-- Copyright (C) Dave Goel 2026--now.
-- SPDX-License-Identifier: Apache-2.0
module

public import Bermond.Defs.SignedSwitch

@[expose] public section

namespace Bermond

private theorem portNeighbor {N : ℕ} (σ : Fin N → Bool)
    (M : Finset (Sym2 (Fin N))) (hM : IsMatching M)
    (i : Fin N) (t : Fin 3) (ht : t ≠ 2) :
    ∃ p : HalfEdge N, p.2 ≠ 2 ∧ (i, t) ≠ p ∧
      ∀ w, portAdj σ M (i, t) w ↔ w = p := by
  let u : Fin 3 := if t = 0 then 1 else 0
  have hu : u ≠ 2 ∧ t ≠ u := by dsimp [u]; split <;> omega
  have hflip (b : Fin 3) (hb : b ≠ 2) : t ≠ b ↔ b = u := by
    dsimp [u]; split <;> omega
  by_cases incident : ∃ e ∈ M, i ∈ e
  · obtain ⟨e, he, hi⟩ := incident
    let j := Sym2.Mem.other hi
    have hij : i ≠ j := (Sym2.other_ne (hM.1 e he) hi).symm
    have hspec : s(i, j) = e := Sym2.other_spec hi
    have hp (k : Fin N) : s(i, k) ∈ M ↔ k = j := by
      constructor
      · intro hk
        apply Sym2.congr_right.mp
        rw [hspec]
        by_contra hne
        exact hM.2 _ hk _ he hne i (Sym2.mem_mk_left i k) hi
      · rintro rfl
        exact hspec ▸ he
    let side := if σ i = σ j then t else u
    have hside : side ≠ 2 := by
      dsimp only [side]
      split
      · exact ht
      · exact hu.1
    refine ⟨(j, side), hside, fun h => hij (congrArg Prod.fst h), ?_⟩
    rintro ⟨k, b⟩
    constructor
    · rintro ⟨⟨_, hb⟩, hun | ⟨hk, _, hsign⟩⟩
      · exact (hun.2.2 e he hi).elim
      · obtain rfl := (hp k).mp hk
        apply congrArg (fun b : Fin 3 => (j, b))
        dsimp only at hsign
        rcases hsign with ⟨hs, heq⟩ | ⟨hs, hne⟩
        · simpa [side, hs] using heq.symm
        · simpa [side, hs] using (hflip b hb).mp hne
    · rintro h
      cases h
      refine ⟨⟨ht, hside⟩, Or.inr ⟨(hp _).mpr rfl, hij, ?_⟩⟩
      by_cases hs : σ i = σ j
      · exact Or.inl ⟨hs, by simp [side, hs]⟩
      · exact Or.inr ⟨hs, by simpa [side, hs] using hu.2⟩
  · have hfree (e) (he : e ∈ M) : i ∉ e := fun hi => incident ⟨e, he, hi⟩
    refine ⟨(i, u), hu.1, fun h => hu.2 (congrArg Prod.snd h), ?_⟩
    rintro ⟨k, b⟩
    constructor
    · rintro ⟨⟨_, hb⟩, ⟨hik, htb, _⟩ | ⟨hk, _⟩⟩
      · exact Prod.ext hik.symm ((hflip b hb).mp htb)
      · exact (hfree _ hk (Sym2.mem_mk_left i k)).elim
    · rintro h
      cases h
      exact ⟨⟨ht, hu.1⟩, Or.inl ⟨rfl, hu.2, hfree⟩⟩

private theorem countTwoNeighbors {V : Type*} (G : SimpleGraph V) (v a b : V)
    (hab : a ≠ b) (h : ∀ w, G.Adj v w ↔ w = a ∨ w = b) :
    (G.neighborSet v).ncard = 2 := by
  have hset : G.neighborSet v = {a, b} := by
    ext w
    exact (G.mem_neighborSet v w).trans (h w)
  rw [hset, Set.ncard_pair hab]

/-- Every half-edge has exactly two neighbors after signed port switching. -/
theorem switchedDegree {N : ℕ} [NeZero N] (σ : Fin N → Bool)
    (M : Finset (Sym2 (Fin N))) (hM : IsMatching M) (v : HalfEdge N) :
    ((switchedGraph σ M).neighborSet v).ncard = 2 := by
  obtain ⟨i, t⟩ := v
  by_cases ht : t = 2
  · subst t
    apply countTwoNeighbors _ _ (i, 1) (i + 1, 0)
    · exact fun h => (by decide : (1 : Fin 3) ≠ 0) (congrArg Prod.snd h)
    · intro w
      change ((i, (2 : Fin 3)) ≠ w ∧ (arcAdj _ w ∨ portAdj σ M _ w)) ↔ _
      simp [arcAdj, portAdj]
      rintro (rfl | rfl) h
      · exact (by decide : (2 : Fin 3) ≠ 1) (congrArg Prod.snd h)
      · exact (by decide : (2 : Fin 3) ≠ 0) (congrArg Prod.snd h)
  · obtain ⟨p, hp, hvp, hw⟩ := portNeighbor σ M hM i t ht
    let j := if t = 0 then i - 1 else i
    have harc (w : HalfEdge N) : arcAdj (i, t) w ↔ w = (j, 2) := by
      by_cases h0 : t = 0
      · simp [arcAdj, j, h0]
      · have h1 : t = 1 := by omega
        simp [arcAdj, j, h1]
    apply countTwoNeighbors _ _ (j, 2) p
    · exact fun h => hp (congrArg Prod.snd h).symm
    · intro w
      change ((i, t) ≠ w ∧ (arcAdj _ w ∨ portAdj σ M _ w)) ↔ _
      rw [harc, hw]
      exact ⟨And.right, fun h => ⟨by
        rcases h with rfl | rfl
        · exact fun heq => ht (congrArg Prod.snd heq)
        · exact hvp, h⟩⟩

end Bermond
