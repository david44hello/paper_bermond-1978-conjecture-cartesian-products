-- Copyright (C) Dave Goel 2026--now.
-- SPDX-License-Identifier: Apache-2.0
module

public import Bermond.Defs.SignedSwitch

/-! # Lifting the signed port graph through a subdivided carrier -/

@[expose] public section

namespace Bermond
namespace SlabPorts

open SimpleGraph Fin.NatCast

variable {V : Type*} {N L : ℕ} [NeZero N] [NeZero L]

/-- The physical end of a port on the indicated side of the cut. -/
def side (lower upper : Fin N → V) (i : Fin N) (b : Bool) : V :=
  if b then lower i else upper i

private theorem map_reachable {A B : Type*} {S : SimpleGraph A} {G : SimpleGraph B}
    (f : A → B) (step : ∀ a b, S.Adj a b → G.Reachable (f a) (f b))
    {x y : A} (h : S.Reachable x y) : G.Reachable (f x) (f y) := by
  obtain ⟨w⟩ := h
  induction w with
  | nil => exact Reachable.refl _
  | cons e _ ih => exact (step _ _ e).trans ih

/-- If the outgoing end of each port can reach the next incoming end, the two
horizontal reconnections for every matched pair and the intact unmatched ports
realize every connection of the concrete signed switch on the physical ends. -/
theorem ends_reachable (G : SimpleGraph V) (lower upper : Fin N → V)
    (σ : Fin N → Bool) (M : Finset (Sym2 (Fin N)))
    (support : (switchedGraph σ M).Preconnected)
    (arc : ∀ i, G.Reachable (side lower upper i (!(σ i)))
      (side lower upper (i+1) (σ (i+1))))
    (intact : ∀ i, (∀ e ∈ M, i ∉ e) → G.Reachable (lower i) (upper i))
    (join : ∀ i j, s(i,j) ∈ M → ∀ b, G.Reachable (side lower upper i b)
      (side lower upper j b)) :
    ∀ i j b c, G.Reachable (side lower upper i b) (side lower upper j c) := by
  let phys (a : HalfEdge N) :=
    side lower upper a.1 (if a.2 = 0 then σ a.1 else !(σ a.1))
  have step : ∀ a b, (switchedGraph σ M).Adj a b → G.Reachable (phys a) (phys b) := by
    rintro ⟨i,p⟩ ⟨j,q⟩ ⟨_, ha | hp⟩
    · rcases ha with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩
      all_goals cases h
      · exact Reachable.refl _
      · exact Reachable.refl _
      · exact arc i
      · simpa [phys] using (arc (i-1)).symm
    · obtain ⟨⟨hp,hq⟩, hu | hm⟩ := hp
      · obtain ⟨hij,hpq,hun⟩ := hu
        change i = j at hij
        subst j
        have h := intact i hun
        have hrev := h.symm
        change p ≠ 2 at hp
        change q ≠ 2 at hq
        change p ≠ q at hpq
        fin_cases p <;> fin_cases q <;> cases hs : σ i <;>
          simp_all [phys,side]
      · obtain ⟨hm,_,he⟩ := hm
        change s(i,j) ∈ M at hm
        change p ≠ 2 at hp
        change q ≠ 2 at hq
        change (σ i = σ j ∧ p = q) ∨ (σ i ≠ σ j ∧ p ≠ q) at he
        have same : (if p = 0 then σ i else !(σ i)) =
            (if q = 0 then σ j else !(σ j)) := by
          fin_cases p <;> fin_cases q <;> cases hs : σ i <;> cases ht : σ j <;> simp_all
        change G.Reachable (side lower upper i _) (side lower upper j _)
        rw [same]
        exact join i j hm _
  have realize (i : Fin N) (b : Bool) : ∃ p : Fin 3, phys (i,p) = side lower upper i b := by
    by_cases h : σ i = b
    · exact ⟨0, by simp [phys,h]⟩
    · exact ⟨1, by cases hs : σ i <;> cases b <;> simp_all [phys]⟩
  intro i j b c
  obtain ⟨p,hp⟩ := realize i b
  obtain ⟨q,hq⟩ := realize j c
  rw [← hp, ← hq]
  exact map_reachable phys step (support _ _)

/-- A path-based version for carriers where the switch can also replace whole
port paths. Every physical vertex must lie in reach of some physical port end. -/
theorem connected_of_port_paths (G : SimpleGraph V) (lower upper : Fin N → V)
    (σ : Fin N → Bool) (M : Finset (Sym2 (Fin N)))
    (support : (switchedGraph σ M).Preconnected)
    (arc : ∀ i, G.Reachable (side lower upper i (!(σ i)))
      (side lower upper (i+1) (σ (i+1))))
    (intact : ∀ i, (∀ e ∈ M, i ∉ e) → G.Reachable (lower i) (upper i))
    (join : ∀ i j, s(i,j) ∈ M → ∀ b, G.Reachable (side lower upper i b)
      (side lower upper j b))
    (cover : ∀ v, ∃ i b, G.Reachable v (side lower upper i b)) : G.Connected := by
  let : Nonempty V := ⟨lower 0⟩
  refine ⟨?_⟩
  intro v w
  obtain ⟨i,b,h⟩ := cover v
  obtain ⟨j,c,k⟩ := cover w
  exact h.trans ((ends_reachable G lower upper σ M support arc intact join i j b c).trans k.symm)

private theorem range_reachable {G : SimpleGraph V} (v : ℕ → V) {a b : ℕ} (h : a ≤ b)
    (step : ∀ k, a ≤ k → k < b → G.Reachable (v k) (v (k+1))) :
    G.Reachable (v a) (v b) := by
  induction b, h using Nat.le_induction with
  | base => exact Reachable.refl _
  | succ b hab ih =>
    exact (ih (fun k hak hkb => step k hak (by omega))).trans (step b hab (by omega))

/-- Strictly increasing port positions give an uncut arc from each successor
vertex to the start of the next port, including the wrap past tour index zero. -/
theorem ordered_arcs (G : SimpleGraph V) (tour : Fin L → V)
    (pos : Fin N → Fin L) (mono : StrictMono pos)
    (keep : ∀ k, (∀ i, pos i ≠ k) → G.Reachable (tour k) (tour (k+1))) (i : Fin N) :
    G.Reachable (tour (pos i+1)) (tour (pos (i+1))) := by
  let v (k : ℕ) := tour (k : Fin L)
  have run {a b : ℕ} (hab : a ≤ b) (hb : b ≤ L)
      (gap : ∀ k, a ≤ k → k < b → ∀ j, (pos j).val ≠ k) :
      G.Reachable (v a) (v b) := by
    apply range_reachable v hab
    intro k hak hkb
    have hk : k < L := by omega
    have h := keep (k : Fin L) (by
      intro j hj
      exact gap k hak hkb j (by simpa [Fin.val_natCast, Nat.mod_eq_of_lt hk] using congrArg Fin.val hj))
    simpa [v] using h
  have hmono {a b : Fin N} (h : a < b) : (pos a).val < (pos b).val := mono h
  by_cases hi : i.val+1 < N
  · have hs : (i+1 : Fin N).val = i.val+1 := by
      simp [Fin.val_add,Nat.add_mod_mod,Nat.mod_eq_of_lt hi]
    have hlt : i < i+1 := Fin.lt_def.mpr (by omega)
    have h := run (a := (pos i).val+1) (b := (pos (i+1)).val)
      (hmono hlt) (Nat.le_of_lt (pos _).isLt) (by
        intro k hak hkb j he
        by_cases hj : j ≤ i
        · have hj' : (pos j).val ≤ (pos i).val := mono.monotone hj
          omega
        · have hj' : i+1 ≤ j := Fin.le_def.mpr (by change ¬ j.val ≤ i.val at hj; omega)
          have hh : (pos (i+1)).val ≤ (pos j).val := mono.monotone hj'
          omega)
    simpa [v] using h
  · have hs : i+1 = 0 := by
      apply Fin.ext
      have he : i.val+1 = N := by have := i.isLt; omega
      simp [Fin.val_add,Nat.add_mod_mod,he]
    have tail := run (a := (pos i).val+1) (b := L) (pos i).isLt le_rfl (by
      intro k hak hkb j he
      have hj : j ≤ i := Fin.le_def.mpr (by have := j.isLt; omega)
      have hh : (pos j).val ≤ (pos i).val := mono.monotone hj
      omega)
    have head := run (a := 0) (b := (pos 0).val) (Nat.zero_le _) (Nat.le_of_lt (pos _).isLt) (by
      intro k _ hkb j he
      have hh : (pos 0).val ≤ (pos j).val := mono.monotone (Fin.zero_le j)
      omega)
    rw [hs]
    have ht : G.Reachable (tour (pos i+1)) (tour 0) := by simpa [v] using tail
    exact ht.trans (by simpa [v] using head)

/-- Connectivity from individual tour steps and the two horizontal copies of
each matching pair. Port order constructs the intervening arcs automatically,
and surjectivity of the tour accounts for every physical vertex. -/
theorem connected_of_ordered_trade (G : SimpleGraph V) (tour : Fin L → V)
    (onto : Function.Surjective tour) (pos : Fin N → Fin L) (mono : StrictMono pos)
    (lower upper : Fin N → V) (σ : Fin N → Bool) (M : Finset (Sym2 (Fin N)))
    (orientation : ∀ i, tour (pos i) = side lower upper i (σ i) ∧
      tour (pos i+1) = side lower upper i (!(σ i)))
    (support : (switchedGraph σ M).Preconnected)
    (keep : ∀ k, (∀ i, pos i = k → ∀ e ∈ M, i ∉ e) →
      G.Reachable (tour k) (tour (k+1)))
    (join : ∀ i j, s(i,j) ∈ M → ∀ b, G.Reachable (side lower upper i b)
      (side lower upper j b)) : G.Connected := by
  have intact (i) (hu : ∀ e ∈ M, i ∉ e) : G.Reachable (lower i) (upper i) := by
    have h := keep (pos i) (fun j hj => mono.injective hj ▸ hu)
    rw [(orientation i).1, (orientation i).2] at h
    cases hs : σ i
    · simpa [side,hs] using h.symm
    · simpa [side,hs] using h
  have arc i := ordered_arcs G tour pos mono
    (fun k hk => keep k (fun j hj => (hk j hj).elim)) i
  have ends := ends_reachable G lower upper σ M support (by
    intro i
    simpa only [← (orientation i).2, ← (orientation (i+1)).1] using arc i) intact join
  have step (k : Fin L) : G.Reachable (tour k) (tour (k+1)) := by
    by_cases h : ∃ i, pos i = k
    · obtain ⟨i,rfl⟩ := h
      rw [(orientation i).1, (orientation i).2]
      exact ends i i _ _
    · exact keep k (fun i hi => (h ⟨i,hi⟩).elim)
  have all (k : Fin L) : G.Reachable (tour 0) (tour k) := by
    have h := range_reachable (G := G) (fun a : ℕ => tour (a : Fin L)) (Nat.zero_le k.val)
      (fun j _ _ => by simpa using step (j : Fin L))
    simpa using h
  let : Nonempty V := ⟨tour 0⟩
  refine ⟨?_⟩
  intro x y
  obtain ⟨k,rfl⟩ := onto x
  obtain ⟨j,rfl⟩ := onto y
  exact (all k).symm.trans (all j)

/-- A uniform reversal of the cut orientation preserves the concrete support. -/
theorem switchedGraph_xor (flip : Bool) (σ : Fin N → Bool) (M : Finset (Sym2 (Fin N))) :
    switchedGraph (fun i => xor flip (σ i)) M = switchedGraph σ M := by
  ext a b
  cases flip <;> simp [switchedGraph,portAdj,Bool.xor]

end SlabPorts
end Bermond
