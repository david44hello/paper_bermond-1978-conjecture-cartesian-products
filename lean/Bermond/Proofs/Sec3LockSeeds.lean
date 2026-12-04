-- Copyright (C) Dave Goel 2026--now.
-- SPDX-License-Identifier: Apache-2.0
module

public import Bermond.Proofs.Sec3SeedPick

@[expose] public section

namespace Bermond

open SeedWindows SeedDet

/-- Paired even-color lock seeds on three ordered windows of the second Hamilton cycle. -/
theorem lem_3_2_even_s_lock_seeds_proved :
    ∃ s_seed : ℕ, ∀ (n s : ℕ) [NeZero n]
      (H : SimpleGraph (Fin n)) (D : HamiltonDecomp H s)
      (_ : Even s) (hs2 : 2 ≤ s), s_seed ≤ s → 2 * s + 1 ≤ n → n ≤ 6 * s →
      D.cycles ⟨0, by omega⟩ = SimpleGraph.cycleGraph n →
      ∃ (φ : SimpleGraph.cycleGraph n ≃g D.cycles ⟨1, by omega⟩) (start : ℕ),
        -- Contiguous `L₀ = 90040`-edge subpath `P₀ ⊆ H₂[W]`:
        (∀ t : ℕ, t ≤ 90040 → 4 ≤ (φ ⟨(start + t) % n, Nat.mod_lt _ (NeZero.pos n)⟩).1) ∧
        let edgeAt (t : ℕ) : Sym2 (Fin n) :=
          s(φ ⟨(start + t) % n, Nat.mod_lt _ (NeZero.pos n)⟩,
            φ ⟨(start + t + 1) % n, Nat.mod_lt _ (NeZero.pos n)⟩)
        let _W₁ : Finset (Sym2 (Fin n)) := (Finset.range 30000).image edgeAt
        let W₂ : Finset (Sym2 (Fin n)) := (Finset.range 30000).image (fun t => edgeAt (30010 + t))
        let _W₃ : Finset (Sym2 (Fin n)) := (Finset.range 30000).image (fun t => edgeAt (60020 + t))
        -- (1) Size-4 matching `M₀^od` with `f₁ ∈ W₁`, `f₂ ∈ W₃`, `g₁, g₂` distinct colors `≥ 2`, `det = 1`:
        ∃ (M₀_od : Finset (Sym2 (Fin (n - 4)))) (t₁ t₂ : ℕ),
          t₁ < 30000 ∧ t₂ < 30000 ∧
          IsMatching M₀_od ∧ M₀_od.card = 4 ∧
          (signedCrossingMatrix (altPortSign n) M₀_od).det = 1 ∧
          edgeAt t₁ ∈ liftWorkingMatching M₀_od ∧
          edgeAt (60020 + t₂) ∈ liftWorkingMatching M₀_od ∧
          (∃ (j₁ j₂ : Fin s) (g₁ g₂ : Sym2 (Fin n)),
            2 ≤ j₁.1 ∧ 2 ≤ j₂.1 ∧ j₁ ≠ j₂ ∧
            g₁ ∈ (D.cycles j₁).edgeSet ∧ g₂ ∈ (D.cycles j₂).edgeSet ∧
            liftWorkingMatching M₀_od = {edgeAt t₁, edgeAt (60020 + t₂), g₁, g₂}) ∧
          -- (2) For any `(2, 1, ..., 1)`-rainbow `M_od ⊇ M₀_od`, there exists `M₀^ev` size 2 in `W₂` avoiding `M_od`:
          (∀ M_od : Finset (Sym2 (Fin (n - 4))),
            let k : Fin s → ℕ := fun j => if j.1 = 1 then 2 else 1
            M₀_od ⊆ M_od →
            IsRainbowMatching D.cycles (Finset.univ.erase ⟨0, by omega⟩) k (workingCols n)
              (liftWorkingMatching M_od) →
            ∃ (M₀_ev : Finset (Sym2 (Fin (n - 4)))) (e₁ g₃ : Sym2 (Fin n)) (j₃ : Fin s),
              IsMatching M₀_ev ∧ M₀_ev.card = 2 ∧
              Disjoint M₀_ev M_od ∧
              (signedCrossingMatrix (altPortSign n) M₀_ev).det = 1 ∧
              e₁ ∈ W₂ ∧ 2 ≤ j₃.1 ∧ g₃ ∈ (D.cycles j₃).edgeSet ∧
              liftWorkingMatching M₀_ev = {e₁, g₃}) ∧
          -- (3) The first edge `edgeAt (t₁ + 1)` of `I₁` facing `f₁` is vertex-disjoint from `f₂`:
          Disjoint (Sym2.toFinset (edgeAt (t₁ + 1))) (Sym2.toFinset (edgeAt (60020 + t₂))) := by
  classical
  refine ⟨225102, ?_⟩
  intro n s _ H D _ hs2 hs hnlo hnhi hzero
  have hn : 450205 ≤ n := by omega
  let _ : NeZero (n-4) := ⟨by omega⟩
  let one : Fin s := ⟨1,by omega⟩
  let zero : Fin s := ⟨0,by omega⟩
  have h10 : one ≠ zero := fun h => (by decide : (1 : ℕ) ≠ 0) (congrArg Fin.val h)
  obtain ⟨φ⟩ : Nonempty (SimpleGraph.cycleGraph n ≃g D.cycles one) := by
    have h : Nonempty (SimpleGraph.cycleGraph (Fintype.card (Fin n)) ≃g D.cycles one) :=
      (D.isCycle one).2
    rwa [Fintype.card_fin] at h
  obtain ⟨start, fits, safe⟩ := exists_clear hn φ φ.injective
  let p : Path φ := ⟨start, fits, safe, φ.injective⟩
  have hC : Disjoint (D.cycles one) (SimpleGraph.cycleGraph n) := by
    rw [← hzero]
    exact D.pairwiseDisjoint h10
  let σ := altPortSign n
  have hempty : IsMatching (∅ : Finset (Sym2 (Fin n))) := by simp [IsMatching]
  obtain ⟨a⟩ := pick (by omega) (by omega) hnhi D φ p hC 0 (by decide)
    (initial σ) ∅ (by simp) ∅ (by simp) ∅ ∅ hempty (by simp)
  have ha : (signedCrossingMatrix σ {a.e,a.g}).det = 1 := (initial_score σ a.ne).trans a.good
  let S := ({a.e,a.g} : Finset _)
  obtain ⟨b⟩ := pick (by omega) (by omega) hnhi D φ p hC 60020 (by decide)
    (locked σ a.e a.g a.ne ha) (matchingVerts S) (verts_pair_le ..) {a.j} (by simp)
    ∅ ∅ hempty (by simp)
  let T := ({b.e,b.g} : Finset _)
  have clean : ∀ e ∈ T, ∀ v ∈ e, v ∉ matchingVerts S := by
    intro e he
    rcases (show e=b.e ∨ e=b.g by simpa [T] using he) with rfl | rfl
    · exact b.e_free
    · exact b.g_free
  obtain ⟨hmatch, hdis⟩ := match_union a.matched b.matched clean
  have sep {e g} (he : e ∈ S) (hg : g ∈ T) : e ≠ g :=
    fun eqv => Finset.disjoint_left.mp hdis he (eqv ▸ hg)
  let M := S ∪ T
  have hM : M = {a.e,a.g,b.e,b.g} := by
    ext z
    simp only [M,S,T,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton]
    tauto
  have detM : (signedCrossingMatrix σ M).det = 1 := by
    rw [hM, locked_score σ a.ne ha (sep (by simp [S]) (by simp [T]))
      (sep (by simp [S]) (by simp [T])) (sep (by simp [S]) (by simp [T]))
      (sep (by simp [S]) (by simp [T])) b.ne]
    exact b.good
  have e₁ : physical n a.e = edgeAt φ p.start a.t := by simpa using a.edge
  have lifted : liftWorkingMatching M =
      {edgeAt φ p.start a.t, edgeAt φ p.start (60020+b.t), physical n a.g, physical n b.g} := by
    rw [hM]
    simp only [liftWorkingMatching,Finset.image_insert,Finset.image_singleton]
    change {physical n a.e, physical n a.g, physical n b.e, physical n b.g} = _
    rw [e₁, b.edge, Finset.insert_comm (physical n a.g)]
  refine ⟨φ,p.start,p.safe,M,a.t,b.t,a.ht,b.ht,hmatch,?_,detM,?_,?_,?_,?_,p.gap_disjoint _ _ a.ht b.ht⟩
  · change (S ∪ T).card = 4
    rw [Finset.card_union_of_disjoint hdis, Finset.card_pair a.ne, Finset.card_pair b.ne]
  · change edgeAt φ p.start a.t ∈ liftWorkingMatching M
    rw [lifted]
    simp
  · change edgeAt φ p.start (60020+b.t) ∈ liftWorkingMatching M
    rw [lifted]
    simp
  · exact ⟨a.j,b.j,physical n a.g,physical n b.g,a.color,b.color,
      fun eqv => b.unused (Finset.mem_singleton.mpr eqv.symm),a.aux,b.aux,lifted⟩
  · intro Modd k _ hrain
    let F := liftWorkingMatching Modd
    have hone : one ∈ (Finset.univ : Finset (Fin s)).erase zero :=
      Finset.mem_erase.mpr ⟨h10,Finset.mem_univ _⟩
    obtain ⟨B, hB, hsize⟩ := hrain.2.2.2 one hone
    have htwo : B.card ≤ 2 := by simpa [one,k] using hsize.le
    obtain ⟨c⟩ := pick (by omega) (by omega) hnhi D φ p hC 30010 (by decide)
      (initial σ) ∅ (by simp) ∅ (by simp) F B hrain.1 htwo
    have hE : physical n c.e ∈ (D.cycles one).edgeSet := by
      rw [c.edge]
      exact edgeAt_mem (by omega) φ _ _
    have cleanE : physical n c.e ∉ F := fun h => c.window_ok ((hB _).mpr ⟨h,hE⟩)
    refine ⟨{c.e,c.g}, physical n c.e, physical n c.g, c.j, c.matched, Finset.card_pair c.ne,
      ?_, (initial_score σ c.ne).trans c.good, ?_, c.color, c.aux, ?_⟩
    · apply Finset.disjoint_left.mpr
      intro e he hf
      have hf' : physical n e ∈ F := Finset.mem_image_of_mem _ hf
      rcases (show e=c.e ∨ e=c.g by simpa using he) with rfl | rfl
      · exact cleanE hf'
      · exact c.aux_ok hf'
    · exact Finset.mem_image.mpr ⟨c.t,Finset.mem_range.mpr c.ht,c.edge.symm⟩
    · simp [liftWorkingMatching, physical]

end Bermond
