-- Copyright (C) Dave Goel 2026--now.
-- SPDX-License-Identifier: Apache-2.0
module

public import Bermond.Defs.External
public import Bermond.Proofs.Sec5FixedOddDefs

/-! # Normalization at the reference Hamilton cycle and Stong's large-order range -/

@[expose] public section

namespace Bermond.FixedOdd

open SimpleGraph

private def pullback {X Y : Type*} [Fintype X] [Fintype Y] {H : SimpleGraph Y} {s : ℕ}
    (D : HamiltonDecomp H s) (f : X ≃ Y) : HamiltonDecomp (H.comap f) s where
  cycles j := (D.cycles j).comap f
  isCycle j := by
    obtain ⟨size,⟨φ⟩⟩ := D.isCycle j
    have eq := Fintype.card_congr f
    refine ⟨by omega,?_⟩
    rw [eq]
    exact ⟨φ.trans (Iso.comap f _).symm⟩
  pairwiseDisjoint := by
    intro i j ne
    exact SimpleGraph.disjoint_left.mpr fun x y hi hj =>
      SimpleGraph.disjoint_left.mp (D.pairwiseDisjoint ne) (f x) (f y) hi hj
  iSup_eq := by
    ext x y
    change (⨆ j, (D.cycles j).comap f).Adj x y ↔ H.Adj (f x) (f y)
    conv_rhs => rw [← D.iSup_eq]
    simp only [iSup_adj,comap_adj]

private theorem transport {X Y : Type*} [Fintype X] [Fintype Y] {G : SimpleGraph X} {H : SimpleGraph Y}
    {s : ℕ} (e : G ≃g H) (d : IsHamiltonDecomposable G s) : IsHamiltonDecomposable H s := by
  obtain ⟨D⟩ := d
  have eq : G.comap e.symm.toEquiv = H := by ext x y; exact e.symm.map_rel_iff
  exact eq ▸ (show IsHamiltonDecomposable (G.comap e.symm.toEquiv) s from ⟨pullback D _⟩)

private def liftRight {W X Y : Type*} (C : SimpleGraph W) {G : SimpleGraph X} {H : SimpleGraph Y}
    (e : G ≃g H) : (C □ G) ≃g (C □ H) where
  toEquiv := (Equiv.refl W).prodCongr e.toEquiv
  map_rel_iff' := by
    rintro ⟨i,x⟩ ⟨j,y⟩
    change (C.Adj i j ∧ e x = e y ∨ H.Adj (e x) (e y) ∧ i=j) ↔ _
    simp only [e.injective.eq_iff,e.map_rel_iff]; rfl

private theorem cycle_rank_one {m : ℕ} (hm : 3 ≤ m) : IsHamiltonDecomposable (cycleGraph m) 1 := by
  have hc : IsHamiltonCycleGraph (cycleGraph m) := by
    unfold IsHamiltonCycleGraph
    rw [Fintype.card_fin]; exact ⟨hm,⟨Iso.refl⟩⟩
  exact ⟨⟨fun _ => cycleGraph m,fun _ => hc,fun _ _ h => (h (Subsingleton.elim ..)).elim,by simp⟩⟩

/-- It suffices to treat standard reference cycles and the near range `n ≤ 6s-4`.
The original factor and all its cycles are transported through the same vertex bijection. -/
theorem reduce_fixed_m (stong : Stong1991Hypothesis) (m : ℕ) (hm : 3 ≤ m)
    (near : ∃ t : ℕ, ∀ (n k : ℕ) [NeZero n], t ≤ k+1 → 2*(k+1)+1 ≤ n → n ≤ 6*(k+1)-4 →
      ∀ (H : SimpleGraph (Fin n)) (D : HamiltonDecomp H (k+1)), D.cycles 0 = cycleGraph n →
        IsHamiltonDecomposable (cycleGraph m □ H) (k+2)) :
    ∃ s₃ : ℕ, ∀ (s : ℕ) {W : Type} [Fintype W] (H : SimpleGraph W),
      s₃ ≤ s → 2*s+1 ≤ Fintype.card W → IsHamiltonDecomposable H s →
      IsHamiltonDecomposable (cycleGraph m □ H) (s+1) := by
  obtain ⟨t,small⟩ := near
  refine ⟨max 1 t,?_⟩
  intro s W _ H hs lo d
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show s ≠ 0 by omega)
  let n := Fintype.card W
  let : NeZero n := ⟨by change Fintype.card W ≠ 0; omega⟩
  obtain ⟨D⟩ := d
  obtain ⟨φ⟩ := (D.isCycle 0).2
  let H' := H.comap φ.toEquiv
  let D' : HamiltonDecomp H' (k+1) := pullback D φ.toEquiv
  have ref : D'.cycles 0 = cycleGraph n := by
    ext x y
    exact φ.map_rel_iff
  apply transport (liftRight (cycleGraph m) (Iso.comap φ.toEquiv H))
  change IsHamiltonDecomposable (cycleGraph m □ H') (k+1+1)
  by_cases high : n ≤ 6*(k+1)-4
  · exact small n k (by omega) lo high H' D' ref
  · have large : 6*ceilDiv (k+1) 1 - 3 ≤ n := by
      simp [ceilDiv]; omega
    rw [show k+1+1 = 1+(k+1) by omega]
    exact stong m n 1 (k+1) (cycleGraph m) H' (by decide) (by omega)
      (cycle_rank_one hm) ⟨D'⟩ (.inr (.inr (.inr large)))

end Bermond.FixedOdd
