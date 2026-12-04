-- Copyright (C) Dave Goel 2026--now.
-- SPDX-License-Identifier: Apache-2.0
module

public import Bermond.Proofs.Sec3SeedCandidates

@[expose] public section

namespace Bermond
namespace SeedWindows

variable {n s : ℕ} {H : SimpleGraph (Fin n)}

def auxGraph (D : HamiltonDecomp H s) (J : Finset (Fin s)) (F : Finset (Sym2 (Fin n))) :
    SimpleGraph (Fin (n-4)) where
  Adj z w := physical n s(z,w) ∉ F ∧ ∃ j : Fin s, 2 ≤ j.val ∧ j ∉ J ∧
    (D.cycles j).Adj (workingColEquiv n z) (workingColEquiv n w)
  symm := ⟨fun _ _ ⟨hf,j,hj,hj',ha⟩ =>
    ⟨by simpa only [Sym2.eq_swap] using hf, j,hj,hj',ha.symm⟩⟩
  loopless := ⟨fun _ ⟨_,_,_,_,h⟩ => h.ne rfl⟩

private def down [NeZero (n-4)] (x : Fin n) : Fin (n-4) :=
  if h : 4 ≤ x.val then ⟨x.val-4,by have := x.isLt; omega⟩ else 0

private theorem lift_down [NeZero (n-4)] {x : Fin n} (h : 4 ≤ x.val) :
    workingColEquiv n (down x) = x := by
  apply Fin.ext
  simp [workingColEquiv, down, h]

private theorem unusedNeighbor (D : HamiltonDecomp H s) (F : Finset (Sym2 (Fin n)))
    (hF : IsMatching F) (x : Fin n) (j : Fin s) :
    ∃ w : Fin n, (D.cycles j).Adj x w ∧ s(x,w) ∉ F := by
  classical
  obtain ⟨hn, ⟨iso⟩⟩ := D.isCycle j
  have hcard : ((D.cycles j).neighborSet x).ncard = 2 := by
    rw [Set.ncard_congr' (iso.symm.mapNeighborSet x)]
    generalize iso.symm x = i
    generalize hq : Fintype.card (Fin n) = q at hn i ⊢
    obtain ⟨k,rfl⟩ : ∃ k, q=k+3 := ⟨q-3,by omega⟩
    simpa [← Set.toFinset_card, SimpleGraph.degree, SimpleGraph.neighborFinset] using
      SimpleGraph.cycleGraph_degree_three_le (v := i)
  obtain ⟨v,hv⟩ := Set.nonempty_of_ncard_ne_zero (by omega : ((D.cycles j).neighborSet x).ncard ≠ 0)
  by_cases hf : s(x,v) ∈ F
  · obtain ⟨w,hw,hne⟩ := ((D.cycles j).neighborSet x).exists_ne_of_one_lt_ncard (by omega) v
    refine ⟨w,hw, fun hb => ?_⟩
    apply hF.2 s(x,v) hf s(x,w) hb _ x (Sym2.mem_mk_left ..) (Sym2.mem_mk_left ..)
    intro eqv
    rcases Sym2.eq_iff.mp eqv with ⟨_,h⟩ | ⟨h,k⟩
    · exact hne h.symm
    · exact hne (h.symm.trans k.symm)
  · exact ⟨v,hv,hf⟩

/-- Each color supplies a different neighbor even after a forbidden matching is removed.
At most four selected neighbors lie outside the working set. -/
theorem aux_degree [NeZero (n-4)] (D : HamiltonDecomp H s) (J : Finset (Fin s))
    (hJ : J.card ≤ 1) (F : Finset (Sym2 (Fin n))) (hF : IsMatching F) (z : Fin (n-4)) :
    s ≤ ((auxGraph D J F).neighborSet z).ncard + 7 := by
  classical
  let x := workingColEquiv n z
  choose nb ha hf using unusedNeighbor D F hF x
  have hi : Function.Injective nb := by
    intro i j eqv
    by_contra h
    exact SimpleGraph.disjoint_left.mp (D.pairwiseDisjoint h) _ _ (ha i) (eqv ▸ ha j)
  let core := Finset.univ.filter fun j : Fin s => (nb j).val < 4
  let low := Finset.univ.filter fun j : Fin s => j.val < 2
  have hc : core.card ≤ 4 := by
    rw [← Finset.card_range 4]
    apply Finset.card_le_card_of_injOn (fun j => (nb j).val)
    · exact fun _ h => Finset.mem_range.mpr (Finset.mem_filter.mp h).2
    · exact (Fin.val_injective.comp hi).injOn
  have hl : low.card ≤ 2 := by
    rw [← Finset.card_range 2]
    apply Finset.card_le_card_of_injOn Fin.val
    · exact fun _ h => Finset.mem_range.mpr (Finset.mem_filter.mp h).2
    · exact Fin.val_injective.injOn
  let bad := core ∪ (low ∪ J)
  let good := Finset.univ \ bad
  have hb : bad.card ≤ 7 := by
    have := Finset.card_union_le core (low ∪ J)
    have := Finset.card_union_le low J
    dsimp only [bad]
    omega
  have spec {j : Fin s} (hj : j ∈ good) : 4 ≤ (nb j).val ∧ 2 ≤ j.val ∧ j ∉ J := by
    simp [good,bad,core,low,not_or] at hj
    exact ⟨hj.1,by omega,hj.2.2⟩
  have hg : good.card ≤ ((auxGraph D J F).neighborSet z).ncard := by
    rw [SimpleGraph.ncard_neighborSet]
    change good.card ≤ ((auxGraph D J F).neighborFinset z).card
    apply Finset.card_le_card_of_injOn (fun j => down (nb j))
    · intro j hj
      obtain ⟨h1,h2,h3⟩ := spec hj
      change down (nb j) ∈ (auxGraph D J F).neighborFinset z
      rw [SimpleGraph.mem_neighborFinset]
      change s(x,workingColEquiv n (down (nb j))) ∉ F ∧ ∃ k, 2 ≤ k.val ∧ k ∉ J ∧
        (D.cycles k).Adj x (workingColEquiv n (down (nb j)))
      rw [lift_down h1]
      exact ⟨hf j,j,h2,h3,ha j⟩
    · intro i h₁ j h₂ h
      apply hi
      simpa only [lift_down (spec h₁).1, lift_down (spec h₂).1] using congrArg (workingColEquiv n) h
  have sizes := Finset.card_le_card_sdiff_add_card (s := (Finset.univ : Finset (Fin s))) (t := bad)
  change Finset.univ.card ≤ good.card+bad.card at sizes
  simp only [Finset.card_univ, Fintype.card_fin] at sizes
  omega

end SeedWindows
end Bermond
