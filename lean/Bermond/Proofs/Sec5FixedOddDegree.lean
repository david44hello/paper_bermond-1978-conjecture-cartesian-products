-- Copyright (C) Dave Goel 2026--now.
-- SPDX-License-Identifier: Apache-2.0
module

public import Bermond.Proofs.Sec5FixedOddTour
public import Bermond.Proofs.Sec2SlabColorsDegree

@[expose] public section

namespace Bermond.FixedOdd

open SimpleGraph

variable {m : ℕ} [NeZero m] {V : Type*} [Fintype V]

theorem row_ne_next (h : Fin m) (hm : 2 ≤ m) : h ≠ h+1 := by
  intro e
  have eq : (1 : Fin m) = 0 := add_left_cancel (show h+1=h+0 by simpa using e.symm)
  have hh := congrArg Fin.val eq
  simp [Nat.mod_eq_of_lt (show 1<m by omega)] at hh

theorem exchange_degree {W : Type*} [Finite W] (G R A : SimpleGraph W)
    (sub : R ≤ G) (dis : Disjoint A G) (v : W)
    (eq : (A.neighborSet v).ncard = (R.neighborSet v).ncard) :
    (((G \ R) ⊔ A).neighborSet v).ncard = (G.neighborSet v).ncard := by
  rw [neighborSet_sup,neighborSet_sdiff,Set.ncard_union_eq]
  · have rem := Set.ncard_sdiff_add_ncard_of_subset (show R.neighborSet v ⊆ G.neighborSet v from
        fun _ h => sub h)
    omega
  · exact Set.disjoint_left.mpr fun w h ha => (SimpleGraph.disjoint_left.mp dis v w ha) h.1

/-- On one cut each affected vertex exchanges one vertical for one horizontal
neighbor. The row index includes the wrap from the last layer to zero. -/
theorem cut_neighbor_count (hm : 2 ≤ m) (h : Fin m) (E : SimpleGraph V) (thin : SlabColors.Thin E)
    (v : Fin m × V) : ((horizontalAt h E).neighborSet v).ncard = ((verticalAt h E).neighborSet v).ncard := by
  classical
  obtain ⟨i,x⟩ := v
  by_cases inrow : i=h ∨ i=h+1
  · by_cases active : x ∈ E.support
    · obtain ⟨y,hy⟩ := active
      have hor : (horizontalAt h E).neighborSet (i,x) = {(i,y)} := by
        ext p; obtain ⟨j,z⟩ := p
        constructor
        · rintro ⟨rfl,_,hz⟩
          exact Prod.ext rfl (thin hz hy)
        · intro he; obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Set.mem_singleton_iff.mp he)
          exact ⟨rfl,inrow,hy⟩
      let j := if i=h then h+1 else h
      have ver : (verticalAt h E).neighborSet (i,x) = {(j,x)} := by
        ext p; obtain ⟨l,z⟩ := p
        have ne := row_ne_next h hm
        constructor
        · rintro ⟨_,rfl,_,⟨ih,lh⟩ | ⟨lh,ih⟩⟩
          · dsimp only at ih lh; exact Prod.ext (by simp [j,ih,lh]) rfl
          · dsimp only at ih lh; exact Prod.ext (by simp [j,ih,lh,ne.symm]) rfl
        · intro he; obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Set.mem_singleton_iff.mp he)
          rcases inrow with rfl | eq
          · exact ⟨by simpa [j] using ne,rfl,⟨y,hy⟩,.inl ⟨rfl,by simp [j]⟩⟩
          · exact ⟨by simp [j,eq,ne.symm],rfl,⟨y,hy⟩,.inr ⟨by simp [j,eq,ne.symm],eq⟩⟩
      rw [hor,ver]; simp
    · have hor : (horizontalAt h E).neighborSet (i,x) = ∅ :=
        Set.eq_empty_iff_forall_notMem.mpr fun _ e => active ⟨_,e.2.2⟩
      have ver : (verticalAt h E).neighborSet (i,x) = ∅ :=
        Set.eq_empty_iff_forall_notMem.mpr fun _ e => active e.2.2.1
      rw [hor,ver]
  · have hor : (horizontalAt h E).neighborSet (i,x) = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun _ e => inrow e.2.1
    have ver : (verticalAt h E).neighborSet (i,x) = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun _ e => inrow (e.2.2.2.imp And.left And.right)
    rw [hor,ver]

theorem single_trade_cycle (hm : 2 ≤ m) (B : SimpleGraph (Fin m × V)) (h : Fin m) (E : SimpleGraph V)
    (old : IsHamiltonCycleGraph B) (thin : SlabColors.Thin E) (sub : verticalAt h E ≤ B)
    (dis : Disjoint (horizontalAt h E) B) (pc : ((B \ verticalAt h E) ⊔ horizontalAt h E).Preconnected) :
    IsHamiltonCycleGraph ((B \ verticalAt h E) ⊔ horizontalAt h E) := by
  apply SlabColors.hamilton_of_preconnected_degree old.1 pc
  intro v
  rw [exchange_degree B _ _ sub dis v (cut_neighbor_count hm h E thin v)]
  exact SlabColors.cycle_neighbor_count old v

end Bermond.FixedOdd
