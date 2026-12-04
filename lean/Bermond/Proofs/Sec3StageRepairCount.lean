-- Copyright (C) Dave Goel 2026--now.
-- SPDX-License-Identifier: Apache-2.0
module

public import Bermond.Proofs.Sec3StageRepairMinor
public import Bermond.Proofs.Sec3Jacobi

/-! # Distinct removable partners and the rank-augmentation count -/

@[expose] public section

namespace Bermond
namespace StageRepair

open Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

noncomputable def alternatingUpdate (A : Matrix ι ι (ZMod 2)) : Matrix ι ι (ZMod 2) :=
  fun i j => A i j + A i i * A j j

theorem jacobi_unindexed (A : Matrix ι ι (ZMod 2)) (hs : A.transpose = A)
    (hd : A.det = 1) (he : Even (Fintype.card ι)) :
    (∀ i, alternatingUpdate A⁻¹ i i = 0) ∧ (alternatingUpdate A⁻¹).det = 1 ∧
    ∀ i j, i ≠ j → alternatingUpdate A⁻¹ i j = 1 →
      (A.submatrix (fun k : {k : ι // k ≠ i ∧ k ≠ j} => k.val) Subtype.val).det = 1 := by
  classical
  let e := (Fintype.equivFin ι).symm
  let B := A.submatrix e e
  have hb : B.transpose = B := by rw [Matrix.transpose_submatrix,hs]
  obtain ⟨diag,det,del⟩ := claim_3_alternating_inverse_jacobi_proved he B hb
    (by simpa only [B,Matrix.det_submatrix_equiv_self] using hd)
  have eq : alternatingUpdate B⁻¹ = (alternatingUpdate A⁻¹).submatrix e e := by
    dsimp only [B]
    rw [Matrix.inv_submatrix_equiv]
    rfl
  change (alternatingUpdate B⁻¹).det = 1 at det
  rw [eq,Matrix.det_submatrix_equiv_self] at det
  refine ⟨?_,det,?_⟩
  · intro i
    have h := diag (e.symm i)
    change alternatingUpdate B⁻¹ _ _ = 0 at h
    simpa only [eq,Matrix.submatrix_apply,Equiv.apply_symm_apply] using h
  · intro i j hij h
    let g := e.subtypeEquiv (p := fun k => k ≠ e.symm i ∧ k ≠ e.symm j)
      (q := fun k => k ≠ i ∧ k ≠ j) (fun k => by simp [Equiv.eq_symm_apply])
    have step := del (e.symm i) (e.symm j) (e.symm.injective.ne hij) (by
      change alternatingUpdate B⁻¹ _ _ = 1
      simpa only [eq,Matrix.submatrix_apply,Equiv.apply_symm_apply] using h)
    rw [← Matrix.det_submatrix_equiv_self g]
    exact step

/-- A nonzero determinant supplies a permutation supported on nonzero entries.
Thus a set of rows has at least as many distinct neighboring columns. -/
theorem det_permutation {R : Type*} [CommRing R] (J : Matrix ι ι R) (h : J.det ≠ 0) :
    ∃ π : Equiv.Perm ι, ∀ i, J i (π i) ≠ 0 := by
  classical
  by_contra! no
  apply h
  rw [Matrix.det_apply']
  apply Finset.sum_eq_zero
  intro π _
  obtain ⟨i,hi⟩ := no π.symm
  have hz : J (π (π.symm i)) (π.symm i) = 0 := by simpa using hi
  rw [Finset.prod_eq_zero (f := fun j => J (π j) j) (Finset.mem_univ (π.symm i)) hz,mul_zero]

theorem removable_partners {N : ℕ} (σ : Fin N → Bool) (u : Finset (Sym2 (Fin N)))
    (he : Even u.card) (hd : (signedCrossingMatrix σ u).det = 1) :
    ∃ π : Equiv.Perm u, ∀ i, i ≠ π i ∧
      (signedCrossingMatrix σ ((u.erase i.val).erase (π i).val)).det = 1 := by
  classical
  let A := signedCrossingMatrix σ u
  obtain ⟨diag,jdet,del⟩ := jacobi_unindexed A (crossing_symmetric σ u) hd (by simpa using he)
  obtain ⟨π,hπ⟩ := det_permutation _ (ne_zero_of_eq_one jdet)
  refine ⟨π,fun i => ?_⟩
  have hne : i ≠ π i := fun e => hπ i (by rw [← e,diag])
  refine ⟨hne,?_⟩
  let t := (u.erase i.val).erase (π i).val
  let g : t ≃ {x : u // x ≠ i ∧ x ≠ π i} :=
    { toFun := fun x =>
        ⟨⟨x.val,Finset.mem_of_mem_erase (Finset.mem_of_mem_erase x.prop)⟩,by
          have h := Finset.mem_erase.mp x.prop
          exact ⟨fun he => (Finset.mem_erase.mp h.2).1 (congrArg Subtype.val he),
            fun he => h.1 (congrArg Subtype.val he)⟩⟩
      invFun := fun x =>
        ⟨x.val.val,Finset.mem_erase.mpr ⟨fun h => x.prop.2 (Subtype.ext h),
          Finset.mem_erase.mpr ⟨fun h => x.prop.1 (Subtype.ext h),x.val.prop⟩⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have h := del i (π i) hne (F2_one _ (hπ i))
  rw [← Matrix.det_submatrix_equiv_self g] at h
  have sub : t ⊆ u := (Finset.erase_subset ..).trans (Finset.erase_subset ..)
  rw [← crossing_submatrix σ sub]
  exact h

/-- If all removable partners of inert rows belong to the locked or obstructed
columns, the three visibility bounds contradict the displayed density threshold. -/
theorem augmentation_count (π : Equiv.Perm ι) (lock xp xq bad : Finset ι) {q : ℕ}
    (hp : 10*xp.card < q) (hq : 10*xq.card < q) (hb : 10*bad.card < q)
    (density : 3*q + 20*lock.card ≤ 10*Fintype.card ι) :
    ∃ i, i ∉ lock ∧ i ∉ xp ∧ i ∉ xq ∧ π i ∉ lock ∧ π i ∉ bad := by
  classical
  let used := lock ∪ xp ∪ xq
  let rest := Finset.univ \ used
  by_contra! no
  have sub : rest.image π ⊆ lock ∪ bad := by
    intro x h
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp h
    have h := (Finset.mem_sdiff.mp hi).2
    simp only [used,Finset.mem_union,not_or] at h
    by_cases hl : π i ∈ lock
    · exact Finset.mem_union_left _ hl
    · exact Finset.mem_union_right _ (no i h.1.1 h.1.2 h.2 hl)
  have cr := Finset.card_le_card sub
  rw [Finset.card_image_of_injective _ π.injective] at cr
  have ct : rest.card + used.card = Fintype.card ι := by
    simpa only [Finset.card_univ] using Finset.card_sdiff_add_card_eq_card (Finset.subset_univ used)
  have c₁ := Finset.card_union_le lock xp
  have c₂ := Finset.card_union_le (lock ∪ xp) xq
  have c₃ := Finset.card_union_le lock bad
  dsimp [used] at ct
  omega

end StageRepair
end Bermond

