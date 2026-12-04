-- Copyright (C) Dave Goel 2026--now.
-- SPDX-License-Identifier: Apache-2.0
module

public import Bermond.Proofs.Sec3StageRepairCount
public import Mathlib.LinearAlgebra.Matrix.Block

/-! # Even principal extraction with a protected even seed

Replacing a symmetric binary matrix by its alternating rank-one update costs
at most one unit of rank. Its nonsingular principal minors have even order and
remain nonsingular in the original matrix.
-/

@[expose] public section

namespace Bermond
namespace StageRepair

open Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private theorem self_sq (x : ZMod 2) : x*x = x := by
  fin_cases x <;> rfl

private theorem double_zero (x : ZMod 2) : x+x = 0 := by
  fin_cases x <;> rfl

omit [Fintype ι] [DecidableEq ι] in
private theorem alt_symmetric (A : Matrix ι ι (ZMod 2)) (hs : A.transpose = A) :
    (alternatingUpdate A).transpose = alternatingUpdate A := by
  ext i j
  change A j i + A j j * A i i = _
  rw [show A j i = A i j from congrFun (congrFun hs i) j,mul_comm]
  rfl

omit [Fintype ι] [DecidableEq ι] in
private theorem alt_zero_diag (A : Matrix ι ι (ZMod 2)) (i : ι) : alternatingUpdate A i i = 0 := by
  simp only [alternatingUpdate,self_sq,double_zero]

private theorem even_update (A : Matrix ι ι (ZMod 2)) (hs : A.transpose = A)
    (he : Even (Fintype.card ι)) (hd : A.det = 1) : (alternatingUpdate A).det = 1 := by
  have hu : IsUnit A.det := hd ▸ isUnit_one
  have h := (jacobi_unindexed A⁻¹ (by rw [Matrix.transpose_nonsing_inv,hs])
    (by simp [Matrix.det_nonsing_inv,hd]) he).2.1
  rwa [Matrix.nonsing_inv_nonsing_inv A hu] at h

theorem even_of_alt_det (A : Matrix ι ι (ZMod 2)) (hs : A.transpose = A)
    (hz : ∀ i, A i i = 0) (hd : A.det = 1) : Even (Fintype.card ι) := by
  classical
  by_contra h
  let B : Matrix (ι ⊕ Unit) (ι ⊕ Unit) (ZMod 2) := Matrix.fromBlocks A 0 0 1
  have bs : B.transpose = B := by simp [B,Matrix.fromBlocks_transpose,hs]
  have be : Even (Fintype.card (ι ⊕ Unit)) := by
    simp only [Fintype.card_sum,Fintype.card_unit,Nat.even_iff] at *
    omega
  have bd : B.det = 1 := by simp [B,Matrix.det_fromBlocks_zero₂₁,hd]
  have bad := even_update B bs be bd
  have eq : alternatingUpdate B = Matrix.fromBlocks A 0 0 (0 : Matrix Unit Unit (ZMod 2)) := by
    ext (i|i) (j|j) <;> simp [B,alternatingUpdate,hz,double_zero]
  rw [eq,Matrix.det_fromBlocks_zero₂₁] at bad
  simp at bad

private theorem quadratic_diagonal (A : Matrix ι ι (ZMod 2)) (hs : A.transpose = A) (v : ι → ZMod 2) :
    v ⬝ᵥ (A *ᵥ v) = A.diag ⬝ᵥ v := by
  classical
  have eq (s : Finset ι) :
      (∑ i ∈ s, ∑ j ∈ s, v i * (A i j * v j)) = ∑ i ∈ s, A i i * v i := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert k s hk ih =>
      simp only [Finset.sum_insert hk,Finset.sum_add_distrib,ih]
      have cross : (∑ i ∈ s, v i * (A i k * v k)) = ∑ j ∈ s, v k * (A k j * v j) := by
        apply Finset.sum_congr rfl
        intro i _
        rw [show A i k = A k i from congrFun (congrFun hs k) i]
        ring
      rw [cross]
      have diag : v k * (A k k * v k) = A k k * v k := by
        rw [mul_left_comm,self_sq]
      rw [diag]
      generalize (∑ j ∈ s, v k * (A k j * v j)) = t
      rw [add_assoc,← add_assoc t t,double_zero,zero_add]
  simpa only [dotProduct,Matrix.mulVec,Finset.mul_sum,Matrix.diag] using eq Finset.univ

private theorem det_of_update_det (A : Matrix ι ι (ZMod 2)) (hs : A.transpose = A)
    (hd : (alternatingUpdate A).det ≠ 0) : A.det ≠ 0 := by
  have inj := Matrix.mulVec_injective_iff.mpr (Matrix.linearIndependent_cols_of_det_ne_zero hd)
  have ker : LinearMap.ker A.mulVecLin = ⊥ := LinearMap.ker_eq_bot'.mpr (by
    intro v hv
    change A *ᵥ v = 0 at hv
    have q := quadratic_diagonal A hs v
    rw [hv,dotProduct_zero] at q
    apply inj
    have eq : alternatingUpdate A = A + vecMulVec A.diag A.diag := rfl
    rw [eq,Matrix.add_mulVec,Matrix.vecMulVec_mulVec,hv,q.symm]
    simp)
  exact (Matrix.isUnit_iff_isUnit_det _ |>.mp (Matrix.linearIndependent_col_iff_isUnit.mp
    (Matrix.mulVec_injective_iff.mp (LinearMap.ker_eq_bot.mp ker)))).ne_zero

omit [DecidableEq ι] in
private theorem update_rank (A : Matrix ι ι (ZMod 2)) : A.rank ≤ (alternatingUpdate A).rank + 1 := by
  let B := alternatingUpdate A
  let D := vecMulVec A.diag A.diag
  have eq : A = B + D := by
    ext i j
    change A i j = (A i j + A i i * A j j) + A i i * A j j
    rw [add_assoc,double_zero,add_zero]
  have sub : LinearMap.range A.mulVecLin ≤ LinearMap.range B.mulVecLin + LinearMap.range D.mulVecLin := by
    rintro _ ⟨v,rfl⟩
    apply Submodule.mem_sup.mpr
    refine ⟨B.mulVec v,⟨v,rfl⟩,D.mulVec v,⟨v,rfl⟩,?_⟩
    change B.mulVec v + D.mulVec v = A.mulVec v
    conv_rhs => rw [eq,Matrix.add_mulVec]
  have sumle := (Submodule.finrank_mono sub).trans
    (Submodule.finrank_add_le_finrank_add_finrank _ _)
  exact sumle.trans (Nat.add_le_add_left (Matrix.rank_vecMulVec_le A.diag A.diag) _)

/-- A retained locked principal block of even order extends to an even
nonsingular principal block of order at least the original rank minus one. -/
theorem even_principal_basis (A : Matrix ι ι (ZMod 2)) (hs : A.transpose = A)
    (seed : Finset ι) (hse : Even seed.card) (hd : (minor A seed).det = 1) :
    ∃ u : Finset ι, seed ⊆ u ∧ Even u.card ∧ (minor A u).det = 1 ∧ A.rank ≤ u.card + 1 := by
  classical
  have sym (t : Finset ι) : (minor A t).transpose = minor A t := by rw [minor,Matrix.transpose_submatrix,hs]
  have eq (t : Finset ι) : minor (alternatingUpdate A) t = alternatingUpdate (minor A t) := rfl
  have seed' := even_update (minor A seed) (sym seed) (by simpa using hse) hd
  obtain ⟨u,hsub,hu,hr⟩ := principal_basis (alternatingUpdate A) (alt_symmetric A hs) seed
    (by rw [eq,seed']; decide)
  have ev := even_of_alt_det _ (alt_symmetric (minor A u) (sym u)) (alt_zero_diag (minor A u))
    (F2_one _ hu)
  exact ⟨u,hsub,by simpa using ev,F2_one _ (det_of_update_det _ (sym u) hu),
    hr.symm ▸ update_rank A⟩

/-- The repaired seed for Theorem 3.1. At most nullity plus one edges are lost,
and every remaining edge belongs to the actual raw matching. -/
theorem even_submatching {N : ℕ} (σ : Fin N → Bool) {raw seed : Finset (Sym2 (Fin N))}
    (hs : seed ⊆ raw) (he : Even seed.card) (hd : (signedCrossingMatrix σ seed).det = 1) :
    ∃ u : Finset (Sym2 (Fin N)), seed ⊆ u ∧ u ⊆ raw ∧
      (signedCrossingMatrix σ u).det = 1 ∧ Even u.card ∧
      raw.card - u.card ≤ f2Nullity (signedCrossingMatrix σ raw) + 1 := by
  let A := signedCrossingMatrix σ raw
  apply transfer_principal σ hs hd (fun r => Even r ∧ raw.card-r ≤ f2Nullity A+1)
  intro t hc ht
  obtain ⟨u,hu,ev,det,hr⟩ := even_principal_basis A (crossing_symmetric σ raw) t (hc ▸ he) ht
  have rn := A.mulVecLin.finrank_range_add_finrank_ker
  rw [Module.finrank_pi,Fintype.card_coe] at rn
  change A.rank + f2Nullity A = raw.card at rn
  exact ⟨u,hu,det,ev,by omega⟩

end StageRepair
end Bermond

