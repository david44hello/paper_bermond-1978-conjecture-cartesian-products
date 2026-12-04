-- Copyright (C) Dave Goel 2026--now.
-- SPDX-License-Identifier: Apache-2.0
module

public import Bermond.Defs.SignedSwitch
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! # Extracting a full-rank principal submatching while retaining a locked seed -/

@[expose] public section

namespace Bermond
namespace StageRepair

open Matrix Submodule

variable {ι K : Type*} [Fintype ι] [DecidableEq ι] [Field K]

abbrev minor (A : Matrix ι ι K) (u : Finset ι) : Matrix u u K :=
  A.submatrix Subtype.val Subtype.val

/-- Extend independent seed rows to a row basis. Symmetry makes the same columns
a column basis, so the restriction to the common index set stays nonsingular. -/
theorem principal_basis (A : Matrix ι ι K) (hsym : A.transpose = A) (seed : Finset ι)
    (hseed : (minor A seed).det ≠ 0) :
    ∃ u : Finset ι, seed ⊆ u ∧ (minor A u).det ≠ 0 ∧ u.card = A.rank := by
  classical
  have hs : LinearIndepOn K A.row (seed : Set ι) :=
    LinearIndependent.of_comp (LinearMap.funLeft K K (Subtype.val : seed → ι))
      (Matrix.linearIndependent_rows_of_det_ne_zero hseed)
  let u := (hs.extend (Set.subset_univ _)).toFinset
  have eu : (u : Set ι) = hs.extend (Set.subset_univ _) := Set.coe_toFinset _
  have hu : LinearIndepOn K A.row (u : Set ι) := eu ▸ hs.linearIndepOn_extend _
  have span_eq : span K (A.row '' (u : Set ι)) = span K (Set.range A.row) := by
    rw [eu, hs.span_image_extend_eq_span_image,Set.image_univ]
  have cnt : u.card = A.rank := by
    rw [A.rank_eq_finrank_span_row, ← span_eq, Set.image_eq_range]
    exact (Fintype.card_coe u).symm.trans (finrank_span_eq_card hu).symm
  refine ⟨u, fun _ h => (show (seed : Set ι) ⊆ (u : Set ι) from
    eu ▸ hs.subset_extend _) h, ?_, cnt⟩
  let B := A.submatrix id (Subtype.val : u → ι)
  have hcol : LinearIndependent K B.col := by
    have eq : B.col = fun j : u => A.row j.val := by
      funext j i
      exact congrFun (congrFun hsym j.val) i
    rw [eq]
    exact hu
  have inj : (minor A u).mulVec.Injective := by
    intro v w hvw
    apply (Matrix.mulVec_injective_iff.mpr hcol)
    funext x
    let L (z : u → K) : (ι → K) →ₗ[K] K := ∑ j : u, z j • LinearMap.proj j.val
    have eval (z : u → K) (i : ι) : L z (A.row i) = (B.mulVec z) i := by
      simp [L,B,Matrix.mulVec,dotProduct,Matrix.row,Matrix.submatrix,mul_comm]
    have sub : span K (A.row '' (u : Set ι)) ≤ LinearMap.ker (L v - L w) := by
      apply span_le.mpr
      rintro _ ⟨i,hi,rfl⟩
      change L v (A.row i) - L w (A.row i) = 0
      rw [sub_eq_zero,eval,eval]
      exact congrFun hvw ⟨i,hi⟩
    have hx := sub (span_eq.symm ▸ subset_span (Set.mem_range_self x))
    change L v (A.row x) - L w (A.row x) = 0 at hx
    simpa only [sub_eq_zero,eval] using hx
  exact (Matrix.isUnit_iff_isUnit_det _ |>.mp (Matrix.linearIndependent_col_iff_isUnit.mp
    (Matrix.mulVec_injective_iff.mp inj))).ne_zero

theorem crossing_symmetric {N : ℕ} (σ : Fin N → Bool) (M : Finset (Sym2 (Fin N))) :
    (signedCrossingMatrix σ M).transpose = signedCrossingMatrix σ M := by
  classical
  have swap (a b : Sym2 (Fin N)) : pairInterlace a b → pairInterlace b a := by
    rintro ⟨x,y,z,w,h1,h2,hxy,hzw,h⟩
    exact ⟨z,w,x,y,h2,h1,hzw,hxy,h.symm⟩
  ext a b
  by_cases eq : a = b
  · subst b; rfl
  · simp only [Matrix.transpose_apply,signedCrossingMatrix,eq,Ne.symm eq,ite_false]
    rw [propext ⟨swap b a,swap a b⟩]

/-- Restricting the index set simply restricts the crossing matrix. -/
theorem crossing_submatrix {N : ℕ} (σ : Fin N → Bool) {M T : Finset (Sym2 (Fin N))}
    (h : T ⊆ M) :
    (signedCrossingMatrix σ M).submatrix (Set.inclusion h) (Set.inclusion h) =
    signedCrossingMatrix σ T := by
  classical
  ext x y
  by_cases eq : x = y
  · subst y; simp [signedCrossingMatrix,Set.inclusion]
  · have ne : Set.inclusion h x ≠ Set.inclusion h y := fun e =>
      eq (Subtype.ext (congrArg (fun z : M => z.val) e))
    simp [signedCrossingMatrix,ne,eq,Set.inclusion]

theorem F2_one (x : ZMod 2) (h : x ≠ 0) : x = 1 := by
  fin_cases x <;> first | rfl | exact (h rfl).elim

/-- Convert the matrix-index subtype into an actual finset of original edges. -/
theorem transfer_principal {N : ℕ} (σ : Fin N → Bool) {raw seed : Finset (Sym2 (Fin N))}
    (hs : seed ⊆ raw) (hdet : (signedCrossingMatrix σ seed).det = 1) (P : ℕ → Prop)
    (extract : ∀ t : Finset raw, t.card = seed.card →
      (minor (signedCrossingMatrix σ raw) t).det = 1 →
      ∃ u : Finset raw, t ⊆ u ∧ (minor (signedCrossingMatrix σ raw) u).det = 1 ∧ P u.card) :
    ∃ u : Finset (Sym2 (Fin N)), seed ⊆ u ∧ u ⊆ raw ∧
      (signedCrossingMatrix σ u).det = 1 ∧ P u.card := by
  classical
  let A := signedCrossingMatrix σ raw
  let liftSet (t : Finset (Sym2 (Fin N))) := raw.attach.filter (fun x => x.val ∈ t)
  let lower (t : Finset raw) := t.image Subtype.val
  have lower_sub (t : Finset raw) : lower t ⊆ raw := by
    intro a ha
    obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp ha
    exact x.prop
  have eq_det (t : Finset raw) : (minor A t).det = (signedCrossingMatrix σ (lower t)).det := by
    let e : t ≃ lower t := Equiv.ofBijective (fun x => ⟨x.val.val,Finset.mem_image.mpr ⟨_,x.prop,rfl⟩⟩)
      ⟨fun x y h => Subtype.ext (Subtype.ext (congrArg (fun z : lower t => z.val) h)), by
        rintro ⟨y,hy⟩; obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy; exact ⟨⟨x,hx⟩,rfl⟩⟩
    have he : (signedCrossingMatrix σ (lower t)).submatrix e e = minor A t := by
      rw [← crossing_submatrix σ (lower_sub t)]
      rfl
    rw [← he,Matrix.det_submatrix_equiv_self]
  have ls : lower (liftSet seed) = seed := by
    ext a
    simp only [lower,liftSet,Finset.mem_image,Finset.mem_filter,Finset.mem_attach,true_and]
    exact ⟨fun ⟨_,h,e⟩ => e ▸ h, fun h => ⟨⟨a,hs h⟩,h,rfl⟩⟩
  have sc : (liftSet seed).card = seed.card := by
    calc
      _ = (lower (liftSet seed)).card := (Finset.card_image_of_injective (liftSet seed)
        (show Function.Injective (Subtype.val : raw → _) from Subtype.val_injective)).symm
      _ = seed.card := congrArg Finset.card ls
  obtain ⟨u,hsu,hu,hc⟩ := extract (liftSet seed) sc (by rw [eq_det,ls,hdet])
  refine ⟨lower u, ls ▸ Finset.image_subset_image hsu,lower_sub u,eq_det u ▸ hu,?_⟩
  simpa only [lower,Finset.card_image_of_injective _ Subtype.val_injective] using hc

theorem principal_submatching {N : ℕ} (σ : Fin N → Bool) {raw seed : Finset (Sym2 (Fin N))}
    (hs : seed ⊆ raw) (hdet : (signedCrossingMatrix σ seed).det = 1) :
    ∃ u : Finset (Sym2 (Fin N)), seed ⊆ u ∧ u ⊆ raw ∧
      (signedCrossingMatrix σ u).det = 1 ∧
      u.card + f2Nullity (signedCrossingMatrix σ raw) = raw.card := by
  apply transfer_principal σ hs hdet (fun r => r + f2Nullity (signedCrossingMatrix σ raw) = raw.card)
  intro t _ ht
  let A := signedCrossingMatrix σ raw
  obtain ⟨u,hsu,hu,hc⟩ := principal_basis A (crossing_symmetric σ raw) t (ne_zero_of_eq_one ht)
  have rn := A.mulVecLin.finrank_range_add_finrank_ker
  rw [Module.finrank_pi,Fintype.card_coe] at rn
  exact ⟨u,hsu,F2_one _ hu,hc ▸ rn⟩

end StageRepair
end Bermond
