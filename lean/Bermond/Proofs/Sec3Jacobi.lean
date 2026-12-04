-- Copyright (C) Dave Goel 2026--now.
-- SPDX-License-Identifier: Apache-2.0
module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Tactic.Ring

/-!
# Section 3.4: Alternating Inverse and Complementary-Minor Identity over `F₂`

Unconditional proof of `claim_3_alternating_inverse_jacobi`:
For any even-order invertible symmetric matrix `A ∈ F₂^{ρ × ρ}`, the alternating
inverse `J = A⁻¹ + a aᵀ` (where `a_i = (A⁻¹)_{ii}`) has zero diagonal, is
nonsingular (`det J = 1`), and whenever `J_{ij} = 1` (`i ≠ j`), the
complementary `(ρ - 2) × (ρ - 2)` principal minor of `A` on `Fin ρ \ {i, j}`
is nonsingular (`det = 1`).
-/

@[expose] public section

namespace Bermond

private theorem zmod2_eq_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 := by
  rcases x with ⟨v, hv⟩
  have hv' : v < 2 := hv
  match v with
  | 0 => left; rfl
  | 1 => right; rfl
  | _ + 2 => omega

private theorem zmod2_eq_of_add_eq_zero {a b : ZMod 2} (h : a + b = 0) : a = b := by
  rcases zmod2_eq_zero_or_one a with rfl | rfl <;>
  rcases zmod2_eq_zero_or_one b with rfl | rfl <;>
  first | rfl | exact absurd h (by decide)

private theorem zmod2_mul_self (x : ZMod 2) : x * x = x := by
  rcases zmod2_eq_zero_or_one x with rfl | rfl <;> decide

private theorem zmod2_add_self (x : ZMod 2) : x + x = 0 := by
  rcases zmod2_eq_zero_or_one x with rfl | rfl <;> decide

/-- A square matrix over `ZMod 2` with `det = 0` has a nonzero vector in its kernel. -/
private theorem exists_nonzero_mulVec_eq_zero_of_det_eq_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι (ZMod 2)) (hdet : M.det = 0) :
    ∃ v : ι → ZMod 2, v ≠ 0 ∧ M.mulVec v = 0 := by
  by_contra h
  push Not at h
  have hinj : Function.Injective (Matrix.mulVecLin M) := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro v hv
    by_contra hv0
    exact h v hv0 hv
  have hunit : IsUnit M.det := by
    have hbij : Function.Bijective (Matrix.mulVecLin M) :=
      ⟨hinj, Finite.injective_iff_surjective.mp hinj⟩
    let e := LinearEquiv.ofBijective (Matrix.mulVecLin M) hbij
    let N : Matrix ι ι (ZMod 2) := LinearMap.toMatrix' e.symm.toLinearMap
    have hinv : M * N = 1 := by
      apply (Matrix.toLin').injective
      apply LinearMap.ext
      intro v
      have h1 : (Matrix.toLin' (M * N)) v = M.mulVec (N.mulVec v) := by
        simp [Matrix.toLin'_mul]
      have h2 : N.mulVec v = e.symm v := by
        have := Matrix.toLin'_toMatrix' e.symm.toLinearMap
        exact congrFun (congrArg DFunLike.coe this) v
      have h3 : M.mulVec (e.symm v) = v := e.apply_symm_apply v
      rw [h1, h2, h3]
      simp
    have hdet1 : M.det * N.det = 1 := by
      rw [← Matrix.det_mul, hinv, Matrix.det_one]
    exact isUnit_iff_exists_inv.mpr ⟨N.det, hdet1⟩
  rw [hdet] at hunit
  exact not_isUnit_zero hunit

/-- For every alternating (symmetric, zero-diagonal) `n × n` matrix `M` over `ZMod 2`,
the cardinality of `{v | M.mulVec v = 0}` equals `2 ^ k` with `Even k ↔ Even n`. -/
private theorem alternating_ker_card_pow_two :
    ∀ (n : ℕ) (M : Matrix (Fin n) (Fin n) (ZMod 2)),
      M.transpose = M → (∀ i, M i i = 0) →
      ∃ k : ℕ, (Finset.univ.filter fun v : Fin n → ZMod 2 => M.mulVec v = 0).card = 2 ^ k ∧
        (Even k ↔ Even n) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro M hsymm hdiag
    by_cases hzero : ∀ i j : Fin n, M i j = 0
    · have hM0 : M = 0 := by ext i j; exact hzero i j
      subst hM0
      refine ⟨n, ?_, Iff.rfl⟩
      have hall : (Finset.univ.filter fun v : Fin n → ZMod 2 => (0 : Matrix (Fin n) (Fin n) (ZMod 2)).mulVec v = 0) =
          Finset.univ := by
        ext v; simp
      rw [hall, Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin]
    · push Not at hzero
      obtain ⟨i₀, j₀, hij_nz⟩ := hzero
      have hij_one : M i₀ j₀ = 1 := by
        rcases zmod2_eq_zero_or_one (M i₀ j₀) with h0 | h1
        · exact absurd h0 hij_nz
        · exact h1
      have hij_ne : i₀ ≠ j₀ := by
        intro heq; subst heq; exact hij_nz (hdiag i₀)
      have hji_one : M j₀ i₀ = 1 := by
        have := congrFun (congrFun hsymm i₀) j₀
        simpa [Matrix.transpose_apply, hij_one] using this
      let S := {k : Fin n // k ≠ i₀ ∧ k ≠ j₀}
      have hn_ge2 : 2 ≤ n := by
        have hlt : ({i₀, j₀} : Finset (Fin n)).card ≤ Fintype.card (Fin n) := Finset.card_le_univ _
        rw [Finset.card_pair hij_ne, Fintype.card_fin] at hlt
        exact hlt
      have hcardS : Fintype.card S = n - 2 := by
        have h1 : Fintype.card S = (Finset.univ.filter fun k : Fin n => k ≠ i₀ ∧ k ≠ j₀).card :=
          Fintype.card_subtype _
        have h2 : (Finset.univ.filter fun k : Fin n => k ≠ i₀ ∧ k ≠ j₀) =
            (Finset.univ.erase i₀).erase j₀ := by
          ext k; simp [and_comm]
        rw [h1, h2, Finset.card_erase_of_mem, Finset.card_erase_of_mem, Finset.card_univ, Fintype.card_fin]
        · omega
        · exact Finset.mem_univ i₀
        · exact Finset.mem_erase.mpr ⟨hij_ne.symm, Finset.mem_univ j₀⟩
      let eS : Fin (n - 2) ≃ S := (Fintype.equivFinOfCardEq hcardS).symm
      let M' : Matrix (Fin (n - 2)) (Fin (n - 2)) (ZMod 2) := fun a b =>
        M (eS a).1 (eS b).1 + M (eS a).1 i₀ * M j₀ (eS b).1 + M (eS a).1 j₀ * M i₀ (eS b).1
      have hM'_symm : M'.transpose = M' := by
        ext a b
        have hs1 : M (eS b).1 (eS a).1 = M (eS a).1 (eS b).1 := congrFun (congrFun hsymm (eS a).1) (eS b).1
        have hs2 : M (eS b).1 i₀ = M i₀ (eS b).1 := congrFun (congrFun hsymm i₀) (eS b).1
        have hs3 : M j₀ (eS a).1 = M (eS a).1 j₀ := congrFun (congrFun hsymm (eS a).1) j₀
        have hs4 : M (eS b).1 j₀ = M j₀ (eS b).1 := congrFun (congrFun hsymm j₀) (eS b).1
        have hs5 : M i₀ (eS a).1 = M (eS a).1 i₀ := congrFun (congrFun hsymm (eS a).1) i₀
        change M (eS b).1 (eS a).1 + M (eS b).1 i₀ * M j₀ (eS a).1 + M (eS b).1 j₀ * M i₀ (eS a).1 =
          M (eS a).1 (eS b).1 + M (eS a).1 i₀ * M j₀ (eS b).1 + M (eS a).1 j₀ * M i₀ (eS b).1
        rw [hs1, hs2, hs3, hs4, hs5]
        ring
      have hM'_diag : ∀ a, M' a a = 0 := by
        intro a
        have hs1 : M j₀ (eS a).1 = M (eS a).1 j₀ := congrFun (congrFun hsymm (eS a).1) j₀
        have hs2 : M i₀ (eS a).1 = M (eS a).1 i₀ := congrFun (congrFun hsymm (eS a).1) i₀
        simp only [M', hdiag, zero_add, hs1, hs2, mul_comm (M (eS a).1 j₀)]
        exact zmod2_add_self _
      obtain ⟨k, hk_card, hk_even⟩ := ih (n - 2) (by omega) M' hM'_symm hM'_diag
      have split_sum : ∀ f : Fin n → ZMod 2,
          ∑ m : Fin n, f m = f i₀ + f j₀ + ∑ b : Fin (n - 2), f (eS b).1 := by
        intro f
        have hsplit : (Finset.univ : Finset (Fin n)) =
            insert i₀ (insert j₀ (Finset.univ.image fun b : Fin (n - 2) => (eS b).1)) := by
          ext m
          simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_image, true_iff]
          by_cases h1 : m = i₀
          · exact Or.inl h1
          · by_cases h2 : m = j₀
            · exact Or.inr (Or.inl h2)
            · right; right
              refine ⟨eS.symm ⟨m, h1, h2⟩, ?_⟩
              simp
        rw [hsplit, Finset.sum_insert, Finset.sum_insert, Finset.sum_image]
        · ring
        · intro b₁ _ b₂ _ hb; exact eS.injective (Subtype.ext hb)
        · simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
          intro b hb; exact (eS b).2.2 hb
        · simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and, not_or, not_exists]
          exact ⟨hij_ne, fun b hb => (eS b).2.1 hb⟩
      -- Bijection between `ker(M)` and `ker(M')`:
      have hcard_eq :
          (Finset.univ.filter fun v : Fin n → ZMod 2 => M.mulVec v = 0).card =
          (Finset.univ.filter fun w : Fin (n - 2) → ZMod 2 => M'.mulVec w = 0).card := by
        refine Finset.card_bij (fun v _ => fun a => v (eS a).1) ?_ ?_ ?_
        · intro v hv
          have hv0 : M.mulVec v = 0 := (Finset.mem_filter.mp hv).2
          rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ _, ?_⟩
          ext a
          have hvi : ∑ m : Fin n, M i₀ m * v m = 0 := congrFun hv0 i₀
          have hvj : ∑ m : Fin n, M j₀ m * v m = 0 := congrFun hv0 j₀
          have hva : ∑ m : Fin n, M (eS a).1 m * v m = 0 := congrFun hv0 (eS a).1
          rw [split_sum] at hvi hvj hva
          simp only [hdiag, zero_mul, zero_add, hij_one, hji_one, one_mul, add_zero] at hvi hvj
          have hvj_val : v j₀ = ∑ b : Fin (n - 2), M i₀ (eS b).1 * v (eS b).1 :=
            zmod2_eq_of_add_eq_zero hvi
          have hvi_val : v i₀ = ∑ b : Fin (n - 2), M j₀ (eS b).1 * v (eS b).1 :=
            zmod2_eq_of_add_eq_zero hvj
          simp only [Matrix.mulVec, dotProduct, M', Pi.zero_apply]
          calc
            ∑ b : Fin (n - 2),
                (M (eS a).1 (eS b).1 + M (eS a).1 i₀ * M j₀ (eS b).1 + M (eS a).1 j₀ * M i₀ (eS b).1) *
                  v (eS b).1
                = (∑ b : Fin (n - 2), M (eS a).1 (eS b).1 * v (eS b).1) +
                  M (eS a).1 i₀ * (∑ b : Fin (n - 2), M j₀ (eS b).1 * v (eS b).1) +
                  M (eS a).1 j₀ * (∑ b : Fin (n - 2), M i₀ (eS b).1 * v (eS b).1) := by
                    simp only [add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]
            _ = (∑ b : Fin (n - 2), M (eS a).1 (eS b).1 * v (eS b).1) +
                  M (eS a).1 i₀ * v i₀ + M (eS a).1 j₀ * v j₀ := by
                    rw [← hvi_val, ← hvj_val]
            _ = 0 := by simpa [add_assoc, add_comm, add_left_comm] using hva
        · intro v₁ hv₁ v₂ hv₂ hEq
          have hv₁0 : M.mulVec v₁ = 0 := (Finset.mem_filter.mp hv₁).2
          have hv₂0 : M.mulVec v₂ = 0 := (Finset.mem_filter.mp hv₂).2
          have get_ij : ∀ v : Fin n → ZMod 2, M.mulVec v = 0 →
              v i₀ = ∑ b : Fin (n - 2), M j₀ (eS b).1 * v (eS b).1 ∧
              v j₀ = ∑ b : Fin (n - 2), M i₀ (eS b).1 * v (eS b).1 := by
            intro v hv0
            have hvi : ∑ m : Fin n, M i₀ m * v m = 0 := congrFun hv0 i₀
            have hvj : ∑ m : Fin n, M j₀ m * v m = 0 := congrFun hv0 j₀
            rw [split_sum] at hvi hvj
            simp only [hdiag, zero_mul, zero_add, hij_one, hji_one, one_mul, add_zero] at hvi hvj
            exact ⟨zmod2_eq_of_add_eq_zero hvj, zmod2_eq_of_add_eq_zero hvi⟩
          funext m
          by_cases h1 : m = i₀
          · subst h1
            rw [(get_ij v₁ hv₁0).1, (get_ij v₂ hv₂0).1]
            exact Finset.sum_congr rfl fun b _ => by rw [congrFun hEq b]
          · by_cases h2 : m = j₀
            · subst h2
              rw [(get_ij v₁ hv₁0).2, (get_ij v₂ hv₂0).2]
              exact Finset.sum_congr rfl fun b _ => by rw [congrFun hEq b]
            · have hm := congrFun hEq (eS.symm ⟨m, h1, h2⟩)
              simpa using hm
        · intro w hw
          have hw0 : M'.mulVec w = 0 := (Finset.mem_filter.mp hw).2
          let vi : ZMod 2 := ∑ b : Fin (n - 2), M j₀ (eS b).1 * w b
          let vj : ZMod 2 := ∑ b : Fin (n - 2), M i₀ (eS b).1 * w b
          let v : Fin n → ZMod 2 := fun m =>
            if h1 : m = i₀ then vi
            else if h2 : m = j₀ then vj
            else w (eS.symm ⟨m, h1, h2⟩)
          have hvS : ∀ b : Fin (n - 2), v (eS b).1 = w b := fun b => by
            simp [v, (eS b).2.1, (eS b).2.2]
          have hvi0 : v i₀ = vi := by simp [v]
          have hvj0 : v j₀ = vj := by simp [v, hij_ne.symm]
          refine ⟨v, ?_, funext hvS⟩
          rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ _, ?_⟩
          ext m
          simp only [Matrix.mulVec, dotProduct, Pi.zero_apply]
          rw [split_sum]
          simp only [hvS, hvi0, hvj0]
          by_cases h1 : m = i₀
          · subst h1
            simp only [hdiag, zero_mul, zero_add, hij_one, one_mul, vj]
            exact zmod2_add_self _
          · by_cases h2 : m = j₀
            · subst h2
              simp only [hdiag, zero_mul, add_zero, hji_one, one_mul, vi]
              exact zmod2_add_self _
            · let a : Fin (n - 2) := eS.symm ⟨m, h1, h2⟩
              have ha : (eS a).1 = m := by simp [a]
              have hwa : ∑ b : Fin (n - 2), M' a b * w b = 0 := congrFun hw0 a
              simp only [M', ha, add_mul, Finset.sum_add_distrib] at hwa
              have hrew : M m i₀ * vi + M m j₀ * vj + ∑ b : Fin (n - 2), M m (eS b).1 * w b =
                  (∑ b : Fin (n - 2), M m (eS b).1 * w b) +
                  (∑ b : Fin (n - 2), M m i₀ * M j₀ (eS b).1 * w b) +
                  (∑ b : Fin (n - 2), M m j₀ * M i₀ (eS b).1 * w b) := by
                simp only [vi, vj, Finset.mul_sum, mul_assoc]
                ring
              rw [hrew, hwa]
      refine ⟨k, hcard_eq.trans hk_card, hk_even.trans ?_⟩
      constructor <;> intro h <;> rcases h with ⟨t, ht⟩
      · exact ⟨t + 1, by omega⟩
      · exact ⟨t - 1, by omega⟩

/-- Proof of `claim_3_alternating_inverse_jacobi`. -/
theorem claim_3_alternating_inverse_jacobi_proved {ρ : ℕ} (hρ : Even ρ)
    (A : Matrix (Fin ρ) (Fin ρ) (ZMod 2))
    (hSymm : A.transpose = A) (hDet : A.det = 1) :
    let Ainv := A⁻¹
    let J : Matrix (Fin ρ) (Fin ρ) (ZMod 2) := fun i j => Ainv i j + Ainv i i * Ainv j j
    (∀ i, J i i = 0) ∧
    J.det = 1 ∧
    ∀ i j : Fin ρ, i ≠ j → J i j = 1 →
      (A.submatrix (fun x : {x : Fin ρ // x ≠ i ∧ x ≠ j} => x.1)
                   (fun y : {y : Fin ρ // y ≠ i ∧ y ≠ j} => y.1)).det = 1 := by
  dsimp only
  let Ainv := A⁻¹
  let J : Matrix (Fin ρ) (Fin ρ) (ZMod 2) := fun i j => Ainv i j + Ainv i i * Ainv j j
  have hA_unit : IsUnit A.det := by rw [hDet]; exact isUnit_one
  have hmul_left : Ainv * A = 1 := Matrix.nonsing_inv_mul A hA_unit
  have hmul_right : A * Ainv = 1 := Matrix.mul_nonsing_inv A hA_unit
  have hAinv_symm : Ainv.transpose = Ainv := by
    have htr : A.transpose * Ainv.transpose = 1 := by
      have := congrArg Matrix.transpose hmul_left
      simpa [Matrix.transpose_mul, Matrix.transpose_one] using this
    rw [hSymm] at htr
    calc
      Ainv.transpose = 1 * Ainv.transpose := (Matrix.one_mul _).symm
      _ = (Ainv * A) * Ainv.transpose := by rw [hmul_left]
      _ = Ainv * (A * Ainv.transpose) := Matrix.mul_assoc _ _ _
      _ = Ainv * 1 := by rw [htr]
      _ = Ainv := Matrix.mul_one _
  have hJ_diag : ∀ i, J i i = 0 := by
    intro i
    change Ainv i i + Ainv i i * Ainv i i = 0
    rw [zmod2_mul_self, zmod2_add_self]
  have hJ_symm : J.transpose = J := by
    ext i j
    have hs : Ainv j i = Ainv i j := congrFun (congrFun hAinv_symm i) j
    change Ainv j i + Ainv j j * Ainv i i = Ainv i j + Ainv i i * Ainv j j
    rw [hs, mul_comm]
  have hJ_det : J.det = 1 := by
    rcases zmod2_eq_zero_or_one J.det with h0 | h1
    · exfalso
      let a : Fin ρ → ZMod 2 := fun k => Ainv k k
      let v₀ : Fin ρ → ZMod 2 := A.mulVec a
      have hker_le : ∀ v : Fin ρ → ZMod 2, J.mulVec v = 0 → v = 0 ∨ v = v₀ := by
        intro v hv
        have hsum : ∀ i, (Ainv.mulVec v) i + a i * (∑ j : Fin ρ, a j * v j) = 0 := by
          intro i
          have hvi := congrFun hv i
          simp only [J, Matrix.mulVec, dotProduct, add_mul, Finset.sum_add_distrib,
            Pi.zero_apply] at hvi
          simpa [a, Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc] using hvi
        rcases zmod2_eq_zero_or_one (∑ j : Fin ρ, a j * v j) with hs0 | hs1
        · left
          have hAv : Ainv.mulVec v = 0 := by
            ext i; have := hsum i; rw [hs0, mul_zero, add_zero] at this; exact this
          have := congrArg A.mulVec hAv
          simpa [Matrix.mulVec_mulVec, hmul_right] using this
        · right
          have hAv : Ainv.mulVec v = a := by
            ext i
            have := hsum i
            rw [hs1, mul_one] at this
            have h' := congrArg (fun x => x + a i) this
            simpa [zmod2_add_self, add_assoc] using h'
          have := congrArg A.mulVec hAv
          simpa [v₀, Matrix.mulVec_mulVec, hmul_right] using this
      obtain ⟨k, hk_card, hk_even⟩ := alternating_ker_card_pow_two ρ J hJ_symm hJ_diag
      have hker_le2 : (Finset.univ.filter fun v : Fin ρ → ZMod 2 => J.mulVec v = 0).card ≤ 2 := by
        have hsub : (Finset.univ.filter fun v : Fin ρ → ZMod 2 => J.mulVec v = 0) ⊆ {0, v₀} := by
          intro v hv
          simp only [Finset.mem_insert, Finset.mem_singleton]
          exact hker_le v (Finset.mem_filter.mp hv).2
        exact (Finset.card_le_card hsub).trans Finset.card_le_two
      obtain ⟨v, hv_ne, hv_ker⟩ := exists_nonzero_mulVec_eq_zero_of_det_eq_zero J h0
      have hker_ge2 : 2 ≤ (Finset.univ.filter fun v : Fin ρ → ZMod 2 => J.mulVec v = 0).card := by
        have hsub : ({0, v} : Finset (Fin ρ → ZMod 2)) ⊆
            Finset.univ.filter fun u : Fin ρ → ZMod 2 => J.mulVec u = 0 := by
          intro u hu
          simp only [Finset.mem_insert, Finset.mem_singleton] at hu
          rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ _, ?_⟩
          rcases hu with rfl | rfl
          · exact Matrix.mulVec_zero _
          · exact hv_ker
        have hle := Finset.card_le_card hsub
        rwa [Finset.card_pair hv_ne.symm] at hle
      have hpow_eq : 2 ^ k = 2 := by omega
      have hk_eq1 : k = 1 := by
        by_contra hne
        match k with
        | 0 => simp at hpow_eq
        | 1 => exact hne rfl
        | m + 2 =>
          have h4 : 4 ≤ 2 ^ (m + 2) := by
            calc 4 = 2 ^ 2 := by norm_num
                 _ ≤ 2 ^ (m + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
          omega
      have hk_even' : Even k := hk_even.mpr hρ
      rw [hk_eq1] at hk_even'
      rcases hk_even' with ⟨t, ht⟩
      omega
    · exact h1
  refine ⟨hJ_diag, hJ_det, ?_⟩
  intro i j hij hJij
  let S := {x : Fin ρ // x ≠ i ∧ x ≠ j}
  let A_S : Matrix S S (ZMod 2) := A.submatrix Subtype.val Subtype.val
  rcases zmod2_eq_zero_or_one A_S.det with h0 | h1
  · exfalso
    obtain ⟨w, hw_ne, hw_ker⟩ := exists_nonzero_mulVec_eq_zero_of_det_eq_zero A_S h0
    let v : Fin ρ → ZMod 2 := fun k =>
      if hk : k ≠ i ∧ k ≠ j then w ⟨k, hk⟩ else 0
    have hv_ne : v ≠ 0 := by
      intro hv0
      apply hw_ne
      funext x
      have := congrFun hv0 x.1
      simpa [v, x.2] using this
    let u : Fin ρ → ZMod 2 := A.mulVec v
    have hu_zero : ∀ k : Fin ρ, k ≠ i → k ≠ j → u k = 0 := by
      intro k hki hkj
      have hwk : ∑ y : S, A k y.1 * w y = 0 := congrFun hw_ker ⟨k, hki, hkj⟩
      have hsum : ∑ y : Fin ρ, A k y * v y = ∑ y : S, A k y.1 * w y := by
        rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.univ) (p := fun y : Fin ρ => y ≠ i ∧ y ≠ j)]
        have hrest : ∑ y ∈ Finset.univ.filter (fun y : Fin ρ => ¬ (y ≠ i ∧ y ≠ j)), A k y * v y = 0 := by
          apply Finset.sum_eq_zero
          intro y hy
          have hnot := (Finset.mem_filter.mp hy).2
          simp [v, hnot]
        rw [hrest, add_zero]
        refine Finset.sum_bij (fun y hy => ⟨y, (Finset.mem_filter.mp hy).2⟩)
          (fun _ _ => Finset.mem_univ _)
          (fun _ _ _ _ h => congrArg Subtype.val h)
          (fun x _ => ⟨x.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩, rfl⟩)
          (fun y hy => by simp [v, (Finset.mem_filter.mp hy).2])
      simpa [u, Matrix.mulVec, dotProduct, hsum] using hwk
    have hAu : Ainv.mulVec u = v := by
      simp [u, Matrix.mulVec_mulVec, hmul_left]
    have hvi : (Ainv.mulVec u) i = 0 := by rw [hAu]; simp [v]
    have hvj : (Ainv.mulVec u) j = 0 := by rw [hAu]; simp [v]
    have hsum_ij : ∀ r : Fin ρ, (Ainv.mulVec u) r = Ainv r i * u i + Ainv r j * u j := by
      intro r
      simp only [Matrix.mulVec, dotProduct]
      rw [← Finset.sum_subset (Finset.subset_univ ({i, j} : Finset (Fin ρ)))]
      · rw [Finset.sum_pair hij]
      · intro k _ hnot
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
        rw [hu_zero k hnot.1 hnot.2, mul_zero]
    rw [hsum_ij i] at hvi
    rw [hsum_ij j] at hvj
    have hu_nz : u i ≠ 0 ∨ u j ≠ 0 := by
      by_contra hall
      push Not at hall
      have hu0 : u = 0 := by
        funext k
        by_cases h1 : k = i
        · exact h1 ▸ hall.1
        · by_cases h2 : k = j
          · exact h2 ▸ hall.2
          · exact hu_zero k h1 h2
      rw [hu0, Matrix.mulVec_zero] at hAu
      exact hv_ne hAu.symm
    have hsym_ij : Ainv j i = Ainv i j := congrFun (congrFun hAinv_symm i) j
    have hdet2 : Ainv i i * Ainv j j + Ainv i j = 1 := by
      simpa [J, add_comm] using hJij
    rcases zmod2_eq_zero_or_one (u i) with hui | hui <;>
    rcases zmod2_eq_zero_or_one (u j) with huj | huj
    · exact hu_nz.elim (fun h => h hui) (fun h => h huj)
    · rw [hui, huj, mul_zero, zero_add, mul_one] at hvi hvj
      rw [hvi, hvj, mul_zero, add_zero] at hdet2
      exact absurd hdet2 (by decide)
    · rw [hui, huj, mul_one, mul_zero, add_zero] at hvi hvj
      rw [hsym_ij] at hvj
      rw [hvi, hvj, zero_mul, add_zero] at hdet2
      exact absurd hdet2 (by decide)
    · rw [hui, huj, mul_one, mul_one] at hvi hvj
      rw [hsym_ij] at hvj
      have h1 : Ainv i i = Ainv i j := by
        have := congrArg (fun x => x + Ainv i j) hvi
        simpa [zmod2_add_self, add_assoc] using this
      have h2 : Ainv j j = Ainv i j := by
        have := congrArg (fun x => x + Ainv j j) hvj
        have h2' : Ainv i j = Ainv j j := by simpa [zmod2_add_self, add_assoc] using this
        exact h2'.symm
      rw [h1, h2, zmod2_mul_self, zmod2_add_self] at hdet2
      exact absurd hdet2 (by decide)
  · exact h1

end Bermond
