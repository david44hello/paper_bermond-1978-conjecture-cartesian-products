-- Copyright (C) Dave Goel 2026--now.
-- SPDX-License-Identifier: Apache-2.0
module

public import Bermond.Proofs.ProbTools
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Section 4 Probabilistic Helpers (McDiarmid's Inequality on `bernoulliProd`)

Self-contained bounded-differences concentration (`bernoulliProd_mcdiarmid`) on
independent product Bernoulli spaces `Fin m → Bool`, proved by `Fin.snoc` induction
from `bernoulli_mgf_le` in `ProbTools.lean`.
-/

@[expose] public section

namespace Bermond

section McDiarmid

/-- Expectation factorization on `Fin (m + 1) → Bool` by peeling off `Fin.last m`. -/
lemma bernoulliProd_expect_snoc {m : ℕ}
    (p : Fin (m + 1) → ℝ) (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∀ i, p i ≤ 1)
    (f : (Fin (m + 1) → Bool) → ℝ) :
    (bernoulliProd p hp0 hp1).expect f =
      (bernoulliProd (fun i : Fin m => p i.castSucc) (fun i => hp0 i.castSucc)
        (fun i => hp1 i.castSucc)).expect
        (fun ω' => p (Fin.last m) * f (Fin.snoc ω' true) +
          (1 - p (Fin.last m)) * f (Fin.snoc ω' false)) := by
  classical
  unfold FinProb.expect bernoulliProd
  dsimp only
  -- Bijection `(Fin m → Bool) × Bool ≃ (Fin (m + 1) → Bool)` via `Fin.snoc`:
  let e : ((Fin m → Bool) × Bool) ≃ (Fin (m + 1) → Bool) :=
    { toFun := fun q => Fin.snoc (α := fun _ => Bool) q.1 q.2
      invFun := fun ω => (Fin.init ω, ω (Fin.last m))
      left_inv := fun ⟨ω', b⟩ => Prod.ext (Fin.init_snoc (α := fun _ => Bool) b ω') (Fin.snoc_last (α := fun _ => Bool) b ω')
      right_inv := fun ω => Fin.snoc_init_self ω }
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun ω' _ => ?_
  rw [Fintype.sum_bool]
  unfold bernoulliWeight
  simp only [e, Equiv.coe_fn_mk]
  have hwt : ∀ b : Bool,
      (∏ i : Fin (m + 1), if Fin.snoc (α := fun _ => Bool) ω' b i then p i else 1 - p i) =
        (∏ i : Fin m, if ω' i then p i.castSucc else 1 - p i.castSucc) *
          (if b then p (Fin.last m) else 1 - p (Fin.last m)) := by
    intro b
    rw [Fin.prod_univ_castSucc, Fin.snoc_last (α := fun _ => Bool)]
    congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [Fin.snoc_castSucc (α := fun _ => Bool)]
  rw [hwt true, hwt false]
  simp only [↓reduceIte, Bool.false_eq_true]
  ring

/-- Exponential MGF bound for bounded-differences functions on `bernoulliProd`
(with sub-Gaussian constant `1/2` inherited from `bernoulli_mgf_le`). -/
private lemma bernoulliProd_mcdiarmid_mgf {m : ℕ}
    (p : Fin m → ℝ) (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∀ i, p i ≤ 1)
    (f : (Fin m → Bool) → ℝ) (c : Fin m → ℝ) (hc : ∀ i, 0 ≤ c i)
    (hdiff : ∀ (ω : Fin m → Bool) (i : Fin m),
      |f (Function.update ω i true) - f (Function.update ω i false)| ≤ c i)
    (lam : ℝ) :
    let μ := bernoulliProd p hp0 hp1
    μ.expect (fun ω => Real.exp (lam * (f ω - μ.expect f))) ≤
      Real.exp (lam ^ 2 * (∑ i : Fin m, c i ^ 2) / 2) := by
  induction m with
  | zero =>
    intro μ
    have hconst : ∀ ω : Fin 0 → Bool, f ω = μ.expect f := by
      intro ω
      have huniq : ∀ ω' : Fin 0 → Bool, ω' = ω := fun ω' => funext fun i => Fin.elim0 i
      have hsum : μ.expect f = f ω * μ.expect (fun _ => 1) := by
        unfold FinProb.expect
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun ω' _ => ?_
        rw [huniq ω']; ring
      have h1 : μ.expect (fun _ => 1) = 1 := by
        simpa [FinProb.expect] using μ.sum_one
      rw [hsum, h1, mul_one]
    have hexp1 : μ.expect (fun ω => Real.exp (lam * (f ω - μ.expect f))) = 1 := by
      have : (fun ω => Real.exp (lam * (f ω - μ.expect f))) = fun _ => (1 : ℝ) := by
        ext ω; rw [hconst ω]; simp
      rw [this]; simpa [FinProb.expect] using μ.sum_one
    rw [hexp1]; simp
  | succ m ih =>
    intro μ
    let p' : Fin m → ℝ := fun i => p i.castSucc
    let hp0' : ∀ i, 0 ≤ p' i := fun i => hp0 i.castSucc
    let hp1' : ∀ i, p' i ≤ 1 := fun i => hp1 i.castSucc
    let μ' := bernoulliProd p' hp0' hp1'
    let pl : ℝ := p (Fin.last m)
    let h : (Fin m → Bool) → ℝ := fun ω' =>
      pl * f (Fin.snoc ω' true) + (1 - pl) * f (Fin.snoc ω' false)
    have hE : μ.expect f = μ'.expect h := bernoulliProd_expect_snoc p hp0 hp1 f
    have hh_diff : ∀ (ω' : Fin m → Bool) (i : Fin m),
        |h (Function.update ω' i true) - h (Function.update ω' i false)| ≤ c i.castSucc := by
      intro ω' i
      have hsnoc_upd : ∀ (b1 b2 : Bool),
          Fin.snoc (α := fun _ => Bool) (Function.update ω' i b1) b2 =
            Function.update (Fin.snoc (α := fun _ => Bool) ω' b2) i.castSucc b1 := by
        intro b1 b2; ext j
        refine Fin.lastCases ?_ (fun k => ?_) j
        · simp [Fin.snoc_last, Function.update, Ne.symm (Fin.castSucc_ne_last i)]
        · by_cases hki : k = i
          · subst hki; simp [Fin.snoc_castSucc, Function.update]
          · have hne : k.castSucc ≠ i.castSucc := fun heq => hki (Fin.castSucc_injective m heq)
            simp [Fin.snoc_castSucc, Function.update, hki, hne]
      have h1 : |f (Fin.snoc (Function.update ω' i true) true) -
          f (Fin.snoc (Function.update ω' i false) true)| ≤ c i.castSucc := by
        rw [hsnoc_upd, hsnoc_upd]; exact hdiff (Fin.snoc ω' true) i.castSucc
      have h0 : |f (Fin.snoc (Function.update ω' i true) false) -
          f (Fin.snoc (Function.update ω' i false) false)| ≤ c i.castSucc := by
        rw [hsnoc_upd, hsnoc_upd]; exact hdiff (Fin.snoc ω' false) i.castSucc
      have hrew : h (Function.update ω' i true) - h (Function.update ω' i false) =
          pl * (f (Fin.snoc (Function.update ω' i true) true) -
            f (Fin.snoc (Function.update ω' i false) true)) +
          (1 - pl) * (f (Fin.snoc (Function.update ω' i true) false) -
            f (Fin.snoc (Function.update ω' i false) false)) := by
        dsimp only [h]; ring
      rw [hrew]
      have hpl0 : 0 ≤ pl := hp0 (Fin.last m)
      have hpl1 : 0 ≤ 1 - pl := by linarith [hp1 (Fin.last m)]
      calc |pl * (f (Fin.snoc (Function.update ω' i true) true) -
              f (Fin.snoc (Function.update ω' i false) true)) +
            (1 - pl) * (f (Fin.snoc (Function.update ω' i true) false) -
              f (Fin.snoc (Function.update ω' i false) false))|
          ≤ |pl * (f (Fin.snoc (Function.update ω' i true) true) -
              f (Fin.snoc (Function.update ω' i false) true))| +
            |(1 - pl) * (f (Fin.snoc (Function.update ω' i true) false) -
              f (Fin.snoc (Function.update ω' i false) false))| := abs_add_le _ _
        _ = pl * |f (Fin.snoc (Function.update ω' i true) true) -
              f (Fin.snoc (Function.update ω' i false) true)| +
            (1 - pl) * |f (Fin.snoc (Function.update ω' i true) false) -
              f (Fin.snoc (Function.update ω' i false) false)| := by
            rw [abs_mul, abs_mul, abs_of_nonneg hpl0, abs_of_nonneg hpl1]
        _ ≤ pl * c i.castSucc + (1 - pl) * c i.castSucc :=
            add_le_add (mul_le_mul_of_nonneg_left h1 hpl0) (mul_le_mul_of_nonneg_left h0 hpl1)
        _ = c i.castSucc := by ring
    -- Peel off the last coordinate via `bernoulliProd_expect_snoc`:
    rw [bernoulliProd_expect_snoc p hp0 hp1, hE]
    have hstep : ∀ ω' : Fin m → Bool,
        pl * Real.exp (lam * (f (Fin.snoc ω' true) - μ'.expect h)) +
        (1 - pl) * Real.exp (lam * (f (Fin.snoc ω' false) - μ'.expect h)) ≤
          Real.exp (lam ^ 2 * c (Fin.last m) ^ 2 / 2) *
            Real.exp (lam * (h ω' - μ'.expect h)) := by
      intro ω'
      let Δ : ℝ := f (Fin.snoc ω' true) - f (Fin.snoc ω' false)
      have hΔ_le : |Δ| ≤ c (Fin.last m) := by
        have hupd : ∀ b : Bool, Fin.snoc (α := fun _ => Bool) ω' b =
            Function.update (Fin.snoc (α := fun _ => Bool) ω' true) (Fin.last m) b := by
          intro b; ext j
          refine Fin.lastCases ?_ (fun k => ?_) j
          · simp [Fin.snoc_last, Function.update]
          · simp [Fin.snoc_castSucc, Function.update, Fin.castSucc_ne_last]
        dsimp only [Δ]
        rw [hupd true, hupd false]
        exact hdiff (Fin.snoc ω' true) (Fin.last m)
      have h1 : lam * (f (Fin.snoc ω' true) - μ'.expect h) =
          (lam * Δ) * (1 - pl) + lam * (h ω' - μ'.expect h) := by dsimp only [Δ, h]; ring
      have h0 : lam * (f (Fin.snoc ω' false) - μ'.expect h) =
          -(lam * Δ) * pl + lam * (h ω' - μ'.expect h) := by dsimp only [Δ, h]; ring
      rw [h1, h0, Real.exp_add, Real.exp_add]
      have hfac : pl * (Real.exp ((lam * Δ) * (1 - pl)) * Real.exp (lam * (h ω' - μ'.expect h))) +
          (1 - pl) * (Real.exp (-(lam * Δ) * pl) * Real.exp (lam * (h ω' - μ'.expect h))) =
          (pl * Real.exp ((lam * Δ) * (1 - pl)) + (1 - pl) * Real.exp (-(lam * Δ) * pl)) *
            Real.exp (lam * (h ω' - μ'.expect h)) := by ring
      rw [hfac]
      have hmgf := bernoulli_mgf_le (hp0 (Fin.last m)) (hp1 (Fin.last m)) (lam * Δ)
      have hsq : (lam * Δ) ^ 2 / 2 ≤ lam ^ 2 * c (Fin.last m) ^ 2 / 2 := by
        have hΔ2 : Δ ^ 2 ≤ c (Fin.last m) ^ 2 := by
          rw [← sq_abs Δ]
          exact pow_le_pow_left₀ (abs_nonneg Δ) hΔ_le 2
        have hmul := mul_le_mul_of_nonneg_left hΔ2 (sq_nonneg lam)
        linarith [show (lam * Δ) ^ 2 = lam ^ 2 * Δ ^ 2 by ring]
      exact mul_le_mul_of_nonneg_right (le_trans hmgf (Real.exp_le_exp.mpr hsq))
        (le_of_lt (Real.exp_pos _))
    have hih := ih p' hp0' hp1' h (fun i => c i.castSucc) (fun i => hc i.castSucc) hh_diff
    calc μ'.expect (fun ω' => pl * Real.exp (lam * (f (Fin.snoc ω' true) - μ'.expect h)) +
            (1 - pl) * Real.exp (lam * (f (Fin.snoc ω' false) - μ'.expect h)))
        ≤ μ'.expect (fun ω' => Real.exp (lam ^ 2 * c (Fin.last m) ^ 2 / 2) *
            Real.exp (lam * (h ω' - μ'.expect h))) := μ'.expect_mono hstep
      _ = Real.exp (lam ^ 2 * c (Fin.last m) ^ 2 / 2) *
            μ'.expect (fun ω' => Real.exp (lam * (h ω' - μ'.expect h))) := μ'.expect_mul_const _ _
      _ ≤ Real.exp (lam ^ 2 * c (Fin.last m) ^ 2 / 2) *
            Real.exp (lam ^ 2 * (∑ i : Fin m, c i.castSucc ^ 2) / 2) :=
          mul_le_mul_of_nonneg_left hih (le_of_lt (Real.exp_pos _))
      _ = Real.exp (lam ^ 2 * (∑ i : Fin (m + 1), c i ^ 2) / 2) := by
          rw [← Real.exp_add, Fin.sum_univ_castSucc]
          congr 1; ring

/-- **McDiarmid's bounded-differences inequality** on `bernoulliProd`:
if flipping coordinate `i` changes `f` by at most `c i` (`V := ∑ i, c i ^ 2 > 0`), then
`P(|f - E[f]| ≥ δ) ≤ 2 * exp(-δ² / (2 * V))` for every `δ > 0`. -/
theorem bernoulliProd_mcdiarmid {m : ℕ}
    (p : Fin m → ℝ) (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∀ i, p i ≤ 1)
    (f : (Fin m → Bool) → ℝ) (c : Fin m → ℝ) (hc : ∀ i, 0 ≤ c i)
    (hdiff : ∀ (ω : Fin m → Bool) (i : Fin m),
      |f (Function.update ω i true) - f (Function.update ω i false)| ≤ c i)
    {δ : ℝ} (hδ : 0 < δ)
    (hV : 0 < ∑ i : Fin m, c i ^ 2) :
    let μ := bernoulliProd p hp0 hp1
    μ.prob (fun ω => δ ≤ |f ω - μ.expect f|) ≤
      2 * Real.exp (-(δ ^ 2) / (2 * ∑ i : Fin m, c i ^ 2)) := by
  intro μ
  set V : ℝ := ∑ i : Fin m, c i ^ 2
  let lam : ℝ := δ / V
  have hlam : 0 < lam := div_pos hδ hV
  have hup : μ.prob (fun ω => δ ≤ f ω - μ.expect f) ≤ Real.exp (-(δ ^ 2) / (2 * V)) := by
    have hmk := μ.exp_markov (fun ω => f ω - μ.expect f) (t := δ) hlam
    have hmgf := bernoulliProd_mcdiarmid_mgf p hp0 hp1 f c hc hdiff lam
    calc μ.prob (fun ω => δ ≤ f ω - μ.expect f)
        ≤ Real.exp (-lam * δ) * μ.expect (fun ω => Real.exp (lam * (f ω - μ.expect f))) := hmk
      _ ≤ Real.exp (-lam * δ) * Real.exp (lam ^ 2 * V / 2) :=
          mul_le_mul_of_nonneg_left hmgf (le_of_lt (Real.exp_pos _))
      _ = Real.exp (-lam * δ + lam ^ 2 * V / 2) := (Real.exp_add _ _).symm
      _ = Real.exp (-(δ ^ 2) / (2 * V)) := by congr 1; simp only [lam]; field_simp; ring
  have hlo : μ.prob (fun ω => δ ≤ -(f ω - μ.expect f)) ≤ Real.exp (-(δ ^ 2) / (2 * V)) := by
    have hmk := μ.exp_markov (fun ω => -(f ω - μ.expect f)) (t := δ) hlam
    have hmgf := bernoulliProd_mcdiarmid_mgf p hp0 hp1 f c hc hdiff (-lam)
    have hrew : (fun ω => Real.exp (lam * -(f ω - μ.expect f))) =
        (fun ω => Real.exp ((-lam) * (f ω - μ.expect f))) := by
      ext ω; congr 1; ring
    rw [hrew] at hmk
    have hsq : (-lam) ^ 2 * V / 2 = lam ^ 2 * V / 2 := by ring
    rw [hsq] at hmgf
    calc μ.prob (fun ω => δ ≤ -(f ω - μ.expect f))
        ≤ Real.exp (-lam * δ) * μ.expect (fun ω => Real.exp ((-lam) * (f ω - μ.expect f))) := hmk
      _ ≤ Real.exp (-lam * δ) * Real.exp (lam ^ 2 * V / 2) :=
          mul_le_mul_of_nonneg_left hmgf (le_of_lt (Real.exp_pos _))
      _ = Real.exp (-lam * δ + lam ^ 2 * V / 2) := (Real.exp_add _ _).symm
      _ = Real.exp (-(δ ^ 2) / (2 * V)) := by congr 1; simp only [lam]; field_simp; ring
  have hsplit : ∀ ω, δ ≤ |f ω - μ.expect f| →
      δ ≤ f ω - μ.expect f ∨ δ ≤ -(f ω - μ.expect f) := by
    intro ω h; rcases le_total 0 (f ω - μ.expect f) with h0 | h0
    · left; rwa [abs_of_nonneg h0] at h
    · right; rwa [abs_of_nonpos h0] at h
  calc μ.prob (fun ω => δ ≤ |f ω - μ.expect f|)
      ≤ μ.prob (fun ω => δ ≤ f ω - μ.expect f ∨ δ ≤ -(f ω - μ.expect f)) := μ.prob_mono hsplit
    _ ≤ μ.prob (fun ω => δ ≤ f ω - μ.expect f) + μ.prob (fun ω => δ ≤ -(f ω - μ.expect f)) :=
        μ.prob_or_le _ _
    _ ≤ Real.exp (-(δ ^ 2) / (2 * V)) + Real.exp (-(δ ^ 2) / (2 * V)) := add_le_add hup hlo
    _ = 2 * Real.exp (-(δ ^ 2) / (2 * V)) := by ring

end McDiarmid

end Bermond
