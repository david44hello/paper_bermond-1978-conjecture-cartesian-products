-- Copyright (C) Dave Goel 2026--now.
-- SPDX-License-Identifier: Apache-2.0
module

public import Bermond.Defs.FiniteProb
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

/-!
# Finite-Space Probability & Concentration Toolbox

Self-contained elementary concentration inequalities over `Bermond.Defs.FiniteProb`:
- Linearity of expectation, Markov's inequality, exponential Markov, union bound;
- Product MGF factorization on `bernoulliProd`;
- Elementary Hoeffding lemma (`E[exp(t X)] ≤ exp(t² c² / 2)` for `|X| ≤ c`, `E[X] = 0`)
  via the `cosh t ≤ exp(t² / 2)` derivative bound;
- Independent Bernoulli sum Hoeffding bound and pairwise-disjoint block-indicator
  Hoeffding bound (directly supporting Lemma 6.4, Theorem 6.3, and Lemma 4.1);
- McDiarmid's bounded-differences inequality on `bernoulliProd`.
-/

@[expose] public section

namespace Bermond

/-! ## Elementary `FinProb` Calculus -/

lemma FinProb.prob_nonneg {Ω : Type*} [Fintype Ω] (μ : FinProb Ω) (E : Ω → Prop) :
    0 ≤ μ.prob E := by
  classical
  unfold FinProb.prob
  exact Finset.sum_nonneg fun ω _ => μ.nonneg ω

lemma FinProb.prob_le_one {Ω : Type*} [Fintype Ω] (μ : FinProb Ω) (E : Ω → Prop) :
    μ.prob E ≤ 1 := by
  classical
  unfold FinProb.prob
  calc ∑ ω ∈ Finset.univ.filter E, μ.weight ω
      ≤ ∑ ω : Ω, μ.weight ω := Finset.sum_le_univ_sum_of_nonneg μ.nonneg
    _ = 1 := μ.sum_one

lemma FinProb.prob_mono {Ω : Type*} [Fintype Ω] (μ : FinProb Ω) {E₁ E₂ : Ω → Prop}
    (h : ∀ ω, E₁ ω → E₂ ω) : μ.prob E₁ ≤ μ.prob E₂ := by
  classical
  unfold FinProb.prob
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro ω hω
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hω ⊢
    exact h ω hω
  · intro ω _ _; exact μ.nonneg ω

lemma FinProb.prob_not {Ω : Type*} [Fintype Ω] (μ : FinProb Ω) (E : Ω → Prop) :
    μ.prob (fun ω => ¬ E ω) = 1 - μ.prob E := by
  classical
  unfold FinProb.prob
  have h1 : (∑ ω ∈ Finset.univ.filter E, μ.weight ω) +
      (∑ ω ∈ Finset.univ.filter (fun ω => ¬ E ω), μ.weight ω) = 1 := by
    rw [Finset.sum_filter_add_sum_filter_not, μ.sum_one]
  have h2 : ∑ ω ∈ @Finset.filter Ω (fun ω => ¬ E ω) (Classical.decPred _) Finset.univ, μ.weight ω =
      ∑ ω ∈ Finset.univ.filter (fun ω => ¬ E ω), μ.weight ω :=
    Finset.sum_congr (by ext ω; simp) (fun _ _ => rfl)
  have h3 : ∑ ω ∈ @Finset.filter Ω E (Classical.decPred _) Finset.univ, μ.weight ω =
      ∑ ω ∈ Finset.univ.filter E, μ.weight ω :=
    Finset.sum_congr (by ext ω; simp) (fun _ _ => rfl)
  linarith

lemma FinProb.prob_or_le {Ω : Type*} [Fintype Ω] (μ : FinProb Ω) (E₁ E₂ : Ω → Prop) :
    μ.prob (fun ω => E₁ ω ∨ E₂ ω) ≤ μ.prob E₁ + μ.prob E₂ := by
  classical
  unfold FinProb.prob
  let s₁ := @Finset.filter Ω E₁ (Classical.decPred _) Finset.univ
  let s₂ := @Finset.filter Ω E₂ (Classical.decPred _) Finset.univ
  have hsub : @Finset.filter Ω (fun ω => E₁ ω ∨ E₂ ω) (Classical.decPred _) Finset.univ = s₁ ∪ s₂ := by
    ext ω; simp [s₁, s₂]
  rw [hsub]
  have hu := Finset.sum_union_inter (s₁ := s₁) (s₂ := s₂) (f := μ.weight)
  have hnn : 0 ≤ ∑ ω ∈ s₁ ∩ s₂, μ.weight ω := Finset.sum_nonneg fun ω _ => μ.nonneg ω
  linarith

lemma FinProb.prob_exists_le_sum {Ω ι : Type*} [Fintype Ω] (μ : FinProb Ω)
    (s : Finset ι) (E : ι → Ω → Prop) :
    μ.prob (fun ω => ∃ i ∈ s, E i ω) ≤ ∑ i ∈ s, μ.prob (E i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.notMem_empty, false_and, exists_false, Finset.sum_empty]
    unfold FinProb.prob; simp
  | @insert a t ha ih =>
    have heq : (fun ω => ∃ i ∈ insert a t, E i ω) = fun ω => E a ω ∨ ∃ i ∈ t, E i ω := by
      funext ω; exact propext (by simp)
    rw [heq, Finset.sum_insert ha]
    exact le_trans (μ.prob_or_le _ _) (add_le_add (le_refl _) ih)

lemma FinProb.exists_of_prob_pos {Ω : Type*} [Fintype Ω] (μ : FinProb Ω) {E : Ω → Prop}
    (hpos : 0 < μ.prob E) : ∃ ω : Ω, E ω := by
  classical
  by_contra hall
  push Not at hall
  have hemp : Finset.univ.filter E = ∅ := by
    ext ω; simp [hall ω]
  unfold FinProb.prob at hpos
  rw [hemp, Finset.sum_empty] at hpos
  exact lt_irrefl 0 hpos

lemma FinProb.exists_of_not_prob_lt_one {Ω : Type*} [Fintype Ω] (μ : FinProb Ω) {E : Ω → Prop}
    (hlt : μ.prob (fun ω => ¬ E ω) < 1) : ∃ ω : Ω, E ω := by
  apply μ.exists_of_prob_pos
  have := μ.prob_not E
  linarith

lemma FinProb.expect_const {Ω : Type*} [Fintype Ω] (μ : FinProb Ω) (c : ℝ) :
    μ.expect (fun _ => c) = c := by
  unfold FinProb.expect
  rw [← Finset.sum_mul, μ.sum_one, one_mul]

lemma FinProb.expect_add {Ω : Type*} [Fintype Ω] (μ : FinProb Ω) (X Y : Ω → ℝ) :
    μ.expect (fun ω => X ω + Y ω) = μ.expect X + μ.expect Y := by
  unfold FinProb.expect
  simp only [mul_add, Finset.sum_add_distrib]

lemma FinProb.expect_sub {Ω : Type*} [Fintype Ω] (μ : FinProb Ω) (X Y : Ω → ℝ) :
    μ.expect (fun ω => X ω - Y ω) = μ.expect X - μ.expect Y := by
  unfold FinProb.expect
  simp only [mul_sub, Finset.sum_sub_distrib]

lemma FinProb.expect_mul_const {Ω : Type*} [Fintype Ω] (μ : FinProb Ω) (c : ℝ) (X : Ω → ℝ) :
    μ.expect (fun ω => c * X ω) = c * μ.expect X := by
  unfold FinProb.expect
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun ω _ => by ring

lemma FinProb.expect_sum {Ω ι : Type*} [Fintype Ω] (μ : FinProb Ω)
    (s : Finset ι) (X : ι → Ω → ℝ) :
    μ.expect (fun ω => ∑ i ∈ s, X i ω) = ∑ i ∈ s, μ.expect (X i) := by
  unfold FinProb.expect
  simp only [Finset.mul_sum]
  exact Finset.sum_comm

lemma FinProb.expect_mono {Ω : Type*} [Fintype Ω] (μ : FinProb Ω) {X Y : Ω → ℝ}
    (h : ∀ ω, X ω ≤ Y ω) : μ.expect X ≤ μ.expect Y := by
  unfold FinProb.expect
  exact Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (h ω) (μ.nonneg ω)

lemma FinProb.markov {Ω : Type*} [Fintype Ω] (μ : FinProb Ω) (X : Ω → ℝ)
    (hnn : ∀ ω, 0 ≤ X ω) {t : ℝ} (ht : 0 < t) :
    μ.prob (fun ω => t ≤ X ω) ≤ μ.expect X / t := by
  classical
  rw [le_div_iff₀ ht, mul_comm]
  unfold FinProb.prob FinProb.expect
  rw [Finset.mul_sum]
  calc ∑ ω ∈ Finset.univ.filter (fun ω => t ≤ X ω), t * μ.weight ω
      ≤ ∑ ω ∈ Finset.univ.filter (fun ω => t ≤ X ω), μ.weight ω * X ω := by
        apply Finset.sum_le_sum
        intro ω hω
        have hle : t ≤ X ω := (Finset.mem_filter.mp hω).2
        rw [mul_comm t (μ.weight ω)]
        exact mul_le_mul_of_nonneg_left hle (μ.nonneg ω)
    _ ≤ ∑ ω : Ω, μ.weight ω * X ω := by
        apply Finset.sum_le_univ_sum_of_nonneg
        intro ω; exact mul_nonneg (μ.nonneg ω) (hnn ω)

lemma FinProb.exp_markov {Ω : Type*} [Fintype Ω] (μ : FinProb Ω) (X : Ω → ℝ)
    {lam t : ℝ} (hlam : 0 < lam) :
    μ.prob (fun ω => t ≤ X ω) ≤ Real.exp (-lam * t) * μ.expect (fun ω => Real.exp (lam * X ω)) := by
  have hmono : μ.prob (fun ω => t ≤ X ω) ≤
      μ.prob (fun ω => Real.exp (lam * t) ≤ Real.exp (lam * X ω)) := by
    apply μ.prob_mono
    intro ω hle
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hle (le_of_lt hlam))
  have hmk := μ.markov (fun ω => Real.exp (lam * X ω)) (fun ω => le_of_lt (Real.exp_pos _)) (Real.exp_pos (lam * t))
  calc μ.prob (fun ω => t ≤ X ω)
      ≤ μ.expect (fun ω => Real.exp (lam * X ω)) / Real.exp (lam * t) := le_trans hmono hmk
    _ = Real.exp (-lam * t) * μ.expect (fun ω => Real.exp (lam * X ω)) := by
        rw [div_eq_mul_inv, ← Real.exp_neg, neg_mul, mul_comm]

/-! ## Elementary `cosh t ≤ exp (t² / 2)` & Bounded-Variable Hoeffding Lemma -/

private lemma cosh_le_exp_sq_half (t : ℝ) :
    (Real.exp t + Real.exp (-t)) / 2 ≤ Real.exp (t ^ 2 / 2) := by
  -- Suffices to prove for `t ≥ 0` by even symmetry:
  suffices hpos : ∀ x : ℝ, 0 ≤ x → (Real.exp x + Real.exp (-x)) / 2 ≤ Real.exp (x ^ 2 / 2) by
    rcases le_total 0 t with h | h
    · exact hpos t h
    · have h1 := hpos (-t) (by linarith)
      simpa [add_comm, neg_sq] using h1
  intro x hx
  -- Step 1: `k(u) = u * (e^u + e^{-u}) - (e^u - e^{-u}) ≥ 0` for `u ≥ 0`:
  have hk_nonneg : ∀ u : ℝ, 0 ≤ u →
      0 ≤ u * (Real.exp u + Real.exp (-u)) - (Real.exp u - Real.exp (-u)) := by
    let k : ℝ → ℝ := fun u => u * (Real.exp u + Real.exp (-u)) - (Real.exp u - Real.exp (-u))
    have hk_deriv : ∀ u : ℝ, HasDerivAt k (u * (Real.exp u - Real.exp (-u))) u := by
      intro u
      have h1 : HasDerivAt (fun y => Real.exp y + Real.exp (-y)) (Real.exp u - Real.exp (-u)) u := by
        have ha := Real.hasDerivAt_exp u
        have hb : HasDerivAt (fun y => Real.exp (-y)) (Real.exp (-u) * -1) u :=
          (Real.hasDerivAt_exp (-u)).comp u (hasDerivAt_neg u)
        convert ha.fun_add hb using 1; ring
      have h2 : HasDerivAt (fun y => Real.exp y - Real.exp (-y)) (Real.exp u + Real.exp (-u)) u := by
        have ha := Real.hasDerivAt_exp u
        have hb : HasDerivAt (fun y => Real.exp (-y)) (Real.exp (-u) * -1) u :=
          (Real.hasDerivAt_exp (-u)).comp u (hasDerivAt_neg u)
        convert ha.fun_sub hb using 1; ring
      have h3 := (hasDerivAt_id' u).fun_mul h1
      convert h3.fun_sub h2 using 1; ring
    have hmono : ∀ u : ℝ, 0 ≤ u → 0 ≤ k u := by
      intro u hu
      by_contra hlt
      push Not at hlt
      have hu_pos : 0 < u := lt_of_le_of_ne hu (fun h0 => by subst h0; simp [k] at hlt)
      obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope k (fun y => y * (Real.exp y - Real.exp (-y))) hu_pos
        (fun y _ => (hk_deriv y).continuousAt.continuousWithinAt)
        (fun y _ => hk_deriv y)
      have hk0 : k 0 = 0 := by simp [k]
      rw [hk0, sub_zero, sub_zero] at hslope
      have hneg : k u / u < 0 := div_neg_of_neg_of_pos hlt hu_pos
      have he : Real.exp (-c) ≤ Real.exp c := Real.exp_le_exp.mpr (by linarith [hc.1])
      have hpos_d : 0 ≤ c * (Real.exp c - Real.exp (-c)) := mul_nonneg (le_of_lt hc.1) (by linarith)
      linarith
    exact hmono
  -- Step 2: `f(u) = exp(-u² / 2) * (e^u + e^{-u}) / 2` satisfies `f x ≤ f 0 = 1` for `x ≥ 0`:
  let f : ℝ → ℝ := fun u => Real.exp (-(u ^ 2) / 2) * ((Real.exp u + Real.exp (-u)) / 2)
  have hf_deriv : ∀ u : ℝ, HasDerivAt f
      (-(Real.exp (-(u ^ 2) / 2) / 2) *
        (u * (Real.exp u + Real.exp (-u)) - (Real.exp u - Real.exp (-u)))) u := by
    intro u
    have h1 : HasDerivAt (fun y : ℝ => -(y ^ 2) / 2) (-u) u := by
      have hp := ((hasDerivAt_pow 2 u).fun_neg).div_const 2
      convert hp using 1; ring
    have he1 : HasDerivAt (fun y : ℝ => Real.exp (-(y ^ 2) / 2)) (Real.exp (-(u ^ 2) / 2) * (-u)) u :=
      h1.exp
    have h2 : HasDerivAt (fun y => (Real.exp y + Real.exp (-y)) / 2)
        ((Real.exp u - Real.exp (-u)) / 2) u := by
      have ha := Real.hasDerivAt_exp u
      have hb : HasDerivAt (fun y => Real.exp (-y)) (Real.exp (-u) * -1) u :=
        (hasDerivAt_neg u).exp
      convert (ha.fun_add hb).div_const 2 using 1; ring
    convert he1.fun_mul h2 using 1; ring
  have hf_le : f x ≤ f 0 := by
    by_contra hgt
    push Not at hgt
    have hx_pos : 0 < x := lt_of_le_of_ne hx (fun h0 => by subst h0; exact lt_irrefl _ hgt)
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope f
      (fun u => -(Real.exp (-(u ^ 2) / 2) / 2) *
        (u * (Real.exp u + Real.exp (-u)) - (Real.exp u - Real.exp (-u)))) hx_pos
      (fun u _ => (hf_deriv u).continuousAt.continuousWithinAt)
      (fun u _ => hf_deriv u)
    rw [sub_zero] at hslope
    have hpos_s : 0 < (f x - f 0) / x := div_pos (by linarith) hx_pos
    have h1 : 0 ≤ Real.exp (-(c ^ 2) / 2) / 2 := by positivity
    have h2 := hk_nonneg c (le_of_lt hc.1)
    nlinarith
  have hf0 : f 0 = 1 := by simp [f]
  rw [hf0] at hf_le
  have hmul := mul_le_mul_of_nonneg_left hf_le (le_of_lt (Real.exp_pos (x ^ 2 / 2)))
  have hcancel : Real.exp (x ^ 2 / 2) * Real.exp (-(x ^ 2) / 2) = 1 := by
    rw [← Real.exp_add]
    have : x ^ 2 / 2 + -(x ^ 2) / 2 = 0 := by ring
    rw [this, Real.exp_zero]
  dsimp only [f] at hmul
  rw [← mul_assoc, hcancel, one_mul, mul_one] at hmul
  exact hmul

/-- Convexity bound for `exp` on `[-c, c]`: for `|x| ≤ c` (`0 < c`) and any `lam : ℝ`,
`exp (lam * x) ≤ ((c + x) / (2 * c)) * exp (lam * c) + ((c - x) / (2 * c)) * exp (-lam * c)`. -/
private lemma exp_le_linear_on_Icc {c x : ℝ} (hc : 0 < c) (hx : |x| ≤ c) (lam : ℝ) :
    Real.exp (lam * x) ≤
      (c + x) / (2 * c) * Real.exp (lam * c) + (c - x) / (2 * c) * Real.exp (-lam * c) := by
  have hbounds := abs_le.mp hx
  have ha : 0 ≤ (c + x) / (2 * c) := div_nonneg (by linarith) (by positivity)
  have hb : 0 ≤ (c - x) / (2 * c) := div_nonneg (by linarith) (by positivity)
  have hsum : (c + x) / (2 * c) + (c - x) / (2 * c) = 1 := by field_simp; ring
  have hcomb : (c + x) / (2 * c) * (lam * c) + (c - x) / (2 * c) * (-lam * c) = lam * x := by
    field_simp; ring
  have hconv := convexOn_exp.2 (Set.mem_univ (lam * c)) (Set.mem_univ (-lam * c)) ha hb hsum
  simpa only [smul_eq_mul, hcomb] using hconv

/-- **General finite-space Hoeffding lemma:** if `E[X] = 0` and `∀ ω, |X ω| ≤ c` (`0 ≤ c`),
then `E[exp (lam * X)] ≤ exp (lam² * c² / 2)`. -/
theorem FinProb.expect_exp_le_of_abs_le {Ω : Type*} [Fintype Ω] (μ : FinProb Ω)
    (X : Ω → ℝ) {c : ℝ} (hc : 0 ≤ c) (hmean : μ.expect X = 0)
    (hbdd : ∀ ω, |X ω| ≤ c) (lam : ℝ) :
    μ.expect (fun ω => Real.exp (lam * X ω)) ≤ Real.exp (lam ^ 2 * c ^ 2 / 2) := by
  by_cases hc0 : c = 0
  · subst hc0
    have hX0 : ∀ ω, X ω = 0 := fun ω => abs_nonpos_iff.mp (hbdd ω)
    simp only [hX0, mul_zero, Real.exp_zero, zero_pow (by decide : 2 ≠ 0), zero_div, μ.expect_const]
    exact le_refl 1
  · have hcpos : 0 < c := lt_of_le_of_ne hc (Ne.symm hc0)
    have hpt : ∀ ω, Real.exp (lam * X ω) ≤
        (Real.exp (lam * c) + Real.exp (-lam * c)) / 2 +
        ((Real.exp (lam * c) - Real.exp (-lam * c)) / (2 * c)) * X ω := by
      intro ω
      have h1 := exp_le_linear_on_Icc hcpos (hbdd ω) lam
      have h2 : (c + X ω) / (2 * c) * Real.exp (lam * c) +
          (c - X ω) / (2 * c) * Real.exp (-lam * c) =
          (Real.exp (lam * c) + Real.exp (-lam * c)) / 2 +
          ((Real.exp (lam * c) - Real.exp (-lam * c)) / (2 * c)) * X ω := by
        field_simp; ring
      linarith
    calc μ.expect (fun ω => Real.exp (lam * X ω))
        ≤ μ.expect (fun ω => (Real.exp (lam * c) + Real.exp (-lam * c)) / 2 +
            ((Real.exp (lam * c) - Real.exp (-lam * c)) / (2 * c)) * X ω) := μ.expect_mono hpt
      _ = (Real.exp (lam * c) + Real.exp (-lam * c)) / 2 +
          ((Real.exp (lam * c) - Real.exp (-lam * c)) / (2 * c)) * μ.expect X := by
          rw [μ.expect_add, μ.expect_const, μ.expect_mul_const]
      _ = (Real.exp (lam * c) + Real.exp (-lam * c)) / 2 := by rw [hmean, mul_zero, add_zero]
      _ ≤ Real.exp ((lam * c) ^ 2 / 2) := by
          have h := cosh_le_exp_sq_half (lam * c)
          simpa [neg_mul] using h
      _ = Real.exp (lam ^ 2 * c ^ 2 / 2) := by ring_nf

/-- Single Bernoulli `(p)` MGF bound: `p * exp(lam * (1 - p)) + (1 - p) * exp(-lam * p) ≤ exp(lam² / 2)`. -/
lemma bernoulli_mgf_le {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (lam : ℝ) :
    p * Real.exp (lam * (1 - p)) + (1 - p) * Real.exp (-lam * p) ≤ Real.exp (lam ^ 2 / 2) := by
  let μ : FinProb Bool := {
    weight := fun b => if b then p else 1 - p
    nonneg := fun b => by cases b <;> simp <;> linarith
    sum_one := by simp
  }
  let X : Bool → ℝ := fun b => (if b then (1 : ℝ) else 0) - p
  have hmean : μ.expect X = 0 := by unfold FinProb.expect; simp [μ, X]; ring
  have hbdd : ∀ b : Bool, |X b| ≤ 1 := by
    intro b; cases b <;> simp only [X, Bool.false_eq_true, ↓reduceIte, zero_sub, abs_neg]
    · rw [abs_of_nonneg hp0]; exact hp1
    · rw [abs_of_nonneg (by linarith)]; linarith
  have h := μ.expect_exp_le_of_abs_le X (by norm_num) hmean hbdd lam
  unfold FinProb.expect at h
  simp only [Fintype.sum_bool, μ, X, ↓reduceIte, Bool.false_eq_true, zero_sub, mul_neg,
    one_pow, mul_one] at h
  simpa [neg_mul] using h

private lemma prod_le_prod_nonneg {ι : Type*} [DecidableEq ι] (s : Finset ι) (f g : ι → ℝ)
    (h0 : ∀ i ∈ s, 0 ≤ f i) (hle : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have ha0 : 0 ≤ f a := h0 a (Finset.mem_insert_self a t)
    have hale : f a ≤ g a := hle a (Finset.mem_insert_self a t)
    have ht0 : 0 ≤ ∏ i ∈ t, f i := Finset.prod_nonneg fun i hi => h0 i (Finset.mem_insert_of_mem hi)
    have htle : ∏ i ∈ t, f i ≤ ∏ i ∈ t, g i :=
      ih (fun i hi => h0 i (Finset.mem_insert_of_mem hi)) (fun i hi => hle i (Finset.mem_insert_of_mem hi))
    exact mul_le_mul hale htle ht0 (le_trans ha0 hale)

/-! ## Product Factorization & Concentration on `bernoulliProd` -/

/-- Exact product MGF factorization on `bernoulliProd`. -/
theorem bernoulliProd_expect_prod {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : ι → ℝ) (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∀ i, p i ≤ 1)
    (f : ι → Bool → ℝ) :
    (bernoulliProd p hp0 hp1).expect (fun ω => ∏ i : ι, f i (ω i)) =
      ∏ i : ι, (p i * f i true + (1 - p i) * f i false) := by
  unfold FinProb.expect bernoulliProd bernoulliWeight
  simp only [← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun i (b : Bool) => (if b then p i else 1 - p i) * f i b)]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Fintype.sum_bool]
  simp only [↓reduceIte, Bool.false_eq_true]

/-- **Independent weighted Bernoulli Hoeffding bound** (two-sided) on `bernoulliProd`:
for `Z(ω) = ∑_{i ∈ s} a_i * (1_{ω i} - p i)` and `δ > 0`,
`P(|Z| ≥ δ) ≤ 2 * exp (-δ² / (2 * ∑_{i ∈ s} a_i²))`. -/
theorem bernoulliProd_hoeffding_weighted {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : ι → ℝ) (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∀ i, p i ≤ 1)
    (s : Finset ι) (a : ι → ℝ) {δ : ℝ} (hδ : 0 < δ)
    (hV : 0 < ∑ i ∈ s, a i ^ 2) :
    let μ := bernoulliProd p hp0 hp1
    let Z : (ι → Bool) → ℝ := fun ω => ∑ i ∈ s, a i * ((if ω i then (1 : ℝ) else 0) - p i)
    μ.prob (fun ω => δ ≤ |Z ω|) ≤
      2 * Real.exp (-(δ ^ 2) / (2 * ∑ i ∈ s, a i ^ 2)) := by
  intro μ Z
  set V : ℝ := ∑ i ∈ s, a i ^ 2
  have htail : ∀ (sgn : ℝ), |sgn| = 1 →
      μ.prob (fun ω => δ ≤ sgn * Z ω) ≤ Real.exp (-(δ ^ 2) / (2 * V)) := by
    intro sgn hsgn
    let lam : ℝ := δ / V
    have hlam : 0 < lam := div_pos hδ hV
    have hmk := μ.exp_markov (fun ω => sgn * Z ω) (t := δ) hlam
    have hexp_eq : ∀ ω, Real.exp (lam * (sgn * Z ω)) =
        ∏ i : ι, if i ∈ s then Real.exp ((lam * sgn * a i) * ((if ω i then (1 : ℝ) else 0) - p i)) else 1 := by
      intro ω
      rw [← Finset.prod_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, ← Real.exp_sum]
      congr 1
      simp only [Z, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by ring
    have hexp_val : μ.expect (fun ω => Real.exp (lam * (sgn * Z ω))) ≤ Real.exp (lam ^ 2 * V / 2) := by
      simp_rw [hexp_eq]
      dsimp only [μ]
      rw [bernoulliProd_expect_prod p hp0 hp1
        (fun i b => if i ∈ s then Real.exp ((lam * sgn * a i) * ((if b then (1 : ℝ) else 0) - p i)) else 1)]
      have hfactor : ∀ i : ι,
          p i * (if i ∈ s then Real.exp ((lam * sgn * a i) * (1 - p i)) else 1) +
          (1 - p i) * (if i ∈ s then Real.exp ((lam * sgn * a i) * (0 - p i)) else 1) ≤
          if i ∈ s then Real.exp ((lam * sgn * a i) ^ 2 / 2) else 1 := by
        intro i
        by_cases hi : i ∈ s
        · simp only [hi, ↓reduceIte, zero_sub, mul_neg]
          simpa [neg_mul] using bernoulli_mgf_le (hp0 i) (hp1 i) (lam * sgn * a i)
        · simp only [hi, ↓reduceIte, mul_one]; linarith
      have hnn : ∀ i : ι,
          0 ≤ p i * (if i ∈ s then Real.exp ((lam * sgn * a i) * (1 - p i)) else 1) +
            (1 - p i) * (if i ∈ s then Real.exp ((lam * sgn * a i) * (0 - p i)) else 1) := by
        intro i
        have h1 : 0 ≤ p i := hp0 i
        have h2 : 0 ≤ 1 - p i := by linarith [hp1 i]
        split_ifs <;> positivity
      calc ∏ i : ι, (p i * (if i ∈ s then Real.exp ((lam * sgn * a i) * (1 - p i)) else 1) +
              (1 - p i) * (if i ∈ s then Real.exp ((lam * sgn * a i) * (0 - p i)) else 1))
          ≤ ∏ i : ι, (if i ∈ s then Real.exp ((lam * sgn * a i) ^ 2 / 2) else 1) :=
            prod_le_prod_nonneg Finset.univ _ _ (fun i _ => hnn i) (fun i _ => hfactor i)
        _ = ∏ i ∈ s, Real.exp ((lam * sgn * a i) ^ 2 / 2) := by
            rw [← Finset.prod_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
        _ = Real.exp (∑ i ∈ s, (lam * sgn * a i) ^ 2 / 2) := (Real.exp_sum s _).symm
        _ = Real.exp (lam ^ 2 * V / 2) := by
            congr 1
            have hs2 : sgn ^ 2 = 1 := by nlinarith [sq_abs sgn]
            have hsum_eq : ∑ i ∈ s, (lam * sgn * a i) ^ 2 / 2 = (lam ^ 2 / 2) * ∑ i ∈ s, a i ^ 2 := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun i _ => ?_
              calc (lam * sgn * a i) ^ 2 / 2 = lam ^ 2 * sgn ^ 2 * a i ^ 2 / 2 := by ring
                _ = lam ^ 2 * 1 * a i ^ 2 / 2 := by rw [hs2]
                _ = lam ^ 2 / 2 * a i ^ 2 := by ring
            rw [hsum_eq]; ring
    calc μ.prob (fun ω => δ ≤ sgn * Z ω)
        ≤ Real.exp (-lam * δ) * μ.expect (fun ω => Real.exp (lam * (sgn * Z ω))) := hmk
      _ ≤ Real.exp (-lam * δ) * Real.exp (lam ^ 2 * V / 2) :=
          mul_le_mul_of_nonneg_left hexp_val (le_of_lt (Real.exp_pos _))
      _ = Real.exp (-lam * δ + lam ^ 2 * V / 2) := (Real.exp_add _ _).symm
      _ = Real.exp (-(δ ^ 2) / (2 * V)) := by
          congr 1; simp only [lam]; field_simp; ring
  have h1 := htail 1 (by norm_num)
  have h2 := htail (-1) (by norm_num)
  have hsplit : ∀ ω, δ ≤ |Z ω| → δ ≤ 1 * Z ω ∨ δ ≤ (-1) * Z ω := by
    intro ω h; rcases le_total 0 (Z ω) with h0 | h0
    · left; rw [abs_of_nonneg h0] at h; linarith
    · right; rw [abs_of_nonpos h0] at h; linarith
  calc μ.prob (fun ω => δ ≤ |Z ω|)
      ≤ μ.prob (fun ω => δ ≤ 1 * Z ω ∨ δ ≤ (-1) * Z ω) := μ.prob_mono hsplit
    _ ≤ μ.prob (fun ω => δ ≤ 1 * Z ω) + μ.prob (fun ω => δ ≤ (-1) * Z ω) := μ.prob_or_le _ _
    _ ≤ Real.exp (-(δ ^ 2) / (2 * V)) + Real.exp (-(δ ^ 2) / (2 * V)) := add_le_add h1 h2
    _ = 2 * Real.exp (-(δ ^ 2) / (2 * V)) := by ring

/-- **Disjoint-block indicator Hoeffding bound** on `bernoulliProd`:
given a finite index set `T`, pairwise disjoint coordinate blocks `B v ⊆ Finset.univ` (`v ∈ T`),
and target patterns `tgt v : ι → Bool`, let `I_v(ω) = 1` iff `∀ i ∈ B v, ω i = tgt v i` and
`q_v = ∏ i ∈ B v, (if tgt v i then p i else 1 - p i)`.
Then `P(|∑_{v ∈ T} (I_v - q_v)| ≥ δ) ≤ 2 * exp(-δ² / (2 * |T|))`! -/
theorem bernoulliProd_block_hoeffding {ι κ : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq κ]
    (p : ι → ℝ) (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∀ i, p i ≤ 1)
    (T : Finset κ) (hT : 0 < T.card)
    (B : κ → Finset ι) (hdisj : (T : Set κ).PairwiseDisjoint B)
    (tgt : κ → ι → Bool) {δ : ℝ} (hδ : 0 < δ) :
    let μ := bernoulliProd p hp0 hp1
    let ind (v : κ) (ω : ι → Bool) : ℝ := if ∀ i ∈ B v, ω i = tgt v i then 1 else 0
    let q (v : κ) : ℝ := ∏ i ∈ B v, if tgt v i then p i else 1 - p i
    μ.prob (fun ω => δ ≤ |∑ v ∈ T, (ind v ω - q v)|) ≤
      2 * Real.exp (-(δ ^ 2) / (2 * (T.card : ℝ))) := by
  classical
  intro μ ind q
  -- Key factorization: for any `f : κ → ℝ → ℝ`, the product `∏ v ∈ T, f v (ind v ω)`
  -- has expectation `∏ v ∈ T, (q v * f v 1 + (1 - q v) * f v 0)` because the blocks `B v` are disjoint!
  have hq_bounds : ∀ v ∈ T, 0 ≤ q v ∧ q v ≤ 1 := by
    intro v _
    have hnn : ∀ i ∈ B v, 0 ≤ (if tgt v i then p i else 1 - p i) := fun i _ => by
      cases tgt v i <;> simp <;> linarith [hp0 i, hp1 i]
    have hle1 : ∀ i ∈ B v, (if tgt v i then p i else 1 - p i) ≤ 1 := fun i _ => by
      cases tgt v i <;> simp <;> linarith [hp0 i, hp1 i]
    refine ⟨Finset.prod_nonneg hnn, ?_⟩
    calc q v = ∏ i ∈ B v, (if tgt v i then p i else 1 - p i) := rfl
      _ ≤ ∏ _i ∈ B v, (1 : ℝ) := prod_le_prod_nonneg (B v) _ _ hnn hle1
      _ = 1 := by simp
  have hblock_exp : ∀ (s : Finset κ), (s : Set κ).PairwiseDisjoint B →
      ∀ (a : κ → ℝ),
      μ.expect (fun ω => ∏ v ∈ s, Real.exp (a v * (ind v ω - q v))) =
        ∏ v ∈ s, (q v * Real.exp (a v * (1 - q v)) + (1 - q v) * Real.exp (-a v * q v)) := by
    intro s hs a
    let c0 (v : κ) : ℝ := Real.exp (-a v * q v)
    let c1 (v : κ) : ℝ := Real.exp (a v * (1 - q v)) - Real.exp (-a v * q v)
    have hpt : ∀ ω, (∏ v ∈ s, Real.exp (a v * (ind v ω - q v))) =
        ∑ U ∈ s.powerset, ((∏ v ∈ s \ U, c0 v) * (∏ v ∈ U, c1 v)) * (∏ v ∈ U, ind v ω) := by
      intro ω
      have hterm : ∀ v ∈ s, Real.exp (a v * (ind v ω - q v)) = c1 v * ind v ω + c0 v := by
        intro v _
        by_cases hall : ∀ i ∈ B v, ω i = tgt v i
        · have hind1 : ind v ω = 1 := by dsimp only [ind]; split_ifs; rfl
          rw [hind1]; dsimp only [c0, c1]; ring
        · have hind0 : ind v ω = 0 := by dsimp only [ind]; split_ifs; rfl
          rw [hind0]; dsimp only [c0, c1]
          have : a v * (0 - q v) = -a v * q v := by ring
          rw [this]; ring
      rw [Finset.prod_congr rfl hterm, Finset.prod_add]
      refine Finset.sum_congr rfl fun U _ => ?_
      rw [Finset.prod_mul_distrib]; ring
    have hind_exp : ∀ U ∈ s.powerset, μ.expect (fun ω => ∏ v ∈ U, ind v ω) = ∏ v ∈ U, q v := by
      intro U hU
      have hU_sub : U ⊆ s := Finset.mem_powerset.mp hU
      have hU_disj : (U : Set κ).PairwiseDisjoint B := hs.subset hU_sub
      let S : Finset ι := U.biUnion B
      let g : ι → Bool → ℝ := fun i b =>
        if hi : ∃ v ∈ U, i ∈ B v then
          if b = tgt (Classical.choose hi) i then 1 else 0
        else 1
      have hprod_eq : ∀ ω, (∏ v ∈ U, ind v ω) = ∏ i : ι, g i (ω i) := by
        intro ω
        have h1 : (∏ i : ι, g i (ω i)) = ∏ i ∈ S, g i (ω i) := by
          symm
          refine Finset.prod_subset (Finset.subset_univ S) fun i _ hiS => ?_
          have hnot : ¬ ∃ v ∈ U, i ∈ B v := by simpa [S] using hiS
          simp only [g, hnot, ↓reduceDIte]
        rw [h1, Finset.prod_biUnion (fun v₁ hv₁ v₂ hv₂ hne => hU_disj hv₁ hv₂ hne)]
        refine Finset.prod_congr rfl fun v hv => ?_
        have hinner : ∀ i ∈ B v, g i (ω i) = if ω i = tgt v i then 1 else 0 := by
          intro i hi
          have hex : ∃ w ∈ U, i ∈ B w := ⟨v, hv, hi⟩
          have hw_eq : Classical.choose hex = v := by
            have hspec := Classical.choose_spec hex
            by_contra hne
            exact Finset.disjoint_left.mp (hU_disj hspec.1 hv hne) hspec.2 hi
          simp only [g, hex, ↓reduceDIte, hw_eq]
        rw [Finset.prod_congr rfl hinner]
        unfold ind
        by_cases hall : ∀ i ∈ B v, ω i = tgt v i
        · have hind1 : (if ∀ i ∈ B v, ω i = tgt v i then (1 : ℝ) else 0) = 1 := by split_ifs; rfl
          rw [hind1]
          exact (Finset.prod_eq_one fun i hi => by simp [hall i hi]).symm
        · have hind0 : (if ∀ i ∈ B v, ω i = tgt v i then (1 : ℝ) else 0) = 0 := by split_ifs; rfl
          rw [hind0]
          push Not at hall
          rcases hall with ⟨i₀, hi₀, hne⟩
          symm
          exact Finset.prod_eq_zero hi₀ (by split_ifs with h; exact absurd h hne; rfl)
      simp_rw [hprod_eq]
      dsimp only [μ]
      rw [bernoulliProd_expect_prod p hp0 hp1 g]
      have h2 : (∏ i : ι, (p i * g i true + (1 - p i) * g i false)) =
          ∏ i ∈ S, (p i * g i true + (1 - p i) * g i false) := by
        symm
        refine Finset.prod_subset (Finset.subset_univ S) fun i _ hiS => ?_
        have hnot : ¬ ∃ v ∈ U, i ∈ B v := by simpa [S] using hiS
        simp only [g, hnot, ↓reduceDIte, mul_one]; ring
      rw [h2, Finset.prod_biUnion (fun v₁ hv₁ v₂ hv₂ hne => hU_disj hv₁ hv₂ hne)]
      refine Finset.prod_congr rfl fun v hv => Finset.prod_congr rfl fun i hi => ?_
      have hex : ∃ w ∈ U, i ∈ B w := ⟨v, hv, hi⟩
      have hw_eq : Classical.choose hex = v := by
        have hspec := Classical.choose_spec hex
        by_contra hne
        exact Finset.disjoint_left.mp (hU_disj hspec.1 hv hne) hspec.2 hi
      simp only [g, hex, ↓reduceDIte, hw_eq]
      cases tgt v i <;> simp
    simp_rw [hpt]
    rw [μ.expect_sum]
    have hsum_eq : ∑ U ∈ s.powerset, μ.expect (fun ω => ((∏ v ∈ s \ U, c0 v) * (∏ v ∈ U, c1 v)) * (∏ v ∈ U, ind v ω)) =
        ∑ U ∈ s.powerset, (∏ v ∈ U, c1 v * q v) * (∏ v ∈ s \ U, c0 v) := by
      refine Finset.sum_congr rfl fun U hU => ?_
      rw [μ.expect_mul_const, hind_exp U hU, Finset.prod_mul_distrib]; ring
    rw [hsum_eq, ← Finset.prod_add]
    refine Finset.prod_congr rfl fun v _ => by simp only [c0, c1]; ring
  -- Now apply exponential Markov with `lam = δ / T.card`:
  have hTpos : (0 : ℝ) < (T.card : ℝ) := by exact_mod_cast hT
  have htail : ∀ (sgn : ℝ), |sgn| = 1 →
      μ.prob (fun ω => δ ≤ sgn * ∑ v ∈ T, (ind v ω - q v)) ≤
        Real.exp (-(δ ^ 2) / (2 * (T.card : ℝ))) := by
    intro sgn hsgn
    let lam : ℝ := δ / (T.card : ℝ)
    have hlam : 0 < lam := div_pos hδ hTpos
    have hmk := μ.exp_markov (fun ω => sgn * ∑ v ∈ T, (ind v ω - q v)) (t := δ) hlam
    have hexp_eq : ∀ ω, Real.exp (lam * (sgn * ∑ v ∈ T, (ind v ω - q v))) =
        ∏ v ∈ T, Real.exp ((lam * sgn) * (ind v ω - q v)) := by
      intro ω; rw [← Real.exp_sum]; congr 1; rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun v _ => by ring
    have hexp_le : μ.expect (fun ω => Real.exp (lam * (sgn * ∑ v ∈ T, (ind v ω - q v)))) ≤
        Real.exp (lam ^ 2 * (T.card : ℝ) / 2) := by
      simp_rw [hexp_eq]
      rw [hblock_exp T hdisj (fun _ => lam * sgn)]
      have hfac : ∀ v ∈ T,
          q v * Real.exp ((lam * sgn) * (1 - q v)) + (1 - q v) * Real.exp (-(lam * sgn) * q v) ≤
            Real.exp ((lam * sgn) ^ 2 / 2) := by
        intro v hv
        exact bernoulli_mgf_le (hq_bounds v hv).1 (hq_bounds v hv).2 (lam * sgn)
      have hnn : ∀ v ∈ T,
          0 ≤ q v * Real.exp ((lam * sgn) * (1 - q v)) + (1 - q v) * Real.exp (-(lam * sgn) * q v) := by
        intro v hv
        have hq0 : 0 ≤ q v := (hq_bounds v hv).1
        have hq1 : 0 ≤ 1 - q v := by linarith [(hq_bounds v hv).2]
        positivity
      calc ∏ v ∈ T, (q v * Real.exp ((lam * sgn) * (1 - q v)) + (1 - q v) * Real.exp (-(lam * sgn) * q v))
          ≤ ∏ _v ∈ T, Real.exp ((lam * sgn) ^ 2 / 2) := prod_le_prod_nonneg T _ _ hnn hfac
        _ = Real.exp (∑ _v ∈ T, (lam * sgn) ^ 2 / 2) := (Real.exp_sum T _).symm
        _ = Real.exp (lam ^ 2 * (T.card : ℝ) / 2) := by
            congr 1
            have hs2 : sgn ^ 2 = 1 := by nlinarith [sq_abs sgn]
            simp only [Finset.sum_const, nsmul_eq_mul]
            calc (T.card : ℝ) * ((lam * sgn) ^ 2 / 2)
                = (T.card : ℝ) * (lam ^ 2 * sgn ^ 2 / 2) := by ring
              _ = (T.card : ℝ) * (lam ^ 2 * 1 / 2) := by rw [hs2]
              _ = lam ^ 2 * (T.card : ℝ) / 2 := by ring
    calc μ.prob (fun ω => δ ≤ sgn * ∑ v ∈ T, (ind v ω - q v))
        ≤ Real.exp (-lam * δ) * μ.expect (fun ω => Real.exp (lam * (sgn * ∑ v ∈ T, (ind v ω - q v)))) := hmk
      _ ≤ Real.exp (-lam * δ) * Real.exp (lam ^ 2 * (T.card : ℝ) / 2) :=
          mul_le_mul_of_nonneg_left hexp_le (le_of_lt (Real.exp_pos _))
      _ = Real.exp (-lam * δ + lam ^ 2 * (T.card : ℝ) / 2) := (Real.exp_add _ _).symm
      _ = Real.exp (-(δ ^ 2) / (2 * (T.card : ℝ))) := by
          congr 1; simp only [lam]; field_simp; ring
  have h1 := htail 1 (by norm_num)
  have h2 := htail (-1) (by norm_num)
  have hsplit : ∀ ω, δ ≤ |∑ v ∈ T, (ind v ω - q v)| →
      δ ≤ 1 * ∑ v ∈ T, (ind v ω - q v) ∨ δ ≤ (-1) * ∑ v ∈ T, (ind v ω - q v) := by
    intro ω h; rcases le_total 0 (∑ v ∈ T, (ind v ω - q v)) with h0 | h0
    · left; rw [abs_of_nonneg h0] at h; linarith
    · right; rw [abs_of_nonpos h0] at h; linarith
  calc μ.prob (fun ω => δ ≤ |∑ v ∈ T, (ind v ω - q v)|)
      ≤ μ.prob (fun ω => δ ≤ 1 * ∑ v ∈ T, (ind v ω - q v) ∨ δ ≤ (-1) * ∑ v ∈ T, (ind v ω - q v)) :=
        μ.prob_mono hsplit
    _ ≤ μ.prob (fun ω => δ ≤ 1 * ∑ v ∈ T, (ind v ω - q v)) +
        μ.prob (fun ω => δ ≤ (-1) * ∑ v ∈ T, (ind v ω - q v)) := μ.prob_or_le _ _
    _ ≤ Real.exp (-(δ ^ 2) / (2 * (T.card : ℝ))) + Real.exp (-(δ ^ 2) / (2 * (T.card : ℝ))) :=
        add_le_add h1 h2
    _ = 2 * Real.exp (-(δ ^ 2) / (2 * (T.card : ℝ))) := by ring

end Bermond
