-- Copyright (C) Dave Goel 2026--now.
-- SPDX-License-Identifier: Apache-2.0
module

public import Bermond.Defs.External
public import Bermond.Proofs.Sec4Prob
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Section 4: Bernstein–McDiarmid & Talagrand Mean-Concentration Helpers (for Lemma 4.2 Step 3)

Provides the three clean probabilistic primitives needed for the Rödl nibble
in Lemma 4.2 (`lem:absorber`):
1. `bernoulliProd_bernstein_mcdiarmid`: variance-sensitive bounded-differences
   concentration `P(|f - E[f]| ≥ δ) ≤ 2 exp(-min(δ² / (4 W), δ / (2 M)))`
   where `W = ∑ i, p i * c i ^ 2` and `c i ≤ M` (proving both Freedman-style
   absorber tracking bounds and outside-hitting Chernoff bounds directly on
   `bernoulliProd`).
2. `talagrand_mean_tail`: converts `Talagrand1995Hypothesis` (median form) into
   two-sided concentration around the expectation `E[Z]`.
3. `bernoulliProd_split_prob`: two-stage conditioning identity on `bernoulliProd`
   for disjoint coordinate partitions `Fin m₁ ⊕ Fin m₂` (used for the two-stage
   internally-isolated absorber reveal).
-/

@[expose] public section

namespace Bermond

section BernsteinMcDiarmid

/-- Elementary bound `exp u ≤ 1 + u + u²` for all `|u| ≤ 1`. -/
lemma exp_le_one_add_add_sq {u : ℝ} (hu : |u| ≤ 1) :
    Real.exp u ≤ 1 + u + u ^ 2 := by
  have hb := Real.exp_bound hu (by decide : 0 < 3)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, zero_add] at hb
  norm_num at hb
  have h1 := (abs_le.mp hb).2
  have hu3 : |u| ^ 3 ≤ u ^ 2 := by
    have h2 : |u| ^ 2 = u ^ 2 := sq_abs u
    have hmul : |u| ^ 2 * |u| ≤ |u| ^ 2 * 1 :=
      mul_le_mul_of_nonneg_left hu (sq_nonneg |u|)
    linarith [show |u| ^ 3 = |u| ^ 2 * |u| by ring]
  nlinarith [sq_nonneg u]

/-- One-step Bernstein MGF bound for a Bernoulli`(p)` variable with step `|x| ≤ 1`:
`p * exp(x * (1 - p)) + (1 - p) * exp(-x * p) ≤ exp(p * x²)`. -/
lemma bernoulli_bernstein_mgf {p x : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hx : |x| ≤ 1) :
    p * Real.exp (x * (1 - p)) + (1 - p) * Real.exp (-x * p) ≤ Real.exp (p * x ^ 2) := by
  have h1mp : 0 ≤ 1 - p := by linarith
  have hu1 : |x * (1 - p)| ≤ 1 := by
    rw [abs_mul, abs_of_nonneg h1mp]
    nlinarith [abs_nonneg x]
  have hu0 : |-x * p| ≤ 1 := by
    rw [neg_mul, abs_neg, abs_mul, abs_of_nonneg hp0]
    nlinarith [abs_nonneg x]
  have he1 := exp_le_one_add_add_sq hu1
  have he0 := exp_le_one_add_add_sq hu0
  have hlin : p * Real.exp (x * (1 - p)) + (1 - p) * Real.exp (-x * p) ≤
      p * (1 + x * (1 - p) + (x * (1 - p)) ^ 2) + (1 - p) * (1 + (-x * p) + (-x * p) ^ 2) :=
    add_le_add (mul_le_mul_of_nonneg_left he1 hp0) (mul_le_mul_of_nonneg_left he0 h1mp)
  have hident : p * (1 + x * (1 - p) + (x * (1 - p)) ^ 2) + (1 - p) * (1 + (-x * p) + (-x * p) ^ 2) =
      1 + p * (1 - p) * x ^ 2 := by ring
  have hdrop : 1 + p * (1 - p) * x ^ 2 ≤ 1 + p * x ^ 2 := by
    have : 0 ≤ p ^ 2 * x ^ 2 := by positivity
    nlinarith
  have hexp := Real.add_one_le_exp (p * x ^ 2)
  linarith

/-- Exponential MGF bound for Bernstein–McDiarmid on `bernoulliProd` (`|lam * c i| ≤ 1`). -/
private lemma bernoulliProd_bernstein_mgf {m : ℕ}
    (p : Fin m → ℝ) (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∀ i, p i ≤ 1)
    (f : (Fin m → Bool) → ℝ) (c : Fin m → ℝ) (hc : ∀ i, 0 ≤ c i)
    (hdiff : ∀ (ω : Fin m → Bool) (i : Fin m),
      |f (Function.update ω i true) - f (Function.update ω i false)| ≤ c i)
    (lam : ℝ) (hlam : ∀ i : Fin m, |lam| * c i ≤ 1) :
    let μ := bernoulliProd p hp0 hp1
    μ.expect (fun ω => Real.exp (lam * (f ω - μ.expect f))) ≤
      Real.exp (lam ^ 2 * ∑ i : Fin m, p i * c i ^ 2) := by
  induction m with
  | zero =>
    intro μ
    have hconst : ∀ ω : Fin 0 → Bool, f ω = μ.expect f := by
      intro ω
      have huniq : ∀ ω' : Fin 0 → Bool, ω' = ω := fun ω' => funext fun i => Fin.elim0 i
      have hsum : μ.expect f = f ω * μ.expect (fun _ => 1) := by
        unfold FinProb.expect; rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun ω' _ => by rw [huniq ω']; ring
      have h1 : μ.expect (fun _ => 1) = 1 := by simpa [FinProb.expect] using μ.sum_one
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
      pl * f (Fin.snoc (α := fun _ => Bool) ω' true) +
      (1 - pl) * f (Fin.snoc (α := fun _ => Bool) ω' false)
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
      have h1 : |f (Fin.snoc (α := fun _ => Bool) (Function.update ω' i true) true) -
          f (Fin.snoc (α := fun _ => Bool) (Function.update ω' i false) true)| ≤ c i.castSucc := by
        rw [hsnoc_upd, hsnoc_upd]; exact hdiff _ i.castSucc
      have h0 : |f (Fin.snoc (α := fun _ => Bool) (Function.update ω' i true) false) -
          f (Fin.snoc (α := fun _ => Bool) (Function.update ω' i false) false)| ≤ c i.castSucc := by
        rw [hsnoc_upd, hsnoc_upd]; exact hdiff _ i.castSucc
      have hrew : h (Function.update ω' i true) - h (Function.update ω' i false) =
          pl * (f (Fin.snoc (α := fun _ => Bool) (Function.update ω' i true) true) -
            f (Fin.snoc (α := fun _ => Bool) (Function.update ω' i false) true)) +
          (1 - pl) * (f (Fin.snoc (α := fun _ => Bool) (Function.update ω' i true) false) -
            f (Fin.snoc (α := fun _ => Bool) (Function.update ω' i false) false)) := by
        dsimp only [h]; ring
      rw [hrew]
      have hpl0 : 0 ≤ pl := hp0 (Fin.last m)
      have hpl1 : 0 ≤ 1 - pl := by linarith [hp1 (Fin.last m)]
      calc |pl * _ + (1 - pl) * _|
          ≤ |pl * _| + |(1 - pl) * _| := abs_add_le _ _
        _ = pl * |_| + (1 - pl) * |_| := by
            rw [abs_mul, abs_mul, abs_of_nonneg hpl0, abs_of_nonneg hpl1]
        _ ≤ pl * c i.castSucc + (1 - pl) * c i.castSucc :=
            add_le_add (mul_le_mul_of_nonneg_left h1 hpl0) (mul_le_mul_of_nonneg_left h0 hpl1)
        _ = c i.castSucc := by ring
    rw [bernoulliProd_expect_snoc p hp0 hp1, hE]
    have hstep : ∀ ω' : Fin m → Bool,
        pl * Real.exp (lam * (f (Fin.snoc (α := fun _ => Bool) ω' true) - μ'.expect h)) +
        (1 - pl) * Real.exp (lam * (f (Fin.snoc (α := fun _ => Bool) ω' false) - μ'.expect h)) ≤
          Real.exp (lam ^ 2 * (pl * c (Fin.last m) ^ 2)) *
            Real.exp (lam * (h ω' - μ'.expect h)) := by
      intro ω'
      let Δ : ℝ := f (Fin.snoc (α := fun _ => Bool) ω' true) - f (Fin.snoc (α := fun _ => Bool) ω' false)
      have hΔ_le : |Δ| ≤ c (Fin.last m) := by
        have hupd : ∀ b : Bool, Fin.snoc (α := fun _ => Bool) ω' b =
            Function.update (Fin.snoc (α := fun _ => Bool) ω' true) (Fin.last m) b := by
          intro b; ext j
          refine Fin.lastCases ?_ (fun k => ?_) j
          · simp [Fin.snoc_last, Function.update]
          · simp [Fin.snoc_castSucc, Function.update, Fin.castSucc_ne_last]
        dsimp only [Δ]
        rw [hupd true, hupd false]
        exact hdiff _ (Fin.last m)
      have hlamΔ : |lam * Δ| ≤ 1 := by
        rw [abs_mul]
        exact le_trans (mul_le_mul_of_nonneg_left hΔ_le (abs_nonneg lam)) (hlam (Fin.last m))
      have h1 : lam * (f (Fin.snoc (α := fun _ => Bool) ω' true) - μ'.expect h) =
          (lam * Δ) * (1 - pl) + lam * (h ω' - μ'.expect h) := by dsimp only [Δ, h]; ring
      have h0 : lam * (f (Fin.snoc (α := fun _ => Bool) ω' false) - μ'.expect h) =
          -(lam * Δ) * pl + lam * (h ω' - μ'.expect h) := by dsimp only [Δ, h]; ring
      rw [h1, h0, Real.exp_add, Real.exp_add]
      have hfac : pl * (Real.exp ((lam * Δ) * (1 - pl)) * Real.exp (lam * (h ω' - μ'.expect h))) +
          (1 - pl) * (Real.exp (-(lam * Δ) * pl) * Real.exp (lam * (h ω' - μ'.expect h))) =
          (pl * Real.exp ((lam * Δ) * (1 - pl)) + (1 - pl) * Real.exp (-(lam * Δ) * pl)) *
            Real.exp (lam * (h ω' - μ'.expect h)) := by ring
      rw [hfac]
      have hmgf := bernoulli_bernstein_mgf (hp0 (Fin.last m)) (hp1 (Fin.last m)) hlamΔ
      have hsq : pl * (lam * Δ) ^ 2 ≤ lam ^ 2 * (pl * c (Fin.last m) ^ 2) := by
        have hΔ2 : Δ ^ 2 ≤ c (Fin.last m) ^ 2 := by
          rw [← sq_abs Δ]; exact pow_le_pow_left₀ (abs_nonneg Δ) hΔ_le 2
        have hmul := mul_le_mul_of_nonneg_left hΔ2 (mul_nonneg (hp0 (Fin.last m)) (sq_nonneg lam))
        linarith [show pl * (lam * Δ) ^ 2 = pl * lam ^ 2 * Δ ^ 2 by ring,
          show lam ^ 2 * (pl * c (Fin.last m) ^ 2) = pl * lam ^ 2 * c (Fin.last m) ^ 2 by ring]
      exact mul_le_mul_of_nonneg_right (le_trans hmgf (Real.exp_le_exp.mpr hsq)) (le_of_lt (Real.exp_pos _))
    have hih := ih p' hp0' hp1' h (fun i => c i.castSucc) (fun i => hc i.castSucc) hh_diff
      (fun i => hlam i.castSucc)
    calc μ'.expect _
        ≤ μ'.expect (fun ω' => Real.exp (lam ^ 2 * (pl * c (Fin.last m) ^ 2)) *
            Real.exp (lam * (h ω' - μ'.expect h))) := μ'.expect_mono hstep
      _ = Real.exp (lam ^ 2 * (pl * c (Fin.last m) ^ 2)) *
            μ'.expect (fun ω' => Real.exp (lam * (h ω' - μ'.expect h))) := μ'.expect_mul_const _ _
      _ ≤ Real.exp (lam ^ 2 * (pl * c (Fin.last m) ^ 2)) *
            Real.exp (lam ^ 2 * ∑ i : Fin m, p' i * c i.castSucc ^ 2) :=
          mul_le_mul_of_nonneg_left hih (le_of_lt (Real.exp_pos _))
      _ = Real.exp (lam ^ 2 * ∑ i : Fin (m + 1), p i * c i ^ 2) := by
          rw [← Real.exp_add, Fin.sum_univ_castSucc]; congr 1; ring

/-- **Bernstein–McDiarmid inequality** on `bernoulliProd`:
if flipping coordinate `i` changes `f` by at most `c i ≤ M`, with `W := ∑ i, p i * c i ^ 2 > 0`,
then for every `δ > 0`:
`P(|f - E[f]| ≥ δ) ≤ 2 * exp(-min(δ² / (4 W), δ / (2 M)))`. -/
theorem bernoulliProd_bernstein_mcdiarmid {m : ℕ}
    (p : Fin m → ℝ) (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∀ i, p i ≤ 1)
    (f : (Fin m → Bool) → ℝ) (c : Fin m → ℝ) (M : ℝ)
    (hc0 : ∀ i, 0 ≤ c i) (hcM : ∀ i, c i ≤ M) (hM : 0 < M)
    (hdiff : ∀ (ω : Fin m → Bool) (i : Fin m),
      |f (Function.update ω i true) - f (Function.update ω i false)| ≤ c i)
    {δ : ℝ} (hδ : 0 < δ)
    (hW : 0 < ∑ i : Fin m, p i * c i ^ 2) :
    let μ := bernoulliProd p hp0 hp1
    μ.prob (fun ω => δ ≤ |f ω - μ.expect f|) ≤
      2 * Real.exp (-min (δ ^ 2 / (4 * ∑ i : Fin m, p i * c i ^ 2)) (δ / (2 * M))) := by
  intro μ
  set W : ℝ := ∑ i : Fin m, p i * c i ^ 2
  let lam : ℝ := min (1 / M) (δ / (2 * W))
  have hlam_pos : 0 < lam := lt_min (by positivity) (by positivity)
  have hlam_M : lam ≤ 1 / M := min_le_left _ _
  have hlam_W : lam ≤ δ / (2 * W) := min_le_right _ _
  have hlam_c : ∀ i : Fin m, |lam| * c i ≤ 1 := by
    intro i
    rw [abs_of_pos hlam_pos]
    calc lam * c i ≤ (1 / M) * M := mul_le_mul hlam_M (hcM i) (hc0 i) (by positivity)
      _ = 1 := by field_simp
  have hexp_opt : -lam * δ + lam ^ 2 * W ≤ -min (δ ^ 2 / (4 * W)) (δ / (2 * M)) := by
    have h1 : lam * W ≤ δ / 2 := by
      have := (le_div_iff₀ (by positivity : 0 < 2 * W)).mp hlam_W; linarith
    have h2 : -lam * δ + lam ^ 2 * W ≤ -(lam * δ / 2) := by
      have hmul := mul_le_mul_of_nonneg_left h1 (le_of_lt hlam_pos)
      linarith [show lam ^ 2 * W = lam * (lam * W) by ring]
    have h3 : min (δ ^ 2 / (4 * W)) (δ / (2 * M)) ≤ lam * δ / 2 := by
      dsimp only [lam]
      rcases le_total (1 / M) (δ / (2 * W)) with hle | hle
      · rw [min_eq_left hle]
        have : (1 / M) * δ / 2 = δ / (2 * M) := by ring
        rw [this]; exact min_le_right _ _
      · rw [min_eq_right hle]
        have : (δ / (2 * W)) * δ / 2 = δ ^ 2 / (4 * W) := by ring
        rw [this]; exact min_le_left _ _
    linarith
  have hup : μ.prob (fun ω => δ ≤ f ω - μ.expect f) ≤
      Real.exp (-min (δ ^ 2 / (4 * W)) (δ / (2 * M))) := by
    have hmk := μ.exp_markov (fun ω => f ω - μ.expect f) (t := δ) hlam_pos
    have hmgf := bernoulliProd_bernstein_mgf p hp0 hp1 f c hc0 hdiff lam hlam_c
    calc μ.prob (fun ω => δ ≤ f ω - μ.expect f)
        ≤ Real.exp (-lam * δ) * Real.exp (lam ^ 2 * W) :=
          le_trans hmk (mul_le_mul_of_nonneg_left hmgf (le_of_lt (Real.exp_pos _)))
      _ = Real.exp (-lam * δ + lam ^ 2 * W) := (Real.exp_add _ _).symm
      _ ≤ Real.exp (-min (δ ^ 2 / (4 * W)) (δ / (2 * M))) := Real.exp_le_exp.mpr hexp_opt
  have hlo : μ.prob (fun ω => δ ≤ -(f ω - μ.expect f)) ≤
      Real.exp (-min (δ ^ 2 / (4 * W)) (δ / (2 * M))) := by
    have hmk := μ.exp_markov (fun ω => -(f ω - μ.expect f)) (t := δ) hlam_pos
    have hlam_neg_c : ∀ i : Fin m, |-lam| * c i ≤ 1 := fun i => by rw [abs_neg]; exact hlam_c i
    have hmgf := bernoulliProd_bernstein_mgf p hp0 hp1 f c hc0 hdiff (-lam) hlam_neg_c
    have hrew : (fun ω => Real.exp (lam * -(f ω - μ.expect f))) =
        (fun ω => Real.exp ((-lam) * (f ω - μ.expect f))) := funext fun ω => by congr 1; ring
    rw [hrew] at hmk
    have hsq : (-lam) ^ 2 * W = lam ^ 2 * W := by ring
    rw [hsq] at hmgf
    calc μ.prob (fun ω => δ ≤ -(f ω - μ.expect f))
        ≤ Real.exp (-lam * δ) * Real.exp (lam ^ 2 * W) :=
          le_trans hmk (mul_le_mul_of_nonneg_left hmgf (le_of_lt (Real.exp_pos _)))
      _ = Real.exp (-lam * δ + lam ^ 2 * W) := (Real.exp_add _ _).symm
      _ ≤ Real.exp (-min (δ ^ 2 / (4 * W)) (δ / (2 * M))) := Real.exp_le_exp.mpr hexp_opt
  have hsplit : ∀ ω, δ ≤ |f ω - μ.expect f| →
      δ ≤ f ω - μ.expect f ∨ δ ≤ -(f ω - μ.expect f) := by
    intro ω h; rcases le_total 0 (f ω - μ.expect f) with h0 | h0
    · left; rwa [abs_of_nonneg h0] at h
    · right; rwa [abs_of_nonpos h0] at h
  calc μ.prob (fun ω => δ ≤ |f ω - μ.expect f|)
      ≤ μ.prob (fun ω => δ ≤ f ω - μ.expect f ∨ δ ≤ -(f ω - μ.expect f)) := μ.prob_mono hsplit
    _ ≤ μ.prob (fun ω => δ ≤ f ω - μ.expect f) + μ.prob (fun ω => δ ≤ -(f ω - μ.expect f)) := μ.prob_or_le _ _
    _ ≤ _ := add_le_add hup hlo
    _ = 2 * Real.exp (-min (δ ^ 2 / (4 * W)) (δ / (2 * M))) := by ring

end BernsteinMcDiarmid

section TalagrandMean

/-- Existence of an integer median `M` for any `ℕ`-valued random variable `Z` on a
finite probability space `μ`. -/
lemma exists_nat_median {Ω : Type*} [Fintype Ω] (μ : FinProb Ω) (Z : Ω → ℕ) :
    ∃ M : ℕ,
      (1 / 2 : ℝ) ≤ μ.prob (fun ω => Z ω ≤ M) ∧
      (1 / 2 : ℝ) ≤ μ.prob (fun ω => M ≤ Z ω) := by
  classical
  have hex : ∃ M : ℕ, (1 / 2 : ℝ) ≤ μ.prob (fun ω => Z ω ≤ M) := by
    let B : ℕ := (Finset.univ.image Z).sup id
    refine ⟨B, ?_⟩
    have hall : μ.prob (fun ω => Z ω ≤ B) = 1 := by
      unfold FinProb.prob
      rw [Finset.sum_filter]
      trans ∑ ω : Ω, μ.weight ω
      · exact Finset.sum_congr rfl fun ω _ => by
          have hle : Z ω ≤ B := Finset.le_sup (f := id) (Finset.mem_image.mpr ⟨ω, Finset.mem_univ _, rfl⟩)
          simp [hle]
      · exact μ.sum_one
    linarith
  let M : ℕ := Nat.find hex
  have hle : (1 / 2 : ℝ) ≤ μ.prob (fun ω => Z ω ≤ M) := Nat.find_spec hex
  have hge : (1 / 2 : ℝ) ≤ μ.prob (fun ω => M ≤ Z ω) := by
    cases hM : M with
    | zero =>
      have hall : μ.prob (fun ω => 0 ≤ Z ω) = 1 := by
        unfold FinProb.prob
        rw [Finset.sum_filter]
        trans ∑ ω : Ω, μ.weight ω
        · exact Finset.sum_congr rfl fun ω _ => by simp
        · exact μ.sum_one
      linarith
    | succ m =>
      have hlt : μ.prob (fun ω => Z ω ≤ m) < (1 / 2 : ℝ) := by
        by_contra hge'; push Not at hge'
        have := Nat.find_min hex (m := m) (by omega)
        exact this hge'
      have hcomp : (fun ω : Ω => m + 1 ≤ Z ω) = (fun ω : Ω => ¬ Z ω ≤ m) := by
        ext ω; omega
      rw [hcomp, μ.prob_not]
      linarith
  exact ⟨M, hle, hge⟩

/-- **Mean-centered Talagrand concentration:** Given `hTal : Talagrand1995Hypothesis`,
if `Z : (Fin m → Bool) → ℕ` is `c`-Lipschitz, `r`-certifiable, and bounded by `Z_max`,
and `t > 0` satisfies `4 * (Z_max : ℝ) * exp(-t² / (4 c² r (Z_max + t))) ≤ t / 2`, then
`P(|Z - E[Z]| ≥ 2 * t) ≤ 4 * exp(-(t/2)² / (4 c² r (Z_max + t)))`. -/
theorem talagrand_mean_tail
    (hTal : Talagrand1995Hypothesis)
    {m : ℕ} (p : Fin m → ℝ) (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∀ i, p i ≤ 1)
    (Z : (Fin m → Bool) → ℕ) (c : ℝ) (r Z_max : ℕ) (t : ℝ)
    (hc : 0 < c) (hr : 0 < r) (ht : 0 < t)
    (hlip : IsCoordLipschitz (fun ω => (Z ω : ℝ)) c)
    (hcert : IsCertifiable Z r)
    (hbound : ∀ ω, Z ω ≤ Z_max)
    (hmed_close : 4 * (Z_max : ℝ) * Real.exp (-(t ^ 2) / (4 * c ^ 2 * (r : ℝ) * ((Z_max : ℝ) + t))) ≤ t / 2) :
    let μ := bernoulliProd p hp0 hp1
    μ.prob (fun ω => 2 * t ≤ |(Z ω : ℝ) - μ.expect (fun ω => (Z ω : ℝ))|) ≤
      4 * Real.exp (-((t / 2) ^ 2) / (4 * c ^ 2 * (r : ℝ) * ((Z_max : ℝ) + t))) := by
  classical
  intro μ
  obtain ⟨M, hM_le, hM_ge⟩ := exists_nat_median μ Z
  have hM_bound : M ≤ Z_max := by
    by_contra hgt
    have h0 : μ.prob (fun ω => M ≤ Z ω) = 0 := by
      unfold FinProb.prob
      rw [Finset.sum_filter]
      refine Finset.sum_eq_zero fun ω _ => ?_
      split_ifs with h
      · exfalso; have h2 := hbound ω; omega
      · rfl
    linarith
  have hMr : (M : ℝ) ≤ (Z_max : ℝ) := by exact_mod_cast hM_bound
  -- Two-sided tail around median `M` at any `s > 0` (`s ≤ t`):
  have hmed_tail : ∀ s : ℝ, 0 < s → s ≤ t →
      μ.prob (fun ω => s ≤ |(Z ω : ℝ) - (M : ℝ)|) ≤
        4 * Real.exp (-(s ^ 2) / (4 * c ^ 2 * (r : ℝ) * ((Z_max : ℝ) + t))) := by
    intro s hs hst
    have hT := hTal m p hp0 hp1 Z c r M s hc hr hs hlip hcert hM_le hM_ge
    have hup : μ.prob (fun ω => (M : ℝ) + s ≤ (Z ω : ℝ)) ≤
        2 * Real.exp (-(s ^ 2) / (4 * c ^ 2 * (r : ℝ) * ((Z_max : ℝ) + t))) := by
      refine le_trans hT.2 (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num))
      have hden_pos : 0 < 4 * c ^ 2 * (r : ℝ) * ((M : ℝ) + s) := by positivity
      have hden_le : 4 * c ^ 2 * (r : ℝ) * ((M : ℝ) + s) ≤ 4 * c ^ 2 * (r : ℝ) * ((Z_max : ℝ) + t) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      have hdiv := div_le_div_of_nonneg_left (sq_nonneg s) hden_pos hden_le
      linarith [neg_div (4 * c ^ 2 * (r : ℝ) * ((M : ℝ) + s)) (s ^ 2),
        neg_div (4 * c ^ 2 * (r : ℝ) * ((Z_max : ℝ) + t)) (s ^ 2)]
    have hlo : μ.prob (fun ω => (Z ω : ℝ) ≤ (M : ℝ) - s) ≤
        2 * Real.exp (-(s ^ 2) / (4 * c ^ 2 * (r : ℝ) * ((Z_max : ℝ) + t))) := by
      by_cases hM0 : M = 0
      · subst hM0
        have h0 : μ.prob (fun ω => (Z ω : ℝ) ≤ (0 : ℕ) - s) = 0 := by
          unfold FinProb.prob
          rw [Finset.sum_filter]
          refine Finset.sum_eq_zero fun ω _ => ?_
          split_ifs with h
          · exfalso; have : (0 : ℝ) ≤ (Z ω : ℝ) := Nat.cast_nonneg _; simp at h; linarith
          · rfl
        rw [h0]; positivity
      · have hMpos : 0 < M := Nat.pos_of_ne_zero hM0
        refine le_trans (hT.1 hMpos) (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num))
        have hden_pos : 0 < 4 * c ^ 2 * (r : ℝ) * (M : ℝ) := by
          have : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hMpos
          positivity
        have hden_le : 4 * c ^ 2 * (r : ℝ) * (M : ℝ) ≤ 4 * c ^ 2 * (r : ℝ) * ((Z_max : ℝ) + t) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        have hdiv := div_le_div_of_nonneg_left (sq_nonneg s) hden_pos hden_le
        linarith [neg_div (4 * c ^ 2 * (r : ℝ) * (M : ℝ)) (s ^ 2),
          neg_div (4 * c ^ 2 * (r : ℝ) * ((Z_max : ℝ) + t)) (s ^ 2)]
    have hsplit : ∀ ω, s ≤ |(Z ω : ℝ) - (M : ℝ)| →
        (M : ℝ) + s ≤ (Z ω : ℝ) ∨ (Z ω : ℝ) ≤ (M : ℝ) - s := by
      intro ω h; rcases le_total 0 ((Z ω : ℝ) - (M : ℝ)) with h0 | h0
      · left; rw [abs_of_nonneg h0] at h; linarith
      · right; rw [abs_of_nonpos h0] at h; linarith
    calc μ.prob (fun ω => s ≤ |(Z ω : ℝ) - (M : ℝ)|)
        ≤ μ.prob (fun ω => (M : ℝ) + s ≤ (Z ω : ℝ) ∨ (Z ω : ℝ) ≤ (M : ℝ) - s) := μ.prob_mono hsplit
      _ ≤ μ.prob (fun ω => (M : ℝ) + s ≤ (Z ω : ℝ)) + μ.prob (fun ω => (Z ω : ℝ) ≤ (M : ℝ) - s) := μ.prob_or_le _ _
      _ ≤ _ := add_le_add hup hlo
      _ = 4 * Real.exp (-(s ^ 2) / (4 * c ^ 2 * (r : ℝ) * ((Z_max : ℝ) + t))) := by ring
  -- Bound `|E[Z] - M| ≤ t + Z_max * P(|Z - M| ≥ t) ≤ 3 * t / 2`:
  have hE_M : |μ.expect (fun ω => (Z ω : ℝ)) - (M : ℝ)| ≤ 3 * t / 2 := by
    have h1 : μ.expect (fun ω => (Z ω : ℝ)) - (M : ℝ) = μ.expect (fun ω => (Z ω : ℝ) - (M : ℝ)) := by
      unfold FinProb.expect
      have hsum : ∑ ω, μ.weight ω * ((Z ω : ℝ) - (M : ℝ)) =
          (∑ ω, μ.weight ω * (Z ω : ℝ)) - (M : ℝ) * ∑ ω, μ.weight ω := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun ω _ => by ring
      rw [hsum, μ.sum_one, mul_one]
    rw [h1]
    have habs_le : |μ.expect (fun ω => (Z ω : ℝ) - (M : ℝ))| ≤
        μ.expect (fun ω => |(Z ω : ℝ) - (M : ℝ)|) := by
      unfold FinProb.expect
      calc |∑ ω, μ.weight ω * ((Z ω : ℝ) - (M : ℝ))|
          ≤ ∑ ω, |μ.weight ω * ((Z ω : ℝ) - (M : ℝ))| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ ω, μ.weight ω * |(Z ω : ℝ) - (M : ℝ)| := Finset.sum_congr rfl fun ω _ => by
            rw [abs_mul, abs_of_nonneg (μ.nonneg ω)]
    have hpt : ∀ ω, |(Z ω : ℝ) - (M : ℝ)| ≤ t + (Z_max : ℝ) * (if t ≤ |(Z ω : ℝ) - (M : ℝ)| then (1 : ℝ) else 0) := by
      intro ω
      by_cases h : t ≤ |(Z ω : ℝ) - (M : ℝ)|
      · simp only [h, ↓reduceIte, mul_one]
        have hz_le : (Z ω : ℝ) ≤ (Z_max : ℝ) := by exact_mod_cast hbound ω
        have hz_nn : (0 : ℝ) ≤ (Z ω : ℝ) := Nat.cast_nonneg _
        have hM_nn : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg _
        have hab : |(Z ω : ℝ) - (M : ℝ)| ≤ (Z_max : ℝ) := abs_le.mpr ⟨by linarith, by linarith⟩
        linarith
      · push Not at h; simp only [not_le.mpr h, ↓reduceIte, mul_zero, add_zero]; exact le_of_lt h
    have hexp_le := μ.expect_mono hpt
    have hsplit_exp : μ.expect (fun ω => t + (Z_max : ℝ) * (if t ≤ |(Z ω : ℝ) - (M : ℝ)| then (1 : ℝ) else 0)) =
        t + (Z_max : ℝ) * μ.prob (fun ω => t ≤ |(Z ω : ℝ) - (M : ℝ)|) := by
      unfold FinProb.expect FinProb.prob
      rw [Finset.mul_sum]
      have h1 : ∑ ω : Fin m → Bool, μ.weight ω * (t + (Z_max : ℝ) * (if t ≤ |(Z ω : ℝ) - (M : ℝ)| then (1 : ℝ) else 0)) =
          t * (∑ ω, μ.weight ω) + (Z_max : ℝ) * (∑ ω, if t ≤ |(Z ω : ℝ) - (M : ℝ)| then μ.weight ω else 0) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun ω _ => by split_ifs <;> ring
      rw [h1, μ.sum_one, mul_one, Finset.sum_filter, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun ω _ => by split_ifs <;> ring
    rw [hsplit_exp] at hexp_le
    have htail_t := hmed_tail t ht le_rfl
    have hZnn : (0 : ℝ) ≤ (Z_max : ℝ) := Nat.cast_nonneg _
    have hmul := mul_le_mul_of_nonneg_left htail_t hZnn
    linarith
  -- Finally, `|Z - E[Z]| ≥ 2t` implies `|Z - M| ≥ t/2`!
  have hmono : μ.prob (fun ω => 2 * t ≤ |(Z ω : ℝ) - μ.expect (fun ω => (Z ω : ℝ))|) ≤
      μ.prob (fun ω => t / 2 ≤ |(Z ω : ℝ) - (M : ℝ)|) :=
    μ.prob_mono fun ω h => by
      have htri : |(Z ω : ℝ) - μ.expect (fun ω => (Z ω : ℝ))| ≤
          |(Z ω : ℝ) - (M : ℝ)| + |μ.expect (fun ω => (Z ω : ℝ)) - (M : ℝ)| := by
        have : (Z ω : ℝ) - μ.expect (fun ω => (Z ω : ℝ)) =
            ((Z ω : ℝ) - (M : ℝ)) - (μ.expect (fun ω => (Z ω : ℝ)) - (M : ℝ)) := by ring
        rw [this]; exact abs_sub _ _
      linarith
  exact le_trans hmono (hmed_tail (t / 2) (by linarith) (by linarith))

end TalagrandMean

section TwoStageSplit

/-- **Two-stage probability conditioning on `bernoulliProd`:**
Given a coordinate partition `Fin m₁ ⊕ Fin m₂ ≃ Fin m`, if for every fixed first-stage
outcome `ω₁` satisfying `Good₁ ω₁` the conditional second-stage failure probability is
at most `q₂`, then `P(Good₁ ∧ Bad₂) ≤ q₂`. -/
theorem bernoulliProd_two_stage_prob {m m₁ m₂ : ℕ}
    (e : Fin m₁ ⊕ Fin m₂ ≃ Fin m)
    (p : Fin m → ℝ) (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∀ i, p i ≤ 1)
    (Good₁ : (Fin m₁ → Bool) → Prop)
    (Bad : (Fin m → Bool) → Prop) (q₂ : ℝ) (hq₂ : 0 ≤ q₂)
    (hcond : ∀ ω₁ : Fin m₁ → Bool, Good₁ ω₁ →
      let μ₂ := bernoulliProd (fun i : Fin m₂ => p (e (Sum.inr i)))
        (fun _ => hp0 _) (fun _ => hp1 _)
      μ₂.prob (fun ω₂ => Bad (fun k => Sum.elim ω₁ ω₂ (e.symm k))) ≤ q₂) :
    let μ := bernoulliProd p hp0 hp1
    μ.prob (fun ω => Good₁ (fun i => ω (e (Sum.inl i))) ∧ Bad ω) ≤ q₂ := by
  classical
  intro μ
  let μ₁ := bernoulliProd (fun i : Fin m₁ => p (e (Sum.inl i))) (fun _ => hp0 _) (fun _ => hp1 _)
  let μ₂ := bernoulliProd (fun i : Fin m₂ => p (e (Sum.inr i))) (fun _ => hp0 _) (fun _ => hp1 _)
  let splitEquiv : ((Fin m₁ → Bool) × (Fin m₂ → Bool)) ≃ (Fin m → Bool) :=
    { toFun := fun q k => Sum.elim q.1 q.2 (e.symm k)
      invFun := fun ω => (fun i => ω (e (Sum.inl i)), fun j => ω (e (Sum.inr j)))
      left_inv := fun ⟨ω₁, ω₂⟩ => Prod.ext (funext fun i => by simp) (funext fun j => by simp)
      right_inv := fun ω => funext fun k => by
        dsimp only
        cases h : e.symm k with
        | inl i =>
          have hk : e (Sum.inl i) = k := by rw [← h]; exact Equiv.apply_symm_apply e k
          rw [Sum.elim_inl, hk]
        | inr j =>
          have hk : e (Sum.inr j) = k := by rw [← h]; exact Equiv.apply_symm_apply e k
          rw [Sum.elim_inr, hk] }
  have hwt_split : ∀ (ω₁ : Fin m₁ → Bool) (ω₂ : Fin m₂ → Bool),
      μ.weight (splitEquiv (ω₁, ω₂)) = μ₁.weight ω₁ * μ₂.weight ω₂ := by
    intro ω₁ ω₂
    dsimp only [μ, μ₁, μ₂, bernoulliProd, bernoulliWeight, splitEquiv]
    rw [← Equiv.prod_comp e, Fintype.prod_sum_type]
    congr 1
    · exact Finset.prod_congr rfl fun i _ => by simp
    · exact Finset.prod_congr rfl fun j _ => by simp
  unfold FinProb.prob
  rw [Finset.sum_filter, ← Equiv.sum_comp splitEquiv, Fintype.sum_prod_type]
  have hrew : (∑ ω₁ : Fin m₁ → Bool, ∑ ω₂ : Fin m₂ → Bool,
        @ite ℝ ((Good₁ fun i => splitEquiv (ω₁, ω₂) (e (Sum.inl i))) ∧ Bad (splitEquiv (ω₁, ω₂)))
          (Classical.propDecidable _) (μ.weight (splitEquiv (ω₁, ω₂))) 0) =
      ∑ ω₁ : Fin m₁ → Bool, μ₁.weight ω₁ *
          (if Good₁ ω₁ then μ₂.prob (fun ω₂ => Bad (splitEquiv (ω₁, ω₂))) else 0) := by
    refine Finset.sum_congr rfl fun ω₁ _ => ?_
    by_cases hg : Good₁ ω₁
    · simp only [hg, ↓reduceIte]
      unfold FinProb.prob
      rw [Finset.sum_filter, Finset.mul_sum]
      refine Finset.sum_congr rfl fun ω₂ _ => ?_
      have hleft : (fun i => splitEquiv (ω₁, ω₂) (e (Sum.inl i))) = ω₁ := funext fun i => by simp [splitEquiv]
      rw [hleft, hwt_split ω₁ ω₂]
      by_cases hb : Bad (splitEquiv (ω₁, ω₂)) <;> simp [hg, hb]
    · simp only [hg, ↓reduceIte, mul_zero]
      refine Finset.sum_eq_zero fun ω₂ _ => ?_
      have hleft : (fun i => splitEquiv (ω₁, ω₂) (e (Sum.inl i))) = ω₁ := funext fun i => by simp [splitEquiv]
      rw [hleft]; simp [hg]
  calc _ = ∑ ω₁ : Fin m₁ → Bool, μ₁.weight ω₁ *
          (if Good₁ ω₁ then μ₂.prob (fun ω₂ => Bad (splitEquiv (ω₁, ω₂))) else 0) := hrew
    _ ≤ ∑ ω₁ : Fin m₁ → Bool, μ₁.weight ω₁ * q₂ := by
        refine Finset.sum_le_sum fun ω₁ _ => mul_le_mul_of_nonneg_left ?_ (μ₁.nonneg ω₁)
        by_cases hg : Good₁ ω₁
        · simp only [hg, ↓reduceIte]; exact hcond ω₁ hg
        · simp only [hg, ↓reduceIte]; exact hq₂
    _ = q₂ := by rw [← Finset.sum_mul, μ₁.sum_one, one_mul]

end TwoStageSplit

end Bermond
