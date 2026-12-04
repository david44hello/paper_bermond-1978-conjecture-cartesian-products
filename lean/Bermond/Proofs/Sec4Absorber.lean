-- Copyright (C) Dave Goel 2026--now.
-- SPDX-License-Identifier: Apache-2.0
module

public import Bermond.Proofs.Sec4AbsStep24
public import Bermond.Proofs.Sec4AbsNibbleTrack
public import Bermond.Proofs.Sec4AbsCycles
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Section 4: Lemma 4.2 Assembly (`lem_4_2_acyclic_absorber_proved`)

Glues all four steps of Lemma 4.2 (`lem:absorber`):
- **Step 1 (`exists_good_reservoir_B0`):** Random reservoir partition `B = B₀ ⊔ B₁`.
- **Step 2 (`regularize_3graph_latin`):** Exact `D`-regular `3`-graph `H_tilde`.
- **Step 3 (`Sec4AbsNibbleBase`, `Sec4AbsNibbleDeg`, `Sec4AbsNibbleTrack`, `Sec4AbsCycles`):**
  `T`-round Rödl nibble with Talagrand degree maintenance, exact Chain-Rule bound,
  early-round absorber tracking (`T₀` rounds), cycle counting, cycle-closing-pair
  second moment, and deterministic cycle breaking.
- **Step 4 (`acyclic_absorption_step4`):** Pure depth-`1` deterministic acyclic absorption.
-/

@[expose] public section

namespace Bermond

/-! ## Prefix Projection & Monotonicity for `NibbleSpace` -/

section NibblePrefix

/-- Project a `(t + d)`-round sample to its `t`-round prefix (avoiding dependent casts). -/
def nibbleProjAdd {m : ℕ} (t : ℕ) : ∀ d : ℕ, NibbleSpace m (t + d) → NibbleSpace m t
  | 0, ω => ω
  | d + 1, (hist, _) => nibbleProjAdd t d hist

lemma nibbleDist_prob_projAdd {m : ℕ}
    (p_seq : ℕ → ℝ) (hp0 : ∀ r, 0 ≤ p_seq r) (hp1 : ∀ r, p_seq r ≤ 1)
    (t : ℕ) (E : NibbleSpace m t → Prop) :
    ∀ d : ℕ,
      (nibbleDist m p_seq hp0 hp1 (t + d)).prob (fun ω => E (nibbleProjAdd t d ω)) =
        (nibbleDist m p_seq hp0 hp1 t).prob E := by
  classical
  intro d
  induction d with
  | zero => rfl
  | succ d ih =>
    change ((nibbleDist m p_seq hp0 hp1 (t + d)).prod
      (bernoulliProd (fun _ : Fin m => p_seq (t + d)) (fun _ => hp0 _) (fun _ => hp1 _))).prob
      (fun p => E (nibbleProjAdd t d p.1)) = _
    rw [FinProb.prod_prob]
    have h1 : (nibbleDist m p_seq hp0 hp1 (t + d)).expect
        (fun x => (bernoulliProd (fun _ : Fin m => p_seq (t + d)) (fun _ => hp0 _) (fun _ => hp1 _)).prob
          (fun _ => E (nibbleProjAdd t d x))) =
        (nibbleDist m p_seq hp0 hp1 (t + d)).prob (fun x => E (nibbleProjAdd t d x)) := by
      rw [FinProb.prob_eq_expect_ite]; unfold FinProb.expect
      refine Finset.sum_congr rfl fun x _ => ?_
      congr 1; dsimp only; rw [FinProb.prob_eq_expect_ite]; unfold FinProb.expect
      by_cases h : E (nibbleProjAdd t d x)
      · simp only [h, ↓reduceIte, mul_one]
        exact (bernoulliProd (fun _ : Fin m => p_seq (t + d)) (fun _ => hp0 _) (fun _ => hp1 _)).sum_one
      · simp only [h, ↓reduceIte, mul_zero, Finset.sum_const_zero]
    rw [h1, ih]

lemma nibbleState_M_mono_add {V : Type*} [Fintype V] [DecidableEq V] {m : ℕ}
    (H : Uniform3Graph V) (edgeOf : Fin m → Finset V) (D_seq γ_seq : ℕ → ℝ) (t : ℕ) :
    ∀ (d : ℕ) (ω : NibbleSpace m (t + d)),
      (nibbleState H edgeOf D_seq γ_seq t (nibbleProjAdd t d ω)).M_acc ⊆
        (nibbleState H edgeOf D_seq γ_seq (t + d) ω).M_acc := by
  intro d
  induction d with
  | zero => intro _; exact Finset.Subset.refl _
  | succ d ih =>
    rintro ⟨hist, step⟩
    refine Finset.Subset.trans (ih hist) ?_
    change (nibbleState H edgeOf D_seq γ_seq (t + d) hist).M_acc ⊆
      ((nibbleState H edgeOf D_seq γ_seq (t + d) hist).stepRound edgeOf (D_seq (t + d)) (γ_seq (t + d)) step).M_acc
    unfold NibbleState.stepRound
    split_ifs
    · exact Finset.Subset.refl _
    · exact Finset.subset_union_left

lemma nibbleState_not_stopped_projAdd {V : Type*} [Fintype V] [DecidableEq V] {m : ℕ}
    (H : Uniform3Graph V) (edgeOf : Fin m → Finset V) (D_seq γ_seq : ℕ → ℝ) (t : ℕ) :
    ∀ (d : ℕ) (ω : NibbleSpace m (t + d)),
      (nibbleState H edgeOf D_seq γ_seq (t + d) ω).stopped = false →
      (nibbleState H edgeOf D_seq γ_seq t (nibbleProjAdd t d ω)).stopped = false := by
  intro d
  induction d with
  | zero => intro _ h; exact h
  | succ d ih =>
    rintro ⟨hist, step⟩ hns
    apply ih hist
    change ((nibbleState H edgeOf D_seq γ_seq (t + d) hist).stepRound edgeOf (D_seq (t + d)) (γ_seq (t + d)) step).stopped = false at hns
    unfold NibbleState.stepRound at hns
    split_ifs at hns with hstop
    push Not at hstop; exact Bool.eq_false_iff.mpr hstop.1

/-- Elementary exponential-vs-polynomial tail: for any `A, c > 0`, `A * k^5 * exp(-c * k) < 1 / 100`
for all `k > (100 * A * 720) / c^6`. -/
private lemma exp_k5_tail_lt {A c k : ℝ} (_hA : 0 < A) (hc : 0 < c) (hk : 0 < k)
    (hbig : 72000 * A / c ^ 6 < k) :
    A * k ^ 5 * Real.exp (-(c * k)) < (1 : ℝ) / 100 := by
  have hlb : (c * k) ^ 6 / 720 ≤ Real.exp (c * k) := by
    have hsum := Real.sum_le_exp_of_nonneg (by positivity : 0 ≤ c * k) 7
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, zero_add] at hsum
    have h1 : 0 ≤ (c * k) := by positivity
    have h2 : 0 ≤ (c * k) ^ 2 / 2 := by positivity
    have h3 : 0 ≤ (c * k) ^ 3 / 6 := by positivity
    have h4 : 0 ≤ (c * k) ^ 4 / 24 := by positivity
    have h5 : 0 ≤ (c * k) ^ 5 / 120 := by positivity
    norm_num at hsum
    linarith
  have hgt : 100 * A * k ^ 5 < Real.exp (c * k) := by
    have h1 : 72000 * A < c ^ 6 * k := by
      have := (div_lt_iff₀ (pow_pos hc 6)).mp hbig; linarith
    have h2 : 72000 * A * k ^ 5 < (c ^ 6 * k) * k ^ 5 :=
      mul_lt_mul_of_pos_right h1 (pow_pos hk 5)
    have hring : (c ^ 6 * k) * k ^ 5 = 720 * ((c * k) ^ 6 / 720) := by ring
    linarith
  rw [Real.exp_neg]
  have hdiv : (100 * A * k ^ 5) / Real.exp (c * k) < 1 := (div_lt_one (Real.exp_pos _)).mpr hgt
  rw [div_eq_mul_inv] at hdiv
  linarith

/-- Elementary Markov inequality on `FinProb` for nonnegative functions. -/
private lemma finProb_markov {Ω : Type*} [Fintype Ω] (μ : FinProb Ω)
    (f : Ω → ℝ) (hf_nn : ∀ ω, 0 ≤ f ω) {a : ℝ} (ha : 0 < a) :
    μ.prob (fun ω => a ≤ f ω) ≤ μ.expect f / a := by
  classical
  rw [le_div_iff₀ ha]
  unfold FinProb.prob FinProb.expect
  rw [Finset.sum_mul, Finset.sum_filter]
  refine Finset.sum_le_sum fun ω _ => ?_
  split_ifs with h
  · exact mul_le_mul_of_nonneg_left h (μ.nonneg ω)
  · exact mul_nonneg (μ.nonneg ω) (hf_nn ω)

private lemma mem_filter_any_abs {α : Type*} {s : Finset α} {p : α → Prop} {d : DecidablePred p} {a : α} :
    a ∈ @Finset.filter α p d s ↔ a ∈ s ∧ p a := by
  let _ := d; exact Finset.mem_filter

end NibblePrefix

/-! ## Main Theorem: Lemma 4.2 (`lem_4_2_acyclic_absorber_proved`) -/

set_option maxHeartbeats 600000 in
/-- Package all universal constants and large-`k` thresholds for Lemma 4.2 as opaque existential witnesses. -/
private lemma abs_choose_constants (δ₁ C_abs : ℝ) (hδ : 0 < δ₁) (_hC : 0 ≤ C_abs) (hδ_le1 : δ₁ ≤ 1) :
    ∃ (p c_A η_abs B_log ε₀ C_cr ε_res c_deg c_abs1 c_abs2 c_abs3 S_cyc S_close : ℝ)
      (T₀ d_rem L k₀ : ℕ),
      p = δ₁ / 4 ∧ 0 < p ∧ p ≤ 1 / 4 ∧ p < 1 ∧
      c_A = (1 - p) * p ^ 2 * (δ₁ / 2) ∧ 0 < c_A ∧ c_A ≤ δ₁ ∧ c_A ≤ 1 ∧
      0 < η_abs ∧ η_abs ≤ δ₁ ∧ η_abs ≤ 1 / 1000 ∧
      B_log = Real.log (40 / η_abs) ∧ 1 ≤ B_log ∧
      0 < ε₀ ∧ ε₀ ≤ 1 / 120 ∧
      ε₀ * (750 * Real.exp (4 * B_log + 4)) ≤ η_abs ∧
      ε₀ * (400 * (B_log + 1)) ≤ η_abs ∧
      B_log ≤ ((T₀ + d_rem : ℕ) : ℝ) * ε₀ ∧
      ((T₀ + d_rem : ℕ) : ℝ) * ε₀ ≤ B_log + 1 ∧
      (T₀ : ℝ) * ε₀ ≤ 0.1 ∧
      70 * η_abs ≤ (T₀ : ℝ) * (0.08 * c_A * ε₀) ∧
      C_cr = 2 * (B_log + 1) * Real.exp (2 * B_log + 2) ∧ 0 < C_cr ∧
      0 < ε_res ∧ ε_res ≤ δ₁ / 20 ∧ 4 * ε_res * C_cr ≤ 0.01 * η_abs ∧
      1 ≤ L ∧ (∀ k : ℕ, ((k / L : ℕ) : ℝ) ≤ 0.25 * η_abs * (k : ℝ)) ∧
      c_deg = (ε₀ ^ 4 / 500) * Real.exp (-(2 * B_log + 2)) ∧ 0 < c_deg ∧
      c_abs1 = ε₀ ^ 3 * c_A ^ 2 / 64 ∧ 0 < c_abs1 ∧
      c_abs2 = c_A ^ 2 * ε₀ / 5000 ∧ 0 < c_abs2 ∧
      c_abs3 = c_A * ε₀ ^ 2 / 400 ∧ 0 < c_abs3 ∧
      S_cyc = ∑ ℓ ∈ Finset.Icc 2 L, (2 * C_cr) ^ ℓ ∧
      S_close = ∑ ℓ ∈ Finset.Icc 1 L, (2 * (2 * C_cr) ^ ℓ + 4 * (2 * C_cr) ^ (2 * ℓ)) ∧
      (∀ k : ℕ, k₀ ≤ k →
        (100 : ℝ) ≤ (k : ℝ) ∧
        20 * C_abs / δ₁ + 100 ≤ (k : ℝ) ∧
        24 * 2 / (ε_res ^ 2 / 8) ^ 3 < (k : ℝ) ∧
        24 * 1 / ((0.9 * c_A) ^ 2 / 396) ^ 3 < (k : ℝ) ∧
        100 * Real.exp (2 * B_log + 2) / ε₀ ≤ (k : ℝ) ∧
        72000 * (24 / ε₀ ^ 2) / (4 * c_deg) ^ 6 < (k : ℝ) ∧
        72000 * (400 * ((T₀ + d_rem : ℕ) : ℝ) + 1) / c_deg ^ 6 < (k : ℝ) ∧
        72000 * (600 * ((T₀ : ℝ) + 1)) / c_abs1 ^ 6 < (k : ℝ) ∧
        72000 * (600 * ((T₀ : ℝ) + 1)) / c_abs2 ^ 6 < (k : ℝ) ∧
        72000 * (600 * ((T₀ : ℝ) + 1)) / c_abs3 ^ 6 < (k : ℝ) ∧
        100 * C_cr / η_abs ≤ (k : ℝ) ∧
        400 * (S_cyc + 1) / η_abs < (k : ℝ) ∧
        400 * (L : ℝ) ^ 2 * (S_close + 1) / η_abs ^ 2 < (k : ℝ) ∧
        100 / η_abs ≤ (k : ℝ)) := by
  let p : ℝ := δ₁ / 4
  have hp_pos : 0 < p := by dsimp only [p]; positivity
  have hp_le : p ≤ 1 / 4 := by dsimp only [p]; linarith
  have hp_lt1 : p < 1 := by linarith
  let c_A : ℝ := (1 - p) * p ^ 2 * (δ₁ / 2)
  have hcA_pos : 0 < c_A := by dsimp only [c_A]; positivity
  have hcA_le_δ : c_A ≤ δ₁ := by
    have hp2 : p ^ 2 ≤ 1 := by nlinarith only [hp_pos, hp_le]
    have h1p : (1 - p) * p ^ 2 ≤ 1 := by nlinarith only [hp_pos, hp_le, hp2]
    dsimp only [c_A]; nlinarith only [hδ, h1p]
  have hcA_le1 : c_A ≤ 1 := le_trans hcA_le_δ hδ_le1
  let η_abs : ℝ := min (c_A / 10000) (1 / 1000)
  have hη_pos : 0 < η_abs := lt_min (by positivity) (by norm_num)
  have hη_le_cA : 70 * η_abs ≤ 0.007 * c_A := by
    have : η_abs ≤ c_A / 10000 := min_le_left _ _; linarith
  have hη_le_δ : η_abs ≤ δ₁ := by linarith only [min_le_left (c_A / 10000) (1 / 1000), hcA_le_δ, hδ]
  have hη_le_1e3 : η_abs ≤ 1 / 1000 := min_le_right _ _
  let B_log : ℝ := Real.log (40 / η_abs)
  have h40_ge : 40000 ≤ 40 / η_abs := by rw [le_div_iff₀ hη_pos]; linarith
  have hBlog_ge1 : 1 ≤ B_log := by
    have h1 : Real.exp 1 ≤ 40 / η_abs := by
      have he : Real.exp 1 ≤ 3 := by
        have := exp_le_one_add_add_sq (u := 1) (by norm_num); norm_num at this; linarith
      linarith
    have := Real.log_le_log (Real.exp_pos 1) h1
    rwa [Real.log_exp] at this
  let ε₀ : ℝ := min (1 / 120) (min (η_abs / (750 * Real.exp (4 * B_log + 4))) (η_abs / (400 * (B_log + 1))))
  have hε₀_pos : 0 < ε₀ := lt_min (by norm_num) (lt_min (by positivity) (by positivity))
  have hε₀_le : ε₀ ≤ 1 / 120 := min_le_left _ _
  have hε_exp : ε₀ * (750 * Real.exp (4 * B_log + 4)) ≤ η_abs :=
    (le_div_iff₀ (by positivity)).mp (le_trans (min_le_right _ _) (min_le_left _ _))
  have hε_Blog : ε₀ * (400 * (B_log + 1)) ≤ η_abs :=
    (le_div_iff₀ (by positivity)).mp (le_trans (min_le_right _ _) (min_le_right _ _))
  let T₀ : ℕ := Nat.floor (0.1 / ε₀)
  let T_raw : ℕ := Nat.ceil (B_log / ε₀)
  have hT₀_le_Traw : T₀ ≤ T_raw := by
    have h1 : (T₀ : ℝ) ≤ 0.1 / ε₀ := Nat.floor_le (by positivity)
    have h2 : B_log / ε₀ ≤ (T_raw : ℝ) := Nat.le_ceil _
    have h3 : 0.1 / ε₀ < B_log / ε₀ := div_lt_div_of_pos_right (by linarith) hε₀_pos
    exact_mod_cast (show (T₀ : ℝ) ≤ (T_raw : ℝ) by linarith)
  let d_rem : ℕ := T_raw - T₀
  have hT_eq : T₀ + d_rem = T_raw := Nat.add_sub_of_le hT₀_le_Traw
  have hT_ε_lo : B_log ≤ ((T₀ + d_rem : ℕ) : ℝ) * ε₀ := by
    rw [hT_eq]; exact (div_le_iff₀ hε₀_pos).mp (Nat.le_ceil _)
  have hT_ε_hi : ((T₀ + d_rem : ℕ) : ℝ) * ε₀ ≤ B_log + 1 := by
    rw [hT_eq]
    have h1 : (T_raw : ℝ) < B_log / ε₀ + 1 := Nat.ceil_lt_add_one (by positivity)
    have h2 := mul_lt_mul_of_pos_right h1 hε₀_pos
    have hring : (B_log / ε₀ + 1) * ε₀ = B_log + ε₀ := by field_simp [ne_of_gt hε₀_pos]
    linarith
  have hT₀_early : (T₀ : ℝ) * ε₀ ≤ 0.1 := (le_div_iff₀ hε₀_pos).mp (Nat.floor_le (by positivity))
  have hT₀_harv : 70 * η_abs ≤ (T₀ : ℝ) * (0.08 * c_A * ε₀) := by
    have h1 : 0.1 / ε₀ - 1 < (T₀ : ℝ) := by dsimp only [T₀]; linarith only [Nat.lt_floor_add_one (0.1 / ε₀)]
    have h2 : 0.0875 / ε₀ ≤ (T₀ : ℝ) := by
      have : 0.0125 / ε₀ ≥ 1 := by rw [ge_iff_le, le_div_iff₀ hε₀_pos]; linarith
      have : 0.0875 / ε₀ = 0.1 / ε₀ - 0.0125 / ε₀ := by ring
      linarith
    have h3 : 0.0875 ≤ (T₀ : ℝ) * ε₀ := (div_le_iff₀ hε₀_pos).mp h2
    have h4 : 0.007 * c_A ≤ (T₀ : ℝ) * (0.08 * c_A * ε₀) := by
      have := mul_le_mul_of_nonneg_right h3 (by positivity : 0 ≤ 0.08 * c_A)
      linarith [show 0.0875 * (0.08 * c_A) = 0.007 * c_A by ring,
        show (T₀ : ℝ) * ε₀ * (0.08 * c_A) = (T₀ : ℝ) * (0.08 * c_A * ε₀) by ring]
    linarith
  let C_cr : ℝ := 2 * (B_log + 1) * Real.exp (2 * B_log + 2)
  have hCcr_pos : 0 < C_cr := by dsimp only [C_cr]; positivity
  let ε_res : ℝ := min (δ₁ / 20) (η_abs / (400 * C_cr))
  have hεres_pos : 0 < ε_res := lt_min (by positivity) (by positivity)
  have hεres_le_δ : ε_res ≤ δ₁ / 20 := min_le_left _ _
  have hεres_Ccr : 4 * ε_res * C_cr ≤ 0.01 * η_abs := by
    have h2 := (le_div_iff₀ (by positivity : 0 < 400 * C_cr)).mp (min_le_right (δ₁ / 20) (η_abs / (400 * C_cr)))
    linarith
  let L : ℕ := Nat.ceil (4 / η_abs)
  have hL_ge1 : 1 ≤ L := by
    have : (1 : ℝ) ≤ 4 / η_abs := by rw [le_div_iff₀ hη_pos]; linarith
    exact_mod_cast le_trans this (Nat.le_ceil _)
  have hL_div : ∀ k : ℕ, ((k / L : ℕ) : ℝ) ≤ 0.25 * η_abs * (k : ℝ) := by
    intro k
    have hdiv_le : ((k / L : ℕ) : ℝ) * (L : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.div_mul_le_self k L
    have hL_ge : 4 / η_abs ≤ (L : ℝ) := Nat.le_ceil _
    have hmul : ((k / L : ℕ) : ℝ) * (4 / η_abs) ≤ (k : ℝ) := by
      have h1 := mul_le_mul_of_nonneg_left hL_ge (Nat.cast_nonneg (k / L)); linarith
    have h2 := mul_le_mul_of_nonneg_right hmul (le_of_lt hη_pos)
    have hring : ((k / L : ℕ) : ℝ) * (4 / η_abs) * η_abs = 4 * ((k / L : ℕ) : ℝ) := by field_simp [ne_of_gt hη_pos]
    linarith
  let c_deg : ℝ := (ε₀ ^ 4 / 500) * Real.exp (-(2 * B_log + 2))
  let c_abs1 : ℝ := ε₀ ^ 3 * c_A ^ 2 / 64
  let c_abs2 : ℝ := c_A ^ 2 * ε₀ / 5000
  let c_abs3 : ℝ := c_A * ε₀ ^ 2 / 400
  have hcdeg_pos : 0 < c_deg := by dsimp only [c_deg]; positivity
  have hcabs1_pos : 0 < c_abs1 := by dsimp only [c_abs1]; positivity
  have hcabs2_pos : 0 < c_abs2 := by dsimp only [c_abs2]; positivity
  have hcabs3_pos : 0 < c_abs3 := by dsimp only [c_abs3]; positivity
  let S_cyc : ℝ := ∑ ℓ ∈ Finset.Icc 2 L, (2 * C_cr) ^ ℓ
  let S_close : ℝ := ∑ ℓ ∈ Finset.Icc 1 L, (2 * (2 * C_cr) ^ ℓ + 4 * (2 * C_cr) ^ (2 * ℓ))
  let K_s1a : ℕ := Nat.ceil (20 * C_abs / δ₁ + 100) + 1
  let K_s1b : ℕ := Nat.ceil (24 * 2 / (ε_res ^ 2 / 8) ^ 3) + 1
  let K_s1c : ℕ := Nat.ceil (24 * 1 / ((0.9 * c_A) ^ 2 / 396) ^ 3) + 1
  let K_Dbig : ℕ := Nat.ceil (100 * Real.exp (2 * B_log + 2) / ε₀) + 100
  let K_med : ℕ := Nat.ceil (72000 * (24 / ε₀ ^ 2) / (4 * c_deg) ^ 6) + 100
  let K_stop : ℕ := Nat.ceil (72000 * (400 * ((T₀ + d_rem : ℕ) : ℝ) + 1) / c_deg ^ 6) + 100
  let K_abs1 : ℕ := Nat.ceil (72000 * (600 * ((T₀ : ℝ) + 1)) / c_abs1 ^ 6) + 100
  let K_abs2 : ℕ := Nat.ceil (72000 * (600 * ((T₀ : ℝ) + 1)) / c_abs2 ^ 6) + 100
  let K_abs3 : ℕ := Nat.ceil (72000 * (600 * ((T₀ : ℝ) + 1)) / c_abs3 ^ 6) + 100
  let K_dum : ℕ := Nat.ceil (100 * C_cr / η_abs) + 100
  let K_cyc : ℕ := Nat.ceil (400 * (S_cyc + 1) / η_abs) + 100
  let K_cl : ℕ := Nat.ceil (400 * (L : ℝ) ^ 2 * (S_close + 1) / η_abs ^ 2) + 100
  let K_step4 : ℕ := Nat.ceil (100 / η_abs) + 100
  let k₀ : ℕ := max (max (max K_s1a K_s1b) (max K_s1c K_Dbig))
    (max (max (max K_med K_stop) (max K_abs1 K_abs2))
      (max (max K_abs3 K_dum) (max (max K_cyc K_cl) K_step4)))
  refine ⟨p, c_A, η_abs, B_log, ε₀, C_cr, ε_res, c_deg, c_abs1, c_abs2, c_abs3, S_cyc, S_close,
    T₀, d_rem, L, k₀,
    rfl, hp_pos, hp_le, hp_lt1, rfl, hcA_pos, hcA_le_δ, hcA_le1,
    hη_pos, hη_le_δ, hη_le_1e3, rfl, hBlog_ge1, hε₀_pos, hε₀_le, hε_exp, hε_Blog,
    hT_ε_lo, hT_ε_hi, hT₀_early, hT₀_harv, rfl, hCcr_pos, hεres_pos, hεres_le_δ, hεres_Ccr,
    hL_ge1, hL_div, rfl, hcdeg_pos, rfl, hcabs1_pos, rfl, hcabs2_pos, rfl, hcabs3_pos, rfl, rfl, ?_⟩
  intro k hk_ge
  have hceil_lt : ∀ (x : ℝ) (c : ℕ), 1 ≤ c → Nat.ceil x + c ≤ k → x < (k : ℝ) := fun x c hc hle => by
    have h1 : ((Nat.ceil x + c : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast hle
    rw [Nat.cast_add] at h1
    have h2 : (1 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc
    linarith only [h1, h2, Nat.le_ceil x]
  have h100 : 100 ≤ k₀ := le_trans (by omega : 100 ≤ K_Dbig) (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_left _ _))
  have hK100 : (100 : ℝ) ≤ (k : ℝ) := by exact_mod_cast le_trans h100 hk_ge
  refine ⟨hK100,
    le_of_lt (hceil_lt _ 1 le_rfl (le_trans (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_left _ _)) hk_ge)),
    hceil_lt _ 1 le_rfl (le_trans (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_left _ _)) hk_ge),
    hceil_lt _ 1 le_rfl (le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_left _ _)) hk_ge),
    le_of_lt (hceil_lt _ 100 (by omega) (le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_left _ _)) hk_ge)),
    hceil_lt _ 100 (by omega) (le_trans (le_trans (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_left _ _)) (le_max_right _ _)) hk_ge),
    hceil_lt _ 100 (by omega) (le_trans (le_trans (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_left _ _)) (le_max_right _ _)) hk_ge),
    hceil_lt _ 100 (by omega) (le_trans (le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_left _ _)) (le_max_right _ _)) hk_ge),
    hceil_lt _ 100 (by omega) (le_trans (le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_left _ _)) (le_max_right _ _)) hk_ge),
    hceil_lt _ 100 (by omega) (le_trans (le_trans (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_right _ _)) (le_max_right _ _)) hk_ge),
    le_of_lt (hceil_lt _ 100 (by omega) (le_trans (le_trans (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_right _ _)) (le_max_right _ _)) hk_ge)),
    hceil_lt _ 100 (by omega) (le_trans (le_trans (le_trans (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_right _ _)) (le_max_right _ _)) (le_max_right _ _)) hk_ge),
    hceil_lt _ 100 (by omega) (le_trans (le_trans (le_trans (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_right _ _)) (le_max_right _ _)) (le_max_right _ _)) hk_ge),
    le_of_lt (hceil_lt _ 100 (by omega) (le_trans (le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _)) (le_max_right _ _)) hk_ge))⟩

set_option maxHeartbeats 1200000 in
/-- **Lemma 4.2 (`lem:absorber`):** Acyclic rainbow matching via Rödl nibble
and pure depth-`1` acyclic absorption. -/
theorem lem_4_2_acyclic_absorber_proved
    (hTal : Talagrand1995Hypothesis)
    (δ₁ C_abs : ℝ) (hδ : 0 < δ₁) (hC : 0 ≤ C_abs) :
    ∃ k₀ : ℕ, ∀ (k : ℕ) {B : Type} [Fintype B] [DecidableEq B]
      (mate : Fin k → B)
      (_hmate_inj : Function.Injective mate)
      (Hstar : Tripartite3Graph (Fin k) (Fin k) B)
      (D_star : ℕ),
      k₀ ≤ k →
      (1 + δ₁) * (k : ℝ) ≤ (D_star : ℝ) →
      D_star ≤ 2 * k →
      (∀ t ∈ Hstar.edges, t.2.2 ≠ mate t.1) →
      (∀ a : Fin k, Hstar.degA a = D_star) →
      (∀ c : Fin k, Hstar.degC c = D_star) →
      (∀ b : B, Hstar.degB b ≤ k) →
      Hstar.CodegLe 2 →
      (∀ (a₀ β : Fin k),
        let goodTriples := Hstar.edges.filter fun t =>
          t.1 ≠ a₀ ∧ t.2.1 ≠ β ∧
          ∃ y₁ y₂ : B,
            t.2.2 ≠ y₁ ∧ t.2.2 ≠ y₂ ∧ y₁ ≠ y₂ ∧
            (a₀, t.2.1, y₁) ∈ Hstar.edges ∧
            (t.1, β, y₂) ∈ Hstar.edges
        δ₁ * (k : ℝ) ^ 2 - C_abs * (k : ℝ) ≤ (goodTriples.card : ℝ)) →
      ∃ M'_A : Finset (Fin k × Fin k × B),
        Hstar.IsRainbowMatching M'_A ∧
        M'_A.card = k ∧
        Tripartite3Graph.IsAcyclicUnion mate M'_A := by
  classical
  -- Handle trivial vacuous case `1 < δ₁` (`(1 + δ₁) * k ≤ D_star ≤ 2 * k` impossible for `k ≥ 1`):
  by_cases hδ_le1 : δ₁ ≤ 1
  swap
  · refine ⟨1, fun k B _ _ mate _ Hstar D_star hk1 hD_lo hD_hi _ _ _ _ _ _ => ?_⟩
    exfalso
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
    have hDr : (D_star : ℝ) ≤ 2 * (k : ℝ) := by exact_mod_cast hD_hi
    nlinarith only [hk_pos, hD_lo, hDr, hδ_le1]
  rcases abs_choose_constants δ₁ C_abs hδ hC hδ_le1 with
    ⟨p, c_A, η_abs, B_log, ε₀, C_cr, ε_res, c_deg, c_abs1, c_abs2, c_abs3, S_cyc, S_close,
    T₀, d_rem, L, k₀,
    hp_eq, hp_pos, hp_le, hp_lt1, hcA_eq, hcA_pos, hcA_le_δ, hcA_le1,
    hη_pos, hη_le_δ, hη_le_1e3, hBlog_eq, hBlog_ge1, hε₀_pos, hε₀_le, hε_exp, hε_Blog,
    hT_ε_lo, hT_ε_hi, hT₀_early, hT₀_harv, hCcr_eq, hCcr_pos, hεres_pos, hεres_le_δ, hεres_Ccr,
    hL_ge1, hL_div, hcdeg_eq, hcdeg_pos, hcabs1_eq, hcabs1_pos, hcabs2_eq, hcabs2_pos, hcabs3_eq, hcabs3_pos,
    hScyc_eq, hSclose_eq, hk_all⟩
  let T : ℕ := T₀ + d_rem
  refine ⟨k₀, ?_⟩
  intro k B _ _ mate hmate_inj Hstar D_star hk_ge hD_lo hD_hi hno_mate hdegA hdegC hdegB hcodeg hgood
  rcases hk_all k hk_ge with ⟨hk100, hk_s1a, hk_s1b, hk_s1c, hk_D, hKmed, hKstop, hK1, hK2, hK3, hKdum, hKcyc, hKcl, hKstep4⟩
  have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith only [hk100]
  -- **STEP 1:** Reservoir partition `B₀, B₁` and fixed witnesses `wit`:
  obtain ⟨B₀, B₁, wit, hdisj01, hB1_act, hH1_degA, hH1_degC, hH1_abs⟩ :=
    exists_good_reservoir_B0 Hstar D_star δ₁ C_abs p c_A ε_res hδ hC hp_eq hp_lt1 hcA_eq
      hεres_pos hεres_le_δ hD_lo hD_hi hdegA hdegC hdegB hcodeg hgood hk_s1a hk_s1b hk_s1c
  let H₁ : Tripartite3Graph (Fin k) (Fin k) B := ⟨Hstar.edges.filter fun t => t.2.2 ∈ B₁⟩
  let D : ℕ := Nat.ceil ((1 - p + ε_res) * (D_star : ℝ))
  have hD_ge_k : (k : ℝ) ≤ (D : ℝ) := by
    have h1 : (1 - p + ε_res) * (D_star : ℝ) ≤ (D : ℝ) := Nat.le_ceil _
    have h2 : (1 : ℝ) ≤ (1 - p + ε_res) * (1 + δ₁) := by
      rw [hp_eq]; nlinarith only [hδ, hδ_le1, hεres_pos]
    have h3 : (k : ℝ) ≤ (1 - p + ε_res) * ((1 + δ₁) * (k : ℝ)) := by nlinarith only [h2, hk_pos]
    have h4 : (1 - p + ε_res) * ((1 + δ₁) * (k : ℝ)) ≤ (1 - p + ε_res) * (D_star : ℝ) :=
      mul_le_mul_of_nonneg_left hD_lo (by linarith only [hp_le, hεres_pos])
    linarith only [h1, h3, h4]
  have hD_le_2k : (D : ℝ) ≤ 2 * (k : ℝ) := by
    have h1 : (D : ℝ) < (1 - p + ε_res) * (D_star : ℝ) + 1 := Nat.ceil_lt_add_one (by positivity)
    have hDr : (D_star : ℝ) ≤ 2 * (k : ℝ) := by exact_mod_cast hD_hi
    have hfac : 1 - p + ε_res ≤ 1 - δ₁ / 5 := by rw [hp_eq]; linarith only [hεres_le_δ]
    have hk_big_δ : 100 / δ₁ ≤ (k : ℝ) :=
      le_trans (div_le_div_of_nonneg_left (by norm_num) hη_pos hη_le_δ) hKstep4
    have hδk : 100 ≤ (k : ℝ) * δ₁ := (div_le_iff₀ hδ).mp hk_big_δ
    have hDstar_nn : (0 : ℝ) ≤ (D_star : ℝ) := Nat.cast_nonneg _
    have hfac_nn : 0 ≤ 1 - δ₁ / 5 := by linarith only [hδ_le1]
    nlinarith only [h1, hDr, hfac, hδk, hDstar_nn, hfac_nn, hk_pos]
  have hD_ge2 : 2 ≤ D := by
    exact_mod_cast (show (2 : ℝ) ≤ (D : ℝ) by linarith only [hk100, hD_ge_k])
  -- Check Step 2 preconditions:
  have hH1_B1 : ∀ t ∈ H₁.edges, t.2.2 ∈ B₁ := fun t ht => (Finset.mem_filter.mp ht).2
  have hH1_degA_le : ∀ a : Fin k, H₁.degA a ≤ D := fun a => by
    exact_mod_cast le_trans (hH1_degA a).2 (Nat.le_ceil _)
  have hH1_degC_le : ∀ c : Fin k, H₁.degC c ≤ D := fun c => by
    exact_mod_cast le_trans (hH1_degC c).2 (Nat.le_ceil _)
  have hH1_degB_le : ∀ b ∈ B₁, H₁.degB b ≤ D := fun b _ => by
    have h1 : H₁.degB b ≤ Hstar.degB b := Finset.card_le_card fun t ht => by
      rcases Finset.mem_filter.mp ht with ⟨ht1, htb⟩
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp ht1).1, htb⟩
    have h2 : H₁.degB b ≤ k := le_trans h1 (hdegB b)
    exact_mod_cast le_trans (by exact_mod_cast h2 : (H₁.degB b : ℝ) ≤ (k : ℝ)) hD_ge_k
  have hH1_codeg : H₁.CodegLe 2 := by
    refine ⟨fun a c => le_trans (Finset.card_le_card fun t ht => ?_) (hcodeg.1 a c),
      fun a b => le_trans (Finset.card_le_card fun t ht => ?_) (hcodeg.2.1 a b),
      fun c b => le_trans (Finset.card_le_card fun t ht => ?_) (hcodeg.2.2 c b)⟩ <;>
    · rcases Finset.mem_filter.mp ht with ⟨ht1, h2⟩
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp ht1).1, h2⟩
  -- **STEP 2:** Exact `D`-regularization via 3-copy Latin-square gadget:
  obtain ⟨V_tilde, _, _, H_tilde, embA, embC, embB, hreg, hcodeg_t, hcard_Vt,
      hdisjAC, hdisjAB, hdisjCB, hcopy0_iff, hdummy_card⟩ :=
    regularize_3graph_latin B₁ H₁ D hD_ge2 hH1_B1 hH1_degA_le hH1_degC_le hH1_degB_le hH1_codeg
  -- Bound `B₁.card ≤ 2 * k²` and `|V_tilde| ≤ 100 * k⁴`:
  have hB1_card_le : B₁.card ≤ 2 * k ^ 2 := by
    have h1 : B₁.card ≤ ∑ b ∈ B₁, Hstar.degB b := by
      calc B₁.card = ∑ _b ∈ B₁, 1 := by simp
        _ ≤ ∑ b ∈ B₁, Hstar.degB b := Finset.sum_le_sum fun b hb => hB1_act b hb
    have h2 : ∑ b ∈ B₁, Hstar.degB b ≤ Hstar.edges.card := by
      have hdisj : ∀ b₁ ∈ B₁, ∀ b₂ ∈ B₁, b₁ ≠ b₂ →
          Disjoint (Hstar.edges.filter fun t => t.2.2 = b₁) (Hstar.edges.filter fun t => t.2.2 = b₂) := by
        intro b₁ _ b₂ _ hne; rw [Finset.disjoint_left]; intro t h1' h2'
        exact hne ((Finset.mem_filter.mp h1').2.symm.trans (Finset.mem_filter.mp h2').2)
      unfold Tripartite3Graph.degB
      rw [← Finset.card_biUnion hdisj]
      exact Finset.card_le_card (Finset.biUnion_subset.mpr fun _ _ => Finset.filter_subset _ _)
    have h3 : Hstar.edges.card = k * D_star := by
      have hpart : Hstar.edges = (Finset.univ : Finset (Fin k)).biUnion fun a => Hstar.edges.filter fun t => t.1 = a := by
        ext t; simp
      have hdisj : ∀ a₁ ∈ (Finset.univ : Finset (Fin k)), ∀ a₂ ∈ Finset.univ, a₁ ≠ a₂ →
          Disjoint (Hstar.edges.filter fun t => t.1 = a₁) (Hstar.edges.filter fun t => t.1 = a₂) := by
        intro a₁ _ a₂ _ hne; rw [Finset.disjoint_left]; intro t h1' h2'
        exact hne ((Finset.mem_filter.mp h1').2.symm.trans (Finset.mem_filter.mp h2').2)
      rw [hpart, Finset.card_biUnion hdisj]
      calc ∑ a : Fin k, (Hstar.edges.filter fun t => t.1 = a).card
          = ∑ _a : Fin k, D_star := Finset.sum_congr rfl fun a _ => hdegA a
        _ = k * D_star := by simp
    have h4 : k * D_star ≤ 2 * k ^ 2 := by
      calc k * D_star ≤ k * (2 * k) := Nat.mul_le_mul_left k hD_hi
        _ = 2 * k ^ 2 := by ring
    omega
  have hVt_le : (Fintype.card V_tilde : ℝ) ≤ 100 * (k : ℝ) ^ 4 := by
    have h1 : (Fintype.card V_tilde : ℝ) ≤ (3 + 6 * (D : ℝ) ^ 2) * (2 * (k : ℝ) + (B₁.card : ℝ)) := by
      exact_mod_cast hcard_Vt
    have hB1r : (B₁.card : ℝ) ≤ 2 * (k : ℝ) ^ 2 := by exact_mod_cast hB1_card_le
    have hD2 : (D : ℝ) ^ 2 ≤ 4 * (k : ℝ) ^ 2 := by nlinarith only [hD_ge_k, hD_le_2k, hk_pos]
    have hfa : 3 + 6 * (D : ℝ) ^ 2 ≤ 25 * (k : ℝ) ^ 2 := by nlinarith only [hD2, hk100]
    have hfb : 2 * (k : ℝ) + (B₁.card : ℝ) ≤ 4 * (k : ℝ) ^ 2 := by nlinarith only [hB1r, hk100]
    calc (Fintype.card V_tilde : ℝ)
        ≤ (3 + 6 * (D : ℝ) ^ 2) * (2 * (k : ℝ) + (B₁.card : ℝ)) := h1
      _ ≤ (25 * (k : ℝ) ^ 2) * (4 * (k : ℝ) ^ 2) := mul_le_mul hfa hfb (by positivity) (by positivity)
      _ = 100 * (k : ℝ) ^ 4 := by ring
  -- **STEP 3:** Set up the `T`-round Rödl nibble on `H_tilde`:
  let m : ℕ := H_tilde.edges.card
  let eEdge : Fin m ≃ {e : Finset V_tilde // e ∈ H_tilde.edges} :=
    (Fintype.equivFinOfCardEq (Fintype.card_coe H_tilde.edges)).symm
  let edgeOf (i : Fin m) : Finset V_tilde := (eEdge i).1
  have hedge_inj : Function.Injective edgeOf := fun i j h => eEdge.injective (Subtype.ext h)
  have hedge_surj : ∀ e ∈ H_tilde.edges, ∃ i : Fin m, edgeOf i = e := fun e he =>
    ⟨eEdge.symm ⟨e, he⟩, by simp [edgeOf]⟩
  -- Define `D_seq`, `γ_seq`, `p_seq`:
  let D_seq (r : ℕ) : ℝ := Real.exp (-2 * (r : ℝ) * ε₀) * (D : ℝ)
  let γ_seq : ℕ → ℝ := Nat.rec 0 (fun _ g => (1 + 4 * ε₀) * g + 6 * ε₀ ^ 2)
  let p_seq (r : ℕ) : ℝ := ε₀ / D_seq r
  have hD0 : D_seq 0 = (D : ℝ) := by simp [D_seq]
  have hD_rec : ∀ r, D_seq (r + 1) = Real.exp (-2 * ε₀) * D_seq r := fun r => by
    dsimp only [D_seq]; rw [← mul_assoc, ← Real.exp_add]; congr 2; push_cast; ring
  have hγ0 : γ_seq 0 = 0 := rfl
  have hγ_rec : ∀ r, γ_seq (r + 1) = (1 + 4 * ε₀) * γ_seq r + 6 * ε₀ ^ 2 := fun _ => rfl
  have hγ_closed : ∀ r, γ_seq r = (3 / 2) * ε₀ * ((1 + 4 * ε₀) ^ r - 1) := by
    intro r; induction r with
    | zero => simp [hγ0]
    | succ r ihr => rw [hγ_rec r, ihr, pow_succ]; ring
  have hγ_nn : ∀ r, 0 ≤ γ_seq r := by
    intro r; rw [hγ_closed r]
    have h1 : (1 : ℝ) ≤ (1 + 4 * ε₀) ^ r := one_le_pow₀ (by linarith only [hε₀_pos])
    nlinarith only [hε₀_pos, h1]
  have hγ_bound_all : ∀ r ≤ T, γ_seq r ≤ η_abs / 500 := by
    intro r hr
    rw [hγ_closed r]
    have h1 : (1 + 4 * ε₀) ^ r ≤ Real.exp (4 * (r : ℝ) * ε₀) := by
      have ha : 1 + 4 * ε₀ ≤ Real.exp (4 * ε₀) := by linarith only [Real.add_one_le_exp (4 * ε₀)]
      calc (1 + 4 * ε₀) ^ r ≤ (Real.exp (4 * ε₀)) ^ r := pow_le_pow_left₀ (by linarith only [hε₀_pos]) ha r
        _ = Real.exp ((r : ℝ) * (4 * ε₀)) := (Real.exp_nat_mul _ _).symm
        _ = Real.exp (4 * (r : ℝ) * ε₀) := by congr 1; ring
    have h2 : Real.exp (4 * (r : ℝ) * ε₀) ≤ Real.exp (4 * B_log + 4) := by
      apply Real.exp_le_exp.mpr
      have hrr : (r : ℝ) ≤ (T : ℝ) := by exact_mod_cast hr
      nlinarith only [hrr, hε₀_pos, hT_ε_hi]
    nlinarith only [h1, h2, hε_exp, hε₀_pos]
  have hγ_early : ∀ r < T₀, γ_seq r ≤ 0.74 * ε₀ := by
    intro r hr
    rw [hγ_closed r]
    have h1 : (1 + 4 * ε₀) ^ r ≤ Real.exp (4 * (r : ℝ) * ε₀) := by
      have ha : 1 + 4 * ε₀ ≤ Real.exp (4 * ε₀) := by linarith only [Real.add_one_le_exp (4 * ε₀)]
      calc (1 + 4 * ε₀) ^ r ≤ (Real.exp (4 * ε₀)) ^ r := pow_le_pow_left₀ (by linarith only [hε₀_pos]) ha r
        _ = Real.exp ((r : ℝ) * (4 * ε₀)) := (Real.exp_nat_mul _ _).symm
        _ = Real.exp (4 * (r : ℝ) * ε₀) := by congr 1; ring
    have h2 : 4 * (r : ℝ) * ε₀ ≤ 0.4 := by
      have hrr : (r : ℝ) ≤ (T₀ : ℝ) := by exact_mod_cast (le_of_lt hr)
      nlinarith only [hrr, hε₀_pos, hT₀_early]
    have h3 : Real.exp (0.4 : ℝ) - 1 ≤ 0.493 := by
      have hb := Real.exp_bound (x := (0.4 : ℝ)) (by norm_num) (by decide : 0 < 4)
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, zero_add] at hb
      norm_num at hb
      linarith only [(abs_le.mp hb).2]
    have h4 : (1 + 4 * ε₀) ^ r - 1 ≤ 0.493 := by linarith only [h1, h3, Real.exp_le_exp.mpr h2]
    nlinarith only [h4, hε₀_pos]
  have hD_T_lo : Real.exp (-(2 * B_log + 2)) * (k : ℝ) ≤ D_seq T := by
    dsimp only [D_seq]
    have h1 : Real.exp (-(2 * B_log + 2)) ≤ Real.exp (-2 * (T : ℝ) * ε₀) :=
      Real.exp_le_exp.mpr (by linarith)
    exact mul_le_mul h1 hD_ge_k (by positivity) (le_of_lt (Real.exp_pos _))
  have hD_big_T : 100 / ε₀ ≤ D_seq T := by
    have hmul := mul_le_mul_of_nonneg_left hk_D (le_of_lt (Real.exp_pos (-(2 * B_log + 2))))
    have hring : Real.exp (-(2 * B_log + 2)) * (100 * Real.exp (2 * B_log + 2) / ε₀) = 100 / ε₀ := by
      rw [Real.exp_neg]; field_simp [ne_of_gt (Real.exp_pos (2 * B_log + 2)), ne_of_gt hε₀_pos]
    linarith only [hD_T_lo, hmul, hring]
  have hD_pos : ∀ r, 0 < D_seq r := fun r => mul_pos (Real.exp_pos _) (by linarith)
  have hp0 : ∀ r, 0 ≤ p_seq r := fun r => div_nonneg (le_of_lt hε₀_pos) (le_of_lt (hD_pos r))
  -- Note: for `r > T`, we only ever run `T` rounds, so define `p_use r := if r < T then p_seq r else 0`!
  let p_use (r : ℕ) : ℝ := if r < T then p_seq r else 0
  have hpu0 : ∀ r, 0 ≤ p_use r := fun r => by dsimp only [p_use]; split_ifs; exact hp0 r; exact le_rfl
  have hpu1 : ∀ r, p_use r ≤ 1 := by
    intro r; dsimp only [p_use]; split_ifs with hr
    · dsimp only [p_seq]; rw [div_le_one (hD_pos r)]
      have hDT_le : D_seq T ≤ D_seq r := by
        dsimp only [D_seq]
        apply mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr _) (by linarith)
        have hrr : (r : ℝ) ≤ (T : ℝ) := by exact_mod_cast (le_of_lt hr)
        nlinarith only [hrr, hε₀_pos]
      have : ε₀ < 100 / ε₀ := by rw [lt_div_iff₀ hε₀_pos]; nlinarith only [hε₀_pos, hε₀_le]
      linarith only [hDT_le, hD_big_T, this]
    · norm_num
  -- Now `p_use r = ε₀ / D_seq r` for all `r < T` and `0 ≤ p_use r ≤ 1` for ALL `r : ℕ`!
  have hpu_def : ∀ r < T, p_use r = ε₀ / D_seq r := fun r hr => by simp [p_use, p_seq, hr]
  let μT := nibbleDist m p_use hpu0 hpu1 T
  let stOf (ω : NibbleSpace m T) : NibbleState V_tilde := nibbleState H_tilde edgeOf D_seq γ_seq T ω
  -- Copy-`0` embedding of a triple `t ∈ H₁.edges` into `H_tilde.edges`:
  let embT (t : Fin k × Fin k × B) (ht : t.2.2 ∈ B₁) : Finset V_tilde :=
    {embA t.1, embC t.2.1, embB ⟨t.2.2, ht⟩}
  have hembT_inj : ∀ t₁ ht₁ t₂ ht₂, embT t₁ ht₁ = embT t₂ ht₂ → t₁ = t₂ := by
    intro t₁ ht₁ t₂ ht₂ heq
    have hm1 : embA t₁.1 ∈ embT t₂ ht₂ := heq ▸ Finset.mem_insert_self _ _
    have hm2 : embC t₁.2.1 ∈ embT t₂ ht₂ := heq ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
    have hm3 : embB ⟨t₁.2.2, ht₁⟩ ∈ embT t₂ ht₂ := heq ▸ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    simp only [embT, Finset.mem_insert, Finset.mem_singleton] at hm1 hm2 hm3
    have ha : t₁.1 = t₂.1 := by
      rcases hm1 with h | h | h
      · exact embA.injective h
      · exact absurd h (hdisjAC _ _)
      · exact absurd h (hdisjAB _ _)
    have hc : t₁.2.1 = t₂.2.1 := by
      rcases hm2 with h | h | h
      · exact absurd h.symm (hdisjAC _ _)
      · exact embC.injective h
      · exact absurd h (hdisjCB _ _)
    have hb : t₁.2.2 = t₂.2.2 := by
      rcases hm3 with h | h | h
      · exact absurd h.symm (hdisjAB _ _)
      · exact absurd h.symm (hdisjCB _ _)
      · exact congrArg Subtype.val (embB.injective h)
    exact Prod.ext ha (Prod.ext hc hb)
  -- Extract Copy-`0` rainbow matching `M_raw ω ⊆ H₁.edges ⊆ Hstar.edges`:
  let M_raw (ω : NibbleSpace m T) : Finset (Fin k × Fin k × B) :=
    H₁.edges.filter fun t => ∃ ht : t.2.2 ∈ B₁, embT t ht ∈ (stOf ω).M_acc
  have hMraw_B1 : ∀ ω, ∀ t ∈ M_raw ω, t.2.2 ∈ B₁ := fun ω t ht => hH1_B1 t (Finset.mem_filter.mp ht).1
  have hMraw_noB0 : ∀ ω, ∀ t ∈ M_raw ω, t.2.2 ∉ B₀ := fun ω t ht hb0 =>
    Finset.disjoint_left.mp hdisj01 hb0 (hMraw_B1 ω t ht)
  have hMraw_rb : ∀ ω, Hstar.IsRainbowMatching (M_raw ω) := by
    intro ω
    have hinv := nibbleState_inv H_tilde edgeOf D_seq γ_seq T ω
    refine ⟨fun t ht => (Finset.mem_filter.mp (Finset.mem_filter.mp ht).1).1, fun t₁ h1 t₂ h2 hne => ?_⟩
    rcases (Finset.mem_filter.mp h1).2 with ⟨ht1, hm1⟩
    rcases (Finset.mem_filter.mp h2).2 with ⟨ht2, hm2⟩
    have hne_e : embT t₁ ht1 ≠ embT t₂ ht2 := fun h => hne (hembT_inj t₁ ht1 t₂ ht2 h)
    have hdisj := hinv.M_match _ hm1 _ hm2 hne_e
    refine ⟨fun ha => Finset.disjoint_left.mp hdisj (Finset.mem_insert_self _ _) (ha ▸ Finset.mem_insert_self _ _),
      fun hc => Finset.disjoint_left.mp hdisj
        (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
        (hc ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)),
      fun hb => ?_⟩
    have hsub_eq : (⟨t₁.2.2, ht1⟩ : {b : B // b ∈ B₁}) = ⟨t₂.2.2, ht2⟩ := Subtype.ext hb
    exact Finset.disjoint_left.mp hdisj
      (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
      (hsub_eq ▸ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
  -- Sum of round probabilities `∑ r ∈ range T, p_use r ≤ C_cr / k`:
  have hsum_p_le : ∑ r ∈ Finset.range T, p_use r ≤ C_cr / (k : ℝ) := by
    have hpt : ∀ r ∈ Finset.range T, p_use r ≤ ε₀ * Real.exp (2 * B_log + 2) / (k : ℝ) := by
      intro r hr
      have hrT : r < T := Finset.mem_range.mp hr
      rw [hpu_def r hrT]
      have hDr : Real.exp (-(2 * B_log + 2)) * (k : ℝ) ≤ D_seq r := by
        refine le_trans hD_T_lo ?_
        dsimp only [D_seq]
        apply mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr _) (by linarith)
        have hrr : (r : ℝ) ≤ (T : ℝ) := by exact_mod_cast (le_of_lt hrT)
        nlinarith only [hrr, hε₀_pos]
      have hdiv := div_le_div_of_nonneg_left (le_of_lt hε₀_pos) (by positivity) hDr
      have hring : ε₀ / (Real.exp (-(2 * B_log + 2)) * (k : ℝ)) = ε₀ * Real.exp (2 * B_log + 2) / (k : ℝ) := by
        rw [Real.exp_neg]; field_simp [ne_of_gt (Real.exp_pos (2 * B_log + 2)), ne_of_gt hk_pos]
      linarith
    calc ∑ r ∈ Finset.range T, p_use r
        ≤ ∑ _r ∈ Finset.range T, (ε₀ * Real.exp (2 * B_log + 2) / (k : ℝ)) := Finset.sum_le_sum hpt
      _ = ((T : ℝ) * ε₀) * Real.exp (2 * B_log + 2) / (k : ℝ) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
      _ ≤ (B_log + 1) * Real.exp (2 * B_log + 2) / (k : ℝ) := by
          apply div_le_div_of_nonneg_right _ (le_of_lt hk_pos)
          exact mul_le_mul_of_nonneg_right hT_ε_hi (le_of_lt (Real.exp_pos _))
      _ ≤ C_cr / (k : ℝ) := by
          apply div_le_div_of_nonneg_right _ (le_of_lt hk_pos)
          rw [hCcr_eq]; nlinarith only [hBlog_ge1, Real.exp_pos (2 * B_log + 2)]
  -- Chain-rule bound lifted to `M_raw` (`P(F ⊆ M_raw) ≤ (C_cr / k)^F.card`):
  have hCR_Mraw : ∀ F : Finset (Fin k × Fin k × B), F ⊆ Hstar.edges →
      μT.prob (fun ω => F ⊆ M_raw ω) ≤ (C_cr / (k : ℝ)) ^ F.card := by
    intro F _
    by_cases hFB1 : ∀ t ∈ F, t ∈ H₁.edges
    · let F_tilde : Finset (Finset V_tilde) := F.attach.image fun t => embT t.1 (hH1_B1 t.1 (hFB1 t.1 t.2))
      have hFt_sub : F_tilde ⊆ H_tilde.edges := by
        intro e he
        rcases Finset.mem_image.mp he with ⟨⟨t, htF⟩, _, rfl⟩
        exact (hcopy0_iff t.1 t.2.1 ⟨t.2.2, hH1_B1 t (hFB1 t htF)⟩).mpr (hFB1 t htF)
      have hFt_card : F_tilde.card = F.card := by
        rw [Finset.card_image_of_injective]
        · exact Finset.card_attach
        · intro a b hab; exact Subtype.ext (hembT_inj _ _ _ _ hab)
      have hmono : μT.prob (fun ω => F ⊆ M_raw ω) ≤ μT.prob (fun ω => F_tilde ⊆ (stOf ω).M_acc) := by
        refine μT.prob_mono fun ω hF e he => ?_
        rcases Finset.mem_image.mp he with ⟨⟨t, htF⟩, _, rfl⟩
        rcases (Finset.mem_filter.mp (hF htF)).2 with ⟨_, hmem⟩
        exact hmem
      have hcr := nibble_chain_rule H_tilde edgeOf hedge_inj hedge_surj D_seq γ_seq p_use hpu0 hpu1 T F_tilde hFt_sub
      rw [hFt_card] at hcr
      exact le_trans hmono (le_trans hcr (pow_le_pow_left₀
        (Finset.sum_nonneg fun r _ => hpu0 r) hsum_p_le F.card))
    · push Not at hFB1
      rcases hFB1 with ⟨t₀, ht₀F, hnt₀⟩
      have h0 : μT.prob (fun ω => F ⊆ M_raw ω) = 0 := by
        unfold FinProb.prob; rw [Finset.sum_filter]
        refine Finset.sum_eq_zero fun ω _ => ?_
        split_ifs with hsub
        · exact absurd (Finset.mem_filter.mp (hsub ht₀F)).1 hnt₀
        · rfl
      rw [h0]; positivity
  -- **EVENT 1 (`E_stop`):** `P(stopped = true ∨ ¬ degGood) < 0.01`:
  let E_stop (ω : NibbleSpace m T) : Prop :=
    (stOf ω).stopped = true ∨ ¬ (stOf ω).degGood (D_seq T) (γ_seq T)
  have hP_stop : μT.prob E_stop < (1 : ℝ) / 100 := by
    have hmed_ok : ∀ r < T, ∀ Z_max : ℕ, (Z_max : ℝ) ≤ 2 * D_seq r + 1 →
        let D_next := D_seq (r + 1)
        let t_tal := 2 * ε₀ ^ 2 * D_next
        4 * (Z_max : ℝ) * Real.exp (-(t_tal ^ 2) / (4 * 6 ^ 2 * (1 : ℝ) * ((Z_max : ℝ) + t_tal))) ≤ t_tal / 2 := by
      intro r hr Z_max hZ D_next t_tal
      have hDr_le : D_seq r ≤ 2 * (k : ℝ) := by
        dsimp only [D_seq]
        have h1 : Real.exp (-2 * (r : ℝ) * ε₀) ≤ 1 :=
          Real.exp_le_one_iff.mpr (by nlinarith only [(Nat.cast_nonneg r : (0 : ℝ) ≤ (r : ℝ)), hε₀_pos])
        have h2 : 0 ≤ (D : ℝ) := Nat.cast_nonneg D
        nlinarith only [h1, h2, hD_le_2k]
      have hDnext_ge : Real.exp (-(2 * B_log + 2)) * (k : ℝ) ≤ D_next := by
        refine le_trans hD_T_lo ?_
        dsimp only [D_next, D_seq]
        apply mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr _) (Nat.cast_nonneg D)
        have hrr : ((r + 1 : ℕ) : ℝ) ≤ (T : ℝ) := by exact_mod_cast (by omega : r + 1 ≤ T)
        nlinarith only [hrr, hε₀_pos]
      have hDnext_ge_Dr : 0.9 * D_seq r ≤ D_next := by
        dsimp only [D_next]; rw [hD_rec r]
        have h1 : 1 - 2 * ε₀ ≤ Real.exp (-2 * ε₀) := by linarith only [Real.add_one_le_exp (-2 * ε₀)]
        nlinarith only [h1, hε₀_le, hD_pos r]
      have hDnext_pos : 0 < D_next := hD_pos (r + 1)
      have hZt : (Z_max : ℝ) + t_tal ≤ 3 * D_next := by
        dsimp only [t_tal]
        have hDr_ge100 : 100 ≤ D_seq r := by
          have h1 : D_seq T ≤ D_seq r := by
            dsimp only [D_seq]
            apply mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr _) (Nat.cast_nonneg D)
            have hrr : (r : ℝ) ≤ (T : ℝ) := by exact_mod_cast (le_of_lt hr)
            nlinarith only [hrr, hε₀_pos]
          have h2 : 100 ≤ 100 / ε₀ := by rw [le_div_iff₀ hε₀_pos]; nlinarith only [hε₀_pos, hε₀_le]
          linarith only [h1, h2, hD_big_T]
        have h2ε : 2 * ε₀ ^ 2 ≤ 1 / 100 := by nlinarith only [hε₀_pos, hε₀_le]
        nlinarith only [hZ, hDnext_ge_Dr, hDr_ge100, h2ε, hDnext_pos]
      have hexp_le : -(t_tal ^ 2) / (4 * (6 : ℝ) ^ 2 * (1 : ℝ) * ((Z_max : ℝ) + t_tal)) ≤ -(4 * c_deg * (k : ℝ)) := by
        have hden_pos : 0 < 4 * (6 : ℝ) ^ 2 * (1 : ℝ) * ((Z_max : ℝ) + t_tal) := by
          have : (0 : ℝ) ≤ (Z_max : ℝ) := Nat.cast_nonneg _; positivity
        have h1 : 4 * c_deg * (k : ℝ) ≤ t_tal ^ 2 / (4 * (6 : ℝ) ^ 2 * (1 : ℝ) * ((Z_max : ℝ) + t_tal)) := by
          rw [le_div_iff₀ hden_pos]
          have hden_le : 4 * (6 : ℝ) ^ 2 * (1 : ℝ) * ((Z_max : ℝ) + t_tal) ≤ 500 * D_next := by
            linarith only [hZt, hDnext_pos]
          have hmul := mul_le_mul_of_nonneg_left hden_le (by positivity : 0 ≤ 4 * c_deg * (k : ℝ))
          have h4ck : 4 * c_deg * (k : ℝ) * (500 * D_next) ≤ t_tal ^ 2 := by
            have hck : 4 * c_deg * (k : ℝ) * 500 = 4 * ε₀ ^ 4 * (Real.exp (-(2 * B_log + 2)) * (k : ℝ)) := by
              rw [hcdeg_eq]; ring
            have hle := mul_le_mul_of_nonneg_left hDnext_ge (by positivity : 0 ≤ 4 * ε₀ ^ 4)
            have hle2 := mul_le_mul_of_nonneg_right hle (le_of_lt hDnext_pos)
            calc 4 * c_deg * (k : ℝ) * (500 * D_next)
                = (4 * ε₀ ^ 4 * (Real.exp (-(2 * B_log + 2)) * (k : ℝ))) * D_next := by rw [← hck]; ring
              _ ≤ (4 * ε₀ ^ 4 * D_next) * D_next := hle2
              _ = t_tal ^ 2 := by dsimp only [t_tal]; ring
          linarith only [hmul, h4ck]
        linarith only [h1, neg_div (4 * (6 : ℝ) ^ 2 * (1 : ℝ) * ((Z_max : ℝ) + t_tal)) (t_tal ^ 2)]
      have hZ_le6k : (Z_max : ℝ) ≤ 6 * (k : ℝ) := by
        linarith only [hZ, hDr_le, hk100]
      have htail := exp_k5_tail_lt (A := 24 / ε₀ ^ 2) (c := 4 * c_deg) (k := (k : ℝ)) (by positivity) (by positivity) hk_pos hKmed
      have hk1 : (1 : ℝ) ≤ (k : ℝ) := by linarith only [hk100]
      have hk5 : (k : ℝ) ≤ (k : ℝ) ^ 5 := by
        calc (k : ℝ) = (k : ℝ) ^ 1 := (pow_one _).symm
          _ ≤ (k : ℝ) ^ 5 := pow_le_pow_right₀ hk1 (by omega)
      have h1 : 4 * (Z_max : ℝ) * Real.exp (-(t_tal ^ 2) / (4 * 6 ^ 2 * (1 : ℝ) * ((Z_max : ℝ) + t_tal))) ≤
          24 * (k : ℝ) * Real.exp (-(4 * c_deg * (k : ℝ))) := by
        have he := Real.exp_le_exp.mpr hexp_le
        have hZnn : (0 : ℝ) ≤ (Z_max : ℝ) := Nat.cast_nonneg _
        exact mul_le_mul (by linarith only [hZ_le6k]) he (le_of_lt (Real.exp_pos _)) (by positivity)
      have h2 : 24 * (k : ℝ) * Real.exp (-(4 * c_deg * (k : ℝ))) ≤
          ((24 / ε₀ ^ 2) * (k : ℝ) ^ 5 * Real.exp (-(4 * c_deg * (k : ℝ)))) * (ε₀ ^ 2) := by
        have hmul := mul_le_mul_of_nonneg_right hk5 (le_of_lt (Real.exp_pos (-(4 * c_deg * (k : ℝ)))))
        have hring : ((24 / ε₀ ^ 2) * (k : ℝ) ^ 5 * Real.exp (-(4 * c_deg * (k : ℝ)))) * ε₀ ^ 2 =
            24 * (k : ℝ) ^ 5 * Real.exp (-(4 * c_deg * (k : ℝ))) := by field_simp [ne_of_gt hε₀_pos]
        linarith only [hmul, hring]
      have hDnext_ge1 : 1 ≤ D_next := by
        have h1' : 100 / ε₀ ≤ D_next := le_trans hD_big_T (by
          dsimp only [D_next, D_seq]
          apply mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr _) (Nat.cast_nonneg D)
          have hrr : ((r + 1 : ℕ) : ℝ) ≤ (T : ℝ) := by exact_mod_cast (by omega : r + 1 ≤ T)
          nlinarith only [hrr, hε₀_pos])
        have h2' : 100 ≤ 100 / ε₀ := by rw [le_div_iff₀ hε₀_pos]; nlinarith only [hε₀_pos, hε₀_le]
        linarith only [h1', h2']
      have h3 : ((24 / ε₀ ^ 2) * (k : ℝ) ^ 5 * Real.exp (-(4 * c_deg * (k : ℝ)))) * ε₀ ^ 2 ≤ ε₀ ^ 2 * D_next := by
        have hle1 : (24 / ε₀ ^ 2) * (k : ℝ) ^ 5 * Real.exp (-(4 * c_deg * (k : ℝ))) ≤ 1 := by linarith only [htail]
        nlinarith only [hle1, hDnext_ge1, sq_nonneg ε₀]
      dsimp only [t_tal]; linarith only [h1, h2, h3]
    have hst := nibble_stop_prob hTal H_tilde hcodeg_t D hreg edgeOf hedge_inj hedge_surj
      T ε₀ hε₀_pos hε₀_le D_seq γ_seq p_use hpu0 hpu1 hD0 hD_rec hγ0 hγ_rec hpu_def
      (fun r _ => hγ_nn r) (fun r hr => le_trans (hγ_bound_all r hr) (by linarith)) hD_big_T hmed_ok T le_rfl
    have hexp_le : -((ε₀ ^ 4 / 500) * D_seq T) ≤ -(c_deg * (k : ℝ)) := by
      have hmul := mul_le_mul_of_nonneg_left hD_T_lo (by positivity : 0 ≤ ε₀ ^ 4 / 500)
      have hring : (ε₀ ^ 4 / 500) * (Real.exp (-(2 * B_log + 2)) * (k : ℝ)) = c_deg * (k : ℝ) := by
        rw [hcdeg_eq]; ring
      linarith only [hmul, hring]
    have htail := exp_k5_tail_lt (A := 400 * (T : ℝ) + 1) (c := c_deg) (k := (k : ℝ)) (by positivity) hcdeg_pos hk_pos hKstop
    have hk45 : (k : ℝ) ^ 4 ≤ (k : ℝ) ^ 5 :=
      pow_le_pow_right₀ (by linarith only [hk100]) (by omega)
    calc μT.prob E_stop
        ≤ (T : ℝ) * ((Fintype.card V_tilde : ℝ) * (4 * Real.exp (-((ε₀ ^ 4 / 500) * D_seq T)))) := hst
      _ ≤ (T : ℝ) * ((100 * (k : ℝ) ^ 4) * (4 * Real.exp (-(c_deg * (k : ℝ))))) := by
          apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
          exact mul_le_mul hVt_le (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_le) (by norm_num))
            (by positivity) (by positivity)
      _ ≤ (400 * (T : ℝ) + 1) * (k : ℝ) ^ 5 * Real.exp (-(c_deg * (k : ℝ))) := by
          have h1 : (T : ℝ) * ((100 * (k : ℝ) ^ 4) * 4) ≤ (400 * (T : ℝ) + 1) * (k : ℝ) ^ 5 := by
            have hTnn : (0 : ℝ) ≤ (T : ℝ) := Nat.cast_nonneg T
            have hk5nn : (0 : ℝ) ≤ (k : ℝ) ^ 5 := pow_nonneg (le_of_lt hk_pos) 5
            nlinarith only [hk45, hTnn, hk5nn]
          have h2 := mul_le_mul_of_nonneg_right h1 (le_of_lt (Real.exp_pos (-(c_deg * (k : ℝ)))))
          linarith [show (T : ℝ) * ((100 * (k : ℝ) ^ 4) * (4 * Real.exp (-(c_deg * (k : ℝ))))) =
            ((T : ℝ) * ((100 * (k : ℝ) ^ 4) * 4)) * Real.exp (-(c_deg * (k : ℝ))) by ring]
      _ < (1 : ℝ) / 100 := htail
  -- **EVENT 2 (`E_uncov`):** `P(|A \ V(M_raw)| ≥ 0.5 * η_abs * k ∧ stopped = false) ≤ 0.20`:
  let uncovCount (ω : NibbleSpace m T) : ℝ :=
    if (stOf ω).stopped = false then
      ((Finset.univ.filter fun a : Fin k => ∀ t ∈ M_raw ω, t.1 ≠ a).card : ℝ)
    else 0
  let E_uncov (ω : NibbleSpace m T) : Prop := 0.5 * η_abs * (k : ℝ) ≤ uncovCount ω
  have hP_uncov : μT.prob E_uncov ≤ (1 : ℝ) / 5 := by
    -- Pointwise bound: if `stopped = false` and `a` is uncovered by `M_raw ω`, then either
    -- `embA a ∈ V_rem`, or `embA a` is wasted, or `embA a` is covered by a dummy edge in `(stOf ω).M_acc`!
    let DummyAt (a : Fin k) : Finset (Finset V_tilde) :=
      H_tilde.edges.filter fun e => embA a ∈ e ∧ ¬ ∃ (c : Fin k) (b : {b : B // b ∈ B₁}), e = {embA a, embC c, embB b}
    have hpt : ∀ ω, uncovCount ω ≤
        (∑ a : Fin k, if embA a ∈ (stOf ω).V_rem ∧ (stOf ω).stopped = false then (1 : ℝ) else 0) +
        (∑ a : Fin k, if embA a ∉ (stOf ω).V_rem ∧ (∀ e ∈ (stOf ω).M_acc, embA a ∉ e) ∧ (stOf ω).stopped = false
          then (1 : ℝ) else 0) +
        (∑ a : Fin k, ∑ e ∈ DummyAt a, if e ∈ (stOf ω).M_acc then (1 : ℝ) else 0) := by
      intro ω
      dsimp only [uncovCount]
      split_ifs with hns
      · rw [Finset.card_filter, Nat.cast_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun a _ => ?_
        have hite : (Nat.cast (if ∀ t ∈ M_raw ω, t.1 ≠ a then (1 : ℕ) else 0) : ℝ) =
            if ∀ t ∈ M_raw ω, t.1 ≠ a then (1 : ℝ) else 0 := by split_ifs <;> simp
        rw [hite]
        by_cases hunc : ∀ t ∈ M_raw ω, t.1 ≠ a
        · rw [ite_eq_left_iff.mpr fun h => absurd hunc h]
          by_cases hv : embA a ∈ (stOf ω).V_rem
          · have h1 : (if embA a ∈ (stOf ω).V_rem ∧ (stOf ω).stopped = false then (1 : ℝ) else 0) = 1 :=
              ite_eq_left_iff.mpr fun h => absurd ⟨hv, hns⟩ h
            have h2 : 0 ≤ (if embA a ∉ (stOf ω).V_rem ∧ (∀ e ∈ (stOf ω).M_acc, embA a ∉ e) ∧ (stOf ω).stopped = false
                then (1 : ℝ) else 0) := by split_ifs <;> norm_num
            have h3 : 0 ≤ ∑ e ∈ DummyAt a, if e ∈ (stOf ω).M_acc then (1 : ℝ) else 0 :=
              Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
            linarith only [h1, h2, h3]
          · by_cases hM : ∀ e ∈ (stOf ω).M_acc, embA a ∉ e
            · have h1 : 0 ≤ (if embA a ∈ (stOf ω).V_rem ∧ (stOf ω).stopped = false then (1 : ℝ) else 0) := by
                split_ifs <;> norm_num
              have h2 : (if embA a ∉ (stOf ω).V_rem ∧ (∀ e ∈ (stOf ω).M_acc, embA a ∉ e) ∧ (stOf ω).stopped = false
                  then (1 : ℝ) else 0) = 1 := ite_eq_left_iff.mpr fun h => absurd ⟨hv, hM, hns⟩ h
              have h3 : 0 ≤ ∑ e ∈ DummyAt a, if e ∈ (stOf ω).M_acc then (1 : ℝ) else 0 :=
                Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
              linarith only [h1, h2, h3]
            · push Not at hM; rcases hM with ⟨e, heM, hae⟩
              have heH : e ∈ H_tilde.edges := (nibbleState_inv H_tilde edgeOf D_seq γ_seq T ω).M_sub heM
              have heDum : e ∈ DummyAt a := by
                refine Finset.mem_filter.mpr ⟨heH, hae, ?_⟩
                rintro ⟨c, ⟨b, hb⟩, rfl⟩
                have ht1 : (a, c, b) ∈ H₁.edges := (hcopy0_iff a c ⟨b, hb⟩).mp heH
                exact hunc (a, c, b) (Finset.mem_filter.mpr ⟨ht1, hb, heM⟩) rfl
              have h3 : 1 ≤ ∑ e' ∈ DummyAt a, if e' ∈ (stOf ω).M_acc then (1 : ℝ) else 0 := by
                have hle := Finset.single_le_sum (f := fun e' => if e' ∈ (stOf ω).M_acc then (1 : ℝ) else 0)
                  (fun _ _ => by split_ifs <;> norm_num) heDum
                simpa [heM] using hle
              have h1 : 0 ≤ (if embA a ∈ (stOf ω).V_rem ∧ (stOf ω).stopped = false then (1 : ℝ) else 0) := by
                split_ifs <;> norm_num
              have h2 : 0 ≤ (if embA a ∉ (stOf ω).V_rem ∧ (∀ e ∈ (stOf ω).M_acc, embA a ∉ e) ∧ (stOf ω).stopped = false
                  then (1 : ℝ) else 0) := by split_ifs <;> norm_num
              linarith only [h1, h2, h3]
        · rw [ite_eq_right_iff.mpr fun h => absurd h hunc]
          have h1 : 0 ≤ (if embA a ∈ (stOf ω).V_rem ∧ (stOf ω).stopped = false then (1 : ℝ) else 0) := by
            split_ifs <;> norm_num
          have h2 : 0 ≤ (if embA a ∉ (stOf ω).V_rem ∧ (∀ e ∈ (stOf ω).M_acc, embA a ∉ e) ∧ (stOf ω).stopped = false
              then (1 : ℝ) else 0) := by split_ifs <;> norm_num
          have h3 : 0 ≤ ∑ e ∈ DummyAt a, if e ∈ (stOf ω).M_acc then (1 : ℝ) else 0 :=
            Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
          linarith only [h1, h2, h3]
      · apply add_nonneg (add_nonneg _ _) _
        · exact Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
        · exact Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
        · exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
    -- Bound each of the three expectations:
    have hE1 : ∑ a : Fin k, μT.prob (fun ω => embA a ∈ (stOf ω).V_rem ∧ (stOf ω).stopped = false) ≤
        (η_abs / 35) * (k : ℝ) := by
      have hterm : ∀ a : Fin k,
          μT.prob (fun ω => embA a ∈ (stOf ω).V_rem ∧ (stOf ω).stopped = false) ≤ η_abs / 35 := by
        intro a
        have h1 := nibble_uncovered_prob H_tilde edgeOf hedge_inj hedge_surj D_seq γ_seq p_use hpu0 hpu1
          T ε₀ (η_abs / 500) hε₀_pos (by linarith) (fun r _ => hD_pos r) hpu_def
          (fun r hr => hγ_bound_all r (le_of_lt hr)) (embA a) T le_rfl
        -- `exp(-T*(1 - η_abs/500)*ε₀) ≤ exp(-(1 - η_abs/500)*B_log) = (η_abs/40) * exp((η_abs/500)*B_log) ≤ η_abs/35`:
        have h2 : -((T : ℝ) * (1 - η_abs / 500) * ε₀) ≤ -B_log + (η_abs / 500) * B_log := by
          have hpos : 0 < 1 - η_abs / 500 := by linarith only [hη_le_1e3]
          nlinarith only [hT_ε_lo, hpos]
        have hBlog_le : (η_abs / 500) * B_log ≤ 0.1 := by
          have hsq : Real.log (40 / η_abs) ≤ 2 * Real.sqrt (40 / η_abs) := by
            have hu : 0 < 40 / η_abs := by positivity
            have hsqrt_pos : 0 < Real.sqrt (40 / η_abs) := Real.sqrt_pos.mpr hu
            have hsq_eq : Real.sqrt (40 / η_abs) * Real.sqrt (40 / η_abs) = 40 / η_abs :=
              Real.mul_self_sqrt (le_of_lt hu)
            have hlog_eq : Real.log (40 / η_abs) = 2 * Real.log (Real.sqrt (40 / η_abs)) := by
              conv_lhs => rw [← hsq_eq]
              rw [Real.log_mul (ne_of_gt hsqrt_pos) (ne_of_gt hsqrt_pos)]; ring
            rw [hlog_eq]
            linarith only [Real.log_le_sub_one_of_pos hsqrt_pos]
          have hprod_sq : ((η_abs / 500) * (2 * Real.sqrt (40 / η_abs))) ^ 2 ≤ (0.1 : ℝ) ^ 2 := by
            have h1' : ((η_abs / 500) * (2 * Real.sqrt (40 / η_abs))) ^ 2 =
                (η_abs / 500) ^ 2 * 4 * (40 / η_abs) := by
              rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]; ring
            rw [h1']
            have hring : (η_abs / 500) ^ 2 * 4 * (40 / η_abs) = 160 * η_abs / 250000 := by
              field_simp [ne_of_gt hη_pos]; ring
            rw [hring]; linarith only [hη_le_1e3]
          have hnn : 0 ≤ (η_abs / 500) * (2 * Real.sqrt (40 / η_abs)) := by positivity
          have hle01 : (η_abs / 500) * (2 * Real.sqrt (40 / η_abs)) ≤ 0.1 := by nlinarith only [hprod_sq, hnn]
          have : (η_abs / 500) * B_log ≤ (η_abs / 500) * (2 * Real.sqrt (40 / η_abs)) :=
            mul_le_mul_of_nonneg_left (by rw [hBlog_eq]; exact hsq) (by positivity)
          linarith only [this, hle01]
        have hexp01 : Real.exp ((η_abs / 500) * B_log) ≤ 1.11 := by
          have h1' := Real.exp_le_exp.mpr hBlog_le
          have h2' := exp_le_one_add_add_sq (u := 0.1) (by norm_num)
          norm_num at h2'; linarith only [h1', h2']
        have hexp_Blog : Real.exp (-B_log) = η_abs / 40 := by
          rw [hBlog_eq, Real.exp_neg, Real.exp_log (by positivity), inv_div]
        have h3 : Real.exp (-B_log + (η_abs / 500) * B_log) ≤ η_abs / 35 := by
          rw [Real.exp_add, hexp_Blog]
          have := mul_le_mul_of_nonneg_left hexp01 (by positivity : 0 ≤ η_abs / 40)
          linarith
        exact le_trans h1 (le_trans (Real.exp_le_exp.mpr h2) h3)
      calc ∑ a : Fin k, _ ≤ ∑ _a : Fin k, (η_abs / 35) := Finset.sum_le_sum fun a _ => hterm a
        _ = (η_abs / 35) * (k : ℝ) := by simp [mul_comm]
    have hE2 : ∑ a : Fin k, μT.prob (fun ω => embA a ∉ (stOf ω).V_rem ∧
          (∀ e ∈ (stOf ω).M_acc, embA a ∉ e) ∧ (stOf ω).stopped = false) ≤ (η_abs / 100) * (k : ℝ) := by
      have h4T : 4 * (T : ℝ) * ε₀ ^ 2 ≤ η_abs / 100 := by
        have h2 : 4 * ((T : ℝ) * ε₀) * ε₀ ≤ 4 * (B_log + 1) * ε₀ := by nlinarith only [hT_ε_hi, hε₀_pos]
        linarith only [h2, hε_Blog, show 4 * (T : ℝ) * ε₀ ^ 2 = 4 * ((T : ℝ) * ε₀) * ε₀ by ring]
      have hterm : ∀ a : Fin k, _ ≤ η_abs / 100 := fun a =>
        le_trans (nibble_wasted_prob H_tilde edgeOf hedge_inj D_seq γ_seq p_use hpu0 hpu1
          T ε₀ (le_of_lt hε₀_pos) (fun r _ => hD_pos r) hpu_def
          (fun r hr => le_trans (hγ_bound_all r (le_of_lt hr)) (by linarith)) (embA a) T le_rfl) h4T
      calc ∑ a : Fin k, _ ≤ ∑ _a : Fin k, (η_abs / 100) := Finset.sum_le_sum fun a _ => hterm a
        _ = (η_abs / 100) * (k : ℝ) := by simp [mul_comm]
    have hE3 : ∑ a : Fin k, ∑ e ∈ DummyAt a, μT.prob (fun ω => e ∈ (stOf ω).M_acc) ≤ 0.02 * η_abs * (k : ℝ) := by
      have hdum_card : ∀ a : Fin k, ((DummyAt a).card : ℝ) ≤ 4 * ε_res * (k : ℝ) + 1 := by
        intro a
        have hEq : (DummyAt a).card = D - H₁.degA a := hdummy_card a
        have hD_lt : (D : ℝ) < (1 - p + ε_res) * (D_star : ℝ) + 1 := Nat.ceil_lt_add_one (by positivity)
        have hH1_lo : (1 - p - ε_res) * (D_star : ℝ) ≤ (H₁.degA a : ℝ) := (hH1_degA a).1
        have hsub_cast : ((D - H₁.degA a : ℕ) : ℝ) = (D : ℝ) - (H₁.degA a : ℝ) :=
          Nat.cast_sub (hH1_degA_le a)
        have hDr : (D_star : ℝ) ≤ 2 * (k : ℝ) := by exact_mod_cast hD_hi
        rw [hEq, hsub_cast]; nlinarith only [hD_lt, hH1_lo, hDr, hεres_pos]
      have hprob_e : ∀ a (e : Finset V_tilde), e ∈ DummyAt a →
          μT.prob (fun ω => e ∈ (stOf ω).M_acc) ≤ C_cr / (k : ℝ) := by
        intro a e he
        have heH : e ∈ H_tilde.edges := (Finset.mem_filter.mp he).1
        have h1 := nibble_chain_rule H_tilde edgeOf hedge_inj hedge_surj D_seq γ_seq p_use hpu0 hpu1 T {e}
          (Finset.singleton_subset_iff.mpr heH)
        have hEq : (fun ω : NibbleSpace m T => ({e} : Finset (Finset V_tilde)) ⊆ (stOf ω).M_acc) =
            (fun ω => e ∈ (stOf ω).M_acc) := by ext ω; simp [stOf]
        rw [hEq, Finset.card_singleton, pow_one] at h1
        exact le_trans h1 hsum_p_le
      have hCcr_k : C_cr / (k : ℝ) ≤ 0.01 * η_abs := by
        rw [div_le_iff₀ hk_pos]
        have h1 : 100 * C_cr ≤ (k : ℝ) * η_abs := (div_le_iff₀ hη_pos).mp hKdum
        linarith only [h1]
      calc ∑ a : Fin k, ∑ e ∈ DummyAt a, μT.prob (fun ω => e ∈ (stOf ω).M_acc)
          ≤ ∑ a : Fin k, ∑ _e ∈ DummyAt a, (C_cr / (k : ℝ)) :=
            Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun e he => hprob_e a e he
        _ = ∑ a : Fin k, ((DummyAt a).card : ℝ) * (C_cr / (k : ℝ)) :=
            Finset.sum_congr rfl fun a _ => by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ _a : Fin k, ((4 * ε_res * (k : ℝ) + 1) * (C_cr / (k : ℝ))) :=
            Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_right (hdum_card a) (by positivity)
        _ = (k : ℝ) * (4 * ε_res * C_cr + C_cr / (k : ℝ)) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            congr 1; field_simp [ne_of_gt hk_pos]
        _ ≤ 0.02 * η_abs * (k : ℝ) := by nlinarith only [hεres_Ccr, hCcr_k, hk_pos]
    have hE_uncov : μT.expect uncovCount ≤ 0.06 * η_abs * (k : ℝ) := by
      have h1 := μT.expect_mono hpt
      rw [μT.expect_add, μT.expect_add, μT.expect_sum, μT.expect_sum, μT.expect_sum] at h1
      have h1a : ∑ a : Fin k, μT.expect (fun ω => if embA a ∈ (stOf ω).V_rem ∧ (stOf ω).stopped = false then (1 : ℝ) else 0) =
          ∑ a : Fin k, μT.prob (fun ω => embA a ∈ (stOf ω).V_rem ∧ (stOf ω).stopped = false) :=
        Finset.sum_congr rfl fun a _ => (FinProb.prob_eq_expect_ite μT _).symm
      have h1b : ∑ a : Fin k, μT.expect (fun ω => if embA a ∉ (stOf ω).V_rem ∧ (∀ e ∈ (stOf ω).M_acc, embA a ∉ e) ∧
            (stOf ω).stopped = false then (1 : ℝ) else 0) =
          ∑ a : Fin k, μT.prob (fun ω => embA a ∉ (stOf ω).V_rem ∧ (∀ e ∈ (stOf ω).M_acc, embA a ∉ e) ∧
            (stOf ω).stopped = false) :=
        Finset.sum_congr rfl fun a _ => (FinProb.prob_eq_expect_ite μT _).symm
      have h1c : ∑ a : Fin k, μT.expect (fun ω => ∑ e ∈ DummyAt a, if e ∈ (stOf ω).M_acc then (1 : ℝ) else 0) =
          ∑ a : Fin k, ∑ e ∈ DummyAt a, μT.prob (fun ω => e ∈ (stOf ω).M_acc) :=
        Finset.sum_congr rfl fun a _ => by
          rw [μT.expect_sum]; exact Finset.sum_congr rfl fun e _ => (FinProb.prob_eq_expect_ite μT _).symm
      rw [h1a, h1b, h1c] at h1
      have hηk_nn : 0 ≤ η_abs * (k : ℝ) := mul_nonneg (le_of_lt hη_pos) (le_of_lt hk_pos)
      linarith only [h1, hE1, hE2, hE3, hηk_nn]
    have hmk := finProb_markov μT uncovCount (fun ω => by dsimp only [uncovCount]; split_ifs <;> positivity)
      (by positivity : 0 < 0.5 * η_abs * (k : ℝ))
    have hdiv : 0.06 * η_abs * (k : ℝ) / (0.5 * η_abs * (k : ℝ)) ≤ (1 : ℝ) / 5 := by
      rw [div_le_iff₀ (by positivity)]
      have hηk_nn : 0 ≤ η_abs * (k : ℝ) := mul_nonneg (le_of_lt hη_pos) (le_of_lt hk_pos)
      linarith only [hηk_nn]
    exact le_trans hmk (le_trans (div_le_div_of_nonneg_right hE_uncov (by positivity)) hdiv)
  -- **EVENT 3 (`E_cyc`):** `P(# short cycles ≥ 0.25 * η_abs * k) < 0.01`:
  let shortCycCount (ω : NibbleSpace m T) : ℝ :=
    ((Finset.univ.filter fun a : Fin k =>
      ∃ ℓ ∈ Finset.Icc 2 L, nextAIter mate (M_raw ω) ℓ a = some a ∧
        ∀ r : ℕ, 0 < r → r < ℓ → nextAIter mate (M_raw ω) r a ≠ some a).card : ℝ)
  let E_cyc (ω : NibbleSpace m T) : Prop := 0.25 * η_abs * (k : ℝ) ≤ shortCycCount ω
  have hP_cyc : μT.prob E_cyc < (1 : ℝ) / 100 := by
    have hE := expect_short_cycles_le μT mate hmate_inj Hstar hcodeg M_raw hMraw_rb C_cr (le_of_lt hCcr_pos) hk_pos hCR_Mraw L
    rw [← hScyc_eq] at hE
    have hmk := finProb_markov μT shortCycCount (fun _ => Nat.cast_nonneg _) (by positivity : 0 < 0.25 * η_abs * (k : ℝ))
    have hS_lt : S_cyc / (0.25 * η_abs * (k : ℝ)) < (1 : ℝ) / 100 := by
      rw [div_lt_iff₀ (by positivity)]
      have h1 : 400 * (S_cyc + 1) < (k : ℝ) * η_abs := (div_lt_iff₀ hη_pos).mp hKcyc
      linarith only [h1]
    exact lt_of_le_of_lt (le_trans hmk (div_le_div_of_nonneg_right hE (by positivity))) hS_lt
  -- **EVENT 4 (`E_close`):** `P(∃ β, ∃ ℓ ∈ Icc 1 L, X_{β, ℓ} ≥ (η_abs / (2 * L)) * k) < 0.01`:
  let closeCount (β : Fin k) (ℓ : ℕ) (ω : NibbleSpace m T) : ℝ :=
    ((Finset.univ.filter fun q : Fin k × Fin k =>
      mate q.1 ∈ B₀ ∧ (q.2, β, mate q.1) ∈ Hstar.edges ∧
      nextAIter mate (M_raw ω) ℓ q.1 = some q.2 ∧
      ∀ r₁ r₂ : ℕ, r₁ < r₂ → r₂ ≤ ℓ → nextAIter mate (M_raw ω) r₁ q.1 ≠ nextAIter mate (M_raw ω) r₂ q.1).card : ℝ)
  let E_close (ω : NibbleSpace m T) : Prop :=
    ∃ q ∈ (Finset.univ : Finset (Fin k)) ×ˢ Finset.Icc 1 L,
      (η_abs / (2 * (L : ℝ))) * (k : ℝ) ≤ closeCount q.1 q.2 ω
  have hP_close : μT.prob E_close < (1 : ℝ) / 100 := by
    have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
    have hthr_pos : 0 < (η_abs / (2 * (L : ℝ))) * (k : ℝ) := by positivity
    have hu := μT.prob_exists_le_sum ((Finset.univ : Finset (Fin k)) ×ˢ Finset.Icc 1 L)
      (fun q ω => (η_abs / (2 * (L : ℝ))) * (k : ℝ) ≤ closeCount q.1 q.2 ω)
    have heach : ∀ q ∈ (Finset.univ : Finset (Fin k)) ×ˢ Finset.Icc 1 L,
        μT.prob (fun ω => (η_abs / (2 * (L : ℝ))) * (k : ℝ) ≤ closeCount q.1 q.2 ω) ≤
          (2 * (2 * C_cr) ^ q.2 + 4 * (2 * C_cr) ^ (2 * q.2)) / (((η_abs / (2 * (L : ℝ))) * (k : ℝ)) ^ 2) := by
      intro ⟨β, ℓ⟩ hq
      have hℓ1 : 1 ≤ ℓ := (Finset.mem_Icc.mp (Finset.mem_product.mp hq).2).1
      have hE2 := expect_sq_closing_paths_le μT mate hmate_inj Hstar hcodeg B₀ M_raw hMraw_rb hMraw_noB0
        C_cr (le_of_lt hCcr_pos) hk_pos hCR_Mraw β ℓ hℓ1
      have hmono : μT.prob (fun ω => (η_abs / (2 * (L : ℝ))) * (k : ℝ) ≤ closeCount β ℓ ω) ≤
          μT.prob (fun ω => ((η_abs / (2 * (L : ℝ))) * (k : ℝ)) ^ 2 ≤ closeCount β ℓ ω ^ 2) :=
        μT.prob_mono fun ω h => pow_le_pow_left₀ (le_of_lt hthr_pos) h 2
      have hmk := finProb_markov μT (fun ω => closeCount β ℓ ω ^ 2) (fun _ => sq_nonneg _) (sq_pos_of_pos hthr_pos)
      exact le_trans hmono (le_trans hmk (div_le_div_of_nonneg_right hE2 (by positivity)))
    have hsum_le : ∑ q ∈ (Finset.univ : Finset (Fin k)) ×ˢ Finset.Icc 1 L,
        (2 * (2 * C_cr) ^ q.2 + 4 * (2 * C_cr) ^ (2 * q.2)) / (((η_abs / (2 * (L : ℝ))) * (k : ℝ)) ^ 2) =
        (k : ℝ) * S_close / (((η_abs / (2 * (L : ℝ))) * (k : ℝ)) ^ 2) := by
      rw [Finset.sum_product]
      simp_rw [div_eq_mul_inv, ← Finset.sum_mul, ← hSclose_eq,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hlt : (k : ℝ) * S_close / (((η_abs / (2 * (L : ℝ))) * (k : ℝ)) ^ 2) < (1 : ℝ) / 100 := by
      rw [div_lt_iff₀ (sq_pos_of_pos hthr_pos)]
      have h1 : 400 * (L : ℝ) ^ 2 * (S_close + 1) < (k : ℝ) * η_abs ^ 2 := (div_lt_iff₀ (sq_pos_of_pos hη_pos)).mp hKcl
      have h2 := mul_lt_mul_of_pos_right h1 hk_pos
      have hring : (1 : ℝ) / 100 * ((η_abs / (2 * (L : ℝ))) * (k : ℝ)) ^ 2 =
          η_abs ^ 2 * (k : ℝ) ^ 2 / (400 * (L : ℝ) ^ 2) := by
        field_simp [ne_of_gt hL_pos]; ring
      rw [hring, lt_div_iff₀ (by positivity)]
      nlinarith only [h2, sq_nonneg (L : ℝ)]
    exact lt_of_le_of_lt (le_trans hu (le_trans (Finset.sum_le_sum heach) (le_of_eq hsum_le))) hlt
  -- **EVENT 5 (`E_abs`):** `P(st_T.stopped = false ∧ ∃ (a₀, β), |(M_raw ∩ A(a₀, β))| < 70 * η_abs * k) < 0.03`:
  let A_set (a₀ β : Fin k) : Finset (Fin k × Fin k × B) :=
    H₁.edges.filter fun t =>
      t.1 ≠ a₀ ∧ t.2.1 ≠ β ∧
      (wit a₀ β t).1 ∈ B₀ ∧ (wit a₀ β t).2 ∈ B₀ ∧
      t.2.2 ≠ (wit a₀ β t).1 ∧ t.2.2 ≠ (wit a₀ β t).2 ∧ (wit a₀ β t).1 ≠ (wit a₀ β t).2 ∧
      (a₀, t.2.1, (wit a₀ β t).1) ∈ Hstar.edges ∧ (t.1, β, (wit a₀ β t).2) ∈ Hstar.edges
  let E_abs (ω : NibbleSpace m T) : Prop :=
    ∃ q ∈ (Finset.univ : Finset (Fin k × Fin k)),
      (stOf ω).stopped = false ∧ ((M_raw ω ∩ A_set q.1 q.2).card : ℝ) < 70 * η_abs * (k : ℝ)
  have hP_abs : μT.prob E_abs < (3 : ℝ) / 100 := by
    have hu := μT.prob_exists_le_sum (Finset.univ : Finset (Fin k × Fin k))
      (fun q ω => (stOf ω).stopped = false ∧ ((M_raw ω ∩ A_set q.1 q.2).card : ℝ) < 70 * η_abs * (k : ℝ))
    let q_pair : ℝ :=
      (T₀ : ℝ) * (2 * Real.exp (-(c_abs1 * (k : ℝ))) +
                  2 * Real.exp (-(c_abs2 * (k : ℝ))) +
                  2 * Real.exp (-(c_abs3 * (k : ℝ))))
    have heach : ∀ q : Fin k × Fin k,
        μT.prob (fun ω => (stOf ω).stopped = false ∧ ((M_raw ω ∩ A_set q.1 q.2).card : ℝ) < 70 * η_abs * (k : ℝ)) ≤ q_pair := by
      rintro ⟨a₀, β⟩
      let A₀_t : Finset (Finset V_tilde) :=
        (A_set a₀ β).attach.image fun t => embT t.1 (hH1_B1 t.1 (Finset.mem_filter.mp t.2).1)
      have hA0_sub : A₀_t ⊆ H_tilde.edges := by
        intro e he; rcases Finset.mem_image.mp he with ⟨⟨t, htA⟩, _, rfl⟩
        exact (hcopy0_iff t.1 t.2.1 ⟨t.2.2, hH1_B1 t (Finset.mem_filter.mp htA).1⟩).mpr (Finset.mem_filter.mp htA).1
      have hA0_card : A₀_t.card = (A_set a₀ β).card := by
        rw [Finset.card_image_of_injective]
        · exact Finset.card_attach
        · intro a b hab; exact Subtype.ext (hembT_inj _ _ _ _ hab)
      have hA0_lo : c_A * (k : ℝ) ^ 2 ≤ (A₀_t.card : ℝ) := by
        rw [hA0_card]; exact hH1_abs a₀ β
      have hA0_le : (A₀_t.card : ℝ) ≤ 2 * (k : ℝ) ^ 2 := by
        rw [hA0_card]
        have h1 : (A_set a₀ β).card ≤ Hstar.edges.card := Finset.card_le_card fun t ht =>
          (Finset.mem_filter.mp (Finset.mem_filter.mp ht).1).1
        have h2 : Hstar.edges.card ≤ 2 * k ^ 2 := by
          have hpart : Hstar.edges = (Finset.univ : Finset (Fin k)).biUnion fun a => Hstar.edges.filter fun t => t.1 = a := by
            ext t; simp
          have hdisj : ∀ a₁ ∈ (Finset.univ : Finset (Fin k)), ∀ a₂ ∈ Finset.univ, a₁ ≠ a₂ →
              Disjoint (Hstar.edges.filter fun t => t.1 = a₁) (Hstar.edges.filter fun t => t.1 = a₂) := by
            intro a₁ _ a₂ _ hne; rw [Finset.disjoint_left]; intro t h1' h2'
            exact hne ((Finset.mem_filter.mp h1').2.symm.trans (Finset.mem_filter.mp h2').2)
          rw [hpart, Finset.card_biUnion hdisj]
          calc ∑ a : Fin k, (Hstar.edges.filter fun t => t.1 = a).card
              = ∑ _a : Fin k, D_star := Finset.sum_congr rfl fun a _ => hdegA a
            _ = k * D_star := by simp
            _ ≤ 2 * k ^ 2 := by
                calc k * D_star ≤ k * (2 * k) := Nat.mul_le_mul_left k hD_hi
                  _ = 2 * k ^ 2 := by ring
        exact_mod_cast le_trans h1 h2
      -- Relate `(st_{T₀}.M_acc ∩ A₀_t).card ≤ (M_raw ω ∩ A_set a₀ β).card` via `nibbleProjAdd T₀ d_rem`:
      have hmono_proj : μT.prob (fun ω => (stOf ω).stopped = false ∧
            ((M_raw ω ∩ A_set a₀ β).card : ℝ) < 70 * η_abs * (k : ℝ)) ≤
          (nibbleDist m p_use hpu0 hpu1 T₀).prob (fun ω₀ =>
            let st₀ := nibbleState H_tilde edgeOf D_seq γ_seq T₀ ω₀
            st₀.stopped = false ∧
            (((A₀_t ∩ st₀.E_rem).card : ℝ) < absTarget ε₀ c_A k T₀ ∨
             ((st₀.M_acc ∩ A₀_t).card : ℝ) < (T₀ : ℝ) * (0.08 * c_A * ε₀ * (k : ℝ)))) := by
        rw [← nibbleDist_prob_projAdd p_use hpu0 hpu1 T₀ _ d_rem]
        refine (nibbleDist m p_use hpu0 hpu1 (T₀ + d_rem)).prob_mono fun ω ⟨hnsT, hlt⟩ => ?_
        refine ⟨nibbleState_not_stopped_projAdd H_tilde edgeOf D_seq γ_seq T₀ d_rem ω hnsT, Or.inr ?_⟩
        have hM_sub := nibbleState_M_mono_add H_tilde edgeOf D_seq γ_seq T₀ d_rem ω
        -- Inject `st₀.M_acc ∩ A₀_t` into `M_raw ω ∩ A_set a₀ β`:
        have hcard_le : ((nibbleState H_tilde edgeOf D_seq γ_seq T₀ (nibbleProjAdd T₀ d_rem ω)).M_acc ∩ A₀_t).card ≤
            (M_raw ω ∩ A_set a₀ β).card := by
          have hsub_t : (nibbleState H_tilde edgeOf D_seq γ_seq T₀ (nibbleProjAdd T₀ d_rem ω)).M_acc ∩ A₀_t ⊆
              (M_raw ω ∩ A_set a₀ β).attach.image fun t => embT t.1 (hMraw_B1 ω t.1 (Finset.mem_inter.mp t.2).1) := by
            intro e he
            rcases Finset.mem_inter.mp he with ⟨heM0, heA0⟩
            rcases Finset.mem_image.mp heA0 with ⟨⟨t, htA⟩, _, rfl⟩
            have htMraw : t ∈ M_raw ω := Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp htA).1, _, hM_sub heM0⟩
            exact Finset.mem_image.mpr ⟨⟨t, Finset.mem_inter.mpr ⟨htMraw, htA⟩⟩, Finset.mem_attach _ _, rfl⟩
          calc _ ≤ ((M_raw ω ∩ A_set a₀ β).attach.image _).card := Finset.card_le_card hsub_t
            _ ≤ (M_raw ω ∩ A_set a₀ β).attach.card := Finset.card_image_le
            _ = (M_raw ω ∩ A_set a₀ β).card := Finset.card_attach
        have hr_le : (((nibbleState H_tilde edgeOf D_seq γ_seq T₀ (nibbleProjAdd T₀ d_rem ω)).M_acc ∩ A₀_t).card : ℝ) ≤
            ((M_raw ω ∩ A_set a₀ β).card : ℝ) := by exact_mod_cast hcard_le
        have h70 : 70 * η_abs * (k : ℝ) ≤ (T₀ : ℝ) * (0.08 * c_A * ε₀ * (k : ℝ)) := by
          have := mul_le_mul_of_nonneg_right hT₀_harv (le_of_lt hk_pos)
          linarith [show (T₀ : ℝ) * (0.08 * c_A * ε₀) * (k : ℝ) = (T₀ : ℝ) * (0.08 * c_A * ε₀ * (k : ℝ)) by ring]
        linarith
      have hD_lo_early : ∀ r < T₀, 0.5 * (k : ℝ) ≤ D_seq r := by
        intro r hr; dsimp only [D_seq]
        have h1 : 0.5 ≤ Real.exp (-2 * (r : ℝ) * ε₀) := by
          have h2 : (r : ℝ) * ε₀ ≤ 0.1 := by
            have hrr : (r : ℝ) ≤ (T₀ : ℝ) := by exact_mod_cast (le_of_lt hr)
            nlinarith only [hrr, hε₀_pos, hT₀_early]
          linarith only [h2, Real.add_one_le_exp (-2 * (r : ℝ) * ε₀)]
        nlinarith only [h1, hD_ge_k, hk_pos]
      have hD_hi_early : ∀ r < T₀, D_seq r ≤ 2 * (k : ℝ) := by
        intro r _; dsimp only [D_seq]
        have h1 : Real.exp (-2 * (r : ℝ) * ε₀) ≤ 1 :=
          Real.exp_le_one_iff.mpr (by nlinarith only [(Nat.cast_nonneg r : (0 : ℝ) ≤ (r : ℝ)), hε₀_pos])
        have hDnn : (0 : ℝ) ≤ (D : ℝ) := Nat.cast_nonneg D
        nlinarith only [h1, hDnn, hD_le_2k]
      have hD_100_early : ∀ r < T₀, 100 ≤ D_seq r := by
        intro r hr
        have h1 : 0.5 * (k : ℝ) ≤ D_seq r := hD_lo_early r hr
        have h2 : (200 : ℝ) ≤ (k : ℝ) := by
          have : (200 : ℝ) ≤ 100 / η_abs := by rw [le_div_iff₀ hη_pos]; linarith only [hη_le_1e3]
          linarith only [this, hKstep4]
        linarith only [h1, h2]
      have htr := nibble_abs_track_prob H_tilde edgeOf hedge_inj hedge_surj A₀_t hA0_sub T₀ ε₀ c_A
        hk_pos hε₀_pos hε₀_le hcA_pos hcA_le1 hA0_lo hA0_le hT₀_early D_seq γ_seq p_use hpu0 hpu1
        (fun r hr => hpu_def r (by omega)) hD_lo_early hD_hi_early hD_100_early
        (fun r _ => hγ_nn r) hγ_early T₀ le_rfl
      rw [← hcabs1_eq, ← hcabs2_eq, ← hcabs3_eq] at htr
      exact le_trans hmono_proj htr
    have ht1 := exp_k5_tail_lt (A := 600 * ((T₀ : ℝ) + 1)) (c := c_abs1) (k := (k : ℝ)) (by positivity) hcabs1_pos hk_pos hK1
    have ht2 := exp_k5_tail_lt (A := 600 * ((T₀ : ℝ) + 1)) (c := c_abs2) (k := (k : ℝ)) (by positivity) hcabs2_pos hk_pos hK2
    have ht3 := exp_k5_tail_lt (A := 600 * ((T₀ : ℝ) + 1)) (c := c_abs3) (k := (k : ℝ)) (by positivity) hcabs3_pos hk_pos hK3
    have hk25 : (k : ℝ) ^ 2 ≤ (k : ℝ) ^ 5 :=
      pow_le_pow_right₀ (by linarith only [hk100]) (by omega)
    have htot : (k : ℝ) ^ 2 * q_pair < (3 : ℝ) / 100 := by
      dsimp only [q_pair]
      have hTnn : (0 : ℝ) ≤ (T₀ : ℝ) := Nat.cast_nonneg T₀
      have hk5nn : (0 : ℝ) ≤ (k : ℝ) ^ 5 := pow_nonneg (le_of_lt hk_pos) 5
      have hle_comm : (k : ℝ) ^ 2 * (T₀ : ℝ) * 2 ≤ 600 * ((T₀ : ℝ) + 1) * (k : ℝ) ^ 5 := by
        nlinarith only [hk25, hTnn, hk5nn]
      have h1 : (k : ℝ) ^ 2 * ((T₀ : ℝ) * (2 * Real.exp (-(c_abs1 * (k : ℝ))))) ≤
          600 * ((T₀ : ℝ) + 1) * (k : ℝ) ^ 5 * Real.exp (-(c_abs1 * (k : ℝ))) := by
        have hmul := mul_le_mul_of_nonneg_right hle_comm (le_of_lt (Real.exp_pos (-(c_abs1 * (k : ℝ)))))
        linarith only [hmul, show (k : ℝ) ^ 2 * ((T₀ : ℝ) * (2 * Real.exp (-(c_abs1 * (k : ℝ))))) =
          ((k : ℝ) ^ 2 * (T₀ : ℝ) * 2) * Real.exp (-(c_abs1 * (k : ℝ))) by ring]
      have h2 : (k : ℝ) ^ 2 * ((T₀ : ℝ) * (2 * Real.exp (-(c_abs2 * (k : ℝ))))) ≤
          600 * ((T₀ : ℝ) + 1) * (k : ℝ) ^ 5 * Real.exp (-(c_abs2 * (k : ℝ))) := by
        have hmul := mul_le_mul_of_nonneg_right hle_comm (le_of_lt (Real.exp_pos (-(c_abs2 * (k : ℝ)))))
        linarith only [hmul, show (k : ℝ) ^ 2 * ((T₀ : ℝ) * (2 * Real.exp (-(c_abs2 * (k : ℝ))))) =
          ((k : ℝ) ^ 2 * (T₀ : ℝ) * 2) * Real.exp (-(c_abs2 * (k : ℝ))) by ring]
      have h3 : (k : ℝ) ^ 2 * ((T₀ : ℝ) * (2 * Real.exp (-(c_abs3 * (k : ℝ))))) ≤
          600 * ((T₀ : ℝ) + 1) * (k : ℝ) ^ 5 * Real.exp (-(c_abs3 * (k : ℝ))) := by
        have hmul := mul_le_mul_of_nonneg_right hle_comm (le_of_lt (Real.exp_pos (-(c_abs3 * (k : ℝ)))))
        linarith only [hmul, show (k : ℝ) ^ 2 * ((T₀ : ℝ) * (2 * Real.exp (-(c_abs3 * (k : ℝ))))) =
          ((k : ℝ) ^ 2 * (T₀ : ℝ) * 2) * Real.exp (-(c_abs3 * (k : ℝ))) by ring]
      linarith only [h1, h2, h3, ht1, ht2, ht3]
    calc μT.prob E_abs ≤ ∑ q : Fin k × Fin k, _ := hu
      _ ≤ ∑ _q : Fin k × Fin k, q_pair := Finset.sum_le_sum fun q _ => heach q
      _ = (k : ℝ) ^ 2 * q_pair := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
            nsmul_eq_mul, Nat.cast_mul]; ring
      _ < (3 : ℝ) / 100 := htot
  -- **UNION BOUND `< 0.01 + 0.20 + 0.01 + 0.01 + 0.03 = 0.26 < 1`:** extract deterministic `ω`!
  have hex : ∃ ω : NibbleSpace m T, ¬ E_stop ω ∧ ¬ E_uncov ω ∧ ¬ E_cyc ω ∧ ¬ E_close ω ∧ ¬ E_abs ω := by
    have hnot : μT.prob (fun ω => ¬ (¬ E_stop ω ∧ ¬ E_uncov ω ∧ ¬ E_cyc ω ∧ ¬ E_close ω ∧ ¬ E_abs ω)) < 1 := by
      have hsub : μT.prob (fun ω => ¬ (¬ E_stop ω ∧ ¬ E_uncov ω ∧ ¬ E_cyc ω ∧ ¬ E_close ω ∧ ¬ E_abs ω)) ≤
          μT.prob (fun ω => (((E_stop ω ∨ E_uncov ω) ∨ E_cyc ω) ∨ E_close ω) ∨ E_abs ω) :=
        μT.prob_mono fun ω h => by tauto
      have h1 := μT.prob_or_le (fun ω => ((E_stop ω ∨ E_uncov ω) ∨ E_cyc ω) ∨ E_close ω) E_abs
      have h2 := μT.prob_or_le (fun ω => (E_stop ω ∨ E_uncov ω) ∨ E_cyc ω) E_close
      have h3 := μT.prob_or_le (fun ω => E_stop ω ∨ E_uncov ω) E_cyc
      have h4 := μT.prob_or_le E_stop E_uncov
      linarith
    exact μT.exists_of_not_prob_lt_one hnot
  rcases hex with ⟨ω, hns_ok, hunc_ok, hcyc_ok, hcl_ok, habs_ok⟩
  have hns : (stOf ω).stopped = false := by
    dsimp only [E_stop] at hns_ok; push Not at hns_ok; exact Bool.eq_false_iff.mpr hns_ok.1
  -- **BREAK CYCLES (`break_directed_cycles`):**
  obtain ⟨M₁, hM1_sub, hM1_rb, hM1_acyc, hM1_del, hM1_close_le⟩ :=
    break_directed_cycles mate hmate_inj Hstar hcodeg hno_mate B₀ B₁ hdisj01
      (M_raw ω) (hMraw_rb ω) (hMraw_B1 ω) L hL_ge1
  -- Verify Step 4 inputs for `M₁`:
  have hM1_card_le : M₁.card ≤ k := by
    have h2 : M₁.card ≤ (Finset.univ : Finset (Fin k)).card :=
      Finset.card_le_card_of_injOn (fun t => t.1) (fun _ _ => Finset.mem_univ _)
        (fun t₁ h1 t₂ h2 h => by by_contra hne; exact (hM1_rb.2 t₁ h1 t₂ h2 hne).1 h)
    simpa using h2
  let q_rem : ℕ := k - M₁.card
  -- Bound `q_rem ≤ η_abs * k`:
  have hMraw_uncov : (k - (M_raw ω).card : ℝ) < 0.5 * η_abs * (k : ℝ) := by
    dsimp only [E_uncov, uncovCount] at hunc_ok
    simp only [hns, ↓reduceIte, not_le] at hunc_ok
    -- Notice `(Finset.univ.filter fun a => ∀ t ∈ M_raw ω, t.1 ≠ a).card = k - (M_raw ω).card`!
    have hcov_card : ((M_raw ω).image fun t => t.1).card = (M_raw ω).card :=
      Finset.card_image_of_injOn fun t₁ h1 t₂ h2 h => by by_contra hne; exact ((hMraw_rb ω).2 t₁ h1 t₂ h2 hne).1 h
    have hcomp : (Finset.univ.filter fun a : Fin k => ∀ t ∈ M_raw ω, t.1 ≠ a) =
        Finset.univ \ ((M_raw ω).image fun t => t.1) := by
      ext a; simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_image, true_and]
      constructor
      · rintro hall ⟨t, ht, rfl⟩; exact hall t ht rfl
      · intro h t ht heq; exact h ⟨t, ht, heq⟩
    have hMraw_le_k : (M_raw ω).card ≤ k := by
      have := Finset.card_le_univ ((M_raw ω).image fun t => t.1)
      rw [hcov_card, Fintype.card_fin] at this; exact this
    have hcard_eq : (Finset.univ.filter fun a : Fin k => ∀ t ∈ M_raw ω, t.1 ≠ a).card = k - (M_raw ω).card := by
      rw [hcomp, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, hcov_card]
    rw [hcard_eq] at hunc_ok
    exact_mod_cast hunc_ok
  have hdel_r : ((M_raw ω \ M₁).card : ℝ) ≤ 0.5 * η_abs * (k : ℝ) := by
    have h1 : ((M_raw ω \ M₁).card : ℝ) ≤ shortCycCount ω + ((k / L : ℕ) : ℝ) := by
      dsimp only [shortCycCount]
      have hcast : ((M_raw ω \ M₁).card : ℝ) ≤ _ := Nat.cast_le.mpr hM1_del
      push_cast at hcast
      convert hcast using 2
    have h2 : shortCycCount ω < 0.25 * η_abs * (k : ℝ) := by
      dsimp only [E_cyc] at hcyc_ok; linarith only [hcyc_ok]
    have h3 := hL_div k
    linarith only [h1, h2, h3]
  have hq_le_ηk : (q_rem : ℝ) ≤ η_abs * (k : ℝ) := by
    have hM1_eq : (M_raw ω).card = M₁.card + (M_raw ω \ M₁).card := by
      rw [Finset.card_sdiff_of_subset hM1_sub]; have := Finset.card_le_card hM1_sub; omega
    have hMraw_le_k : (M_raw ω).card ≤ k := by
      have h2 : (M_raw ω).card ≤ (Finset.univ : Finset (Fin k)).card :=
        Finset.card_le_card_of_injOn (fun t => t.1) (fun _ _ => Finset.mem_univ _)
          (fun t₁ h1 t₂ h2 h => by by_contra hne; exact ((hMraw_rb ω).2 t₁ h1 t₂ h2 hne).1 h)
      simpa using h2
    have hq_nat : q_rem = (k - (M_raw ω).card) + (M_raw ω \ M₁).card := by dsimp only [q_rem]; omega
    have hq_cast : (q_rem : ℝ) = ((k - (M_raw ω).card : ℕ) : ℝ) + ((M_raw ω \ M₁).card : ℝ) := by exact_mod_cast hq_nat
    have hsub_cast : ((k - (M_raw ω).card : ℕ) : ℝ) = (k : ℝ) - ((M_raw ω).card : ℝ) := Nat.cast_sub hMraw_le_k
    linarith
  let C_close : ℕ := Nat.ceil (η_abs * (k : ℝ))
  have hCclose_le : (C_close : ℝ) ≤ η_abs * (k : ℝ) + 1 := by
    have := Nat.ceil_lt_add_one (by positivity : 0 ≤ η_abs * (k : ℝ)); linarith
  have hM1_close_ok : ∀ β : Fin k,
      (Finset.univ.filter fun a : Fin k =>
        pathStartA mate M₁ a ∈ B₀ ∧ (a, β, pathStartA mate M₁ a) ∈ Hstar.edges).card ≤ C_close := by
    intro β
    have h1 := hM1_close_le β
    -- Bound the short closing pairs summed over `ℓ ∈ Icc 1 L`:
    let ShortCloseSet := Finset.univ.filter fun q : Fin k × Fin k =>
      mate q.1 ∈ B₀ ∧ (q.2, β, mate q.1) ∈ Hstar.edges ∧
      ∃ ℓ ∈ Finset.Icc 1 L, nextAIter mate (M_raw ω) ℓ q.1 = some q.2 ∧
        ∀ r₁ r₂ : ℕ, r₁ < r₂ → r₂ ≤ ℓ → nextAIter mate (M_raw ω) r₁ q.1 ≠ nextAIter mate (M_raw ω) r₂ q.1
    have hshort_le : (ShortCloseSet.card : ℝ) ≤ 0.5 * η_abs * (k : ℝ) := by
      have hsub : ShortCloseSet ⊆
          (Finset.Icc 1 L).biUnion fun ℓ => Finset.univ.filter fun q : Fin k × Fin k =>
            mate q.1 ∈ B₀ ∧ (q.2, β, mate q.1) ∈ Hstar.edges ∧
            nextAIter mate (M_raw ω) ℓ q.1 = some q.2 ∧
            ∀ r₁ r₂ : ℕ, r₁ < r₂ → r₂ ≤ ℓ → nextAIter mate (M_raw ω) r₁ q.1 ≠ nextAIter mate (M_raw ω) r₂ q.1 := by
        intro q hq; rw [mem_filter_any_abs] at hq
        rcases hq.2 with ⟨h1', h2', ℓ, hℓ, h3', h4'⟩
        exact Finset.mem_biUnion.mpr ⟨ℓ, hℓ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1', h2', h3', h4'⟩⟩
      have hnat : ShortCloseSet.card ≤
          ∑ ℓ ∈ Finset.Icc 1 L, (Finset.univ.filter fun q : Fin k × Fin k =>
            mate q.1 ∈ B₀ ∧ (q.2, β, mate q.1) ∈ Hstar.edges ∧
            nextAIter mate (M_raw ω) ℓ q.1 = some q.2 ∧
            ∀ r₁ r₂ : ℕ, r₁ < r₂ → r₂ ≤ ℓ → nextAIter mate (M_raw ω) r₁ q.1 ≠ nextAIter mate (M_raw ω) r₂ q.1).card :=
        le_trans (Finset.card_le_card hsub) Finset.card_biUnion_le
      have hcast : (ShortCloseSet.card : ℝ) ≤ ∑ ℓ ∈ Finset.Icc 1 L, closeCount β ℓ ω := by
        dsimp only [closeCount]; rw [← Nat.cast_sum]; exact_mod_cast hnat
      have heach_ℓ : ∀ ℓ ∈ Finset.Icc 1 L, closeCount β ℓ ω ≤ (η_abs / (2 * (L : ℝ))) * (k : ℝ) := by
        intro ℓ hℓ
        dsimp only [E_close] at hcl_ok; push Not at hcl_ok
        exact le_of_lt (hcl_ok (β, ℓ) (Finset.mem_product.mpr ⟨Finset.mem_univ _, hℓ⟩))
      have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
      calc _ ≤ ∑ _ℓ ∈ Finset.Icc 1 L, ((η_abs / (2 * (L : ℝ))) * (k : ℝ)) :=
            le_trans hcast (Finset.sum_le_sum heach_ℓ)
        _ = (L : ℝ) * ((η_abs / (2 * (L : ℝ))) * (k : ℝ)) := by
            rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
        _ = 0.5 * η_abs * (k : ℝ) := by field_simp [ne_of_gt hL_pos]; ring
    have hreal : ((Finset.univ.filter fun a : Fin k =>
        pathStartA mate M₁ a ∈ B₀ ∧ (a, β, pathStartA mate M₁ a) ∈ Hstar.edges).card : ℝ) ≤ (C_close : ℝ) := by
      have h1r : ((Finset.univ.filter fun a : Fin k =>
          pathStartA mate M₁ a ∈ B₀ ∧ (a, β, pathStartA mate M₁ a) ∈ Hstar.edges).card : ℝ) ≤
          (ShortCloseSet.card : ℝ) + 2 * ((k / L : ℕ) : ℝ) := by
        dsimp only [ShortCloseSet]
        have hcast : ((Finset.univ.filter fun a : Fin k =>
            pathStartA mate M₁ a ∈ B₀ ∧ (a, β, pathStartA mate M₁ a) ∈ Hstar.edges).card : ℝ) ≤ _ := Nat.cast_le.mpr h1
        push_cast at hcast
        convert hcast using 2
      have h2 := hL_div k
      have h3 : η_abs * (k : ℝ) ≤ (C_close : ℝ) := Nat.le_ceil _
      linarith only [h1r, hshort_le, h2, h3]
    exact_mod_cast hreal
  -- Verify absorbing count for `M₁`: `14 * q_rem + C_close + 5 ≤ (M₁.filter ...).card`:
  have hM1_abs_ok : ∀ a₀ β : Fin k,
      14 * q_rem + C_close + 5 ≤
        (M₁.filter fun t =>
          t.1 ≠ a₀ ∧ t.2.1 ≠ β ∧
          (wit a₀ β t).1 ∈ B₀ ∧ (wit a₀ β t).2 ∈ B₀ ∧
          t.2.2 ≠ (wit a₀ β t).1 ∧ t.2.2 ≠ (wit a₀ β t).2 ∧ (wit a₀ β t).1 ≠ (wit a₀ β t).2 ∧
          (a₀, t.2.1, (wit a₀ β t).1) ∈ Hstar.edges ∧
          (t.1, β, (wit a₀ β t).2) ∈ Hstar.edges).card := by
    intro a₀ β
    let M1AbsSet := M₁.filter fun t =>
      t.1 ≠ a₀ ∧ t.2.1 ≠ β ∧
      (wit a₀ β t).1 ∈ B₀ ∧ (wit a₀ β t).2 ∈ B₀ ∧
      t.2.2 ≠ (wit a₀ β t).1 ∧ t.2.2 ≠ (wit a₀ β t).2 ∧ (wit a₀ β t).1 ≠ (wit a₀ β t).2 ∧
      (a₀, t.2.1, (wit a₀ β t).1) ∈ Hstar.edges ∧
      (t.1, β, (wit a₀ β t).2) ∈ Hstar.edges
    dsimp only [E_abs] at habs_ok; push Not at habs_ok
    have hraw_ge : 70 * η_abs * (k : ℝ) ≤ ((M_raw ω ∩ A_set a₀ β).card : ℝ) :=
      habs_ok (a₀, β) (Finset.mem_univ _) hns
    have hsub : M_raw ω ∩ A_set a₀ β ⊆ M1AbsSet ∪ (M_raw ω \ M₁) := by
      intro t ht
      rcases Finset.mem_inter.mp ht with ⟨htr, htA⟩
      by_cases ht1 : t ∈ M₁
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨ht1, (Finset.mem_filter.mp htA).2⟩)
      · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨htr, ht1⟩)
    have hcard_le := le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
    have hreal : ((M_raw ω ∩ A_set a₀ β).card : ℝ) ≤
        (M1AbsSet.card : ℝ) + ((M_raw ω \ M₁).card : ℝ) := by exact_mod_cast hcard_le
    have hηk_ge100 : 100 ≤ (k : ℝ) * η_abs := (div_le_iff₀ hη_pos).mp hKstep4
    have hgoal_r : (14 * (q_rem : ℝ) + (C_close : ℝ) + 5) ≤ (M1AbsSet.card : ℝ) := by
      linarith only [hraw_ge, hreal, hdel_r, hq_le_ηk, hCclose_le, hηk_ge100]
    exact_mod_cast hgoal_r
  -- **STEP 4:** Pure depth-`1` deterministic acyclic absorption (`acyclic_absorption_step4`)!
  exact acyclic_absorption_step4 mate Hstar hcodeg B₀ B₁ hdisj01 wit M₁ q_rem C_close
    (Nat.sub_le k M₁.card) hM1_rb hM1_acyc (by dsimp only [q_rem]; omega)
    (fun t ht => hMraw_B1 ω t (hM1_sub ht)) hM1_abs_ok hM1_close_ok

end Bermond
