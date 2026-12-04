-- Copyright (C) Dave Goel 2026--now.
-- SPDX-License-Identifier: Apache-2.0
module

public import Bermond.Proofs.Sec4AbsNibbleDeg
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Section 4: Early-Round Absorber Tracking for the Rödl Nibble (Lemma 4.2 Step 3C)

Proves the three absorber-tracking theorems for any absorbing family `A₀ ⊆ H.edges`
with `c_A k² ≤ A₀.card ≤ 2 k²` over early rounds `0 ≤ t < T₀` (`T₀ ≤ 0.1 / ε₀`):
1. **`nibble_abs_survive_step`:** Single-round survival `|A_{t+1}| ≥ a_{t+1}` via
   `bernoulliProd_bernstein_mcdiarmid`.
2. **`nibble_abs_harvest_step`:** Single-round harvest `|(M_new ∩ A_t)| ≥ 0.08 c_A ε₀ k`
   via `bernoulliProd_two_stage_prob` + `bernoulliProd_bernstein_mcdiarmid` (Stage 1:
   internally isolated absorbers `|I_in| ≥ 0.09 c_A ε₀ k`; Stage 2: outside hitting).
3. **`nibble_abs_track_prob`:** `T₀`-round induction combining survival + harvest
   into `|(M_acc ∩ A₀)| ≥ T₀ * 0.08 * c_A * ε₀ * k` with exponentially small failure.
-/

@[expose] public section

namespace Bermond

section AbsorberTracking

/-- Deterministic decay target `a_t = (1 - 10 t ε₀²) exp(-3 t ε₀) c_A k²`. -/
noncomputable def absTarget (ε₀ c_A : ℝ) (k t : ℕ) : ℝ :=
  (1 - 10 * (t : ℝ) * ε₀ ^ 2) * Real.exp (-3 * (t : ℝ) * ε₀) * c_A * (k : ℝ) ^ 2

set_option maxHeartbeats 600000 in
/-- **Single-round absorber survival (`nibble_abs_survive_step`):**
Conditioned on a valid nibble state `st` satisfying `degGood D_t γ_t` and
`|(A₀ ∩ st.E_rem)| ≥ absTarget ε₀ c_A k t`, the surviving family `A₀ ∩ st'.E_rem`
falls below `absTarget ε₀ c_A k (t + 1)` with probability at most
`2 * exp(-(ε₀³ * c_A² / 64) * k)`. -/
theorem nibble_abs_survive_step
    {V : Type*} [Fintype V] [DecidableEq V] {m k : ℕ}
    (H : Uniform3Graph V)
    (edgeOf : Fin m → Finset V) (hedge_inj : Function.Injective edgeOf)
    (st : NibbleState V) (hinv : NibbleInv H st)
    (A₀ : Finset (Finset V)) (hA₀_sub : A₀ ⊆ H.edges) (hA₀_le : (A₀.card : ℝ) ≤ 2 * (k : ℝ) ^ 2)
    (D_t γ_t ε₀ c_A : ℝ) (t : ℕ)
    (hk_pos : (0 : ℝ) < (k : ℝ))
    (hε₀_pos : 0 < ε₀) (hε₀_le : ε₀ ≤ 1 / 120)
    (hcA_pos : 0 < c_A) (hcA_le : c_A ≤ 1)
    (hγ_nn : 0 ≤ γ_t) (hγ_le : γ_t ≤ 0.74 * ε₀)
    (ht_early : ((t + 1 : ℕ) : ℝ) * ε₀ ≤ 0.11)
    (hD_lo : 0.5 * (k : ℝ) ≤ D_t) (hD_hi : D_t ≤ 2 * (k : ℝ))
    (hD_ge100 : 100 ≤ D_t)
    (hdg : st.degGood D_t γ_t) (hns : st.stopped = false)
    (hAt_ge : absTarget ε₀ c_A k t ≤ ((A₀ ∩ st.E_rem).card : ℝ)) :
    let p_t : ℝ := ε₀ / D_t
    have hp0 : 0 ≤ p_t := div_nonneg (le_of_lt hε₀_pos) (by linarith)
    have hp1 : p_t ≤ 1 := by
      rw [div_le_one (by linarith)]; linarith
    let ν := bernoulliProd (fun _ : Fin m => p_t) (fun _ => hp0) (fun _ => hp1)
    ν.prob (fun step =>
      ((A₀ ∩ (st.stepRound edgeOf D_t γ_t step).E_rem).card : ℝ) < absTarget ε₀ c_A k (t + 1)) ≤
      2 * Real.exp (-((ε₀ ^ 3 * c_A ^ 2 / 64) * (k : ℝ))) := by
  classical
  intro p_t hp0 hp1 ν
  have hD_pos : 0 < D_t := by linarith
  have hpt_pos : 0 < p_t := div_pos hε₀_pos hD_pos
  have hpt_le : p_t ≤ 1 / 2 := by dsimp only [p_t]; rw [div_le_iff₀ hD_pos]; linarith
  let At : Finset (Finset V) := A₀ ∩ st.E_rem
  have hAt_subE : At ⊆ st.E_rem := Finset.inter_subset_right
  have hAt_subH : At ⊆ H.edges := Finset.Subset.trans Finset.inter_subset_left hA₀_sub
  have hAt_le2k2 : (At.card : ℝ) ≤ 2 * (k : ℝ) ^ 2 :=
    le_trans (by exact_mod_cast Finset.card_le_card Finset.inter_subset_left) hA₀_le
  -- Surviving count `f step = ((A₀ ∩ st'.E_rem).card : ℝ)`:
  let f (step : Fin m → Bool) : ℝ :=
    ((A₀ ∩ (st.stepRound edgeOf D_t γ_t step).E_rem).card : ℝ)
  have hf_eq : ∀ step, f step = ∑ e ∈ At,
      if ∀ i : Fin m, step i = true → edgeOf i ∈ st.E_rem → Disjoint e (edgeOf i) then (1 : ℝ) else 0 := by
    intro step
    have hcond : ¬ (st.stopped = true ∨ ¬ st.degGood D_t γ_t) := by simp [hns, hdg]
    have hE' : (st.stepRound edgeOf D_t γ_t step).E_rem =
        st.E_rem.filter fun e => ∀ u ∈ e, u ∈ st.V_rem \ (st.sampledSet edgeOf step).biUnion id := by
      unfold NibbleState.stepRound; simp [hcond]
    have hset : A₀ ∩ (st.stepRound edgeOf D_t γ_t step).E_rem =
        At.filter fun e => ∀ i : Fin m, step i = true → edgeOf i ∈ st.E_rem → Disjoint e (edgeOf i) := by
      rw [hE']; ext e; simp only [At, Finset.mem_inter, Finset.mem_filter]
      constructor
      · rintro ⟨he0, heE, hall⟩
        refine ⟨⟨he0, heE⟩, fun i hstep hiE => ?_⟩
        rw [Finset.disjoint_left]; intro u hue hui
        have := (Finset.mem_sdiff.mp (hall u hue)).2
        exact this (Finset.mem_biUnion.mpr ⟨edgeOf i,
          Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hstep, hiE⟩, rfl⟩, hui⟩)
      · rintro ⟨⟨he0, heE⟩, hdisj⟩
        refine ⟨he0, heE, fun u hue => Finset.mem_sdiff.mpr ⟨hinv.E_in_V e heE u hue, fun huS => ?_⟩⟩
        rcases Finset.mem_biUnion.mp huS with ⟨g, hgS, hug⟩
        rcases Finset.mem_image.mp hgS with ⟨i, hi, rfl⟩
        rcases Finset.mem_filter.mp hi with ⟨_, hstep, hiE⟩
        exact Finset.disjoint_left.mp (hdisj i hstep hiE) hue hug
    dsimp only [f]; rw [hset, Finset.card_filter, Nat.cast_sum]
    exact Finset.sum_congr rfl fun e _ => by split_ifs <;> norm_num
  -- Expectation lower bound: `E[f] ≥ absTarget (t+1) + 4 * ε₀² * c_A * k²`:
  have hEf_lo : absTarget ε₀ c_A k (t + 1) + 4 * ε₀ ^ 2 * c_A * (k : ℝ) ^ 2 ≤ ν.expect f := by
    rw [show f = fun step => ∑ e ∈ At,
      if ∀ i : Fin m, step i = true → edgeOf i ∈ st.E_rem → Disjoint e (edgeOf i) then (1 : ℝ) else 0 from
      funext hf_eq, ν.expect_sum]
    have hterm : ∀ e ∈ At,
        (1 - 3 * ε₀ ^ 2) * Real.exp (-3 * ε₀) ≤
          ν.expect (fun step => if ∀ i : Fin m, step i = true → edgeOf i ∈ st.E_rem → Disjoint e (edgeOf i)
            then (1 : ℝ) else 0) := by
      intro e heAt
      have heE : e ∈ st.E_rem := hAt_subE heAt
      have heH : e ∈ H.edges := hAt_subH heAt
      let Ie : Finset (Fin m) := Finset.univ.filter fun i => edgeOf i ∈ st.E_rem ∧ ¬ Disjoint e (edgeOf i)
      have hprob_e : ν.expect (fun step => if ∀ i : Fin m, step i = true → edgeOf i ∈ st.E_rem → Disjoint e (edgeOf i)
          then (1 : ℝ) else 0) = (1 - p_t) ^ Ie.card := by
        have heq : (fun step : Fin m → Bool =>
            if ∀ i : Fin m, step i = true → edgeOf i ∈ st.E_rem → Disjoint e (edgeOf i) then (1 : ℝ) else 0) =
            (fun step => if ∀ i ∈ Ie, step i = false then (1 : ℝ) else 0) := by
          ext step; congr 1; apply propext
          simp only [Ie, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · intro h i ⟨hiE, hnd⟩
            cases hb : step i
            · rfl
            · exact absurd (h i hb hiE) hnd
          · intro h i htrue hiE
            by_contra hnd; have := h i ⟨hiE, hnd⟩; rw [htrue] at this; cases this
        rw [heq, ← FinProb.prob_eq_expect_ite]
        rw [bernoulliProd_prob_all_false, Finset.prod_const]
      have hIe_le : (Ie.card : ℝ) ≤ 3 * (1 + γ_t) * D_t := by
        have hsub : Ie ⊆ e.biUnion fun u => Finset.univ.filter fun i => edgeOf i ∈ st.E_rem ∧ u ∈ edgeOf i := by
          intro i hi; rcases Finset.mem_filter.mp hi with ⟨_, hiE, hnd⟩
          rcases Finset.not_disjoint_iff.mp hnd with ⟨u, hue, hui⟩
          exact Finset.mem_biUnion.mpr ⟨u, hue, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hiE, hui⟩⟩
        have hnat : Ie.card ≤ ∑ u ∈ e, st.deg u := by
          refine le_trans (Finset.card_le_card hsub) (le_trans Finset.card_biUnion_le ?_)
          refine Finset.sum_le_sum fun u _ => ?_
          unfold NibbleState.deg
          exact Finset.card_le_card_of_injOn edgeOf
            (fun i hi => Finset.mem_filter.mpr (Finset.mem_filter.mp hi).2)
            (fun _ _ _ _ h => hedge_inj h)
        calc (Ie.card : ℝ) ≤ ∑ u ∈ e, (st.deg u : ℝ) := by exact_mod_cast hnat
          _ ≤ ∑ _u ∈ e, ((1 + γ_t) * D_t) :=
              Finset.sum_le_sum fun u hu => by linarith [(abs_le.mp (hdg u (hinv.E_in_V e heE u hu))).2]
          _ = (e.card : ℝ) * ((1 + γ_t) * D_t) := by rw [Finset.sum_const, nsmul_eq_mul]
          _ = 3 * (1 + γ_t) * D_t := by rw [H.card_three e heH]; ring
      rw [hprob_e]
      have h1 := exp_neg_nat_mul_le_pow hp0 hpt_le Ie.card
      have hmul : (Ie.card : ℝ) * (p_t + p_t ^ 2) ≤ 3 * ε₀ + 3 * ε₀ ^ 2 := by
        have hle1 := mul_le_mul_of_nonneg_right hIe_le (by positivity : 0 ≤ p_t + p_t ^ 2)
        have hring : 3 * (1 + γ_t) * D_t * (p_t + p_t ^ 2) =
            3 * ε₀ + 3 * γ_t * ε₀ + 3 * (1 + γ_t) * ε₀ ^ 2 / D_t := by
          dsimp only [p_t]; field_simp [ne_of_gt hD_pos]
        have hdiv : 3 * (1 + γ_t) * ε₀ ^ 2 / D_t ≤ 0.1 * ε₀ ^ 2 := by
          rw [div_le_iff₀ hD_pos]; nlinarith [sq_nonneg ε₀]
        nlinarith [sq_nonneg ε₀]
      have hexp_ge : Real.exp (-3 * ε₀) * Real.exp (-(3 * ε₀ ^ 2)) ≤ Real.exp (-((Ie.card : ℝ) * (p_t + p_t ^ 2))) := by
        rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
      have hlin : 1 - 3 * ε₀ ^ 2 ≤ Real.exp (-(3 * ε₀ ^ 2)) := by linarith [Real.add_one_le_exp (-(3 * ε₀ ^ 2))]
      have hmul2 := mul_le_mul_of_nonneg_left hlin (le_of_lt (Real.exp_pos (-3 * ε₀)))
      linarith
    have hsum_ge : (At.card : ℝ) * ((1 - 3 * ε₀ ^ 2) * Real.exp (-3 * ε₀)) ≤
        ∑ e ∈ At, ν.expect (fun step =>
          if ∀ i : Fin m, step i = true → edgeOf i ∈ st.E_rem → Disjoint e (edgeOf i) then (1 : ℝ) else 0) := by
      have := Finset.sum_le_sum hterm
      rwa [Finset.sum_const, nsmul_eq_mul] at this
    have hfac_nn : 0 ≤ (1 - 3 * ε₀ ^ 2) * Real.exp (-3 * ε₀) :=
      mul_nonneg (by nlinarith) (le_of_lt (Real.exp_pos _))
    have hmul1 := mul_le_mul_of_nonneg_right hAt_ge hfac_nn
    have hexp_comb : Real.exp (-3 * (t : ℝ) * ε₀) * Real.exp (-3 * ε₀) = Real.exp (-3 * ((t + 1 : ℕ) : ℝ) * ε₀) := by
      rw [← Real.exp_add]; congr 1; push_cast; ring
    have hexp_lo : 0.67 ≤ Real.exp (-3 * ((t + 1 : ℕ) : ℝ) * ε₀) := by
      have h1 := Real.add_one_le_exp (-3 * ((t + 1 : ℕ) : ℝ) * ε₀)
      linarith
    have hdiff_fac : (1 - 10 * ((t + 1 : ℕ) : ℝ) * ε₀ ^ 2) * Real.exp (-3 * ((t + 1 : ℕ) : ℝ) * ε₀) + 4 * ε₀ ^ 2 ≤
        (1 - 10 * (t : ℝ) * ε₀ ^ 2) * (1 - 3 * ε₀ ^ 2) * Real.exp (-3 * ((t + 1 : ℕ) : ℝ) * ε₀) := by
      have h1 : 7 * ε₀ ^ 2 ≤
          ((1 - 10 * (t : ℝ) * ε₀ ^ 2) * (1 - 3 * ε₀ ^ 2) - (1 - 10 * ((t + 1 : ℕ) : ℝ) * ε₀ ^ 2)) := by
        push_cast
        have hring : (1 - 10 * (t : ℝ) * ε₀ ^ 2) * (1 - 3 * ε₀ ^ 2) - (1 - 10 * ((t : ℝ) + 1) * ε₀ ^ 2) =
            7 * ε₀ ^ 2 + 30 * (t : ℝ) * ε₀ ^ 4 := by ring
        have hnn : 0 ≤ 30 * (t : ℝ) * ε₀ ^ 4 := by positivity
        linarith
      have h2 : 4 * ε₀ ^ 2 ≤ 7 * ε₀ ^ 2 * Real.exp (-3 * ((t + 1 : ℕ) : ℝ) * ε₀) := by
        nlinarith [sq_nonneg ε₀]
      nlinarith [Real.exp_pos (-3 * ((t + 1 : ℕ) : ℝ) * ε₀)]
    have hmul2 := mul_le_mul_of_nonneg_right hdiff_fac (by positivity : 0 ≤ c_A * (k : ℝ) ^ 2)
    have hring1 : absTarget ε₀ c_A k t * ((1 - 3 * ε₀ ^ 2) * Real.exp (-3 * ε₀)) =
        ((1 - 10 * (t : ℝ) * ε₀ ^ 2) * (1 - 3 * ε₀ ^ 2) * Real.exp (-3 * ((t + 1 : ℕ) : ℝ) * ε₀)) *
          (c_A * (k : ℝ) ^ 2) := by
      dsimp only [absTarget]; rw [← hexp_comb]; ring
    have hring2 : absTarget ε₀ c_A k (t + 1) + 4 * ε₀ ^ 2 * c_A * (k : ℝ) ^ 2 =
        ((1 - 10 * ((t + 1 : ℕ) : ℝ) * ε₀ ^ 2) * Real.exp (-3 * ((t + 1 : ℕ) : ℝ) * ε₀) + 4 * ε₀ ^ 2) *
          (c_A * (k : ℝ) ^ 2) := by
      dsimp only [absTarget]; ring
    linarith
  -- Bounded differences `c i ≤ 8 * k` and variance `W = ∑ p_t * c_i^2 ≤ 256 * ε₀ * k^3`:
  let c (i : Fin m) : ℝ :=
    if edgeOf i ∈ st.E_rem then ((At.filter fun e => ¬ Disjoint e (edgeOf i)).card : ℝ) else 0
  have hc0 : ∀ i, 0 ≤ c i := fun i => by dsimp only [c]; split_ifs <;> positivity
  have hcM : ∀ i, c i ≤ 8 * (k : ℝ) := by
    intro i; dsimp only [c]; split_ifs with hiE
    · have hiH : edgeOf i ∈ H.edges := hinv.E_sub hiE
      have hsub : (At.filter fun e => ¬ Disjoint e (edgeOf i)) ⊆
          (edgeOf i).biUnion fun u => st.E_rem.filter fun e => u ∈ e := by
        intro e he; rcases Finset.mem_filter.mp he with ⟨heAt, hnd⟩
        rcases Finset.not_disjoint_iff.mp hnd with ⟨u, hue, hui⟩
        exact Finset.mem_biUnion.mpr ⟨u, hui, Finset.mem_filter.mpr ⟨hAt_subE heAt, hue⟩⟩
      have hnat : (At.filter fun e => ¬ Disjoint e (edgeOf i)).card ≤ ∑ u ∈ edgeOf i, st.deg u :=
        le_trans (Finset.card_le_card hsub) Finset.card_biUnion_le
      calc ((At.filter _).card : ℝ) ≤ ∑ u ∈ edgeOf i, (st.deg u : ℝ) := by exact_mod_cast hnat
        _ ≤ ∑ _u ∈ edgeOf i, ((1 + γ_t) * D_t) :=
            Finset.sum_le_sum fun u hu => by linarith [(abs_le.mp (hdg u (hinv.E_in_V _ hiE u hu))).2]
        _ = ((edgeOf i).card : ℝ) * ((1 + γ_t) * D_t) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ = 3 * (1 + γ_t) * D_t := by rw [H.card_three _ hiH]; ring
        _ ≤ 8 * (k : ℝ) := by nlinarith
    · positivity
  have hdiff : ∀ step i, |f (Function.update step i true) - f (Function.update step i false)| ≤ c i := by
    intro step i
    rw [hf_eq, hf_eq, ← Finset.sum_sub_distrib]
    by_cases hiE : edgeOf i ∈ st.E_rem
    · have hzero : ∀ e ∈ At, Disjoint e (edgeOf i) →
          (if ∀ j, Function.update step i true j = true → edgeOf j ∈ st.E_rem → Disjoint e (edgeOf j) then (1 : ℝ) else 0) -
          (if ∀ j, Function.update step i false j = true → edgeOf j ∈ st.E_rem → Disjoint e (edgeOf j) then (1 : ℝ) else 0) = 0 := by
        intro e _ hdisj
        have heq : (∀ j, Function.update step i true j = true → edgeOf j ∈ st.E_rem → Disjoint e (edgeOf j)) ↔
            (∀ j, Function.update step i false j = true → edgeOf j ∈ st.E_rem → Disjoint e (edgeOf j)) := by
          constructor <;> intro h j hj hjE <;> by_cases hji : j = i
          · subst hji; exact hdisj
          · exact h j (by simpa [Function.update, hji] using hj) hjE
          · subst hji; exact hdisj
          · exact h j (by simpa [Function.update, hji] using hj) hjE
        simp only [heq, sub_self]
      rw [← Finset.sum_subset (Finset.filter_subset (fun e => ¬ Disjoint e (edgeOf i)) At)
        (fun e he hnf => hzero e he (by by_contra hnd; exact hnf (Finset.mem_filter.mpr ⟨he, hnd⟩)))]
      calc |∑ e ∈ At.filter (fun e => ¬ Disjoint e (edgeOf i)), _|
          ≤ ∑ e ∈ At.filter (fun e => ¬ Disjoint e (edgeOf i)), |_| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _e ∈ At.filter (fun e => ¬ Disjoint e (edgeOf i)), (1 : ℝ) :=
            Finset.sum_le_sum fun e _ => by split_ifs <;> norm_num
        _ = c i := by simp [c, hiE]
    · have hzero : ∀ e ∈ At,
          (if ∀ j, Function.update step i true j = true → edgeOf j ∈ st.E_rem → Disjoint e (edgeOf j) then (1 : ℝ) else 0) -
          (if ∀ j, Function.update step i false j = true → edgeOf j ∈ st.E_rem → Disjoint e (edgeOf j) then (1 : ℝ) else 0) = 0 := by
        intro e _
        have heq : (∀ j, Function.update step i true j = true → edgeOf j ∈ st.E_rem → Disjoint e (edgeOf j)) ↔
            (∀ j, Function.update step i false j = true → edgeOf j ∈ st.E_rem → Disjoint e (edgeOf j)) := by
          constructor <;> intro h j hj hjE
          · have hji : j ≠ i := fun h' => hiE (h' ▸ hjE)
            exact h j (by simpa [Function.update, hji] using hj) hjE
          · have hji : j ≠ i := fun h' => hiE (h' ▸ hjE)
            exact h j (by simpa [Function.update, hji] using hj) hjE
        simp only [heq, sub_self]
      rw [Finset.sum_eq_zero hzero]; simp [c, hiE]
  -- Double-count `∑_i c i ≤ 16 * k^3` and `W = ∑_i p_t * c i ^ 2 ≤ 256 * ε₀ * k^3`:
  have hsum_c : ∑ i : Fin m, c i ≤ 16 * (k : ℝ) ^ 3 := by
    have hnat : ∑ i : Fin m, (if edgeOf i ∈ st.E_rem then (At.filter fun e => ¬ Disjoint e (edgeOf i)).card else 0) =
        ∑ e ∈ At, (Finset.univ.filter fun i : Fin m => edgeOf i ∈ st.E_rem ∧ ¬ Disjoint e (edgeOf i)).card := by
      have h1 : ∀ i : Fin m, (if edgeOf i ∈ st.E_rem then (At.filter fun e => ¬ Disjoint e (edgeOf i)).card else 0) =
          ∑ e ∈ At, if edgeOf i ∈ st.E_rem ∧ ¬ Disjoint e (edgeOf i) then 1 else 0 := by
        intro i; by_cases hi : edgeOf i ∈ st.E_rem
        · simp [hi, Finset.card_filter]
        · simp [hi]
      simp_rw [h1]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun e _ => (Finset.card_filter _ _).symm
    have hcast : ∑ i : Fin m, c i =
        ∑ e ∈ At, ((Finset.univ.filter fun i : Fin m => edgeOf i ∈ st.E_rem ∧ ¬ Disjoint e (edgeOf i)).card : ℝ) := by
      have hpt : ∀ i : Fin m, c i =
          ((if edgeOf i ∈ st.E_rem then (At.filter fun e => ¬ Disjoint e (edgeOf i)).card else 0 : ℕ) : ℝ) := by
        intro i; dsimp only [c]; split_ifs <;> simp
      simp_rw [hpt]; exact_mod_cast hnat
    rw [hcast]
    have heach : ∀ e ∈ At,
        ((Finset.univ.filter fun i : Fin m => edgeOf i ∈ st.E_rem ∧ ¬ Disjoint e (edgeOf i)).card : ℝ) ≤ 8 * (k : ℝ) := by
      intro e heAt
      have heE : e ∈ st.E_rem := hAt_subE heAt
      have hsub : (Finset.univ.filter fun i : Fin m => edgeOf i ∈ st.E_rem ∧ ¬ Disjoint e (edgeOf i)) ⊆
          e.biUnion fun u => Finset.univ.filter fun i : Fin m => edgeOf i ∈ st.E_rem ∧ u ∈ edgeOf i := by
        intro i hi; rcases Finset.mem_filter.mp hi with ⟨_, hiE, hnd⟩
        rcases Finset.not_disjoint_iff.mp hnd with ⟨u, hue, hui⟩
        exact Finset.mem_biUnion.mpr ⟨u, hue, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hiE, hui⟩⟩
      have hnat2 : (Finset.univ.filter fun i : Fin m => edgeOf i ∈ st.E_rem ∧ ¬ Disjoint e (edgeOf i)).card ≤
          ∑ u ∈ e, st.deg u := by
        refine le_trans (Finset.card_le_card hsub) (le_trans Finset.card_biUnion_le ?_)
        refine Finset.sum_le_sum fun u _ => ?_
        unfold NibbleState.deg
        exact Finset.card_le_card_of_injOn edgeOf
          (fun i hi => Finset.mem_filter.mpr (Finset.mem_filter.mp hi).2)
          (fun _ _ _ _ h => hedge_inj h)
      calc ((Finset.univ.filter _).card : ℝ) ≤ ∑ u ∈ e, (st.deg u : ℝ) := by exact_mod_cast hnat2
        _ ≤ ∑ _u ∈ e, ((1 + γ_t) * D_t) :=
            Finset.sum_le_sum fun u hu => by linarith [(abs_le.mp (hdg u (hinv.E_in_V e heE u hu))).2]
        _ = (e.card : ℝ) * ((1 + γ_t) * D_t) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ = 3 * (1 + γ_t) * D_t := by rw [H.card_three e (hAt_subH heAt)]; ring
        _ ≤ 8 * (k : ℝ) := by nlinarith
    calc ∑ e ∈ At, _ ≤ ∑ _e ∈ At, (8 * (k : ℝ)) := Finset.sum_le_sum heach
      _ = (At.card : ℝ) * (8 * (k : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (2 * (k : ℝ) ^ 2) * (8 * (k : ℝ)) := mul_le_mul_of_nonneg_right hAt_le2k2 (by positivity)
      _ = 16 * (k : ℝ) ^ 3 := by ring
  let W : ℝ := ∑ i : Fin m, p_t * c i ^ 2
  have hW_le : W ≤ 256 * ε₀ * (k : ℝ) ^ 3 := by
    have hpt_le2 : p_t ≤ 2 * ε₀ / (k : ℝ) := by
      dsimp only [p_t]; rw [div_le_div_iff₀ hD_pos hk_pos]; nlinarith
    have h1 : ∑ i : Fin m, c i ^ 2 ≤ 8 * (k : ℝ) * (16 * (k : ℝ) ^ 3) := by
      calc ∑ i : Fin m, c i ^ 2 ≤ ∑ i : Fin m, 8 * (k : ℝ) * c i :=
            Finset.sum_le_sum fun i _ => by
              have := hc0 i; have := hcM i; nlinarith [sq (c i)]
        _ = 8 * (k : ℝ) * ∑ i : Fin m, c i := (Finset.mul_sum _ _ _).symm
        _ ≤ 8 * (k : ℝ) * (16 * (k : ℝ) ^ 3) := mul_le_mul_of_nonneg_left hsum_c (by positivity)
    calc W = p_t * ∑ i : Fin m, c i ^ 2 := by dsimp only [W]; rw [← Finset.mul_sum]
      _ ≤ (2 * ε₀ / (k : ℝ)) * (8 * (k : ℝ) * (16 * (k : ℝ) ^ 3)) :=
          mul_le_mul hpt_le2 h1 (Finset.sum_nonneg fun i _ => sq_nonneg _) (by positivity)
      _ = 256 * ε₀ * (k : ℝ) ^ 3 := by field_simp [ne_of_gt hk_pos]; ring
  -- Check `W > 0` (since `At.Nonempty` and `p_t > 0`, or handle `W = 0` cleanly!):
  by_cases hW_pos : 0 < W
  · let δ : ℝ := 4 * ε₀ ^ 2 * c_A * (k : ℝ) ^ 2
    have hδ_pos : 0 < δ := by dsimp only [δ]; positivity
    have hbm := bernoulliProd_bernstein_mcdiarmid (fun _ : Fin m => p_t) (fun _ => hp0) (fun _ => hp1)
      f c (8 * (k : ℝ)) hc0 hcM (by positivity) hdiff hδ_pos hW_pos
    dsimp only at hbm
    have hmono : ν.prob (fun step => f step < absTarget ε₀ c_A k (t + 1)) ≤
        ν.prob (fun step => δ ≤ |f step - ν.expect f|) :=
      ν.prob_mono fun step hlt => by
        have : δ ≤ ν.expect f - f step := by dsimp only [δ]; linarith
        linarith [neg_le_abs (f step - ν.expect f)]
    have hmin_ge : (ε₀ ^ 3 * c_A ^ 2 / 64) * (k : ℝ) ≤
        min (δ ^ 2 / (4 * W)) (δ / (2 * (8 * (k : ℝ)))) := by
      refine le_min ?_ ?_
      · rw [le_div_iff₀ (by linarith : 0 < 4 * W)]
        have hmul := mul_le_mul_of_nonneg_left (show 4 * W ≤ 1024 * ε₀ * (k : ℝ) ^ 3 by linarith)
          (by positivity : 0 ≤ (ε₀ ^ 3 * c_A ^ 2 / 64) * (k : ℝ))
        have hring : (ε₀ ^ 3 * c_A ^ 2 / 64) * (k : ℝ) * (1024 * ε₀ * (k : ℝ) ^ 3) = δ ^ 2 := by
          dsimp only [δ]; ring
        linarith
      · rw [le_div_iff₀ (by positivity)]
        dsimp only [δ]
        have h1 : ε₀ ^ 3 * c_A ^ 2 ≤ 16 * ε₀ ^ 2 * c_A := by
          have : ε₀ * c_A ≤ 1 := by nlinarith
          nlinarith [sq_nonneg ε₀, sq_nonneg c_A]
        nlinarith [sq_nonneg (k : ℝ)]
    refine le_trans hmono (le_trans hbm ?_)
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by norm_num)
  · -- If `W = 0`, then `c i = 0` for all `i`, so `f` is constant `= ν.expect f > absTarget (t+1)`!
    have hW0 : W = 0 := le_antisymm (not_lt.mp hW_pos) (Finset.sum_nonneg fun i _ => mul_nonneg hp0 (sq_nonneg _))
    have hc_zero : ∀ i, c i = 0 := by
      intro i
      have hterm0 : p_t * c i ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => mul_nonneg hp0 (sq_nonneg _))).mp hW0 i (Finset.mem_univ i)
      have hsq0 : c i ^ 2 = 0 := (mul_eq_zero.mp hterm0).resolve_left (ne_of_gt hpt_pos)
      exact sq_eq_zero_iff.mp hsq0
    have hconst : ∀ step, f step = f (fun _ => false) := by
      intro step
      have hgen : ∀ (n_idx : ℕ) (ω₁ ω₂ : Fin m → Bool),
          (∀ j : Fin m, n_idx ≤ j.1 → ω₁ j = ω₂ j) → f ω₁ = f ω₂ := by
        intro n_idx
        induction n_idx with
        | zero => intro ω₁ ω₂ h; congr 1; ext j; exact h j (Nat.zero_le _)
        | succ n_idx ih =>
          intro ω₁ ω₂ h
          by_cases hn : n_idx < m
          · let i₀ : Fin m := ⟨n_idx, hn⟩
            have heq1 : f ω₁ = f (Function.update ω₁ i₀ (ω₂ i₀)) := by
              have hd := hdiff ω₁ i₀; rw [hc_zero i₀] at hd
              have htf : f (Function.update ω₁ i₀ true) = f (Function.update ω₁ i₀ false) :=
                sub_eq_zero.mp (abs_nonpos_iff.mp hd)
              cases h1 : ω₁ i₀ <;> cases h2 : ω₂ i₀
              · rw [← h1, Function.update_eq_self]
              · have := htf.symm; rwa [← h1, Function.update_eq_self] at this
              · rwa [← h1, Function.update_eq_self] at htf
              · rw [← h1, Function.update_eq_self]
            rw [heq1]
            apply ih
            intro j hj
            by_cases hji : j = i₀
            · subst hji; simp [Function.update]
            · simp only [Function.update, hji, ↓reduceDIte]
              have hne : j.1 ≠ n_idx := fun h => hji (Fin.ext h)
              exact h j (by omega)
          · apply ih; intro j hj; exact h j (by omega)
      exact hgen m step (fun _ => false) (fun j hj => absurd j.2 (not_lt.mpr hj))
    have hEf_eq : ν.expect f = f (fun _ => false) := by
      unfold FinProb.expect
      have h1 : ∑ step, ν.weight step * f step = f (fun _ => false) * ∑ step, ν.weight step := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun step _ => by rw [hconst step]; ring
      rw [h1, ν.sum_one, mul_one]
    have hprob0 : ν.prob (fun step => f step < absTarget ε₀ c_A k (t + 1)) = 0 := by
      unfold FinProb.prob; rw [Finset.sum_filter]
      refine Finset.sum_eq_zero fun step _ => ?_
      split_ifs with hlt
      · exfalso; rw [hconst step, ← hEf_eq] at hlt
        have : 0 < 4 * ε₀ ^ 2 * c_A * (k : ℝ) ^ 2 := by positivity
        linarith
      · rfl
    rw [hprob0]; positivity

set_option maxHeartbeats 600000 in
/-- **Single-round absorber harvest (`nibble_abs_harvest_step`):**
Using two-stage conditioning (`bernoulliProd_two_stage_prob`) + `bernoulliProd_bernstein_mcdiarmid`,
proves that conditioned on `degGood D_t γ_t` and `0.73 * c_A * k² ≤ |A_t|`, the number of
isolated absorbers harvested in one round `|(st.isolatedSet edgeOf step ∩ A_t)|` is at least
`0.08 * c_A * ε₀ * k` with failure probability at most
`2 * exp(-(c_A² * ε₀ / 5000) * k) + 2 * exp(-(c_A * ε₀² / 400) * k)`. -/
theorem nibble_abs_harvest_step
    {V : Type*} [Fintype V] [DecidableEq V] {m k : ℕ}
    (H : Uniform3Graph V)
    (edgeOf : Fin m → Finset V) (hedge_inj : Function.Injective edgeOf)
    (hedge_surj : ∀ e ∈ H.edges, ∃ i : Fin m, edgeOf i = e)
    (st : NibbleState V) (hinv : NibbleInv H st)
    (A₀ : Finset (Finset V)) (hA₀_sub : A₀ ⊆ H.edges) (hA₀_le : (A₀.card : ℝ) ≤ 2 * (k : ℝ) ^ 2)
    (D_t γ_t ε₀ c_A : ℝ)
    (hk_pos : (0 : ℝ) < (k : ℝ))
    (hε₀_pos : 0 < ε₀) (hε₀_le : ε₀ ≤ 1 / 120)
    (hcA_pos : 0 < c_A) (hcA_le : c_A ≤ 1)
    (_hγ_nn : 0 ≤ γ_t) (hγ_le : γ_t ≤ 1 / 10)
    (hD_lo : 0.5 * (k : ℝ) ≤ D_t) (hD_hi : D_t ≤ 2 * (k : ℝ))
    (hdg : st.degGood D_t γ_t)
    (hAt_ge : 0.73 * c_A * (k : ℝ) ^ 2 ≤ ((A₀ ∩ st.E_rem).card : ℝ)) :
    let p_t : ℝ := ε₀ / D_t
    have hp0 : 0 ≤ p_t := div_nonneg (le_of_lt hε₀_pos) (by linarith)
    have hp1 : p_t ≤ 1 := by
      have hD_pos : 0 < D_t := by linarith
      rw [div_le_one hD_pos]
      -- Note `D_t ≥ 0.5 * k` and `At.card ≥ 0.73 * c_A * k^2 > 0`, while `ε₀ ≤ 1/120` and `1 ≤ D_t` if `k ≥ 2`?
      -- Wait: `D_t ≥ 100` is even cleaner; let's check using `hAt_ge` & `hA₀_le`? Actually `k ≥ 1` gives `D_t ≥ 0.5 ≥ 1/120 ≥ ε₀`!
      have hk1 : (1 : ℝ) ≤ (k : ℝ) := by
        have hk_nat : 0 < k := by exact_mod_cast hk_pos
        exact_mod_cast hk_nat
      linarith
    let ν := bernoulliProd (fun _ : Fin m => p_t) (fun _ => hp0) (fun _ => hp1)
    ν.prob (fun step =>
      ((st.isolatedSet edgeOf step ∩ (A₀ ∩ st.E_rem)).card : ℝ) < 0.08 * c_A * ε₀ * (k : ℝ)) ≤
      2 * Real.exp (-((c_A ^ 2 * ε₀ / 5000) * (k : ℝ))) +
      2 * Real.exp (-((c_A * ε₀ ^ 2 / 400) * (k : ℝ))) := by
  classical
  intro p_t hp0 hp1 ν
  have hD_pos : 0 < D_t := by linarith
  have hpt_pos : 0 < p_t := div_pos hε₀_pos hD_pos
  let At : Finset (Finset V) := A₀ ∩ st.E_rem
  have hAt_subE : At ⊆ st.E_rem := Finset.inter_subset_right
  have hAt_subH : At ⊆ H.edges := Finset.Subset.trans Finset.inter_subset_left hA₀_sub
  have hAt_le2k2 : (At.card : ℝ) ≤ 2 * (k : ℝ) ^ 2 :=
    le_trans (by exact_mod_cast Finset.card_le_card Finset.inter_subset_left) hA₀_le
  -- Partition `Fin m` into `I_A = {i | edgeOf i ∈ At}` (`Fin m₁`) and `I_Aᶜ` (`Fin m₂`):
  let IA : Finset (Fin m) := Finset.univ.filter fun i => edgeOf i ∈ At
  let IB : Finset (Fin m) := Finset.univ.filter fun i => edgeOf i ∉ At
  have hIA_card : IA.card = At.card := by
    have hEq : At = IA.image edgeOf := by
      ext e; simp only [IA, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro he; rcases hedge_surj e (hAt_subH he) with ⟨i, rfl⟩; exact ⟨i, he, rfl⟩
      · rintro ⟨i, hi, rfl⟩; exact hi
    rw [hEq, Finset.card_image_of_injective _ hedge_inj]
  let m₁ : ℕ := IA.card
  let m₂ : ℕ := IB.card
  let eA : Fin m₁ ≃ {i : Fin m // i ∈ IA} := (Fintype.equivFinOfCardEq (Fintype.card_coe IA)).symm
  let eB : Fin m₂ ≃ {i : Fin m // i ∈ IB} := (Fintype.equivFinOfCardEq (Fintype.card_coe IB)).symm
  let e : Fin m₁ ⊕ Fin m₂ ≃ Fin m :=
    { toFun := fun x => match x with | Sum.inl a => (eA a).1 | Sum.inr b => (eB b).1
      invFun := fun i =>
        if h : i ∈ IA then Sum.inl (eA.symm ⟨i, h⟩)
        else Sum.inr (eB.symm ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun hi =>
          h (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩)⟩⟩)
      left_inv := fun x => by
        rcases x with a | b
        · have ha : (eA a).1 ∈ IA := (eA a).2
          simp [ha]
        · have hb : (eB b).1 ∉ IA := by
            have := (Finset.mem_filter.mp (eB b).2).2
            intro h; exact this (Finset.mem_filter.mp h).2
          simp [hb]
      right_inv := fun i => by
        by_cases h : i ∈ IA <;> simp [h] }
  let edgeA (a : Fin m₁) : Finset V := edgeOf (e (Sum.inl a))
  let edgeB (b : Fin m₂) : Finset V := edgeOf (e (Sum.inr b))
  have hedgeA_mem : ∀ a : Fin m₁, edgeA a ∈ At := fun a => (Finset.mem_filter.mp (eA a).2).2
  have hedgeB_notMem : ∀ b : Fin m₂, edgeB b ∉ At := fun b => (Finset.mem_filter.mp (eB b).2).2
  have hedgeA_inj : Function.Injective edgeA := fun a₁ a₂ h => by
    have := e.injective (hedge_inj h); cases this; rfl
  have hedgeB_inj : Function.Injective edgeB := fun b₁ b₂ h => by
    have := e.injective (hedge_inj h); cases this; rfl
  -- Stage 1: Internally isolated set `Iin ω₁` in `Fin m₁`:
  let Iin (ω₁ : Fin m₁ → Bool) : Finset (Fin m₁) :=
    Finset.univ.filter fun a => ω₁ a = true ∧
      ∀ a' : Fin m₁, ω₁ a' = true → a' ≠ a → Disjoint (edgeA a) (edgeA a')
  let Good₁ (ω₁ : Fin m₁ → Bool) : Prop :=
    0.09 * c_A * ε₀ * (k : ℝ) ≤ ((Iin ω₁).card : ℝ)
  let μ₁ := bernoulliProd (fun _ : Fin m₁ => p_t) (fun _ => hp0) (fun _ => hp1)
  -- Stage 1 failure bound: `P(¬ Good₁) ≤ 2 * exp(-(c_A² * ε₀ / 5000) * k)`:
  have hStage1 : μ₁.prob (fun ω₁ => ¬ Good₁ ω₁) ≤ 2 * Real.exp (-((c_A ^ 2 * ε₀ / 5000) * (k : ℝ))) := by
    let g₁ (ω₁ : Fin m₁ → Bool) : ℝ := ((Iin ω₁).card : ℝ)
    -- Expectation `E[g₁] ≥ 0.32 * c_A * ε₀ * k`:
    have hEg₁ : 0.32 * c_A * ε₀ * (k : ℝ) ≤ μ₁.expect g₁ := by
      have hsum : ∀ ω₁, g₁ ω₁ = ∑ a : Fin m₁,
          if ω₁ a = true ∧ ∀ a' : Fin m₁, ω₁ a' = true → a' ≠ a → Disjoint (edgeA a) (edgeA a')
          then (1 : ℝ) else 0 := by
        intro ω₁; dsimp only [g₁, Iin]; rw [Finset.card_filter, Nat.cast_sum]
        exact Finset.sum_congr rfl fun a _ => by split_ifs <;> norm_num
      rw [show g₁ = fun ω₁ => ∑ a : Fin m₁,
        if ω₁ a = true ∧ ∀ a' : Fin m₁, ω₁ a' = true → a' ≠ a → Disjoint (edgeA a) (edgeA a')
        then (1 : ℝ) else 0 from funext hsum, μ₁.expect_sum]
      have hterm : ∀ a : Fin m₁, 0.9 * p_t ≤
          μ₁.expect (fun ω₁ => if ω₁ a = true ∧ ∀ a' : Fin m₁, ω₁ a' = true → a' ≠ a → Disjoint (edgeA a) (edgeA a')
            then (1 : ℝ) else 0) := by
        intro a
        let Nbr : Finset (Fin m₁) := Finset.univ.filter fun a' => a' ≠ a ∧ ¬ Disjoint (edgeA a) (edgeA a')
        have ha_not_Nbr : a ∉ Nbr := by simp [Nbr]
        have hprob_a : μ₁.expect (fun ω₁ => if ω₁ a = true ∧ ∀ a' : Fin m₁, ω₁ a' = true → a' ≠ a → Disjoint (edgeA a) (edgeA a')
            then (1 : ℝ) else 0) = p_t * (1 - p_t) ^ Nbr.card := by
          let gf : Fin m₁ → Bool → ℝ := fun j x =>
            if j = a then (if x = true then 1 else 0)
            else if j ∈ Nbr then (if x = false then 1 else 0)
            else 1
          have hpt : ∀ ω₁ : Fin m₁ → Bool,
              (if ω₁ a = true ∧ ∀ a' : Fin m₁, ω₁ a' = true → a' ≠ a → Disjoint (edgeA a) (edgeA a')
                then (1 : ℝ) else 0) = ∏ j : Fin m₁, gf j (ω₁ j) := by
            intro ω₁
            rw [← Finset.prod_subset (Finset.subset_univ (insert a Nbr))]
            · rw [Finset.prod_insert ha_not_Nbr]
              have hfa : gf a (ω₁ a) = if ω₁ a = true then 1 else 0 := by simp [gf]
              have hfN : ∏ j ∈ Nbr, gf j (ω₁ j) = if ∀ j ∈ Nbr, ω₁ j = false then 1 else 0 := by
                split_ifs with hall
                · exact Finset.prod_eq_one fun j hj => by
                    have hja : j ≠ a := (Finset.mem_filter.mp hj).2.1
                    simp [gf, hja, hj, hall j hj]
                · push Not at hall; rcases hall with ⟨j₀, hj₀, hne⟩
                  have hja : j₀ ≠ a := (Finset.mem_filter.mp hj₀).2.1
                  exact Finset.prod_eq_zero hj₀ (by simp [gf, hja, hj₀, hne])
              rw [hfa, hfN]
              have hiff : (ω₁ a = true ∧ ∀ a' : Fin m₁, ω₁ a' = true → a' ≠ a → Disjoint (edgeA a) (edgeA a')) ↔
                  (ω₁ a = true ∧ ∀ j ∈ Nbr, ω₁ j = false) := by
                constructor
                · rintro ⟨ha1, hdisj⟩; refine ⟨ha1, fun j hj => ?_⟩
                  rcases (Finset.mem_filter.mp hj).2 with ⟨hja, hnd⟩
                  cases h : ω₁ j with
                  | false => rfl
                  | true => exact absurd (hdisj j h hja) hnd
                · rintro ⟨ha1, hall⟩; refine ⟨ha1, fun a' ha' hne => ?_⟩
                  by_contra hnd
                  have := hall a' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne, hnd⟩)
                  rw [ha'] at this; cases this
              have hlhs : (if ω₁ a = true ∧ ∀ a' : Fin m₁, ω₁ a' = true → a' ≠ a → Disjoint (edgeA a) (edgeA a')
                  then (1 : ℝ) else 0) = if ω₁ a = true ∧ ∀ j ∈ Nbr, ω₁ j = false then (1 : ℝ) else 0 := by
                congr 1; exact propext hiff
              rw [hlhs]
              by_cases h1 : ω₁ a = true <;> by_cases h2 : ∀ j ∈ Nbr, ω₁ j = false <;>
                simp [h1, h2]
            · intro j _ hj
              simp only [Finset.mem_insert, not_or] at hj
              simp [gf, hj.1, hj.2]
          simp_rw [hpt]; dsimp only [μ₁]; rw [bernoulliProd_expect_prod]
          rw [← Finset.prod_subset (Finset.subset_univ (insert a Nbr))]
          · rw [Finset.prod_insert ha_not_Nbr]
            have h1 : p_t * gf a true + (1 - p_t) * gf a false = p_t := by simp [gf]
            have h2 : ∏ j ∈ Nbr, (p_t * gf j true + (1 - p_t) * gf j false) = (1 - p_t) ^ Nbr.card := by
              rw [← Finset.prod_const]
              exact Finset.prod_congr rfl fun j hj => by
                have hja : j ≠ a := (Finset.mem_filter.mp hj).2.1
                simp [gf, hja, hj]
            rw [h1, h2]
          · intro j _ hj; simp only [Finset.mem_insert, not_or] at hj; simp [gf, hj.1, hj.2]
        have hNbr_le : (Nbr.card : ℝ) ≤ 3.3 * D_t := by
          have haE : edgeA a ∈ st.E_rem := hAt_subE (hedgeA_mem a)
          have hsub : Nbr ⊆ (edgeA a).biUnion fun u => Finset.univ.filter fun a' : Fin m₁ => u ∈ edgeA a' := by
            intro a' ha'; rcases (Finset.mem_filter.mp ha').2 with ⟨_, hnd⟩
            rcases Finset.not_disjoint_iff.mp hnd with ⟨u, hu1, hu2⟩
            exact Finset.mem_biUnion.mpr ⟨u, hu1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu2⟩⟩
          have hnat : Nbr.card ≤ ∑ u ∈ edgeA a, st.deg u := by
            refine le_trans (Finset.card_le_card hsub) (le_trans Finset.card_biUnion_le ?_)
            refine Finset.sum_le_sum fun u _ => ?_
            unfold NibbleState.deg
            exact Finset.card_le_card_of_injOn edgeA
              (fun a' ha' => Finset.mem_filter.mpr ⟨hAt_subE (hedgeA_mem a'), (Finset.mem_filter.mp ha').2⟩)
              (fun _ _ _ _ h => hedgeA_inj h)
          calc (Nbr.card : ℝ) ≤ ∑ u ∈ edgeA a, (st.deg u : ℝ) := by exact_mod_cast hnat
            _ ≤ ∑ _u ∈ edgeA a, ((1 + γ_t) * D_t) :=
                Finset.sum_le_sum fun u hu => by linarith [(abs_le.mp (hdg u (hinv.E_in_V _ haE u hu))).2]
            _ = ((edgeA a).card : ℝ) * ((1 + γ_t) * D_t) := by rw [Finset.sum_const, nsmul_eq_mul]
            _ = 3 * (1 + γ_t) * D_t := by rw [H.card_three _ (hAt_subH (hedgeA_mem a))]; ring
            _ ≤ 3.3 * D_t := by nlinarith
        rw [hprob_a]
        -- Bernoulli inequality: `1 - Nbr.card * p_t ≤ (1 - p_t)^Nbr.card`:
        have hbern : 1 - (Nbr.card : ℝ) * p_t ≤ (1 - p_t) ^ Nbr.card := by
          have := one_add_mul_le_pow (a := -p_t) (by linarith : (-2 : ℝ) ≤ -p_t) Nbr.card
          rw [show 1 + (-p_t) = 1 - p_t by ring] at this
          linarith [show 1 + (Nbr.card : ℝ) * (-p_t) = 1 - (Nbr.card : ℝ) * p_t by ring]
        have hNp : (Nbr.card : ℝ) * p_t ≤ 0.1 := by
          have h1 := mul_le_mul_of_nonneg_right hNbr_le hp0
          have hring : 3.3 * D_t * p_t = 3.3 * ε₀ := by dsimp only [p_t]; field_simp [ne_of_gt hD_pos]
          linarith
        nlinarith
      have hsum_ge : (m₁ : ℝ) * (0.9 * p_t) ≤ ∑ a : Fin m₁, μ₁.expect (fun ω₁ =>
          if ω₁ a = true ∧ ∀ a' : Fin m₁, ω₁ a' = true → a' ≠ a → Disjoint (edgeA a) (edgeA a') then (1 : ℝ) else 0) := by
        have := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin m₁))) fun a _ => hterm a
        rwa [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
      have hm1_eq : (m₁ : ℝ) = (At.card : ℝ) := by exact_mod_cast hIA_card
      have hpt_lo : ε₀ / (2 * (k : ℝ)) ≤ p_t := by
        dsimp only [p_t]; exact div_le_div_of_nonneg_left (le_of_lt hε₀_pos) hD_pos hD_hi
      have hmul : 0.73 * c_A * (k : ℝ) ^ 2 * (0.9 * (ε₀ / (2 * (k : ℝ)))) ≤ (m₁ : ℝ) * (0.9 * p_t) := by
        rw [hm1_eq]
        exact mul_le_mul hAt_ge (by linarith) (by positivity) (by positivity)
      have hring : 0.73 * c_A * (k : ℝ) ^ 2 * (0.9 * (ε₀ / (2 * (k : ℝ)))) = 0.3285 * c_A * ε₀ * (k : ℝ) := by
        field_simp [ne_of_gt hk_pos]; ring
      nlinarith
    -- Bounded differences: flipping `ω₁ a` changes `|Iin|` by at most `4`:
    have hdiff₁ : ∀ ω₁ a, |g₁ (Function.update ω₁ a true) - g₁ (Function.update ω₁ a false)| ≤ 4 := by
      intro ω₁ a
      let S_t := Iin (Function.update ω₁ a true)
      let S_f := Iin (Function.update ω₁ a false)
      -- Every `b ∈ S_t` with `b ≠ a` lies in `S_f`!
      have hsub1 : S_t.erase a ⊆ S_f := by
        intro b hb
        rcases Finset.mem_erase.mp hb with ⟨hba, hbSt⟩
        rcases (Finset.mem_filter.mp hbSt).2 with ⟨hb1, hdisj⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [Function.update, hba] using hb1, ?_⟩
        intro b' hb' hbb'
        have hb'a : b' ≠ a := by intro h; subst h; simp [Function.update] at hb'
        exact hdisj b' (by simpa [Function.update, hb'a] using hb') hbb'
      -- Every `b ∈ S_f \ S_t` must intersect `edgeA a`, and `S_f` is a matching, so `(S_f \ S_t).card ≤ 3`!
      have hsub2 : (S_f \ S_t).card ≤ 3 := by
        have hdisj_Sf : ∀ b₁ ∈ S_f, ∀ b₂ ∈ S_f, b₁ ≠ b₂ → Disjoint (edgeA b₁) (edgeA b₂) := by
          intro b₁ h1 b₂ h2 hne
          exact (Finset.mem_filter.mp h1).2.2 b₂ (Finset.mem_filter.mp h2).2.1 hne.symm
        have hhit : ∀ b ∈ S_f \ S_t, ¬ Disjoint (edgeA a) (edgeA b) := by
          intro b hb
          rcases Finset.mem_sdiff.mp hb with ⟨hbSf, hbnotSt⟩
          rcases (Finset.mem_filter.mp hbSf).2 with ⟨hb1, hdisj⟩
          have hba : b ≠ a := by intro h; subst h; simp [Function.update] at hb1
          by_contra hda
          apply hbnotSt
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [Function.update, hba] using hb1, ?_⟩
          intro b' hb' hbb'
          by_cases hb'a : b' = a
          · subst hb'a; exact hda.symm
          · exact hdisj b' (by simpa [Function.update, hb'a] using hb') hbb'
        -- Map each `b ∈ S_f \ S_t` to a vertex `u ∈ edgeA a ∩ edgeA b` (injective since `S_f` is a matching!):
        let pickU : Fin m₁ → V := fun b =>
          if h : b ∈ S_f \ S_t then Classical.choose (Finset.not_disjoint_iff.mp (hhit b h))
          else Classical.choose (Finset.card_pos.mp (by rw [H.card_three _ (hAt_subH (hedgeA_mem a))]; omega))
        have hcard_le : (S_f \ S_t).card ≤ (edgeA a).card := by
          refine Finset.card_le_card_of_injOn pickU ?_ ?_
          · intro b hb
            have hb' : b ∈ S_f \ S_t := hb
            simp only [pickU, hb', ↓reduceDIte]
            exact (Classical.choose_spec (Finset.not_disjoint_iff.mp (hhit b hb'))).1
          · intro b₁ h1 b₂ h2 heq
            by_contra hne
            have h1' : b₁ ∈ S_f \ S_t := h1
            have h2' : b₂ ∈ S_f \ S_t := h2
            simp only [pickU, h1', h2', ↓reduceDIte] at heq
            have hu1 := (Classical.choose_spec (Finset.not_disjoint_iff.mp (hhit b₁ h1'))).2
            have hu2 := (Classical.choose_spec (Finset.not_disjoint_iff.mp (hhit b₂ h2'))).2
            exact Finset.disjoint_left.mp (hdisj_Sf b₁ (Finset.mem_sdiff.mp h1').1 b₂ (Finset.mem_sdiff.mp h2').1 hne)
              hu1 (heq ▸ hu2)
        exact le_trans hcard_le (by rw [H.card_three _ (hAt_subH (hedgeA_mem a))])
      have hle1 : S_t.card ≤ S_f.card + 1 := by
        have := Finset.card_le_card hsub1
        have := Finset.card_erase_le (a := a) (s := S_t)
        by_cases ha : a ∈ S_t
        · have := Finset.card_erase_of_mem ha; omega
        · rw [Finset.erase_eq_of_notMem ha] at *; omega
      have hle2 : S_f.card ≤ S_t.card + 3 := by
        have h1 : S_f ⊆ S_t ∪ (S_f \ S_t) := fun x hx => by
          by_cases h : x ∈ S_t; exact Finset.mem_union_left _ h
          exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hx, h⟩)
        have := le_trans (Finset.card_le_card h1) (Finset.card_union_le _ _)
        omega
      dsimp only [g₁]
      change |((S_t.card : ℝ) - (S_f.card : ℝ))| ≤ 4
      have hr1 : (S_t.card : ℝ) ≤ (S_f.card : ℝ) + 1 := by exact_mod_cast hle1
      have hr2 : (S_f.card : ℝ) ≤ (S_t.card : ℝ) + 3 := by exact_mod_cast hle2
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    -- Variance `W₁ = ∑ p_t * 16 = 16 * p_t * m₁ ≤ 64 * ε₀ * k` and `W₁ > 0` (`m₁ > 0`):
    have hm1_pos : (0 : ℝ) < (m₁ : ℝ) := by
      have hm1_eq : (m₁ : ℝ) = (At.card : ℝ) := by exact_mod_cast hIA_card
      rw [hm1_eq]
      have hpos_rhs : 0 < 0.73 * c_A * (k : ℝ) ^ 2 := by positivity
      linarith
    have hW1_eq : ∑ _a : Fin m₁, p_t * (4 : ℝ) ^ 2 = 16 * p_t * (m₁ : ℝ) := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    have hW1_pos : 0 < ∑ _a : Fin m₁, p_t * (4 : ℝ) ^ 2 := by rw [hW1_eq]; positivity
    have hW1_le : ∑ _a : Fin m₁, p_t * (4 : ℝ) ^ 2 ≤ 64 * ε₀ * (k : ℝ) := by
      rw [hW1_eq]
      have hm1_le : (m₁ : ℝ) ≤ 2 * (k : ℝ) ^ 2 := by rw [show (m₁ : ℝ) = (At.card : ℝ) by exact_mod_cast hIA_card]; exact hAt_le2k2
      have hpt_hi : p_t ≤ 2 * ε₀ / (k : ℝ) := by
        dsimp only [p_t]; rw [div_le_div_iff₀ hD_pos hk_pos]; nlinarith
      calc 16 * p_t * (m₁ : ℝ) ≤ 16 * (2 * ε₀ / (k : ℝ)) * (2 * (k : ℝ) ^ 2) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hpt_hi (by norm_num)) hm1_le (le_of_lt hm1_pos) (by positivity)
        _ = 64 * ε₀ * (k : ℝ) := by field_simp [ne_of_gt hk_pos]; ring
    let δ₁ : ℝ := 0.23 * c_A * ε₀ * (k : ℝ)
    have hδ₁_pos : 0 < δ₁ := by positivity
    have hbm := bernoulliProd_bernstein_mcdiarmid (fun _ : Fin m₁ => p_t) (fun _ => hp0) (fun _ => hp1)
      g₁ (fun _ => 4) 4 (fun _ => by norm_num) (fun _ => le_rfl) (by norm_num) hdiff₁ hδ₁_pos hW1_pos
    dsimp only at hbm
    have hmono : μ₁.prob (fun ω₁ => ¬ Good₁ ω₁) ≤ μ₁.prob (fun ω₁ => δ₁ ≤ |g₁ ω₁ - μ₁.expect g₁|) :=
      μ₁.prob_mono fun ω₁ hbad => by
        dsimp only [Good₁] at hbad; push Not at hbad
        have : δ₁ ≤ μ₁.expect g₁ - g₁ ω₁ := by dsimp only [δ₁, g₁]; linarith
        linarith [neg_le_abs (g₁ ω₁ - μ₁.expect g₁)]
    have hmin_ge : (c_A ^ 2 * ε₀ / 5000) * (k : ℝ) ≤
        min (δ₁ ^ 2 / (4 * ∑ _a : Fin m₁, p_t * (4 : ℝ) ^ 2)) (δ₁ / (2 * 4)) := by
      refine le_min ?_ ?_
      · rw [le_div_iff₀ (by positivity)]
        have hmul := mul_le_mul_of_nonneg_left (show 4 * ∑ _a : Fin m₁, p_t * (4 : ℝ) ^ 2 ≤ 256 * ε₀ * (k : ℝ) by linarith)
          (by positivity : 0 ≤ (c_A ^ 2 * ε₀ / 5000) * (k : ℝ))
        have hring : (c_A ^ 2 * ε₀ / 5000) * (k : ℝ) * (256 * ε₀ * (k : ℝ)) = (256 / 5000) * (c_A * ε₀ * (k : ℝ)) ^ 2 := by ring
        have hδsq : δ₁ ^ 2 = (0.23 ^ 2) * (c_A * ε₀ * (k : ℝ)) ^ 2 := by dsimp only [δ₁]; ring
        nlinarith [sq_nonneg (c_A * ε₀ * (k : ℝ))]
      · rw [le_div_iff₀ (by norm_num)]
        dsimp only [δ₁]
        have hcA_sq : c_A ^ 2 ≤ c_A := by nlinarith
        have h1 : (c_A ^ 2 * ε₀ / 5000) * (k : ℝ) * (2 * 4) ≤ (c_A * ε₀ / 5000) * (k : ℝ) * (2 * 4) := by
          have : 0 ≤ ε₀ * (k : ℝ) := by positivity
          nlinarith
        nlinarith [mul_pos hε₀_pos hk_pos]
    exact le_trans hmono (le_trans hbm (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by norm_num)))
  -- Stage 2: Conditioned on `Good₁ ω₁`, bound outside-hitting failure via `bernoulliProd_two_stage_prob`:
  have hStage2 : ν.prob (fun step =>
        Good₁ (fun a => step (e (Sum.inl a))) ∧
        ((st.isolatedSet edgeOf step ∩ At).card : ℝ) < 0.08 * c_A * ε₀ * (k : ℝ)) ≤
      2 * Real.exp (-((c_A * ε₀ ^ 2 / 400) * (k : ℝ))) := by
    refine bernoulliProd_two_stage_prob e (fun _ : Fin m => p_t) (fun _ => hp0) (fun _ => hp1)
      Good₁ (fun step => ((st.isolatedSet edgeOf step ∩ At).card : ℝ) < 0.08 * c_A * ε₀ * (k : ℝ))
      (2 * Real.exp (-((c_A * ε₀ ^ 2 / 400) * (k : ℝ)))) (by positivity) ?_
    intro ω₁ hG1 μ₂
    let V_Iin : Finset V := (Iin ω₁).biUnion edgeA
    let HitB : Finset (Fin m₂) := Finset.univ.filter fun b => edgeB b ∈ st.E_rem ∧ ¬ Disjoint (edgeB b) V_Iin
    let OutHit (ω₂ : Fin m₂ → Bool) : ℝ := ((HitB.filter fun b => ω₂ b = true).card : ℝ)
    -- Deterministic implication: `OutHit ω₂ ≤ 4 * ε₀ * (Iin ω₁).card` implies `|(iso ∩ At)| ≥ 0.08 * c_A * ε₀ * k`!
    have hdet : ∀ ω₂ : Fin m₂ → Bool,
        OutHit ω₂ ≤ 4 * ε₀ * ((Iin ω₁).card : ℝ) →
        0.08 * c_A * ε₀ * (k : ℝ) ≤
          ((st.isolatedSet edgeOf (fun idx => Sum.elim ω₁ ω₂ (e.symm idx)) ∩ At).card : ℝ) := by
      intro ω₂ hout
      set step : Fin m → Bool := fun idx => Sum.elim ω₁ ω₂ (e.symm idx)
      let Spoiled : Finset (Fin m₁) := (Iin ω₁).filter fun a =>
        ∃ b ∈ HitB.filter (fun b => ω₂ b = true), ¬ Disjoint (edgeA a) (edgeB b)
      -- Each `b ∈ HitB` hits at most `3` edges of the matching `Iin ω₁`:
      have hSpoil_le : Spoiled.card ≤ 3 * (HitB.filter fun b => ω₂ b = true).card := by
        have hsub : Spoiled ⊆ (HitB.filter fun b => ω₂ b = true).biUnion fun b =>
            (Iin ω₁).filter fun a => ¬ Disjoint (edgeA a) (edgeB b) := by
          intro a ha; rcases Finset.mem_filter.mp ha with ⟨haI, b, hb, hnd⟩
          exact Finset.mem_biUnion.mpr ⟨b, hb, Finset.mem_filter.mpr ⟨haI, hnd⟩⟩
        have heach_b : ∀ b ∈ HitB.filter (fun b => ω₂ b = true),
            ((Iin ω₁).filter fun a => ¬ Disjoint (edgeA a) (edgeB b)).card ≤ 3 := by
          intro b hb
          have hbE : edgeB b ∈ st.E_rem := (Finset.mem_filter.mp (Finset.mem_filter.mp hb).1).2.1
          have hdisj_I : ∀ a₁ ∈ Iin ω₁, ∀ a₂ ∈ Iin ω₁, a₁ ≠ a₂ → Disjoint (edgeA a₁) (edgeA a₂) := fun a₁ h1 a₂ h2 hne =>
            (Finset.mem_filter.mp h1).2.2 a₂ (Finset.mem_filter.mp h2).2.1 hne.symm
          let pickV : Fin m₁ → V := fun a =>
            if h : ¬ Disjoint (edgeA a) (edgeB b) then Classical.choose (Finset.not_disjoint_iff.mp h)
            else Classical.choose (Finset.card_pos.mp (by rw [H.card_three _ (hinv.E_sub hbE)]; omega))
          have hle : ((Iin ω₁).filter fun a => ¬ Disjoint (edgeA a) (edgeB b)).card ≤ (edgeB b).card := by
            have hp_mem : ∀ a (ha : a ∈ (Iin ω₁).filter fun a => ¬ Disjoint (edgeA a) (edgeB b)),
                pickV a ∈ edgeA a ∧ pickV a ∈ edgeB b := by
              intro a ha
              have hnd := (Finset.mem_filter.mp ha).2
              simp only [pickV, hnd]
              exact Classical.choose_spec (Finset.not_disjoint_iff.mp hnd)
            refine Finset.card_le_card_of_injOn pickV (fun a ha => (hp_mem a ha).2) ?_
            intro a₁ h1 a₂ h2 heq
            by_contra hne
            have hu1 : pickV a₁ ∈ edgeA a₁ := (hp_mem a₁ h1).1
            have hu2 : pickV a₂ ∈ edgeA a₂ := (hp_mem a₂ h2).1
            rw [← heq] at hu2
            exact Finset.disjoint_left.mp (hdisj_I a₁ (Finset.mem_filter.mp h1).1 a₂ (Finset.mem_filter.mp h2).1 hne)
              hu1 hu2
          exact le_trans hle (by rw [H.card_three _ (hinv.E_sub hbE)])
        calc Spoiled.card ≤ _ := Finset.card_le_card hsub
          _ ≤ ∑ b ∈ HitB.filter (fun b => ω₂ b = true), _ := Finset.card_biUnion_le
          _ ≤ ∑ _b ∈ HitB.filter (fun b => ω₂ b = true), 3 := Finset.sum_le_sum heach_b
          _ = 3 * (HitB.filter fun b => ω₂ b = true).card := by simp [mul_comm]
      -- Every `a ∈ Iin ω₁ \ Spoiled` maps injectively via `edgeA` into `st.isolatedSet edgeOf step ∩ At`!
      have hsurv_le : (Iin ω₁ \ Spoiled).card ≤ (st.isolatedSet edgeOf step ∩ At).card := by
        refine Finset.card_le_card_of_injOn edgeA ?_ (fun _ _ _ _ h => hedgeA_inj h)
        intro a ha
        rcases Finset.mem_sdiff.mp ha with ⟨haI, hnaS⟩
        rcases (Finset.mem_filter.mp haI).2 with ⟨ha1, hdisj_in⟩
        refine Finset.mem_inter.mpr ⟨(NibbleState.mem_isolatedSet edgeOf st step (edgeA a)).mpr ⟨?_, ?_⟩, hedgeA_mem a⟩
        · exact Finset.mem_image.mpr ⟨e (Sum.inl a), Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            by dsimp only [step]; rw [Equiv.symm_apply_apply]; exact ha1, hAt_subE (hedgeA_mem a)⟩, rfl⟩
        · intro f hfS hne
          rcases Finset.mem_image.mp hfS with ⟨idx, hidx, rfl⟩
          rcases Finset.mem_filter.mp hidx with ⟨_, hstep_idx, hidxE⟩
          cases hpre : e.symm idx with
          | inl a' =>
            have hidx_eq : idx = e (Sum.inl a') := by rw [← hpre]; exact (Equiv.apply_symm_apply e idx).symm
            rw [hidx_eq] at hne hstep_idx ⊢
            have ha'1 : ω₁ a' = true := by dsimp only [step] at hstep_idx; rw [Equiv.symm_apply_apply] at hstep_idx; exact hstep_idx
            exact hdisj_in a' ha'1 (fun h => hne (by subst h; rfl))
          | inr b =>
            have hidx_eq : idx = e (Sum.inr b) := by rw [← hpre]; exact (Equiv.apply_symm_apply e idx).symm
            rw [hidx_eq] at hidxE hstep_idx ⊢
            have hb1 : ω₂ b = true := by dsimp only [step] at hstep_idx; rw [Equiv.symm_apply_apply] at hstep_idx; exact hstep_idx
            by_contra hnd
            apply hnaS
            have hbHit : b ∈ HitB := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hidxE, by
              rcases Finset.not_disjoint_iff.mp hnd with ⟨u, hua, hub⟩
              exact Finset.not_disjoint_iff.mpr ⟨u, hub, Finset.mem_biUnion.mpr ⟨a, haI, hua⟩⟩⟩
            exact Finset.mem_filter.mpr ⟨haI, b, Finset.mem_filter.mpr ⟨hbHit, hb1⟩, hnd⟩
      have hcard_sdiff : (Iin ω₁).card - Spoiled.card ≤ (Iin ω₁ \ Spoiled).card := by
        have hsub : Spoiled ⊆ Iin ω₁ := Finset.filter_subset _ _
        rw [Finset.card_sdiff_of_subset hsub]
      have hr1 : ((Iin ω₁).card : ℝ) - 3 * OutHit ω₂ ≤ ((st.isolatedSet edgeOf step ∩ At).card : ℝ) := by
        have hnat : (Iin ω₁).card ≤ (st.isolatedSet edgeOf step ∩ At).card + 3 * (HitB.filter fun b => ω₂ b = true).card := by omega
        have hreal : ((Iin ω₁).card : ℝ) ≤ ((st.isolatedSet edgeOf step ∩ At).card : ℝ) + 3 * OutHit ω₂ := by
          dsimp only [OutHit]; exact_mod_cast hnat
        linarith
      have h12 : (1 - 12 * ε₀) * ((Iin ω₁).card : ℝ) ≤ ((st.isolatedSet edgeOf step ∩ At).card : ℝ) := by linarith
      dsimp only [Good₁] at hG1
      nlinarith
    -- Count `HitB.card ≤ 3.3 * D_t * (Iin ω₁).card` and `E[OutHit] = p_t * HitB.card ≤ 3.3 * ε₀ * (Iin ω₁).card`:
    have hHitB_le : (HitB.card : ℝ) ≤ 3.3 * D_t * ((Iin ω₁).card : ℝ) := by
      have hsub : HitB ⊆ (Iin ω₁).biUnion fun a => (edgeA a).biUnion fun u =>
          Finset.univ.filter fun b : Fin m₂ => edgeB b ∈ st.E_rem ∧ u ∈ edgeB b := by
        intro b hb
        rcases (Finset.mem_filter.mp hb).2 with ⟨hbE, hnd⟩
        rcases Finset.not_disjoint_iff.mp hnd with ⟨u, hub, huV⟩
        rcases Finset.mem_biUnion.mp huV with ⟨a, haI, hua⟩
        exact Finset.mem_biUnion.mpr ⟨a, haI, Finset.mem_biUnion.mpr ⟨u, hua,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbE, hub⟩⟩⟩
      have hnat : HitB.card ≤ ∑ a ∈ Iin ω₁, ∑ u ∈ edgeA a, st.deg u := by
        refine le_trans (Finset.card_le_card hsub) (le_trans Finset.card_biUnion_le ?_)
        refine Finset.sum_le_sum fun a _ => le_trans Finset.card_biUnion_le ?_
        refine Finset.sum_le_sum fun u _ => ?_
        unfold NibbleState.deg
        exact Finset.card_le_card_of_injOn edgeB
          (fun b hb => Finset.mem_filter.mpr (Finset.mem_filter.mp hb).2)
          (fun _ _ _ _ h => hedgeB_inj h)
      calc (HitB.card : ℝ) ≤ ∑ a ∈ Iin ω₁, ∑ u ∈ edgeA a, (st.deg u : ℝ) := by exact_mod_cast hnat
        _ ≤ ∑ a ∈ Iin ω₁, ∑ _u ∈ edgeA a, ((1 + γ_t) * D_t) :=
            Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun u hu => by
              linarith [(abs_le.mp (hdg u (hinv.E_in_V _ (hAt_subE (hedgeA_mem a)) u hu))).2]
        _ = ∑ a ∈ Iin ω₁, (3 * (1 + γ_t) * D_t) :=
            Finset.sum_congr rfl fun a _ => by
              rw [Finset.sum_const, nsmul_eq_mul, H.card_three _ (hAt_subH (hedgeA_mem a))]; ring
        _ = ((Iin ω₁).card : ℝ) * (3 * (1 + γ_t) * D_t) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ 3.3 * D_t * ((Iin ω₁).card : ℝ) := by
            have h33 : 3 * (1 + γ_t) * D_t ≤ 3.3 * D_t := by nlinarith
            have hnn : (0 : ℝ) ≤ ((Iin ω₁).card : ℝ) := Nat.cast_nonneg _
            nlinarith
    have hEOut : μ₂.expect OutHit = p_t * (HitB.card : ℝ) := by
      have hsum : ∀ ω₂, OutHit ω₂ = ∑ b ∈ HitB, if ω₂ b = true then (1 : ℝ) else 0 := by
        intro ω₂; dsimp only [OutHit]; rw [Finset.card_filter, Nat.cast_sum]
        exact Finset.sum_congr rfl fun b _ => by split_ifs <;> norm_num
      rw [show OutHit = fun ω₂ => ∑ b ∈ HitB, if ω₂ b = true then (1 : ℝ) else 0 from funext hsum, μ₂.expect_sum]
      have hterm : ∀ b ∈ HitB, μ₂.expect (fun ω₂ => if ω₂ b = true then (1 : ℝ) else 0) = p_t := by
        intro b _
        have heq : (fun ω₂ : Fin m₂ → Bool => if ω₂ b = true then (1 : ℝ) else 0) =
            (fun ω₂ => if ∀ i ∈ ({b} : Finset (Fin m₂)), ω₂ i = true then (1 : ℝ) else 0) := by
          ext ω₂; simp
        rw [heq, ← FinProb.prob_eq_expect_ite]
        rw [bernoulliProd_prob_all_true, Finset.prod_singleton]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]; ring
    have hEOut_le : μ₂.expect OutHit ≤ 3.3 * ε₀ * ((Iin ω₁).card : ℝ) := by
      rw [hEOut]
      have h1 := mul_le_mul_of_nonneg_left hHitB_le hp0
      have hring : p_t * (3.3 * D_t * ((Iin ω₁).card : ℝ)) = 3.3 * ε₀ * ((Iin ω₁).card : ℝ) := by
        dsimp only [p_t]; field_simp [ne_of_gt hD_pos]
      linarith
    -- Handle `HitB = ∅` vs `HitB.Nonempty`:
    by_cases hHemp : HitB = ∅
    · have hprob0 : μ₂.prob (fun ω₂ => ((st.isolatedSet edgeOf (fun idx => Sum.elim ω₁ ω₂ (e.symm idx)) ∩ At).card : ℝ) <
          0.08 * c_A * ε₀ * (k : ℝ)) = 0 := by
        unfold FinProb.prob; rw [Finset.sum_filter]
        refine Finset.sum_eq_zero fun ω₂ _ => ?_
        split_ifs with hlt
        · exfalso
          have hout0 : OutHit ω₂ = 0 := by simp [OutHit, hHemp]
          have hge := hdet ω₂ (by rw [hout0]; positivity)
          linarith
        · rfl
      rw [hprob0]; positivity
    · let c₂ (b : Fin m₂) : ℝ := if b ∈ HitB then 1 else 0
      have hc₂0 : ∀ b, 0 ≤ c₂ b := fun b => by dsimp only [c₂]; split_ifs <;> norm_num
      have hc₂M : ∀ b, c₂ b ≤ 1 := fun b => by dsimp only [c₂]; split_ifs <;> norm_num
      have hdiff₂ : ∀ ω₂ b, |OutHit (Function.update ω₂ b true) - OutHit (Function.update ω₂ b false)| ≤ c₂ b := by
        intro ω₂ b
        have hsum : ∀ ω₂', OutHit ω₂' = ∑ j ∈ HitB, if ω₂' j = true then (1 : ℝ) else 0 := by
          intro ω₂'; dsimp only [OutHit]; rw [Finset.card_filter, Nat.cast_sum]
          exact Finset.sum_congr rfl fun j _ => by split_ifs <;> norm_num
        rw [hsum, hsum, ← Finset.sum_sub_distrib]
        by_cases hb : b ∈ HitB
        · rw [Finset.sum_eq_single b]
          · simp [Function.update, c₂, hb]
          · intro j _ hjb; simp [Function.update, hjb]
          · intro h; exact absurd hb h
        · rw [Finset.sum_eq_zero fun j hj => by
            have hjb : j ≠ b := fun h => hb (h ▸ hj)
            simp [Function.update, hjb]]
          simp [c₂, hb]
      have hW2_eq : ∑ b : Fin m₂, p_t * c₂ b ^ 2 = p_t * (HitB.card : ℝ) := by
        have h1 : ∀ b : Fin m₂, p_t * c₂ b ^ 2 = if b ∈ HitB then p_t else 0 := fun b => by
          dsimp only [c₂]; split_ifs <;> ring
        simp_rw [h1, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]; ring
      have hHitB_pos : (0 : ℝ) < (HitB.card : ℝ) := by
        have : 0 < HitB.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hHemp)
        exact_mod_cast this
      have hW2_pos : 0 < ∑ b : Fin m₂, p_t * c₂ b ^ 2 := by rw [hW2_eq]; positivity
      have hW2_le : ∑ b : Fin m₂, p_t * c₂ b ^ 2 ≤ 3.3 * ε₀ * ((Iin ω₁).card : ℝ) := by
        rw [hW2_eq, ← hEOut]; exact hEOut_le
      have hIin_pos : (0 : ℝ) < ((Iin ω₁).card : ℝ) := by
        dsimp only [Good₁] at hG1
        have hpos_rhs : 0 < 0.09 * c_A * ε₀ * (k : ℝ) := by positivity
        linarith
      let δ₂ : ℝ := 0.7 * ε₀ * ((Iin ω₁).card : ℝ)
      have hδ₂_pos : 0 < δ₂ := by positivity
      have hbm2 := bernoulliProd_bernstein_mcdiarmid (fun _ : Fin m₂ => p_t) (fun _ => hp0) (fun _ => hp1)
        OutHit c₂ 1 hc₂0 hc₂M zero_lt_one hdiff₂ hδ₂_pos hW2_pos
      dsimp only at hbm2
      have hmono2 : μ₂.prob (fun ω₂ => ((st.isolatedSet edgeOf (fun idx => Sum.elim ω₁ ω₂ (e.symm idx)) ∩ At).card : ℝ) <
            0.08 * c_A * ε₀ * (k : ℝ)) ≤
          μ₂.prob (fun ω₂ => δ₂ ≤ |OutHit ω₂ - μ₂.expect OutHit|) :=
        μ₂.prob_mono fun ω₂ hlt => by
          have hout_gt : 4 * ε₀ * ((Iin ω₁).card : ℝ) < OutHit ω₂ := by
            by_contra hle; push Not at hle; linarith [hdet ω₂ hle]
          have : δ₂ ≤ OutHit ω₂ - μ₂.expect OutHit := by dsimp only [δ₂]; linarith
          linarith [le_abs_self (OutHit ω₂ - μ₂.expect OutHit)]
      have hmin_ge2 : (c_A * ε₀ ^ 2 / 400) * (k : ℝ) ≤
          min (δ₂ ^ 2 / (4 * ∑ b : Fin m₂, p_t * c₂ b ^ 2)) (δ₂ / (2 * 1)) := by
        dsimp only [Good₁] at hG1
        refine le_min ?_ ?_
        · rw [le_div_iff₀ (by positivity)]
          have hmul := mul_le_mul_of_nonneg_left
            (show 4 * ∑ b : Fin m₂, p_t * c₂ b ^ 2 ≤ 13.2 * ε₀ * ((Iin ω₁).card : ℝ) by linarith)
            (by positivity : 0 ≤ (c_A * ε₀ ^ 2 / 400) * (k : ℝ))
          have h1 : (c_A * ε₀ ^ 2 / 400) * (k : ℝ) * (13.2 * ε₀ * ((Iin ω₁).card : ℝ)) ≤
              (0.49 * ε₀ ^ 2 * ((Iin ω₁).card : ℝ) ^ 2) := by
            -- `(13.2 / 400) * c_A * ε₀ * k ≤ (13.2 / 400) * (Iin.card / 0.09) = 0.3667 * Iin.card ≤ 0.49 * Iin.card`!
            have h2 : 13.2 / 400 * (c_A * ε₀ * (k : ℝ)) ≤ 0.49 * ((Iin ω₁).card : ℝ) := by linarith
            have h3 := mul_le_mul_of_nonneg_right h2 (by positivity : 0 ≤ ε₀ ^ 2 * ((Iin ω₁).card : ℝ))
            linarith [show (c_A * ε₀ ^ 2 / 400) * (k : ℝ) * (13.2 * ε₀ * ((Iin ω₁).card : ℝ)) =
                (13.2 / 400 * (c_A * ε₀ * (k : ℝ))) * (ε₀ ^ 2 * ((Iin ω₁).card : ℝ)) by ring,
              show 0.49 * ε₀ ^ 2 * ((Iin ω₁).card : ℝ) ^ 2 =
                (0.49 * ((Iin ω₁).card : ℝ)) * (ε₀ ^ 2 * ((Iin ω₁).card : ℝ)) by ring]
          have hδsq : δ₂ ^ 2 = 0.49 * ε₀ ^ 2 * ((Iin ω₁).card : ℝ) ^ 2 := by dsimp only [δ₂]; ring
          linarith
        · rw [le_div_iff₀ (by norm_num)]
          dsimp only [δ₂]; nlinarith
      exact le_trans hmono2 (le_trans hbm2 (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by norm_num)))
  -- Combine Stage 1 (`P(¬ Good₁)`) and Stage 2 (`P(Good₁ ∧ Bad)`) via union bound:
  have hsub_tot : ν.prob (fun step => ((st.isolatedSet edgeOf step ∩ At).card : ℝ) < 0.08 * c_A * ε₀ * (k : ℝ)) ≤
      ν.prob (fun step => ¬ Good₁ (fun a => step (e (Sum.inl a))) ∨
        (Good₁ (fun a => step (e (Sum.inl a))) ∧ ((st.isolatedSet edgeOf step ∩ At).card : ℝ) < 0.08 * c_A * ε₀ * (k : ℝ))) :=
    ν.prob_mono fun step hbad => by
      by_cases hg : Good₁ (fun a => step (e (Sum.inl a)))
      · exact Or.inr ⟨hg, hbad⟩
      · exact Or.inl hg
  -- Marginal of `¬ Good₁` under `ν` equals `μ₁.prob (¬ Good₁)`:
  have hmarg : ν.prob (fun step => ¬ Good₁ (fun a => step (e (Sum.inl a)))) = μ₁.prob (fun ω₁ => ¬ Good₁ ω₁) := by
    let μ₂ := bernoulliProd (fun _ : Fin m₂ => p_t) (fun _ => hp0) (fun _ => hp1)
    let splitEquiv : ((Fin m₁ → Bool) × (Fin m₂ → Bool)) ≃ (Fin m → Bool) :=
      { toFun := fun q idx => Sum.elim q.1 q.2 (e.symm idx)
        invFun := fun ω => (fun a => ω (e (Sum.inl a)), fun b => ω (e (Sum.inr b)))
        left_inv := fun ⟨ω₁, ω₂⟩ => Prod.ext (funext fun a => by simp) (funext fun b => by simp)
        right_inv := fun ω => funext fun idx => by
          dsimp only
          cases h : e.symm idx with
          | inl a => have hk : e (Sum.inl a) = idx := by rw [← h]; exact Equiv.apply_symm_apply e idx
                     rw [Sum.elim_inl, hk]
          | inr b => have hk : e (Sum.inr b) = idx := by rw [← h]; exact Equiv.apply_symm_apply e idx
                     rw [Sum.elim_inr, hk] }
    have hwt : ∀ ω₁ ω₂, ν.weight (splitEquiv (ω₁, ω₂)) = μ₁.weight ω₁ * μ₂.weight ω₂ := by
      intro ω₁ ω₂; dsimp only [ν, μ₁, μ₂, bernoulliProd, bernoulliWeight, splitEquiv]
      rw [← Equiv.prod_comp e, Fintype.prod_sum_type]; congr 1
      · exact Finset.prod_congr rfl fun a _ => by simp
      · exact Finset.prod_congr rfl fun b _ => by simp
    unfold FinProb.prob
    rw [Finset.sum_filter, Finset.sum_filter, ← Equiv.sum_comp splitEquiv, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun ω₁ _ => ?_
    have hleft : ∀ ω₂, (fun a => splitEquiv (ω₁, ω₂) (e (Sum.inl a))) = ω₁ := fun ω₂ => funext fun a => by simp [splitEquiv]
    by_cases hg : Good₁ ω₁
    · simp only [hg, not_true_eq_false, ↓reduceIte]
      refine Finset.sum_eq_zero fun ω₂ _ => by simp only [hleft ω₂, hg, not_true_eq_false, ↓reduceIte]
    · simp only [hg, not_false_eq_true, ↓reduceIte]
      trans ∑ ω₂ : Fin m₂ → Bool, μ₁.weight ω₁ * μ₂.weight ω₂
      · refine Finset.sum_congr rfl fun ω₂ _ => by simp only [hleft ω₂, hg, not_false_eq_true, ↓reduceIte, hwt ω₁ ω₂]
      · rw [← Finset.mul_sum, μ₂.sum_one, mul_one]
  have hor := ν.prob_or_le (fun step => ¬ Good₁ (fun a => step (e (Sum.inl a))))
    (fun step => Good₁ (fun a => step (e (Sum.inl a))) ∧
      ((st.isolatedSet edgeOf step ∩ At).card : ℝ) < 0.08 * c_A * ε₀ * (k : ℝ))
  linarith

/-- **`T₀`-round absorber tracking (`nibble_abs_track_prob`):**
For any fixed absorbing family `A₀ ⊆ H.edges` with `c_A k² ≤ A₀.card ≤ 2 k²`, after `t ≤ T₀`
rounds (`T₀ * ε₀ ≤ 0.1`), the probability that `stopped = false ∧ degGood` yet
`|(M_acc ∩ A₀)| < t * 0.08 * c_A * ε₀ * k` is at most
`t * (2 exp(-(ε₀³ c_A² / 64) k) + 2 exp(-(c_A² ε₀ / 5000) k) + 2 exp(-(c_A ε₀² / 400) k))`. -/
theorem nibble_abs_track_prob
    {V : Type*} [Fintype V] [DecidableEq V] {m k : ℕ}
    (H : Uniform3Graph V)
    (edgeOf : Fin m → Finset V) (hedge_inj : Function.Injective edgeOf)
    (hedge_surj : ∀ e ∈ H.edges, ∃ i : Fin m, edgeOf i = e)
    (A₀ : Finset (Finset V)) (hA₀_sub : A₀ ⊆ H.edges)
    (T₀ : ℕ) (ε₀ c_A : ℝ)
    (hk_pos : (0 : ℝ) < (k : ℝ))
    (hε₀_pos : 0 < ε₀) (hε₀_le : ε₀ ≤ 1 / 120)
    (hcA_pos : 0 < c_A) (hcA_le : c_A ≤ 1)
    (hA₀_lo : c_A * (k : ℝ) ^ 2 ≤ (A₀.card : ℝ))
    (hA₀_le : (A₀.card : ℝ) ≤ 2 * (k : ℝ) ^ 2)
    (hT₀_early : (T₀ : ℝ) * ε₀ ≤ 0.1)
    (D_seq γ_seq p_seq : ℕ → ℝ) (hp0 : ∀ r, 0 ≤ p_seq r) (hp1 : ∀ r, p_seq r ≤ 1)
    (hp_def : ∀ r < T₀, p_seq r = ε₀ / D_seq r)
    (hD_lo : ∀ r < T₀, 0.5 * (k : ℝ) ≤ D_seq r)
    (hD_hi : ∀ r < T₀, D_seq r ≤ 2 * (k : ℝ))
    (hD_ge100 : ∀ r < T₀, 100 ≤ D_seq r)
    (hγ_nn : ∀ r < T₀, 0 ≤ γ_seq r)
    (hγ_le : ∀ r < T₀, γ_seq r ≤ 0.74 * ε₀) :
    ∀ t ≤ T₀,
      (nibbleDist m p_seq hp0 hp1 t).prob (fun ω =>
        let st := nibbleState H edgeOf D_seq γ_seq t ω
        st.stopped = false ∧
        (((A₀ ∩ st.E_rem).card : ℝ) < absTarget ε₀ c_A k t ∨
         ((st.M_acc ∩ A₀).card : ℝ) < (t : ℝ) * (0.08 * c_A * ε₀ * (k : ℝ)))) ≤
      (t : ℝ) * (2 * Real.exp (-((ε₀ ^ 3 * c_A ^ 2 / 64) * (k : ℝ))) +
                 2 * Real.exp (-((c_A ^ 2 * ε₀ / 5000) * (k : ℝ))) +
                 2 * Real.exp (-((c_A * ε₀ ^ 2 / 400) * (k : ℝ)))) := by
  classical
  let q_step : ℝ :=
    2 * Real.exp (-((ε₀ ^ 3 * c_A ^ 2 / 64) * (k : ℝ))) +
    2 * Real.exp (-((c_A ^ 2 * ε₀ / 5000) * (k : ℝ))) +
    2 * Real.exp (-((c_A * ε₀ ^ 2 / 400) * (k : ℝ)))
  have hq_nn : 0 ≤ q_step := by dsimp only [q_step]; positivity
  intro t
  induction t with
  | zero =>
    intro _
    have hz : (nibbleDist m p_seq hp0 hp1 0).prob (fun ω =>
        let st := nibbleState H edgeOf D_seq γ_seq 0 ω
        st.stopped = false ∧
        (((A₀ ∩ st.E_rem).card : ℝ) < absTarget ε₀ c_A k 0 ∨
         ((st.M_acc ∩ A₀).card : ℝ) < (0 : ℕ) * (0.08 * c_A * ε₀ * (k : ℝ)))) = 0 := by
      unfold FinProb.prob; rw [Finset.sum_filter]
      refine Finset.sum_eq_zero fun ω _ => ?_
      split_ifs with h
      · exfalso
        rcases h.2 with h1 | h2
        · have hEq : A₀ ∩ H.edges = A₀ := Finset.inter_eq_left.mpr hA₀_sub
          change ((A₀ ∩ H.edges).card : ℝ) < _ at h1
          rw [hEq] at h1
          dsimp only [absTarget] at h1; simp at h1; linarith
        · simp at h2
          have : (0 : ℝ) ≤ (((∅ : Finset (Finset V)) ∩ A₀).card : ℝ) := Nat.cast_nonneg _
          change (((∅ : Finset (Finset V)) ∩ A₀).card : ℝ) < 0 at h2
          linarith
      · rfl
    rw [hz]; simp
  | succ t ih =>
    intro htT
    let μt := nibbleDist m p_seq hp0 hp1 t
    let νt := bernoulliProd (fun _ : Fin m => p_seq t) (fun _ => hp0 t) (fun _ => hp1 t)
    let BadT (r : ℕ) (ω : NibbleSpace m r) : Prop :=
      let st := nibbleState H edgeOf D_seq γ_seq r ω
      st.stopped = false ∧
      (((A₀ ∩ st.E_rem).card : ℝ) < absTarget ε₀ c_A k r ∨
       ((st.M_acc ∩ A₀).card : ℝ) < (r : ℝ) * (0.08 * c_A * ε₀ * (k : ℝ)))
    let GoodPrev (hist : NibbleSpace m t) : Prop :=
      let st := nibbleState H edgeOf D_seq γ_seq t hist
      st.stopped = false ∧ st.degGood (D_seq t) (γ_seq t) ∧
      absTarget ε₀ c_A k t ≤ ((A₀ ∩ st.E_rem).card : ℝ) ∧
      (t : ℝ) * (0.08 * c_A * ε₀ * (k : ℝ)) ≤ ((st.M_acc ∩ A₀).card : ℝ)
    let BadNew (p : NibbleSpace m t × (Fin m → Bool)) : Prop :=
      GoodPrev p.1 ∧
      let st := nibbleState H edgeOf D_seq γ_seq t p.1
      (((A₀ ∩ (st.stepRound edgeOf (D_seq t) (γ_seq t) p.2).E_rem).card : ℝ) < absTarget ε₀ c_A k (t + 1) ∨
       ((st.isolatedSet edgeOf p.2 ∩ (A₀ ∩ st.E_rem)).card : ℝ) < 0.08 * c_A * ε₀ * (k : ℝ))
    have hsplit : (μt.prod νt).prob (BadT (t + 1)) ≤ (μt.prod νt).prob (fun p => BadT t p.1 ∨ BadNew p) := by
      refine (μt.prod νt).prob_mono ?_
      rintro ⟨hist, step⟩ ⟨hns1, hfail⟩
      set st := nibbleState H edgeOf D_seq γ_seq t hist
      have hcond : ¬ (st.stopped = true ∨ ¬ st.degGood (D_seq t) (γ_seq t)) := by
        intro hc
        change (st.stepRound edgeOf (D_seq t) (γ_seq t) step).stopped = false at hns1
        unfold NibbleState.stepRound at hns1; simp [hc] at hns1
      push Not at hcond
      have hns0 : st.stopped = false := Bool.eq_false_iff.mpr hcond.1
      by_cases hbp : BadT t hist
      · exact Or.inl hbp
      · right
        have hgp : GoodPrev hist := by
          dsimp only [BadT] at hbp; push Not at hbp
          exact ⟨hns0, hcond.2, (hbp hns0).1, (hbp hns0).2⟩
        refine ⟨hgp, ?_⟩
        rcases hfail with hsurv | hharv
        · exact Or.inl hsurv
        · right
          -- `M_{t+1} ∩ A₀ = (M_t ∩ A₀) ⊔ (M_new ∩ (A₀ ∩ E_t))` (disjoint since `M_t` is disjoint from `V_t ⊇ E_t`!):
          have hM1_eq : (st.stepRound edgeOf (D_seq t) (γ_seq t) step).M_acc =
              st.M_acc ∪ st.isolatedSet edgeOf step := by
            unfold NibbleState.stepRound
            have hc' : ¬ (st.stopped = true ∨ ¬ st.degGood (D_seq t) (γ_seq t)) := by simp [hns0, hcond.2]
            simp [hc']
          have hdisj : Disjoint (st.M_acc ∩ A₀) (st.isolatedSet edgeOf step ∩ (A₀ ∩ st.E_rem)) := by
            rw [Finset.disjoint_left]; intro e h1 h2
            have hinv := nibbleState_inv H edgeOf D_seq γ_seq t hist
            have heM : e ∈ st.M_acc := (Finset.mem_inter.mp h1).1
            have heE : e ∈ st.E_rem := (Finset.mem_inter.mp (Finset.mem_inter.mp h2).2).2
            have hne : e.Nonempty := Finset.card_pos.mp (by rw [H.card_three e (hinv.E_sub heE)]; omega)
            rcases hne with ⟨v, hv⟩
            exact hinv.M_disj_V e heM v hv (hinv.E_in_V e heE v hv)
          have hsub : (st.M_acc ∩ A₀) ∪ (st.isolatedSet edgeOf step ∩ (A₀ ∩ st.E_rem)) ⊆
              (st.stepRound edgeOf (D_seq t) (γ_seq t) step).M_acc ∩ A₀ := by
            rw [hM1_eq]; intro e he
            rcases Finset.mem_union.mp he with h1 | h2
            · exact Finset.mem_inter.mpr ⟨Finset.mem_union_left _ (Finset.mem_inter.mp h1).1, (Finset.mem_inter.mp h1).2⟩
            · exact Finset.mem_inter.mpr ⟨Finset.mem_union_right _ (Finset.mem_inter.mp h2).1,
                (Finset.mem_inter.mp (Finset.mem_inter.mp h2).2).1⟩
          have hcard_ge : (st.M_acc ∩ A₀).card + (st.isolatedSet edgeOf step ∩ (A₀ ∩ st.E_rem)).card ≤
              ((st.stepRound edgeOf (D_seq t) (γ_seq t) step).M_acc ∩ A₀).card := by
            rw [← Finset.card_union_of_disjoint hdisj]; exact Finset.card_le_card hsub
          have hr : ((st.M_acc ∩ A₀).card : ℝ) + ((st.isolatedSet edgeOf step ∩ (A₀ ∩ st.E_rem)).card : ℝ) ≤
              (((st.stepRound edgeOf (D_seq t) (γ_seq t) step).M_acc ∩ A₀).card : ℝ) := by exact_mod_cast hcard_ge
          have hprev := hgp.2.2.2
          change (((st.stepRound edgeOf (D_seq t) (γ_seq t) step).M_acc ∩ A₀).card : ℝ) <
            ((t + 1 : ℕ) : ℝ) * (0.08 * c_A * ε₀ * (k : ℝ)) at hharv
          push_cast at hharv
          linarith
    have hfirst : (μt.prod νt).prob (fun p => BadT t p.1) = μt.prob (BadT t) := by
      rw [FinProb.prod_prob, FinProb.prob_eq_expect_ite μt (BadT t)]; unfold FinProb.expect
      refine Finset.sum_congr rfl fun hist _ => ?_
      congr 1; dsimp only; rw [FinProb.prob_eq_expect_ite νt]; unfold FinProb.expect
      by_cases h : BadT t hist
      · simp only [h, ↓reduceIte]; simpa using νt.sum_one
      · simp only [h, ↓reduceIte]; simp
    have hstep_le : ∀ hist, GoodPrev hist →
        νt.prob (fun step =>
          let st := nibbleState H edgeOf D_seq γ_seq t hist
          ((A₀ ∩ (st.stepRound edgeOf (D_seq t) (γ_seq t) step).E_rem).card : ℝ) < absTarget ε₀ c_A k (t + 1) ∨
          ((st.isolatedSet edgeOf step ∩ (A₀ ∩ st.E_rem)).card : ℝ) < 0.08 * c_A * ε₀ * (k : ℝ)) ≤ q_step := by
      intro hist ⟨hns0, hdg0, hAt0, _⟩
      set st := nibbleState H edgeOf D_seq γ_seq t hist
      have ht_lt : t < T₀ := by omega
      have ht_early : ((t + 1 : ℕ) : ℝ) * ε₀ ≤ 0.11 := by
        have h1 : ((t + 1 : ℕ) : ℝ) ≤ (T₀ : ℝ) := by exact_mod_cast htT
        have := mul_le_mul_of_nonneg_right h1 (le_of_lt hε₀_pos)
        linarith
      have hν_eq : νt = bernoulliProd (fun _ : Fin m => ε₀ / D_seq t)
          (fun _ => by rw [← hp_def t ht_lt]; exact hp0 t) (fun _ => by rw [← hp_def t ht_lt]; exact hp1 t) := by
        dsimp only [νt]; congr 1; ext _; exact hp_def t ht_lt
      have hs1 := nibble_abs_survive_step H edgeOf hedge_inj st (nibbleState_inv H edgeOf D_seq γ_seq t hist)
        A₀ hA₀_sub hA₀_le (D_seq t) (γ_seq t) ε₀ c_A t hk_pos hε₀_pos hε₀_le hcA_pos hcA_le
        (hγ_nn t ht_lt) (hγ_le t ht_lt) ht_early (hD_lo t ht_lt) (hD_hi t ht_lt) (hD_ge100 t ht_lt)
        hdg0 hns0 hAt0
      dsimp only at hs1
      -- Show `0.73 * c_A * k^2 ≤ absTarget ε₀ c_A k t`:
      have h73 : 0.73 * c_A * (k : ℝ) ^ 2 ≤ ((A₀ ∩ st.E_rem).card : ℝ) := by
        refine le_trans ?_ hAt0
        dsimp only [absTarget]
        have hte : (t : ℝ) * ε₀ ≤ 0.1 := by
          have : (t : ℝ) ≤ (T₀ : ℝ) := by exact_mod_cast (by omega : t ≤ T₀)
          nlinarith
        have h1 : 1 - 10 * (t : ℝ) * ε₀ ^ 2 ≥ 0.99 := by nlinarith
        have h2 : Real.exp (-3 * (t : ℝ) * ε₀) ≥ 0.738 := by
          have hu : |-3 * (t : ℝ) * ε₀| ≤ 1 := by
            rw [abs_of_nonpos (by nlinarith : -3 * (t : ℝ) * ε₀ ≤ 0)]; linarith
          have hb := Real.exp_bound hu (by decide : 0 < 3)
          simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, zero_add] at hb
          norm_num at hb
          have hlo := (abs_le.mp hb).1
          rw [abs_of_pos hε₀_pos, show -(3 * (t : ℝ) * ε₀) = -3 * (t : ℝ) * ε₀ by ring] at hlo
          have h3 : (3 * (t : ℝ) * ε₀) ^ 3 ≤ 0.027 := by
            have h0 : 0 ≤ 3 * (t : ℝ) * ε₀ := by positivity
            have hle : 3 * (t : ℝ) * ε₀ ≤ 0.3 := by linarith
            calc (3 * (t : ℝ) * ε₀) ^ 3 ≤ 0.3 ^ 3 := pow_le_pow_left₀ h0 hle 3
              _ = 0.027 := by norm_num
          have hquad : 0.745 ≤ 1 + -3 * (t : ℝ) * ε₀ + (3 * (t : ℝ) * ε₀) ^ 2 / 2 := by
            have hfact : 1 + -3 * (t : ℝ) * ε₀ + (3 * (t : ℝ) * ε₀) ^ 2 / 2 - 0.745 =
                (0.3 - 3 * (t : ℝ) * ε₀) * (1.7 - 3 * (t : ℝ) * ε₀) / 2 := by ring
            have hnn : 0 ≤ (0.3 - 3 * (t : ℝ) * ε₀) * (1.7 - 3 * (t : ℝ) * ε₀) / 2 := by nlinarith
            linarith
          linarith
        have hprod : 0.73 ≤ (1 - 10 * (t : ℝ) * ε₀ ^ 2) * Real.exp (-3 * (t : ℝ) * ε₀) := by nlinarith
        have := mul_le_mul_of_nonneg_right hprod (by positivity : 0 ≤ c_A * (k : ℝ) ^ 2)
        linarith [show (1 - 10 * (t : ℝ) * ε₀ ^ 2) * Real.exp (-3 * (t : ℝ) * ε₀) * (c_A * (k : ℝ) ^ 2) =
          (1 - 10 * (t : ℝ) * ε₀ ^ 2) * Real.exp (-3 * (t : ℝ) * ε₀) * c_A * (k : ℝ) ^ 2 by ring]
      have hs2 := nibble_abs_harvest_step H edgeOf hedge_inj hedge_surj st (nibbleState_inv H edgeOf D_seq γ_seq t hist)
        A₀ hA₀_sub hA₀_le (D_seq t) (γ_seq t) ε₀ c_A hk_pos hε₀_pos hε₀_le hcA_pos hcA_le
        (hγ_nn t ht_lt) (by linarith [hγ_le t ht_lt]) (hD_lo t ht_lt) (hD_hi t ht_lt) hdg0 h73
      dsimp only at hs2
      rw [hν_eq]
      have hor := (bernoulliProd (fun _ : Fin m => ε₀ / D_seq t)
        (fun _ => by rw [← hp_def t ht_lt]; exact hp0 t) (fun _ => by rw [← hp_def t ht_lt]; exact hp1 t)).prob_or_le
        (fun step => ((A₀ ∩ (st.stepRound edgeOf (D_seq t) (γ_seq t) step).E_rem).card : ℝ) < absTarget ε₀ c_A k (t + 1))
        (fun step => ((st.isolatedSet edgeOf step ∩ (A₀ ∩ st.E_rem)).card : ℝ) < 0.08 * c_A * ε₀ * (k : ℝ))
      dsimp only [q_step]; linarith
    have hsecond : (μt.prod νt).prob BadNew ≤ q_step := by
      have hprod := FinProb.prod_prob_and_le μt νt GoodPrev
        (fun hist step =>
          let st := nibbleState H edgeOf D_seq γ_seq t hist
          ((A₀ ∩ (st.stepRound edgeOf (D_seq t) (γ_seq t) step).E_rem).card : ℝ) < absTarget ε₀ c_A k (t + 1) ∨
          ((st.isolatedSet edgeOf step ∩ (A₀ ∩ st.E_rem)).card : ℝ) < 0.08 * c_A * ε₀ * (k : ℝ))
        q_step hstep_le
      have hprod' : (μt.prod νt).prob BadNew ≤ q_step * μt.prob GoodPrev := hprod
      have hle1 : μt.prob GoodPrev ≤ 1 := μt.prob_le_one _
      nlinarith
    have hor := (μt.prod νt).prob_or_le (fun p => BadT t p.1) BadNew
    have hih : μt.prob (BadT t) ≤ (t : ℝ) * q_step := ih (by omega)
    calc (nibbleDist m p_seq hp0 hp1 (t + 1)).prob (BadT (t + 1))
        ≤ (μt.prod νt).prob (fun p => BadT t p.1) + (μt.prod νt).prob BadNew := le_trans hsplit hor
      _ ≤ (t : ℝ) * q_step + q_step := by rw [hfirst]; linarith
      _ = ((t + 1 : ℕ) : ℝ) * q_step := by push_cast; ring

end AbsorberTracking

end Bermond
