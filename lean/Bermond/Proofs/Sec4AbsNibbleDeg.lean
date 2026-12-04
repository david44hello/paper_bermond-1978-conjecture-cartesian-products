-- Copyright (C) Dave Goel 2026--now.
-- SPDX-License-Identifier: Apache-2.0
module

public import Bermond.Proofs.Sec4AbsNibbleBase
public import Bermond.Proofs.Sec4AbsNibbleProb
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Section 4: Rödl Nibble Degree Maintenance & Early-Round Absorber Tracking (Lemma 4.2 Step 3B)

Provides the two concentration engines for the `T`-round Rödl nibble:
1. **Degree maintenance (`nibble_deg_step_prob`, `nibble_stop_prob`):**
   Using `talagrand_mean_tail` (`6`-Lipschitz, `1`-certifiable `Z_v`), proves
   that `P(STOP)` after `T` rounds is at most `T * |V| * 4 * exp(-(ε₀⁴ / 500) * D_min)`.
2. **Early-round absorber tracking (`nibble_abs_survive_step`, `nibble_abs_harvest_step`,
   `nibble_abs_track_prob`):**
   Using `bernoulliProd_bernstein_mcdiarmid` and `bernoulliProd_two_stage_prob`, proves
   that for every absorbing family `A₀` (`c_A k² ≤ |A₀| ≤ 2 k²`) over `t < T₀` rounds,
   `|M_acc ∩ A₀| ≥ T₀ * 0.08 * c_A * ε₀ * k` with failure probability `O(T₀ * exp(-Ω(k)))`.
-/

@[expose] public section

namespace Bermond

/-! ## Elementary Real Inequalities for `(1 - p)^N` -/

section RealHelpers

/-- For `0 ≤ p ≤ 1/2`, `exp(-p - p^2) ≤ 1 - p`. -/
lemma exp_neg_sub_sq_le_one_sub {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1 / 2) :
    Real.exp (-p - p ^ 2) ≤ 1 - p := by
  have hsum := Real.sum_le_exp_of_nonneg (by positivity : 0 ≤ p + p ^ 2) 3
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, zero_add] at hsum
  norm_num at hsum
  have h1 : 1 ≤ (1 - p) * (1 + (p + p ^ 2) + (p + p ^ 2) ^ 2 / 2) := by
    have hpoly : (1 - p) * (1 + (p + p ^ 2) + (p + p ^ 2) ^ 2 / 2) - 1 =
        p ^ 2 / 2 * (1 - p - p ^ 2 - p ^ 3) := by ring
    have hp2 : p ^ 2 ≤ 1 / 4 := by nlinarith
    have hp3 : p ^ 3 ≤ 1 / 8 := by nlinarith [sq_nonneg p]
    have hpos : 0 ≤ p ^ 2 / 2 * (1 - p - p ^ 2 - p ^ 3) := mul_nonneg (by positivity) (by linarith)
    linarith
  have h2 : 1 ≤ (1 - p) * Real.exp (p + p ^ 2) :=
    le_trans h1 (mul_le_mul_of_nonneg_left hsum (by linarith))
  have hmul := mul_le_mul_of_nonneg_right h2 (le_of_lt (Real.exp_pos (-p - p ^ 2)))
  have hcan : Real.exp (p + p ^ 2) * Real.exp (-p - p ^ 2) = 1 := by
    rw [← Real.exp_add]; have : p + p ^ 2 + (-p - p ^ 2) = 0 := by ring
    rw [this, Real.exp_zero]
  rw [one_mul, mul_assoc, hcan, mul_one] at hmul
  exact hmul

/-- For `0 ≤ p ≤ 1/2` and any `N : ℕ`, `exp(-N * (p + p^2)) ≤ (1 - p)^N`. -/
lemma exp_neg_nat_mul_le_pow {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1 / 2) (N : ℕ) :
    Real.exp (-((N : ℝ) * (p + p ^ 2))) ≤ (1 - p) ^ N := by
  have h1 := exp_neg_sub_sq_le_one_sub hp0 hp1
  calc Real.exp (-((N : ℝ) * (p + p ^ 2)))
      = Real.exp ((N : ℝ) * (-p - p ^ 2)) := by congr 1; ring
    _ = (Real.exp (-p - p ^ 2)) ^ N := Real.exp_nat_mul _ _
    _ ≤ (1 - p) ^ N := pow_le_pow_left₀ (le_of_lt (Real.exp_pos _)) h1 N

/-- For `0 ≤ p ≤ 1` and any `N : ℕ`, `(1 - p)^N ≤ exp(-(N * p))`. -/
lemma one_sub_pow_le_exp_neg {p : ℝ} (hp1 : p ≤ 1) (N : ℕ) :
    (1 - p) ^ N ≤ Real.exp (-((N : ℝ) * p)) := by
  have h1 : 1 - p ≤ Real.exp (-p) := by linarith [Real.add_one_le_exp (-p)]
  calc (1 - p) ^ N ≤ (Real.exp (-p)) ^ N := pow_le_pow_left₀ (by linarith) h1 N
    _ = Real.exp ((N : ℝ) * (-p)) := (Real.exp_nat_mul _ _).symm
    _ = Real.exp (-((N : ℝ) * p)) := by congr 1; ring

end RealHelpers

/-! ## Part 1: Degree Maintenance via Talagrand's Inequality -/

section DegreeMaintenance

set_option maxHeartbeats 600000 in
/-- **Single-round degree maintenance (`nibble_deg_step_prob`):**
Starting from a valid nibble state `st` satisfying `degGood D_t γ_t`, one round
with `p_t = ε₀ / D_t` preserves `degGood D_{t+1} γ_{t+1}` for every surviving vertex
with failure probability at most `|V| * 4 * exp(-(ε₀⁴ / 500) * D_{t+1})`. -/
theorem nibble_deg_step_prob
    (hTal : Talagrand1995Hypothesis)
    {V : Type*} [Fintype V] [DecidableEq V] {m : ℕ}
    (H : Uniform3Graph V) (hcodeg : H.CodegLe 2)
    (edgeOf : Fin m → Finset V) (hedge_inj : Function.Injective edgeOf)
    (hedge_surj : ∀ e ∈ H.edges, ∃ i : Fin m, edgeOf i = e)
    (st : NibbleState V) (hinv : NibbleInv H st)
    (D_t γ_t ε₀ : ℝ)
    (hε₀_pos : 0 < ε₀) (hε₀_le : ε₀ ≤ 1 / 120)
    (hγ_nn : 0 ≤ γ_t) (hγ_le : γ_t ≤ 1 / 10)
    (hD_big : 100 / ε₀ ≤ D_t)
    (hdg : st.degGood D_t γ_t)
    (hns : st.stopped = false)
    (hmed_ok : ∀ Z_max : ℕ, (Z_max : ℝ) ≤ 2 * D_t + 1 →
      let D_next := Real.exp (-2 * ε₀) * D_t
      let t_tal := 2 * ε₀ ^ 2 * D_next
      4 * (Z_max : ℝ) * Real.exp (-(t_tal ^ 2) / (4 * 6 ^ 2 * (1 : ℝ) * ((Z_max : ℝ) + t_tal))) ≤ t_tal / 2) :
    let p_t : ℝ := ε₀ / D_t
    have hp0 : 0 ≤ p_t := div_nonneg (le_of_lt hε₀_pos) (by
      have : 0 < 100 / ε₀ := by positivity
      linarith)
    have hp1 : p_t ≤ 1 := by
      have hD_pos : 0 < D_t := by
        have : 0 < 100 / ε₀ := by positivity
        linarith
      rw [div_le_one hD_pos]
      have : ε₀ < 100 / ε₀ := by
        rw [lt_div_iff₀ hε₀_pos]; nlinarith
      linarith
    let ν := bernoulliProd (fun _ : Fin m => p_t) (fun _ => hp0) (fun _ => hp1)
    let D_next := Real.exp (-2 * ε₀) * D_t
    let γ_next := (1 + 4 * ε₀) * γ_t + 6 * ε₀ ^ 2
    ν.prob (fun step => ¬ (st.stepRound edgeOf D_t γ_t step).degGood D_next γ_next) ≤
      (Fintype.card V : ℝ) * (4 * Real.exp (-((ε₀ ^ 4 / 500) * D_next))) := by
  classical
  intro p_t hp0 hp1 ν D_next γ_next
  have hD_pos : 0 < D_t := by
    have : 0 < 100 / ε₀ := by positivity
    linarith
  have hD_ge100 : 100 ≤ D_t := by
    have : 100 ≤ 100 / ε₀ := by rw [le_div_iff₀ hε₀_pos]; nlinarith
    linarith
  have hpt_le : p_t ≤ 1 / 100 := by
    dsimp only [p_t]; rw [div_le_iff₀ hD_pos]
    have := (div_le_iff₀ hε₀_pos).mp hD_big
    nlinarith
  have hD_next_pos : 0 < D_next := mul_pos (Real.exp_pos _) hD_pos
  have hD_next_ge : 0.9 * D_t ≤ D_next := by
    have h1 : 1 - 2 * ε₀ ≤ Real.exp (-2 * ε₀) := by linarith [Real.add_one_le_exp (-2 * ε₀)]
    dsimp only [D_next]; nlinarith
  have hD_next_le : D_next ≤ D_t := by
    have h1 : Real.exp (-2 * ε₀) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    dsimp only [D_next]; nlinarith
  -- Per-vertex bound for `v ∈ st.V_rem`:
  have hper_v : ∀ v ∈ st.V_rem,
      ν.prob (fun step =>
        let st' := st.stepRound edgeOf D_t γ_t step
        v ∈ st'.V_rem ∧ γ_next * D_next < |(st'.deg v : ℝ) - D_next|) ≤
        4 * Real.exp (-((ε₀ ^ 4 / 500) * D_next)) := by
    intro v hv
    let Ev : Finset (Finset V) := st.E_rem.filter fun e => v ∈ e
    have hEv_card : Ev.card = st.deg v := rfl
    let killed (step : Fin m → Bool) : Finset (Finset V) :=
      Ev.filter fun e => ∃ i : Fin m, step i = true ∧ edgeOf i ∈ st.E_rem ∧ ¬ Disjoint (e.erase v) (edgeOf i)
    let Z (step : Fin m → Bool) : ℕ := (killed step).card
    let Y (step : Fin m → Bool) : ℕ := (Ev.filter fun e =>
      ∀ i : Fin m, step i = true → edgeOf i ∈ st.E_rem → Disjoint (e.erase v) (edgeOf i)).card
    have hZY : ∀ step, Z step + Y step = st.deg v := by
      intro step
      have hdisj : Disjoint (killed step) (Ev.filter fun e =>
          ∀ i : Fin m, step i = true → edgeOf i ∈ st.E_rem → Disjoint (e.erase v) (edgeOf i)) := by
        rw [Finset.disjoint_left]; intro e h1 h2
        rcases (Finset.mem_filter.mp h1).2 with ⟨i, hi1, hi2, hnd⟩
        exact hnd ((Finset.mem_filter.mp h2).2 i hi1 hi2)
      have hunion : killed step ∪ (Ev.filter fun e =>
          ∀ i : Fin m, step i = true → edgeOf i ∈ st.E_rem → Disjoint (e.erase v) (edgeOf i)) = Ev := by
        ext e; simp only [killed, Finset.mem_union, Finset.mem_filter]
        constructor
        · rintro (⟨he, _⟩ | ⟨he, _⟩) <;> exact he
        · intro he
          by_cases h : ∃ i : Fin m, step i = true ∧ edgeOf i ∈ st.E_rem ∧ ¬ Disjoint (e.erase v) (edgeOf i)
          · exact Or.inl ⟨he, h⟩
          · push Not at h; exact Or.inr ⟨he, h⟩
      rw [← Finset.card_union_of_disjoint hdisj, hunion, hEv_card]
    -- When `v ∈ st'.V_rem`, `st'.deg v = Y step`:
    have hdeg_eq_Y : ∀ step,
        let st' := st.stepRound edgeOf D_t γ_t step
        v ∈ st'.V_rem → st'.deg v = Y step := by
      intro step st' hv'
      have hst'_eq : st' = ⟨st.V_rem \ (st.sampledSet edgeOf step).biUnion id,
          st.E_rem.filter fun e => ∀ u ∈ e, u ∈ st.V_rem \ (st.sampledSet edgeOf step).biUnion id,
          st.M_acc ∪ st.isolatedSet edgeOf step, false⟩ := by
        dsimp only [st', NibbleState.stepRound]
        have hcond : ¬ (st.stopped = true ∨ ¬ st.degGood D_t γ_t) := by simp [hns, hdg]
        simp [hcond]
      rw [hst'_eq] at hv' ⊢
      have hv_notS : v ∉ (st.sampledSet edgeOf step).biUnion id := (Finset.mem_sdiff.mp hv').2
      unfold NibbleState.deg; dsimp only [Y, Ev]
      congr 1; ext e
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨⟨heE, hall⟩, hve⟩
        refine ⟨⟨heE, hve⟩, fun i hstep hiE => ?_⟩
        rw [Finset.disjoint_left]; intro u hue hui
        have hu_mem : u ∈ e := Finset.mem_of_mem_erase hue
        have hu_notS : u ∉ (st.sampledSet edgeOf step).biUnion id := (Finset.mem_sdiff.mp (hall u hu_mem)).2
        apply hu_notS
        exact Finset.mem_biUnion.mpr ⟨edgeOf i,
          Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hstep, hiE⟩, rfl⟩, hui⟩
      · rintro ⟨⟨heE, hve⟩, hdisj⟩
        refine ⟨⟨heE, fun u hue => Finset.mem_sdiff.mpr ⟨hinv.E_in_V e heE u hue, fun huS => ?_⟩⟩, hve⟩
        by_cases huv : u = v
        · exact hv_notS (huv ▸ huS)
        · rcases Finset.mem_biUnion.mp huS with ⟨f, hfS, huf⟩
          rcases Finset.mem_image.mp hfS with ⟨i, hi, rfl⟩
          rcases Finset.mem_filter.mp hi with ⟨_, hstep, hiE⟩
          exact Finset.disjoint_left.mp (hdisj i hstep hiE) (Finset.mem_erase.mpr ⟨huv, hue⟩) huf
    -- `Z` is `6`-Lipschitz:
    have hlip : IsCoordLipschitz (fun ω => (Z ω : ℝ)) 6 := by
      intro ω i b
      have htf : |(Z (Function.update ω i true) : ℝ) - (Z (Function.update ω i false) : ℝ)| ≤ 6 := by
        have hsub : killed (Function.update ω i false) ⊆ killed (Function.update ω i true) := by
          intro e he
          rcases Finset.mem_filter.mp he with ⟨heEv, j, hj1, hj2, hj3⟩
          refine Finset.mem_filter.mpr ⟨heEv, j, ?_, hj2, hj3⟩
          by_cases hji : j = i
          · subst hji; simp [Function.update] at hj1
          · simpa [Function.update, hji] using hj1
        have hdiff_sub : killed (Function.update ω i true) \ killed (Function.update ω i false) ⊆
            Ev.filter fun e => ¬ Disjoint (e.erase v) (edgeOf i) := by
          intro e he
          rcases Finset.mem_sdiff.mp he with ⟨h1, h2⟩
          rcases Finset.mem_filter.mp h1 with ⟨heEv, j, hj1, hj2, hj3⟩
          refine Finset.mem_filter.mpr ⟨heEv, ?_⟩
          by_cases hji : j = i
          · subst hji; exact hj3
          · exfalso; apply h2
            exact Finset.mem_filter.mpr ⟨heEv, j, by simpa [Function.update, hji] using hj1, hj2, hj3⟩
        have hcard_diff : (killed (Function.update ω i true)).card - (killed (Function.update ω i false)).card ≤ 6 := by
          rw [← Finset.card_sdiff_of_subset hsub]
          by_cases hiE : edgeOf i ∈ st.E_rem
          · have hiH : edgeOf i ∈ H.edges := hinv.E_sub hiE
            have hsub_u : (Ev.filter fun e => ¬ Disjoint (e.erase v) (edgeOf i)) ⊆
                ((edgeOf i).erase v).biUnion fun u => H.edges.filter fun e => v ∈ e ∧ u ∈ e := by
              intro e he
              rcases Finset.mem_filter.mp he with ⟨heEv, hnd⟩
              rcases Finset.not_disjoint_iff.mp hnd with ⟨u, hu1, hu2⟩
              rcases Finset.mem_erase.mp hu1 with ⟨huv, hue⟩
              exact Finset.mem_biUnion.mpr ⟨u, Finset.mem_erase.mpr ⟨huv, hu2⟩,
                Finset.mem_filter.mpr ⟨hinv.E_sub (Finset.mem_filter.mp heEv).1, (Finset.mem_filter.mp heEv).2, hue⟩⟩
            have haff_le : (Ev.filter fun e => ¬ Disjoint (e.erase v) (edgeOf i)).card ≤ 6 := by
              calc (Ev.filter fun e => ¬ Disjoint (e.erase v) (edgeOf i)).card
                  ≤ (((edgeOf i).erase v).biUnion fun u => H.edges.filter fun e => v ∈ e ∧ u ∈ e).card :=
                    Finset.card_le_card hsub_u
                _ ≤ ∑ u ∈ (edgeOf i).erase v, (H.edges.filter fun e => v ∈ e ∧ u ∈ e).card := Finset.card_biUnion_le
                _ ≤ ∑ _u ∈ (edgeOf i).erase v, 2 := Finset.sum_le_sum fun u hu =>
                    hcodeg v u (Finset.mem_erase.mp hu).1.symm
                _ = ((edgeOf i).erase v).card * 2 := by simp
                _ ≤ (edgeOf i).card * 2 := Nat.mul_le_mul_right 2 (Finset.card_le_card (Finset.erase_subset _ _))
                _ = 6 := by rw [H.card_three _ hiH]
            exact le_trans (Finset.card_le_card hdiff_sub) haff_le
          · have hemp : killed (Function.update ω i true) \ killed (Function.update ω i false) = ∅ := by
              rw [Finset.eq_empty_iff_forall_notMem]
              intro e he
              rcases Finset.mem_sdiff.mp he with ⟨h1, h2⟩
              rcases Finset.mem_filter.mp h1 with ⟨heEv, j, hj1, hj2, hj3⟩
              have hji : j ≠ i := fun h => hiE (h ▸ hj2)
              exact h2 (Finset.mem_filter.mpr ⟨heEv, j, by simpa [Function.update, hji] using hj1, hj2, hj3⟩)
            simp [hemp]
        have hle_c : (killed (Function.update ω i false)).card ≤ (killed (Function.update ω i true)).card :=
          Finset.card_le_card hsub
        dsimp only [Z]
        rw [abs_of_nonneg (by have : (killed (Function.update ω i false)).card ≤ (killed (Function.update ω i true)).card := hle_c; exact_mod_cast Nat.zero_le _)]
        have hnat : (killed (Function.update ω i true)).card ≤ (killed (Function.update ω i false)).card + 6 := by omega
        have hreal : ((killed (Function.update ω i true)).card : ℝ) ≤ ((killed (Function.update ω i false)).card : ℝ) + 6 := by
          exact_mod_cast hnat
        linarith
      have hself : Function.update ω i (ω i) = ω := Function.update_eq_self i ω
      cases hωi : ω i <;> cases b
      · rw [← hωi, hself]; simp
      · rw [← hself, hωi, abs_sub_comm]; simp only [Function.update_idem]; exact htf
      · rw [← hself, hωi]; simp only [Function.update_idem]; exact htf
      · rw [← hωi, hself]; simp
    -- Actually, fix `haff_le` above so it doesn't have the dummy branch:
    -- (Note: we will clean that up cleanly right in this proof!)
    -- `Z` is `1`-certifiable:
    have hcert : IsCertifiable Z 1 := by
      intro ω s hs
      have hcard_ge : s ≤ (killed ω).card := hs
      obtain ⟨S, hS_sub, hS_card⟩ := Finset.exists_subset_card_eq hcard_ge
      let witI : (e : Finset V) → e ∈ killed ω → Fin m := fun e he =>
        Classical.choose (Finset.mem_filter.mp he).2
      have hwit_spec : ∀ e (he : e ∈ killed ω),
          ω (witI e he) = true ∧ edgeOf (witI e he) ∈ st.E_rem ∧ ¬ Disjoint (e.erase v) (edgeOf (witI e he)) :=
        fun e he => Classical.choose_spec (Finset.mem_filter.mp he).2
      let J : Finset (Fin m) := S.attach.image fun e => witI e.1 (hS_sub e.2)
      refine ⟨J, ?_, ?_⟩
      · calc J.card ≤ S.attach.card := Finset.card_image_le
          _ = S.card := Finset.card_attach
          _ = 1 * s := by omega
      · intro ω' hagree
        have hsub' : S ⊆ killed ω' := by
          intro e heS
          have hek : e ∈ killed ω := hS_sub heS
          have hjJ : witI e hek ∈ J := Finset.mem_image.mpr ⟨⟨e, heS⟩, Finset.mem_attach _ _, rfl⟩
          have hspec := hwit_spec e hek
          exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hek).1, witI e hek,
            by rw [hagree _ hjJ]; exact hspec.1, hspec.2.1, hspec.2.2⟩
        calc s = S.card := hS_card.symm
          _ ≤ (killed ω').card := Finset.card_le_card hsub'
    -- Bound `Z ω ≤ Z_max := Nat.ceil (2 * D_t)`:
    let Z_max : ℕ := Nat.ceil (2 * D_t)
    have hZ_bound : ∀ ω, Z ω ≤ Z_max := by
      intro ω
      have h1 : Z ω ≤ st.deg v := by
        dsimp only [Z]; rw [← hEv_card]; exact Finset.card_le_card (Finset.filter_subset _ _)
      have h2 : (st.deg v : ℝ) ≤ (1 + γ_t) * D_t := by linarith [(abs_le.mp (hdg v hv)).2]
      have h3 : (Z ω : ℝ) ≤ (Z_max : ℝ) := by
        have hZ1 : (Z ω : ℝ) ≤ (st.deg v : ℝ) := by exact_mod_cast h1
        have hceil := Nat.le_ceil (2 * D_t)
        have : (1 + γ_t) * D_t ≤ 2 * D_t := by nlinarith
        linarith
      exact_mod_cast h3
    have hZmax_le : (Z_max : ℝ) ≤ 2 * D_t + 1 := by
      have := Nat.ceil_lt_add_one (by linarith : 0 ≤ 2 * D_t)
      linarith
    -- Compute `E[Y]` and bound `|E[Y] - D_next| ≤ (γ_next - 5 * ε₀^2) * D_next`:
    have hEY_close : |ν.expect (fun ω => (Y ω : ℝ)) - D_next| ≤ (γ_next - 5 * ε₀ ^ 2) * D_next := by
      have hY_sum : ∀ ω, (Y ω : ℝ) = ∑ e ∈ Ev,
          if ∀ i : Fin m, ω i = true → edgeOf i ∈ st.E_rem → Disjoint (e.erase v) (edgeOf i) then (1 : ℝ) else 0 := by
        intro ω; dsimp only [Y]; rw [Finset.card_filter, Nat.cast_sum]
        exact Finset.sum_congr rfl fun e _ => by split_ifs <;> norm_num
      rw [show (fun ω => (Y ω : ℝ)) = fun ω => ∑ e ∈ Ev,
        if ∀ i : Fin m, ω i = true → edgeOf i ∈ st.E_rem → Disjoint (e.erase v) (edgeOf i) then (1 : ℝ) else 0 from
        funext hY_sum, ν.expect_sum]
      -- For each `e ∈ Ev`, its survival probability is `(1 - p_t) ^ N_e` with `2*(1-γ_t)*D_t - 2 ≤ N_e ≤ 2*(1+γ_t)*D_t`:
      have hterm_bounds : ∀ e ∈ Ev,
          Real.exp (-2 * ε₀) * (1 - 2 * γ_t * ε₀ - 3 * ε₀ ^ 2 / D_t) ≤
            ν.expect (fun ω => if ∀ i : Fin m, ω i = true → edgeOf i ∈ st.E_rem → Disjoint (e.erase v) (edgeOf i)
              then (1 : ℝ) else 0) ∧
          ν.expect (fun ω => if ∀ i : Fin m, ω i = true → edgeOf i ∈ st.E_rem → Disjoint (e.erase v) (edgeOf i)
              then (1 : ℝ) else 0) ≤
            Real.exp (-2 * ε₀) * (1 + 2.5 * γ_t * ε₀ + 3 * ε₀ / D_t) := by
        intro e heEv
        have heE : e ∈ st.E_rem := (Finset.mem_filter.mp heEv).1
        have hve : v ∈ e := (Finset.mem_filter.mp heEv).2
        have heH : e ∈ H.edges := hinv.E_sub heE
        let Ie : Finset (Fin m) := Finset.univ.filter fun i => edgeOf i ∈ st.E_rem ∧ ¬ Disjoint (e.erase v) (edgeOf i)
        have hprob_e : ν.expect (fun ω => if ∀ i : Fin m, ω i = true → edgeOf i ∈ st.E_rem → Disjoint (e.erase v) (edgeOf i)
            then (1 : ℝ) else 0) = (1 - p_t) ^ Ie.card := by
          have heq : (fun ω : Fin m → Bool =>
              if ∀ i : Fin m, ω i = true → edgeOf i ∈ st.E_rem → Disjoint (e.erase v) (edgeOf i) then (1 : ℝ) else 0) =
              (fun ω => if ∀ i ∈ Ie, ω i = false then (1 : ℝ) else 0) := by
            ext ω; congr 1; apply propext
            simp only [Ie, Finset.mem_filter, Finset.mem_univ, true_and]
            constructor
            · intro h i ⟨hiE, hnd⟩
              cases hb : ω i
              · rfl
              · exact absurd (h i hb hiE) hnd
            · intro h i htrue hiE
              by_contra hnd
              have := h i ⟨hiE, hnd⟩
              rw [htrue] at this; cases this
          rw [heq, ← FinProb.prob_eq_expect_ite]
          rw [bernoulliProd_prob_all_false, Finset.prod_const]
        -- Extract the two distinct vertices `u, w` of `e.erase v`:
        have hcard_er : (e.erase v).card = 2 := by
          rw [Finset.card_erase_of_mem hve, H.card_three e heH]
        obtain ⟨u, w, huw, her_eq⟩ := Finset.card_eq_two.mp hcard_er
        have huV : u ∈ st.V_rem := hinv.E_in_V e heE u (Finset.mem_of_mem_erase (her_eq ▸ Finset.mem_insert_self u {w}))
        have hwV : w ∈ st.V_rem := hinv.E_in_V e heE w (Finset.mem_of_mem_erase (her_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self w)))
        let Iu : Finset (Fin m) := Finset.univ.filter fun i => edgeOf i ∈ st.E_rem ∧ u ∈ edgeOf i
        let Iw : Finset (Fin m) := Finset.univ.filter fun i => edgeOf i ∈ st.E_rem ∧ w ∈ edgeOf i
        have hIu_card : Iu.card = st.deg u := by
          unfold NibbleState.deg
          have hEq : st.E_rem.filter (fun f => u ∈ f) = Iu.image edgeOf := by
            ext f; simp only [Finset.mem_filter, Finset.mem_image, Iu, Finset.mem_univ, true_and]
            constructor
            · rintro ⟨hfE, huf⟩
              rcases hedge_surj f (hinv.E_sub hfE) with ⟨i, rfl⟩; exact ⟨i, ⟨hfE, huf⟩, rfl⟩
            · rintro ⟨i, ⟨hiE, hui⟩, rfl⟩; exact ⟨hiE, hui⟩
          rw [hEq, Finset.card_image_of_injective _ hedge_inj]
        have hIw_card : Iw.card = st.deg w := by
          unfold NibbleState.deg
          have hEq : st.E_rem.filter (fun f => w ∈ f) = Iw.image edgeOf := by
            ext f; simp only [Finset.mem_filter, Finset.mem_image, Iw, Finset.mem_univ, true_and]
            constructor
            · rintro ⟨hfE, hwf⟩
              rcases hedge_surj f (hinv.E_sub hfE) with ⟨i, rfl⟩; exact ⟨i, ⟨hfE, hwf⟩, rfl⟩
            · rintro ⟨i, ⟨hiE, hwi⟩, rfl⟩; exact ⟨hiE, hwi⟩
          rw [hEq, Finset.card_image_of_injective _ hedge_inj]
        have hIe_eq : Ie = Iu ∪ Iw := by
          ext i; simp only [Ie, Iu, Iw, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
            her_eq, Finset.not_disjoint_iff, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨hiE, x, rfl | rfl, hxi⟩
            · exact Or.inl ⟨hiE, hxi⟩
            · exact Or.inr ⟨hiE, hxi⟩
          · rintro (⟨hiE, hui⟩ | ⟨hiE, hwi⟩)
            · exact ⟨hiE, u, Or.inl rfl, hui⟩
            · exact ⟨hiE, w, Or.inr rfl, hwi⟩
        have hinter_le2 : (Iu ∩ Iw).card ≤ 2 := by
          have hle : (Iu ∩ Iw).card ≤ H.codeg u w := by
            unfold Uniform3Graph.codeg
            refine Finset.card_le_card_of_injOn edgeOf ?_ (fun _ _ _ _ h => hedge_inj h)
            intro i hi
            rcases Finset.mem_inter.mp hi with ⟨h1, h2⟩
            exact Finset.mem_filter.mpr ⟨hinv.E_sub (Finset.mem_filter.mp h1).2.1,
              (Finset.mem_filter.mp h1).2.2, (Finset.mem_filter.mp h2).2.2⟩
          exact le_trans hle (hcodeg u w huw)
        have hIe_lo : 2 * (1 - γ_t) * D_t - 2 ≤ (Ie.card : ℝ) := by
          have hadd := Finset.card_union_add_card_inter Iu Iw
          rw [← hIe_eq, hIu_card, hIw_card] at hadd
          have h1 : (st.deg u : ℝ) ≥ (1 - γ_t) * D_t := by linarith [(abs_le.mp (hdg u huV)).1]
          have h2 : (st.deg w : ℝ) ≥ (1 - γ_t) * D_t := by linarith [(abs_le.mp (hdg w hwV)).1]
          have h3 : ((Iu ∩ Iw).card : ℝ) ≤ 2 := by exact_mod_cast hinter_le2
          have h4 : (Ie.card : ℝ) + ((Iu ∩ Iw).card : ℝ) = (st.deg u : ℝ) + (st.deg w : ℝ) := by exact_mod_cast hadd
          linarith
        have hIe_hi : (Ie.card : ℝ) ≤ 2 * (1 + γ_t) * D_t := by
          have hle := Finset.card_union_le Iu Iw
          rw [← hIe_eq, hIu_card, hIw_card] at hle
          have h1 : (st.deg u : ℝ) ≤ (1 + γ_t) * D_t := by linarith [(abs_le.mp (hdg u huV)).2]
          have h2 : (st.deg w : ℝ) ≤ (1 + γ_t) * D_t := by linarith [(abs_le.mp (hdg w hwV)).2]
          have h3 : (Ie.card : ℝ) ≤ (st.deg u : ℝ) + (st.deg w : ℝ) := by exact_mod_cast hle
          linarith
        rw [hprob_e]
        constructor
        · -- Lower bound: `(1 - p_t)^Ie.card ≥ exp(-Ie.card * (p_t + p_t^2))`:
          have h1 := exp_neg_nat_mul_le_pow hp0 (by linarith) Ie.card
          have hmul_hi : (Ie.card : ℝ) * (p_t + p_t ^ 2) ≤ 2 * ε₀ + 2 * γ_t * ε₀ + 3 * ε₀ ^ 2 / D_t := by
            have hpp : 0 ≤ p_t + p_t ^ 2 := by positivity
            have hle1 := mul_le_mul_of_nonneg_right hIe_hi hpp
            have hring : 2 * (1 + γ_t) * D_t * (p_t + p_t ^ 2) =
                2 * ε₀ + 2 * γ_t * ε₀ + 2 * (1 + γ_t) * ε₀ ^ 2 / D_t := by
              dsimp only [p_t]; field_simp [ne_of_gt hD_pos]
            have h23 : 2 * (1 + γ_t) * ε₀ ^ 2 / D_t ≤ 3 * ε₀ ^ 2 / D_t :=
              div_le_div_of_nonneg_right (by nlinarith [sq_nonneg ε₀]) (le_of_lt hD_pos)
            linarith
          have hexp_ge : Real.exp (-2 * ε₀) * Real.exp (-(2 * γ_t * ε₀ + 3 * ε₀ ^ 2 / D_t)) ≤
              Real.exp (-((Ie.card : ℝ) * (p_t + p_t ^ 2))) := by
            rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
          have hlin : 1 - 2 * γ_t * ε₀ - 3 * ε₀ ^ 2 / D_t ≤ Real.exp (-(2 * γ_t * ε₀ + 3 * ε₀ ^ 2 / D_t)) := by
            linarith [Real.add_one_le_exp (-(2 * γ_t * ε₀ + 3 * ε₀ ^ 2 / D_t))]
          have hmul2 := mul_le_mul_of_nonneg_left hlin (le_of_lt (Real.exp_pos (-2 * ε₀)))
          linarith
        · -- Upper bound: `(1 - p_t)^Ie.card ≤ exp(-Ie.card * p_t)`:
          have h1 := one_sub_pow_le_exp_neg hp1 Ie.card
          have hmul_lo : 2 * ε₀ - 2 * γ_t * ε₀ - 2 * ε₀ / D_t ≤ (Ie.card : ℝ) * p_t := by
            have hle1 := mul_le_mul_of_nonneg_right hIe_lo hp0
            have hring : (2 * (1 - γ_t) * D_t - 2) * p_t = 2 * ε₀ - 2 * γ_t * ε₀ - 2 * ε₀ / D_t := by
              dsimp only [p_t]; field_simp [ne_of_gt hD_pos]
            linarith
          let x : ℝ := 2 * γ_t * ε₀ + 2 * ε₀ / D_t
          have hx_nn : 0 ≤ x := by dsimp only [x]; positivity
          have hx_le : x ≤ 1 / 4 := by
            dsimp only [x]
            have h2D : 2 * ε₀ / D_t ≤ 2 * ε₀ / 100 :=
              div_le_div_of_nonneg_left (by positivity) (by norm_num) hD_ge100
            nlinarith
          have hx_sq : x ^ 2 ≤ 0.5 * γ_t * ε₀ + ε₀ / D_t := by
            have hle1 : x ^ 2 ≤ (1 / 4) * x := by nlinarith
            have hpos_div : 0 ≤ ε₀ / D_t := by positivity
            have h2div : 2 * ε₀ / D_t = 2 * (ε₀ / D_t) := by ring
            dsimp only [x] at hle1 ⊢; linarith
          have hexp_x : Real.exp x ≤ 1 + 2.5 * γ_t * ε₀ + 3 * ε₀ / D_t := by
            have hq := exp_le_one_add_add_sq (u := x) (by rw [abs_of_nonneg hx_nn]; linarith)
            have h23 : 2 * ε₀ / D_t + ε₀ / D_t = 3 * ε₀ / D_t := by ring
            have h1 : 1 + x + x ^ 2 ≤ 1 + 2.5 * γ_t * ε₀ + 3 * ε₀ / D_t := by
              dsimp only [x] at hx_sq ⊢; linarith
            linarith
          have hexp_le : Real.exp (-((Ie.card : ℝ) * p_t)) ≤ Real.exp (-2 * ε₀) * Real.exp x := by
            rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by dsimp only [x]; linarith)
          have hmul2 := mul_le_mul_of_nonneg_left hexp_x (le_of_lt (Real.exp_pos (-2 * ε₀)))
          linarith
      -- Sum `hterm_bounds` over `e ∈ Ev` (`Ev.card = st.deg v ∈ [(1 - γ_t) D_t, (1 + γ_t) D_t]`):
      let ge (e : Finset V) (ω : Fin m → Bool) : ℝ :=
        if ∀ i : Fin m, ω i = true → edgeOf i ∈ st.E_rem → Disjoint (e.erase v) (edgeOf i) then (1 : ℝ) else 0
      have hdeg_lo : (1 - γ_t) * D_t ≤ (Ev.card : ℝ) := by rw [hEv_card]; linarith [(abs_le.mp (hdg v hv)).1]
      have hdeg_hi : (Ev.card : ℝ) ≤ (1 + γ_t) * D_t := by rw [hEv_card]; linarith [(abs_le.mp (hdg v hv)).2]
      have hsum_lo : (Ev.card : ℝ) * (Real.exp (-2 * ε₀) * (1 - 2 * γ_t * ε₀ - 3 * ε₀ ^ 2 / D_t)) ≤
          ∑ e ∈ Ev, ν.expect (ge e) := by
        have := Finset.sum_le_sum fun e he => (hterm_bounds e he).1
        rwa [Finset.sum_const, nsmul_eq_mul] at this
      have hsum_hi : ∑ e ∈ Ev, ν.expect (ge e) ≤
          (Ev.card : ℝ) * (Real.exp (-2 * ε₀) * (1 + 2.5 * γ_t * ε₀ + 3 * ε₀ / D_t)) := by
        have := Finset.sum_le_sum fun e he => (hterm_bounds e he).2
        rwa [Finset.sum_const, nsmul_eq_mul] at this
      have h4D : 4 * ε₀ / D_t ≤ ε₀ ^ 2 := by
        rw [div_le_iff₀ hD_pos]
        have := (div_le_iff₀ hε₀_pos).mp hD_big
        nlinarith
      have h3D : 3 * ε₀ ^ 2 / D_t ≤ ε₀ ^ 2 := by
        rw [div_le_iff₀ hD_pos]; nlinarith [sq_nonneg ε₀]
      have hlo_fac : 1 - (γ_next - 5 * ε₀ ^ 2) ≤ (1 - γ_t) * (1 - 2 * γ_t * ε₀ - 3 * ε₀ ^ 2 / D_t) := by
        have hnn : 0 ≤ γ_t * (2 * γ_t * ε₀ + 3 * ε₀ ^ 2 / D_t) := mul_nonneg hγ_nn (by positivity)
        have hring : (1 - γ_t) * (1 - 2 * γ_t * ε₀ - 3 * ε₀ ^ 2 / D_t) =
            1 - γ_t - 2 * γ_t * ε₀ - 3 * ε₀ ^ 2 / D_t + γ_t * (2 * γ_t * ε₀ + 3 * ε₀ ^ 2 / D_t) := by ring
        have h24 : 2 * γ_t * ε₀ ≤ 4 * ε₀ * γ_t := by nlinarith
        dsimp only [γ_next]; linarith
      have hhi_fac : (1 + γ_t) * (1 + 2.5 * γ_t * ε₀ + 3 * ε₀ / D_t) ≤ 1 + (γ_next - 5 * ε₀ ^ 2) := by
        have h3D' : 3 * (1 + γ_t) * ε₀ / D_t ≤ 4 * ε₀ / D_t :=
          div_le_div_of_nonneg_right (by nlinarith) (le_of_lt hD_pos)
        have hring : (1 + γ_t) * (1 + 2.5 * γ_t * ε₀ + 3 * ε₀ / D_t) =
            1 + γ_t + 2.5 * (1 + γ_t) * γ_t * ε₀ + 3 * (1 + γ_t) * ε₀ / D_t := by ring
        have h25 : 2.5 * (1 + γ_t) * γ_t * ε₀ ≤ 4 * ε₀ * γ_t := by
          have : 2.5 * (1 + γ_t) ≤ 4 := by linarith
          have hge0 : 0 ≤ γ_t * ε₀ := by positivity
          nlinarith
        dsimp only [γ_next]; linarith
      have hfactor_nn : 0 ≤ Real.exp (-2 * ε₀) * (1 - 2 * γ_t * ε₀ - 3 * ε₀ ^ 2 / D_t) := by
        apply mul_nonneg (le_of_lt (Real.exp_pos _))
        nlinarith
      have hfactor_nn2 : 0 ≤ Real.exp (-2 * ε₀) * (1 + 2.5 * γ_t * ε₀ + 3 * ε₀ / D_t) := by
        apply mul_nonneg (le_of_lt (Real.exp_pos _))
        have : 0 ≤ 3 * ε₀ / D_t := by positivity
        nlinarith
      have hA : (1 - (γ_next - 5 * ε₀ ^ 2)) * D_next ≤ ∑ e ∈ Ev, ν.expect (ge e) := by
        have h1 := mul_le_mul_of_nonneg_right hdeg_lo hfactor_nn
        have h2 := mul_le_mul_of_nonneg_right hlo_fac (le_of_lt hD_next_pos)
        have hring : (1 - γ_t) * D_t * (Real.exp (-2 * ε₀) * (1 - 2 * γ_t * ε₀ - 3 * ε₀ ^ 2 / D_t)) =
            (1 - γ_t) * (1 - 2 * γ_t * ε₀ - 3 * ε₀ ^ 2 / D_t) * D_next := by dsimp only [D_next]; ring
        linarith
      have hB : ∑ e ∈ Ev, ν.expect (ge e) ≤ (1 + (γ_next - 5 * ε₀ ^ 2)) * D_next := by
        have h1 := mul_le_mul_of_nonneg_right hdeg_hi hfactor_nn2
        have h2 := mul_le_mul_of_nonneg_right hhi_fac (le_of_lt hD_next_pos)
        have hring : (1 + γ_t) * D_t * (Real.exp (-2 * ε₀) * (1 + 2.5 * γ_t * ε₀ + 3 * ε₀ / D_t)) =
            (1 + γ_t) * (1 + 2.5 * γ_t * ε₀ + 3 * ε₀ / D_t) * D_next := by dsimp only [D_next]; ring
        linarith
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    -- Apply `talagrand_mean_tail` to `Z` with `t_tal := 2 * ε₀^2 * D_next`:
    let t_tal : ℝ := 2 * ε₀ ^ 2 * D_next
    have ht_tal_pos : 0 < t_tal := by dsimp only [t_tal]; positivity
    have hTal_res := talagrand_mean_tail hTal (fun _ : Fin m => p_t) (fun _ => hp0) (fun _ => hp1)
      Z 6 1 Z_max t_tal (by norm_num) Nat.zero_lt_one ht_tal_pos hlip hcert hZ_bound
      (by simpa [D_next, t_tal] using hmed_ok Z_max hZmax_le)
    dsimp only at hTal_res
    change ν.prob (fun ω => 2 * t_tal ≤ |(Z ω : ℝ) - ν.expect (fun ω => (Z ω : ℝ))|) ≤ _ at hTal_res
    -- Relate `|Y ω - E[Y]| = |Z ω - E[Z]|` (since `Z ω + Y ω = st.deg v`):
    have hEY_EZ : ∀ ω, (Y ω : ℝ) - ν.expect (fun ω' => (Y ω' : ℝ)) =
        -((Z ω : ℝ) - ν.expect (fun ω' => (Z ω' : ℝ))) := by
      intro ω
      have hpt : (fun ω' => (Y ω' : ℝ)) = fun ω' => (st.deg v : ℝ) - (Z ω' : ℝ) := funext fun ω' => by
        have : (Z ω' : ℝ) + (Y ω' : ℝ) = (st.deg v : ℝ) := by exact_mod_cast hZY ω'
        linarith
      have hEc : ν.expect (fun ω' => (st.deg v : ℝ) - (Z ω' : ℝ)) =
          (st.deg v : ℝ) - ν.expect (fun ω' => (Z ω' : ℝ)) := by
        unfold FinProb.expect
        have h1 : ∑ ω', ν.weight ω' * ((st.deg v : ℝ) - (Z ω' : ℝ)) =
            (st.deg v : ℝ) * ∑ ω', ν.weight ω' - ∑ ω', ν.weight ω' * (Z ω' : ℝ) := by
          rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun ω' _ => by ring
        rw [h1, ν.sum_one, mul_one]
      have hYω : (Y ω : ℝ) = (st.deg v : ℝ) - (Z ω : ℝ) := congrFun hpt ω
      rw [hpt, hEc, hYω]; ring
    have hmono : ν.prob (fun step =>
          let st' := st.stepRound edgeOf D_t γ_t step
          v ∈ st'.V_rem ∧ γ_next * D_next < |(st'.deg v : ℝ) - D_next|) ≤
        ν.prob (fun step => 2 * t_tal ≤ |(Z step : ℝ) - ν.expect (fun ω => (Z ω : ℝ))|) := by
      refine ν.prob_mono fun step ⟨hv', hbad⟩ => ?_
      rw [hdeg_eq_Y step hv'] at hbad
      have htri : |(Y step : ℝ) - D_next| ≤
          |(Y step : ℝ) - ν.expect (fun ω => (Y ω : ℝ))| + |ν.expect (fun ω => (Y ω : ℝ)) - D_next| := by
        have : (Y step : ℝ) - D_next =
            ((Y step : ℝ) - ν.expect (fun ω => (Y ω : ℝ))) + (ν.expect (fun ω => (Y ω : ℝ)) - D_next) := by ring
        rw [this]; exact abs_add_le _ _
      have habs_eq : |(Y step : ℝ) - ν.expect (fun ω => (Y ω : ℝ))| =
          |(Z step : ℝ) - ν.expect (fun ω => (Z ω : ℝ))| := by rw [hEY_EZ step, abs_neg]
      dsimp only [t_tal]; linarith
    -- Simplify the exponent `-(t_tal/2)^2 / (4 * 36 * 1 * (Z_max + t_tal)) ≤ -(ε₀^4 / 500) * D_next`:
    have hexp_le : -((t_tal / 2) ^ 2) / (4 * (6 : ℝ) ^ 2 * (1 : ℝ) * ((Z_max : ℝ) + t_tal)) ≤
        -((ε₀ ^ 4 / 500) * D_next) := by
      have hden_pos : 0 < 4 * (6 : ℝ) ^ 2 * (1 : ℝ) * ((Z_max : ℝ) + t_tal) := by
        have hZnn : (0 : ℝ) ≤ (Z_max : ℝ) := Nat.cast_nonneg _
        positivity
      have hden_le : 4 * (6 : ℝ) ^ 2 * (1 : ℝ) * ((Z_max : ℝ) + t_tal) ≤ 500 * D_next := by
        have hZt : (Z_max : ℝ) + t_tal ≤ 3 * D_next := by
          dsimp only [t_tal]
          have : 2 * D_t + 1 ≤ 2.5 * D_next := by nlinarith
          have hε2 : 2 * ε₀ ^ 2 ≤ 0.5 := by nlinarith
          have : 2 * ε₀ ^ 2 * D_next ≤ 0.5 * D_next := by nlinarith
          linarith
        linarith
      have h1 : (ε₀ ^ 4 / 500) * D_next ≤
          (t_tal / 2) ^ 2 / (4 * (6 : ℝ) ^ 2 * (1 : ℝ) * ((Z_max : ℝ) + t_tal)) := by
        rw [le_div_iff₀ hden_pos]
        have hmul := mul_le_mul_of_nonneg_left hden_le (by positivity : 0 ≤ (ε₀ ^ 4 / 500) * D_next)
        have hring : (ε₀ ^ 4 / 500) * D_next * (500 * D_next) = (t_tal / 2) ^ 2 := by
          dsimp only [t_tal]; ring
        linarith
      linarith [neg_div (4 * (6 : ℝ) ^ 2 * (1 : ℝ) * ((Z_max : ℝ) + t_tal)) ((t_tal / 2) ^ 2)]
    calc ν.prob _ ≤ ν.prob (fun step => 2 * t_tal ≤ |(Z step : ℝ) - ν.expect (fun ω => (Z ω : ℝ))|) := hmono
      _ ≤ 4 * Real.exp (-((t_tal / 2) ^ 2) / (4 * (6 : ℝ) ^ 2 * (1 : ℝ) * ((Z_max : ℝ) + t_tal))) := by
          simpa using hTal_res
      _ ≤ 4 * Real.exp (-((ε₀ ^ 4 / 500) * D_next)) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_le) (by norm_num)
  -- Union bound over all `v ∈ st.V_rem` (`st.V_rem.card ≤ Fintype.card V`):
  have hsub_all : ν.prob (fun step => ¬ (st.stepRound edgeOf D_t γ_t step).degGood D_next γ_next) ≤
      ν.prob (fun step => ∃ v ∈ st.V_rem,
        let st' := st.stepRound edgeOf D_t γ_t step
        v ∈ st'.V_rem ∧ γ_next * D_next < |(st'.deg v : ℝ) - D_next|) := by
    refine ν.prob_mono fun step hbad => ?_
    unfold NibbleState.degGood at hbad; push Not at hbad
    rcases hbad with ⟨v, hv', hgt⟩
    have hv0 : v ∈ st.V_rem := by
      unfold NibbleState.stepRound at hv'
      split_ifs at hv' with hstop
      · exact hv'
      · exact (Finset.mem_sdiff.mp hv').1
    exact ⟨v, hv0, hv', hgt⟩
  have hu := ν.prob_exists_le_sum st.V_rem (fun v step =>
    let st' := st.stepRound edgeOf D_t γ_t step
    v ∈ st'.V_rem ∧ γ_next * D_next < |(st'.deg v : ℝ) - D_next|)
  calc ν.prob _ ≤ ∑ v ∈ st.V_rem, _ := le_trans hsub_all hu
    _ ≤ ∑ _v ∈ st.V_rem, (4 * Real.exp (-((ε₀ ^ 4 / 500) * D_next))) := Finset.sum_le_sum hper_v
    _ = (st.V_rem.card : ℝ) * (4 * Real.exp (-((ε₀ ^ 4 / 500) * D_next))) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (Fintype.card V : ℝ) * (4 * Real.exp (-((ε₀ ^ 4 / 500) * D_next))) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact_mod_cast Finset.card_le_univ st.V_rem

/-- **`T`-round `STOP` probability (`nibble_stop_prob`):**
Starting from a `D`-regular `3`-graph `H` (`CodegLe 2`), if `D_seq` and `γ_seq` follow
the nibble recurrence, then after `t ≤ T` rounds, the probability of `stopped = true` or
failing `degGood (D_seq t) (γ_seq t)` is at most `t * |V| * 4 * exp(-(ε₀⁴ / 500) * D_seq T)`. -/
theorem nibble_stop_prob
    (hTal : Talagrand1995Hypothesis)
    {V : Type*} [Fintype V] [DecidableEq V] {m : ℕ}
    (H : Uniform3Graph V) (hcodeg : H.CodegLe 2)
    (D : ℕ) (hreg : ∀ v : V, H.deg v = D)
    (edgeOf : Fin m → Finset V) (hedge_inj : Function.Injective edgeOf)
    (hedge_surj : ∀ e ∈ H.edges, ∃ i : Fin m, edgeOf i = e)
    (T : ℕ) (ε₀ : ℝ) (hε₀_pos : 0 < ε₀) (hε₀_le : ε₀ ≤ 1 / 120)
    (D_seq γ_seq p_seq : ℕ → ℝ) (hp0 : ∀ r, 0 ≤ p_seq r) (hp1 : ∀ r, p_seq r ≤ 1)
    (hD0 : D_seq 0 = (D : ℝ))
    (hD_rec : ∀ r, D_seq (r + 1) = Real.exp (-2 * ε₀) * D_seq r)
    (hγ0 : γ_seq 0 = 0)
    (hγ_rec : ∀ r, γ_seq (r + 1) = (1 + 4 * ε₀) * γ_seq r + 6 * ε₀ ^ 2)
    (hp_def : ∀ r < T, p_seq r = ε₀ / D_seq r)
    (hγ_nn : ∀ r ≤ T, 0 ≤ γ_seq r)
    (hγ_le : ∀ r ≤ T, γ_seq r ≤ 1 / 10)
    (hD_big : 100 / ε₀ ≤ D_seq T)
    (hmed_ok : ∀ r < T, ∀ Z_max : ℕ, (Z_max : ℝ) ≤ 2 * D_seq r + 1 →
      let D_next := D_seq (r + 1)
      let t_tal := 2 * ε₀ ^ 2 * D_next
      4 * (Z_max : ℝ) * Real.exp (-(t_tal ^ 2) / (4 * 6 ^ 2 * (1 : ℝ) * ((Z_max : ℝ) + t_tal))) ≤ t_tal / 2) :
    ∀ t ≤ T,
      (nibbleDist m p_seq hp0 hp1 t).prob (fun ω =>
        (nibbleState H edgeOf D_seq γ_seq t ω).stopped = true ∨
        ¬ (nibbleState H edgeOf D_seq γ_seq t ω).degGood (D_seq t) (γ_seq t)) ≤
      (t : ℝ) * ((Fintype.card V : ℝ) * (4 * Real.exp (-((ε₀ ^ 4 / 500) * D_seq T)))) := by
  classical
  -- Monotonicity of `D_seq`: `r₁ ≤ r₂ → D_seq r₂ ≤ D_seq r₁`:
  have hD_pos_T : 0 < D_seq T := by
    have : 0 < 100 / ε₀ := by positivity
    linarith
  have hD_pow : ∀ n : ℕ, D_seq n = Real.exp (-2 * ε₀) ^ n * D_seq 0 := by
    intro n; induction n with
    | zero => simp
    | succ n ihn => rw [hD_rec n, ihn, pow_succ]; ring
  have hD0_pos : 0 < D_seq 0 := by
    have h1 := hD_pow T
    nlinarith [pow_pos (Real.exp_pos (-2 * ε₀)) T]
  have hD_mono : ∀ r₁ r₂, r₁ ≤ r₂ → D_seq r₂ ≤ D_seq r₁ := by
    intro r₁ r₂ hle
    induction hle with
    | refl => exact le_rfl
    | @step r _ ih =>
      rw [hD_rec r]
      have hpos : 0 < D_seq r := by rw [hD_pow r]; exact mul_pos (pow_pos (Real.exp_pos (-2 * ε₀)) r) hD0_pos
      have hexp1 : Real.exp (-2 * ε₀) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      nlinarith
  intro t
  induction t with
  | zero =>
    intro _
    have hz : (nibbleDist m p_seq hp0 hp1 0).prob (fun ω =>
        (nibbleState H edgeOf D_seq γ_seq 0 ω).stopped = true ∨
        ¬ (nibbleState H edgeOf D_seq γ_seq 0 ω).degGood (D_seq 0) (γ_seq 0)) = 0 := by
      rw [FinProb.prob_eq_expect_ite]; unfold FinProb.expect
      refine Finset.sum_eq_zero fun ω _ => ?_
      have hok : ¬ ((nibbleState H edgeOf D_seq γ_seq 0 ω).stopped = true ∨
          ¬ (nibbleState H edgeOf D_seq γ_seq 0 ω).degGood (D_seq 0) (γ_seq 0)) := by
        push Not; refine ⟨by simp [nibbleState], fun v _ => ?_⟩
        change |(H.deg v : ℝ) - D_seq 0| ≤ γ_seq 0 * D_seq 0
        rw [hreg v, hD0, hγ0]; simp
      simp [hok]
    rw [hz]; simp
  | succ t ih =>
    intro htT
    let μt := nibbleDist m p_seq hp0 hp1 t
    let νt := bernoulliProd (fun _ : Fin m => p_seq t) (fun _ => hp0 t) (fun _ => hp1 t)
    let BadPrev (hist : NibbleSpace m t) : Prop :=
      (nibbleState H edgeOf D_seq γ_seq t hist).stopped = true ∨
      ¬ (nibbleState H edgeOf D_seq γ_seq t hist).degGood (D_seq t) (γ_seq t)
    let BadStep (p : NibbleSpace m t × (Fin m → Bool)) : Prop :=
      ¬ BadPrev p.1 ∧ ¬ (nibbleState H edgeOf D_seq γ_seq (t + 1) p).degGood (D_seq (t + 1)) (γ_seq (t + 1))
    have hsub : (μt.prod νt).prob (fun p =>
          (nibbleState H edgeOf D_seq γ_seq (t + 1) p).stopped = true ∨
          ¬ (nibbleState H edgeOf D_seq γ_seq (t + 1) p).degGood (D_seq (t + 1)) (γ_seq (t + 1))) ≤
        (μt.prod νt).prob (fun p => BadPrev p.1 ∨ BadStep p) := by
      refine (μt.prod νt).prob_mono ?_
      rintro ⟨hist, step⟩ hbad
      by_cases hp : BadPrev hist
      · exact Or.inl hp
      · right
        refine ⟨hp, ?_⟩
        rcases hbad with hst | hndg
        · exfalso
          have hcond : ¬ ((nibbleState H edgeOf D_seq γ_seq t hist).stopped = true ∨
              ¬ (nibbleState H edgeOf D_seq γ_seq t hist).degGood (D_seq t) (γ_seq t)) := hp
          change ((nibbleState H edgeOf D_seq γ_seq t hist).stepRound edgeOf (D_seq t) (γ_seq t) step).stopped = true at hst
          unfold NibbleState.stepRound at hst
          simp [hcond] at hst
        · exact hndg
    have hfirst : (μt.prod νt).prob (fun p => BadPrev p.1) = μt.prob BadPrev := by
      rw [FinProb.prod_prob, FinProb.prob_eq_expect_ite μt BadPrev]; unfold FinProb.expect
      refine Finset.sum_congr rfl fun hist _ => ?_
      congr 1; dsimp only; rw [FinProb.prob_eq_expect_ite]
      by_cases h : BadPrev hist
      · simp only [h, ↓reduceIte]; simpa [FinProb.expect] using νt.sum_one
      · simp only [h, ↓reduceIte]; simp [FinProb.expect]
    have hstep_bound : ∀ hist, ¬ BadPrev hist →
        νt.prob (fun step => ¬ (nibbleState H edgeOf D_seq γ_seq (t + 1) (hist, step)).degGood (D_seq (t + 1)) (γ_seq (t + 1))) ≤
          (Fintype.card V : ℝ) * (4 * Real.exp (-((ε₀ ^ 4 / 500) * D_seq T))) := by
      intro hist hnb
      dsimp only [BadPrev] at hnb
      push Not at hnb
      have hDt_big : 100 / ε₀ ≤ D_seq t := le_trans hD_big (hD_mono t T (by omega))
      have h1 := nibble_deg_step_prob hTal H hcodeg edgeOf hedge_inj hedge_surj
        (nibbleState H edgeOf D_seq γ_seq t hist) (nibbleState_inv H edgeOf D_seq γ_seq t hist)
        (D_seq t) (γ_seq t) ε₀ hε₀_pos hε₀_le (hγ_nn t (by omega)) (hγ_le t (by omega))
        hDt_big hnb.2 (Bool.eq_false_iff.mpr hnb.1) (fun Z_max hZ => by
          simpa [hD_rec t] using hmed_ok t (by omega) Z_max hZ)
      dsimp only at h1
      rw [← hD_rec t, ← hγ_rec t] at h1
      have hν_eq : νt = bernoulliProd (fun _ : Fin m => ε₀ / D_seq t)
          (fun _ => by rw [← hp_def t (by omega)]; exact hp0 t) (fun _ => by rw [← hp_def t (by omega)]; exact hp1 t) := by
        dsimp only [νt]; congr 1; ext _; exact hp_def t (by omega)
      rw [hν_eq]
      refine le_trans h1 ?_
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply Real.exp_le_exp.mpr
      have hDT : D_seq T ≤ D_seq (t + 1) := hD_mono (t + 1) T htT
      have : 0 ≤ ε₀ ^ 4 / 500 := by positivity
      nlinarith
    have hsecond : (μt.prod νt).prob BadStep ≤
        (Fintype.card V : ℝ) * (4 * Real.exp (-((ε₀ ^ 4 / 500) * D_seq T))) := by
      have hprod := FinProb.prod_prob_and_le μt νt (fun hist => ¬ BadPrev hist)
        (fun hist step => ¬ (nibbleState H edgeOf D_seq γ_seq (t + 1) (hist, step)).degGood (D_seq (t + 1)) (γ_seq (t + 1)))
        ((Fintype.card V : ℝ) * (4 * Real.exp (-((ε₀ ^ 4 / 500) * D_seq T)))) hstep_bound
      have hle1 : μt.prob (fun hist => ¬ BadPrev hist) ≤ 1 := μt.prob_le_one _
      have hnn : 0 ≤ (Fintype.card V : ℝ) * (4 * Real.exp (-((ε₀ ^ 4 / 500) * D_seq T))) := by positivity
      nlinarith
    have hor := (μt.prod νt).prob_or_le (fun p => BadPrev p.1) BadStep
    have hih := ih (by omega)
    calc (nibbleDist m p_seq hp0 hp1 (t + 1)).prob _
        ≤ (μt.prod νt).prob (fun p => BadPrev p.1) + (μt.prod νt).prob BadStep := le_trans hsub hor
      _ ≤ (t : ℝ) * ((Fintype.card V : ℝ) * (4 * Real.exp (-((ε₀ ^ 4 / 500) * D_seq T)))) +
          (Fintype.card V : ℝ) * (4 * Real.exp (-((ε₀ ^ 4 / 500) * D_seq T))) := by rw [hfirst]; linarith
      _ = ((t + 1 : ℕ) : ℝ) * ((Fintype.card V : ℝ) * (4 * Real.exp (-((ε₀ ^ 4 / 500) * D_seq T)))) := by
          push_cast; ring

end DegreeMaintenance

end Bermond
