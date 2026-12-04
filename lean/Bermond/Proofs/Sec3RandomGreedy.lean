-- Copyright (C) Dave Goel 2026--now.
-- SPDX-License-Identifier: Apache-2.0
module

public import Bermond.Proofs.Sec3GreedyPrefix
public import Bermond.Proofs.Sec3GreedyFinish
public import Bermond.Proofs.Sec3ActiveDriftBridge

/-! # Full random greedy matching under the frozen Stage 1 hypotheses -/

@[expose] public section

namespace Bermond

open Greedy

theorem lem_3_3_random_greedy_proved
    (c₁ f_min κ : ℝ) (hc₁ : 0 < c₁) (hf : 0 < f_min) (hκ : 0 < κ) (C_forb : ℕ) :
    ∃ (C_deg C_edge C_rect C_null C_prob ε₀ : ℝ),
      0 < C_deg ∧ 0 < C_edge ∧ 0 < C_rect ∧ 0 < C_null ∧ 0 < C_prob ∧ 0 < ε₀ ∧
      ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
        ∃ s_gr : ℕ, ∀ (n s : ℕ) [NeZero n]
          (st : Stage1Setup n s c₁ f_min κ C_forb),
          s_gr ≤ s →
          let q := st.targetSize
          let toW : Sym2 (Fin (n - 4)) → Sym2 (Fin n) := Sym2.map fun i => (st.C_init i).1
          let Good (M_raw : Finset (Sym2 (Fin (n - 4)))) : Prop :=
            let M_W := M_raw.image toW
            let F_raw := workingCols n \ matchingVerts M_W
            let f_raw : ℝ := (F_raw.card : ℝ) / (n : ℝ)
            st.M₀ ⊆ M_raw ∧
            IsRainbowMatching st.decomp.cycles st.C_colors st.k (workingCols n) M_W ∧
            (∀ e ∈ M_W, e ∉ st.F_forb) ∧
            (∀ j ∈ st.C_colors,
              |(inducedEdgeCount (st.decomp.cycles j) F_raw : ℝ) -
                (n : ℝ) * f_raw ^ 2| ≤ C_edge * ε * (n : ℝ)) ∧
            (∀ z : Fin n,
              |(colorUnionDeg st.decomp.cycles st.C_colors z F_raw : ℝ) -
                2 * (st.C_colors.card : ℝ) * f_raw| ≤ C_deg * ε * (n : ℝ)) ∧
            (∀ j ∈ st.C_colors,
              ∃ Q_surv : Finset (Fin (n - 4) × Fin n),
                (∀ p ∈ Q_surv,
                  let u := (st.C_init p.1).1
                  let e := s(u, p.2)
                  e ∈ (st.decomp.cycles j).edgeSet ∧ e ∉ st.F_forb ∧
                  (st.k j = 2 → st.M₀.card = 2 → e ∈ st.I₂) ∧
                  ¬ @IsPerimeterEdge n (n - 4) ⟨by have := st.hW_pos; omega⟩ (fun i => (st.C_init i).1) e ∧
                  @quadrupleTest n (n - 4) ⟨by have := st.hW_pos; omega⟩ (fun i => (st.C_init i).1) p.1 p.2 ⊆ F_raw) ∧
                (1 : ℝ) / 2 * κ * f_min ^ 4 * (n : ℝ) ≤ (Q_surv.card : ℝ)) ∧
            (∀ (S : Finset (Fin n)) (I : Finset (Fin s)), I ⊆ st.C_colors →
              |(incidenceSum st.decomp.cycles I S F_raw : ℝ) -
                2 * f_raw * (S.card : ℝ) * (I.card : ℝ)| ≤ C_rect * ε * (n : ℝ) ^ 2) ∧
            (f2Nullity (signedCrossingMatrix st.σ M_raw) : ℝ) ≤
              C_null * Real.sqrt ((q : ℝ) * Real.log (q : ℝ))
          (1 : ℝ) / 2 - C_prob / (n : ℝ) ^ 4 ≤
            greedyEventProb st Good (q - st.M₀.card) st.M₀ := by
  obtain ⟨ε₀,hε₀,N₀,hN₀⟩ := Tail.parameters c₁ f_min κ C_forb hc₁ hf hκ
  have hnull : 0 < nullConst c₁ f_min := by unfold nullConst; positivity
  refine ⟨5,9,5,nullConst c₁ f_min,1,ε₀,by norm_num,by norm_num,by norm_num,
    hnull,by norm_num,hε₀,?_⟩
  intro ε he hemax
  let a := ε*c₁
  let r := f_min/2
  let K := rateConst a r C_forb
  let C := driftConst a K
  let τ := min ε (ε^2/10)
  have ha : 0 < a := mul_pos he hc₁
  have hr : 0 < r := by dsimp [r]; positivity
  have hK : 0 ≤ K := (show (0:ℝ) ≤ 2/r by positivity).trans (le_max_left ..)
  have hC : 0 ≤ C := (show 0 ≤ 60*K+112 by positivity).trans (le_max_left ..)
  have hτ : 0 < τ := lt_min he (by positivity)
  obtain ⟨x,lam,N₁,hx,hl,hld,env⟩ := Tracking.choose_envelope C 48 12 192 τ hC
    (by norm_num) (by norm_num) (by norm_num) hτ
  obtain ⟨N₂,hN₂⟩ := exists_nat_ge (max (8/ε^2) (Real.exp 1/c₁))
  refine ⟨max 8 (max N₀ (max N₁ N₂)),?_⟩
  intro n s inst st hs
  have ns := st.hn_lo
  have sn : s ≤ n := by omega
  obtain ⟨hn8,hn0,hn1,hn2⟩ := (max_le_iff.mp (hs.trans sn)).imp id
    (fun h => (max_le_iff.mp h).imp id max_le_iff.mp)
  obtain ⟨half,pool,tests,large,fixed,big,bigTests⟩ := hN₀ ε he.le hemax n s st hn0
  obtain ⟨hnpos,cap,budget,tail⟩ := env n hn1
  let b := Tracking.envelope x (2*C+1) n
  have hb (t : ℕ) : 0 ≤ b t := by dsimp [b,Tracking.envelope]; positivity
  have cap' (t : ℕ) (ht : t ≤ n) : b t ≤ ε*n :=
    (cap t ht).trans (mul_le_mul_of_nonneg_right (min_le_left ..) hnpos.le)
  have upper := hN₂.trans (by exact_mod_cast hn2 : (N₂ : ℝ) ≤ n)
  have er := (div_le_iff₀ (sq_pos_of_pos he)).mp ((le_max_left ..).trans upper)
  have rect (t : ℕ) (ht : t ≤ n) : 5*b t+4 ≤ ε^2*n := by
    have h := (cap t ht).trans (mul_le_mul_of_nonneg_right (min_le_right ..) hnpos.le)
    change b t ≤ ε^2/10*n at h
    linarith
  have logq : 1 ≤ Real.log (st.targetSize : ℝ) :=
    (Real.le_log_iff_exp_le ((mul_pos hc₁ hnpos).trans_le st.hq_floor)).mpr
      (by have h := (div_le_iff₀ hc₁).mp ((le_max_right ..).trans upper)
          exact (by linarith : Real.exp 1 ≤ c₁*n).trans st.hq_floor)
  have small (t : ℕ) (ht : t ≤ n) : b t + 2*C_forb ≤ n*r^2/2 := by
    have h₁ := (cap' t ht).trans (mul_le_mul_of_nonneg_right pool hnpos.le)
    dsimp [r]
    nlinarith [mul_nonneg (sq_nonneg f_min) hnpos.le]
  have pref := prefix_mass st hn8 hf hc₁ ε he half big (by linarith) a r K ha hr hK
    rfl (by dsimp [r]; linarith) rfl (activeEst_of_rates st ha hK) b hb small lam hl hld tail budget
  exact finish_prefix st hc₁ hf hκ hn8 ε he half pool tests large fixed big bigTests logq
    b hb cap' rect pref

end Bermond
