-- Copyright (C) Dave Goel 2026--now.
-- SPDX-License-Identifier: Apache-2.0
module

public import Bermond.Proofs.Sec3TestPool

/-! # Assembly interface for Theorem 3.1 -/

@[expose] public section

namespace Bermond
namespace StageRepair

/-- The frozen Lemma 3.3 signature, supplied by the random greedy construction. -/
def FrozenGreedy : Prop :=
  ∀ (c₁ f_min κ : ℝ) (hc₁ : 0 < c₁) (hf : 0 < f_min) (hκ : 0 < κ) (C_forb : ℕ),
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
            greedyEventProb st Good (q - st.M₀.card) st.M₀

end StageRepair

/-- Theorem 3.1 from the literal frozen statement of Lemma 3.3. -/
theorem thm_3_1_stage1_matching_of_greedy (greedy : StageRepair.FrozenGreedy)
    (c₁ f_min κ : ℝ) (hc₁ : 0 < c₁) (hf : 0 < f_min) (hκ : 0 < κ) (C_forb : ℕ) :
    ∃ (C_deg C_edge C_rect ε₀ : ℝ),
      0 < C_deg ∧ 0 < C_edge ∧ 0 < C_rect ∧ 0 < ε₀ ∧
      ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
        ∃ s_S1 : ℕ, ∀ (n s : ℕ) [NeZero n]
          (st : Stage1Setup n s c₁ f_min κ C_forb),
          s_S1 ≤ s →
          ∃ M : Finset (Sym2 (Fin (n - 4))),
            let toW : Sym2 (Fin (n - 4)) → Sym2 (Fin n) := Sym2.map fun i => (st.C_init i).1
            let M_W : Finset (Sym2 (Fin n)) := M.image toW
            let F : Finset (Fin n) := workingCols n \ matchingVerts M_W
            let f : ℝ := (F.card : ℝ) / (n : ℝ)
            st.M₀ ⊆ M ∧
            IsRainbowMatching st.decomp.cycles st.C_colors st.k (workingCols n) M_W ∧
            (∀ e ∈ M_W, e ∉ st.F_forb) ∧
            (∀ j₂ ∈ st.C_colors, st.k j₂ = 2 → st.M₀.card = 2 →
              ∀ e ∈ M \ st.M₀, toW e ∈ (st.decomp.cycles j₂).edgeSet → toW e ∈ st.I₂) ∧
            (signedCrossingMatrix st.σ M).det = 1 ∧
            (∀ z : Fin n,
              |(colorUnionDeg st.decomp.cycles st.C_colors z F : ℝ) -
                2 * (st.C_colors.card : ℝ) * f| ≤ C_deg * ε * (n : ℝ)) ∧
            (∀ j ∈ st.C_colors,
              |(inducedEdgeCount (st.decomp.cycles j) F : ℝ) -
                (n : ℝ) * f ^ 2| ≤ C_edge * ε * (n : ℝ)) ∧
            (∀ (S : Finset (Fin n)) (I : Finset (Fin s)), I ⊆ st.C_colors →
              |(incidenceSum st.decomp.cycles I S F : ℝ) -
                2 * f * (S.card : ℝ) * (I.card : ℝ)| ≤ C_rect * ε * (n : ℝ) ^ 2) :=
  StageRepair.from_greedy_and_pools c₁ f_min κ hc₁ hf hκ C_forb
    (greedy c₁ f_min κ hc₁ hf hκ C_forb) (StageRepair.testPoolInput c₁ f_min κ C_forb)

end Bermond
