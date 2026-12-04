-- Copyright (C) Dave Goel 2026--now.
-- SPDX-License-Identifier: Apache-2.0
module

public import Bermond.Proofs.Sec3StageRepair
public import Bermond.Proofs.Sec3RandomGreedy

@[expose] public section

namespace Bermond

/-- Full-rank signed-tour matchings from the uniform greedy sampler and bounded rank repair. -/
theorem thm_3_1_stage1_matching_proved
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
  thm_3_1_stage1_matching_of_greedy lem_3_3_random_greedy_proved c₁ f_min κ hc₁ hf hκ C_forb

end Bermond
