-- Copyright (C) Dave Goel 2026--now.
-- SPDX-License-Identifier: Apache-2.0
module

public import Bermond.Proofs.Sec3GreedyCoordinates
public import Bermond.Proofs.Sec3GreedyTailGuard

@[expose] public section

namespace Bermond.Greedy

variable {n s C_forb : ℕ} [NeZero n] {c₁ f_min κ : ℝ}
variable (st : Stage1Setup n s c₁ f_min κ C_forb)

theorem within_edges {hn : 8 ≤ n} {b : ℕ → ℝ} {t : ℕ} {M : State n}
    (hw : Tracking.within (deviation st hn) b t M) :
    ∀ j, |(inducedEdgeCount (st.decomp.cycles j) (free st M):ℝ) - n*(density st M)^2| ≤ b t := by
  intro j
  rw [←edge_dev]
  exact within_static st hw (.inl j)

theorem within_rows {hn : 8 ≤ n} {b : ℕ → ℝ} {t : ℕ} {M : State n}
    (hw : Tracking.within (deviation st hn) b t M) :
    ∀ z, |(colorUnionDeg st.decomp.cycles st.C_colors z (free st M):ℝ) -
      2*st.C_colors.card*density st M| ≤ b t := by
  intro z
  rw [←row_dev]
  exact within_static st hw (.inr (.inl z))

theorem within_verified {hn : 8 ≤ n} {b : ℕ → ℝ} {t : ℕ} {M : State n} {ε : ℝ}
    (hw : Tracking.within (deviation st hn) b t M) (hε : 0 ≤ ε) (hb : 0 ≤ b t)
    (cap : b t ≤ ε*n) (rect : 5*b t+4 ≤ ε^2*n) (large : 8*(C_forb:ℝ) ≤ κ*n) :
    Tail.Verified st ε M := by
  refine ⟨⟨fun z => (within_rows st hw z).trans cap,fun j _ => (within_edges st hw j).trans cap,?_⟩,?_⟩
  · exact rectangle_of_pair_dev st M (b t) ε hb hε rect (within_rows st hw)
      (fun z w => within_static st hw (.inr (.inr (.inr (z,w)))))
  · apply Tail.cutoff_tests_of_deviations st large
    intro j _
    have h := within_static st hw (.inr (.inr (.inl j)))
    change |(quadStatic st hn j).dev st M| ≤ _ at h
    rw [quad_dev] at h
    exact h.trans cap

theorem within_rates {hn : 8 ≤ n} {b : ℕ → ℝ} {t : ℕ} {M : State n} {a r : ℝ}
    (hw : Tracking.within (deviation st hn) b t M)
    (ha : 0 < a) (hr : 0 < r) (hb : 0 ≤ b t) (slots : a*n ≤ (active st M).card)
    (floor : r ≤ density st M) (small : b t + 2*C_forb ≤ (n:ℝ)*r^2/2) :
    Rates st M (b t) (rateConst a r C_forb) := by
  apply (rates_of_observables st M a r (b t) ha hr hb slots floor small (fun j _ => within_edges st hw j) _).1
  intro u _
  simpa only [active_dev_expr,row_dev] using within_active st hw u

end Bermond.Greedy
