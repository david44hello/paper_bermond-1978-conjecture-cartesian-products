-- Copyright (C) Dave Goel 2026--now.
-- SPDX-License-Identifier: Apache-2.0
module

public import Bermond.Proofs.Sec5FixedOddConditional
public import Bermond.Proofs.Sec3StageOne

@[expose] public section

namespace Bermond

/-- Fixed odd cycle factors down to the minimum order. -/
theorem thm_1_4_fixed_odd_cycle_proved
    (hStong : Stong1991Hypothesis) :
    ∀ m : ℕ, Odd m → 3 ≤ m →
      ∃ s₃ : ℕ, ∀ (s : ℕ) {W : Type} [Fintype W] (H : SimpleGraph W),
        s₃ ≤ s → 2 * s + 1 ≤ Fintype.card W →
        IsHamiltonDecomposable H s →
        IsHamiltonDecomposable (SimpleGraph.cycleGraph m □ H) (s + 1) :=
  FixedOdd.fixed_odd_of_stage thm_3_1_stage1_matching_proved hStong

end Bermond
