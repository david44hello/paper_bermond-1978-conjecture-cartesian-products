-- Copyright (C) Dave Goel 2026--now.
-- SPDX-License-Identifier: Apache-2.0
module

public import Bermond.Proofs.Sec2BaseRanks

@[expose] public section

namespace Bermond
namespace BaseWiring
open Dir

/-- Verify the two incoming and two outgoing rank equations of a specified local layout. -/
macro "check_layout " a:term:arg b:term:arg c:term:arg d:term:arg : tactic =>
  `(tactic| (
    refine ⟨layout $a $b $c $d, by decide, ?_⟩
    simp (disch := omega) [localSteps, layout, move, next, prev, redRank, blueRank,
      ite_eq_left, ite_eq_right]
    repeat' apply And.intro
    all_goals first | exact Or.inl (by ring1) | exact Or.inr (by ring1)))
end BaseWiring
end Bermond
