-- Copyright (C) Dave Goel 2026--now.
-- SPDX-License-Identifier: Apache-2.0
module

public import Bermond.Defs.SignedSwitch

@[expose] public section

namespace Bermond.Greedy

open SimpleGraph

open Classical in
noncomputable def smallComponents {V : Type*} [Fintype V] (G : SimpleGraph V) (L : ℝ) : ℕ := by
  classical
  letI := Fintype.ofFinite G.ConnectedComponent
  exact (Finset.univ.filter fun c : G.ConnectedComponent =>
    ((Finset.univ.filter fun v : V => G.connectedComponentMk v = c).card : ℝ) < L).card

end Bermond.Greedy
