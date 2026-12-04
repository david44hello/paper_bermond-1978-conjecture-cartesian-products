-- Copyright (C) Dave Goel 2026--now.
-- SPDX-License-Identifier: Apache-2.0
module

public import Bermond.Proofs.Sec2BaseTable
public import Bermond.Proofs.Sec2BaseGeometry

@[expose] public section

namespace Bermond

/-- The explicit blue and red rankings of the torus give a Hamilton decomposition
with the oriented working-column ports of Lemma 2.1. In each working column
the blue tour visits three successive vertices through layer zero, and the red
tour visits layers one through the top. The two blocks are traversed in reverse
order of layers in every other column. -/
theorem lem_2_1_base_wiring_proved (m n : ℕ) (hm_odd : Odd m) (hm : 3 ≤ m) (hn : 5 ≤ n) :
    Nonempty (BaseWiringWitness m n hm hn) := by
  let : NeZero m := ⟨by omega⟩
  let : NeZero n := ⟨by omega⟩
  obtain ⟨hb, hr, hd, hu⟩ :=
    BaseWiring.ranked_partition hm hn (BaseWiring.certified_product hm_odd hm hn)
  exact ⟨BaseWiring.witnessOfRanks hm hn hb hr hd hu⟩

end Bermond
