-- Copyright (C) Dave Goel 2026--now.
-- SPDX-License-Identifier: Apache-2.0
module

public import Bermond.Proofs.Sec3NeighborRectangles
public import Bermond.Proofs.Sec3GreedyStatic

@[expose] public section

namespace Bermond.Greedy

variable {n s C_forb : ℕ} [NeZero n] {c₁ f_min κ : ℝ}
variable (st : Stage1Setup n s c₁ f_min κ C_forb)

/-- A static two-site test for each pair of origins and each common color.
Distinct index triples retain multiplicity even when their two sites agree. -/
noncomputable def neighborPairStatic (z w : Fin n) : Static n where
  Index := PairIndex n s
  tests := pairTests st.decomp st.C_colors z w
  sites := pairSites
  k := 2
  arity := Or.inr (Or.inl rfl)
  size := fun _ h => pairSites_two st.decomp st.C_colors h
  sparse v := (pairTests_multiplicity st.decomp st.C_colors z w v).trans (by decide)
  total := (pairTests_card_le st.decomp st.C_colors z w).trans
    (Nat.mul_le_mul_left 4 (by
      have := Finset.card_le_univ st.C_colors
      have := st.hn_lo
      simp only [Fintype.card_fin] at *
      omega))

/-- Row-degree and pair-test tracking give the exact rectangle statement
simultaneously for every row subset and every participating color subset. -/
theorem rectangle_of_pair_dev (M : State n) (err ε : ℝ) (herr : 0 ≤ err) (hε : 0 ≤ ε)
    (budget : 5*err+4 ≤ ε^2*(n:ℝ))
    (row : ∀ z : Fin n,
      |(colorUnionDeg st.decomp.cycles st.C_colors z (free st M):ℝ) -
        2*st.C_colors.card*density st M| ≤ err)
    (pair : ∀ z w : Fin n, |(neighborPairStatic st z w).dev st M| ≤ err)
    (S : Finset (Fin n)) (I : Finset (Fin s)) (hI : I ⊆ st.C_colors) :
    |(incidenceSum st.decomp.cycles I S (free st M):ℝ) -
      2*density st M*S.card*I.card| ≤ ε*(n:ℝ)^2 := by
  have hsn := st.hn_lo
  exact rectangle_of_scalar_control st.decomp st.C_colors (by omega) (free st M) (density st M) err ε
    (by unfold density; positivity) (density_le_one st M) herr hε budget row pair S I hI

end Bermond.Greedy
