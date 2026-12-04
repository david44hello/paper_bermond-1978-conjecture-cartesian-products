-- Copyright (C) Dave Goel 2026--now.
-- SPDX-License-Identifier: Apache-2.0
module

public import Bermond.Proofs.Sec3StabilityCounts

@[expose] public section

namespace Bermond.Stability

open StageRepair

variable {n s b : ℕ} [NeZero n] {c f κ : ℝ}
variable (st : Stage1Setup n s c f κ b)

theorem fraction_range (M : Finset (Chord n)) : 0 ≤ fraction st M ∧ fraction st M ≤ 1 := by
  have hn : (0 : ℝ) < n := by exact_mod_cast NeZero.pos n
  exact ⟨div_nonneg (Nat.cast_nonneg _) hn.le, (div_le_one hn).mpr (by
    exact_mod_cast (Finset.card_le_univ (free st M)).trans_eq (Fintype.card_fin n))⟩

theorem fraction_edit (U V : Finset (Chord n)) {t : ℕ} (ht : symmDiffCard U V ≤ t) :
    |fraction st U - fraction st V| * n ≤ 2*(t : ℝ) := by
  have hn : (0 : ℝ) < n := by exact_mod_cast NeZero.pos n
  rw [fraction, fraction, ← sub_div, abs_div, abs_of_pos hn, div_mul_cancel₀ _ hn.ne']
  exact free_size st U V ht

theorem degree_target (U V : Finset (Chord n)) {t : ℕ} (ht : symmDiffCard U V ≤ t)
    (I : Finset (Fin s)) :
    |2*(I.card : ℝ)*fraction st U - 2*I.card*fraction st V| ≤ 2*t := by
  have hi : 2*(I.card : ℝ) ≤ n := by
    have h₁ := (Finset.card_le_univ I).trans_eq (Fintype.card_fin s)
    have h₂ := st.hn_lo
    exact_mod_cast (show 2*I.card ≤ n by omega)
  rw [← mul_sub,abs_mul,abs_of_nonneg (by positivity : 0 ≤ 2*(I.card : ℝ)),mul_comm]
  exact (mul_le_mul_of_nonneg_left hi (abs_nonneg _)).trans (fraction_edit st U V ht)

theorem edge_target (U V : Finset (Chord n)) {t : ℕ} (ht : symmDiffCard U V ≤ t) :
    |(n : ℝ)*fraction st U^2 - n*fraction st V^2| ≤ 4*t := by
  obtain ⟨hu,hu'⟩ := fraction_range st U
  obtain ⟨hv,hv'⟩ := fraction_range st V
  have factor : (n : ℝ)*fraction st U^2 - n*fraction st V^2 =
      (fraction st U-fraction st V)*n*(fraction st U+fraction st V) := by ring
  rw [factor, abs_mul,abs_mul,abs_of_nonneg (Nat.cast_nonneg n : (0:ℝ) ≤ n), abs_of_nonneg (add_nonneg hu hv)]
  calc
    _ ≤ (2*t:ℝ)*2 := mul_le_mul (fraction_edit st U V ht) (by linarith)
      (add_nonneg hu hv) (by positivity)
    _ = _ := by ring

theorem rectangle_target (U V : Finset (Chord n)) {t : ℕ} (ht : symmDiffCard U V ≤ t)
    (S : Finset (Fin n)) (I : Finset (Fin s)) :
    |2*fraction st U*(S.card : ℝ)*I.card - 2*fraction st V*S.card*I.card| ≤ 2*t*n := by
  have factor : 2*fraction st U*(S.card : ℝ)*I.card - 2*fraction st V*S.card*I.card =
      (2*I.card*fraction st U - 2*I.card*fraction st V)*S.card := by ring
  rw [factor, abs_mul, abs_of_nonneg (Nat.cast_nonneg S.card : (0:ℝ) ≤ S.card)]
  apply mul_le_mul (degree_target st U V ht I) _ (Nat.cast_nonneg _) (by positivity)
  exact_mod_cast (Finset.card_le_univ S).trans_eq (Fintype.card_fin n)

/-- Exact centered estimates for the degree, monochromatic edges, and all rectangles.
Each tolerance is the total additive allowance in the units of that observable. -/
structure Estimates (M : Finset (Chord n)) (deg edge rect : ℝ) : Prop where
  degree : ∀ z : Fin n, |(colorUnionDeg st.decomp.cycles st.C_colors z (free st M) : ℝ) -
    2*(st.C_colors.card : ℝ)*fraction st M| ≤ deg
  edges : ∀ j ∈ st.C_colors, |(inducedEdgeCount (st.decomp.cycles j) (free st M) : ℝ) -
    n*fraction st M^2| ≤ edge
  rectangle : ∀ (S : Finset (Fin n)) (I : Finset (Fin s)), I ⊆ st.C_colors →
    |(incidenceSum st.decomp.cycles I S (free st M) : ℝ) -
      2*fraction st M*(S.card : ℝ)*(I.card : ℝ)| ≤ rect

private theorem recenter {a b c d E A B : ℝ} (base : |a-c| ≤ E)
    (move : |a-b| ≤ A) (target : |c-d| ≤ B) : |b-d| ≤ E+A+B := by
  have h := abs_sub_le b a d
  have k := abs_sub_le a c d
  rw [abs_sub_comm b a] at h
  linarith

theorem estimates_edit (U V : Finset (Chord n)) {t : ℕ} (ht : symmDiffCard U V ≤ t)
    {deg edge rect : ℝ} (h : Estimates st U deg edge rect) :
    Estimates st V (deg+4*t) (edge+8*t) (rect+4*t*n) := by
  constructor
  · intro z
    have hh := recenter (h.degree z) (degree_edit st U V ht st.C_colors z)
      (degree_target st U V ht st.C_colors)
    linarith
  · intro j hj
    have hh := recenter (h.edges j hj) (edges_edit st U V ht j) (edge_target st U V ht)
    linarith
  · intro S I hi
    have hh := recenter (h.rectangle S I hi) (rectangle_edit st U V ht S I)
      (rectangle_target st U V ht S I)
    linarith

end Bermond.Stability
