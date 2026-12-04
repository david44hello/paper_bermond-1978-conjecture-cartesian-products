-- Copyright (C) Dave Goel 2026--now.
-- SPDX-License-Identifier: Apache-2.0
module

public import Bermond.Proofs.Sec3GreedyState
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

/-! # Exact eligible fibers and normalization of the one-step sampling hazards -/

@[expose] public section

namespace Bermond.Greedy

variable {n s C_forb : ℕ} [NeZero n] {c₁ f_min κ : ℝ}
variable (st : Stage1Setup n s c₁ f_min κ C_forb)

noncomputable def active (M : State n) := st.C_colors.filter (fun j => used st M j < st.k j)

open Classical in
noncomputable def choices (M : State n) (j : Fin s) :=
  (eligibleNextEdges st M).filter fun e => toW st e ∈ (st.decomp.cycles j).edgeSet

/-- Every eligible draw belongs to exactly one active color. -/
theorem sum_choices (M : State n) :
    ∑ j ∈ active st M, (choices st M j).card = (eligibleNextEdges st M).card := by
  classical
  simp only [choices,Finset.card_filter]
  rw [Finset.sum_comm]
  calc
    _ = ∑ _e ∈ eligibleNextEdges st M, 1 := by
      apply Finset.sum_congr rfl
      intro e he
      obtain ⟨j,hj,hc,hk,_⟩ := ((eligible_iff st M e).mp he).2.2.2
      rw [Finset.sum_eq_single j]
      · simp [hc]
      · intro l _ hlj
        simp [show toW st e ∉ (st.decomp.cycles l).edgeSet from fun h => hlj (color_unique st h hc)]
      · exact fun h => (h (Finset.mem_filter.mpr ⟨hj,hk⟩)).elim
    _ = _ := by simp

/-- In all three printed seed cases at most one slot per color is unfilled.
In particular the frozen sampler does not need to weight edges by slot multiplicity. -/
theorem quota_le_used_add_one {M : State n} (hM : Valid st M) {j : Fin s} (hj : j ∈ st.C_colors) :
    st.k j ≤ used st M j + 1 := by
  classical
  rcases st.hk_range j hj with h | h
  · omega
  rcases st.hM₀_cases with ⟨ones,_⟩ | ⟨d,hd,h2,hh⟩
  · have := ones j hj
    omega
  have eq := st.hk_at_most_one_two j hj d hd h h2
  subst d
  have enough {S : Finset (Sym2 (Fin (n-4)))} (hpos : 0 < S.card)
      (hs : ∀ e, e ∈ S ↔ e ∈ st.M₀ ∧ toW st e ∈ (st.decomp.cycles j).edgeSet) :
      0 < used st M j := by
    obtain ⟨e,he⟩ := Finset.card_pos.mp hpos
    obtain ⟨hm,hc⟩ := (hs e).mp he
    exact Finset.card_pos.mpr ⟨e,Finset.mem_filter.mpr ⟨hM.seed hm,hc⟩⟩
  rcases hh with ⟨_,S,hs,hc⟩ | ⟨_,⟨S,hs,hc⟩,_⟩
  all_goals have := enough (S := S) (by omega) hs; omega

theorem active_card {M : State n} (hM : Valid st M) :
    (active st M).card + M.card = st.targetSize := by
  classical
  rw [← sum_used st hM]
  unfold active Stage1Setup.targetSize
  rw [Finset.card_filter,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j hj
  have := hM.quota j hj
  have := quota_le_used_add_one st hM hj
  split <;> omega

/-- Dividing by the actual eligible count gives simultaneous site and color hazards.
The error is measured before division, so the same lemma applies at every tracked time. -/
theorem normalized_hazards {E h n f d m_j d_u : ℝ}
    (hE : 0 < E) (hh : 0 < h) (hn : 0 < n) (hf : 0 < f)
    (hTot : |E - h*n*f^2| ≤ h*d)
    (hCol : |m_j - n*f^2| ≤ d) (hVert : |d_u - 2*h*f| ≤ d) :
    |m_j/E - 1/h| ≤ 2*d/E ∧
    |d_u/E - 2/(n*f)| ≤ (1+2*h/(n*f))*d/E := by
  have H := abs_le.mp hTot
  have C := abs_le.mp hCol
  have U := abs_le.mp hVert
  have nf : 0 < n*f := mul_pos hn hf
  constructor
  · rw [abs_le]
    constructor <;> field_simp [hE.ne',hh.ne'] <;>
      nlinarith [mul_le_mul_of_nonneg_left C.1 hh.le,mul_le_mul_of_nonneg_left C.2 hh.le]
  · rw [abs_le]
    constructor <;> field_simp [hE.ne',hn.ne',hf.ne'] <;>
      nlinarith [mul_le_mul_of_nonneg_left U.1 nf.le,mul_le_mul_of_nonneg_left U.2 nf.le]

/-- The total discrepancy is the sum of the active-color discrepancies. -/
theorem eligible_count_error (M : State n) (t d : ℝ)
    (h : ∀ j ∈ active st M, |((choices st M j).card : ℝ) - t| ≤ d) :
    |((eligibleNextEdges st M).card : ℝ) - (active st M).card*t| ≤ (active st M).card*d := by
  rw [← sum_choices st M,Nat.cast_sum]
  have eq : ((active st M).card : ℝ)*t = ∑ _j ∈ active st M, t := by simp
  rw [eq,← Finset.sum_sub_distrib]
  exact (Finset.abs_sum_le_sum_abs ..).trans (by simpa using Finset.sum_le_sum h)

end Bermond.Greedy
