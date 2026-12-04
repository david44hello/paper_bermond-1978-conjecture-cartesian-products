-- Copyright (C) Dave Goel 2026--now.
-- SPDX-License-Identifier: Apache-2.0
module

public import Bermond.Proofs.Sec3StageRepairAugment
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith

@[expose] public section

namespace Bermond.StageRepair

/-- A sublinear nullity bound gives any fixed linear edit tolerance, uniformly
in all quota sizes up to the order of the host. -/
theorem repair_threshold (C τ : ℝ) (hC : 0 < C) (hτ : 0 < τ) :
    ∃ n₀ : ℕ, ∀ n q : ℕ, n₀ ≤ n → q ≤ n →
      4 * (C * Real.sqrt ((q:ℝ) * Real.log q) + 1) ≤ τ*(n:ℝ) := by
  let u := τ/(8*C)
  have hu : 0 < u := by dsimp [u]; positivity
  obtain ⟨n₀,h₀⟩ := exists_nat_gt (max ((2/u^2)^2) (8/τ))
  refine ⟨n₀,?_⟩
  intro n q hn hq
  have hlarge : max ((2/u^2)^2) (8/τ) ≤ (n:ℝ) := h₀.le.trans (by exact_mod_cast hn)
  have hside := le_trans (le_max_right _ _) hlarge
  have hτn := (div_le_iff₀ hτ).mp hside
  have hn0 : 0 ≤ (n:ℝ) := by positivity
  have hx := Real.sqrt_le_sqrt ((le_max_left _ _).trans hlarge)
  rw [Real.sqrt_sq (by positivity : 0 ≤ 2/u^2)] at hx
  have hroot := (div_le_iff₀ (by positivity : 0 < u^2)).mp hx
  have logbound : Real.log q ≤ 2*Real.sqrt n := by
    by_cases hz : q = 0
    · simp [hz]
    · have hq' : (0:ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero hz
      have h := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hq')
      rw [Real.log_sqrt hq'.le] at h
      have hmono := Real.sqrt_le_sqrt (show (q:ℝ) ≤ n by exact_mod_cast hq)
      linarith
  have logsmall : Real.log q ≤ u^2*(n:ℝ) := by
    refine logbound.trans ?_
    calc 2*Real.sqrt n ≤ (Real.sqrt n*u^2)*Real.sqrt n :=
           mul_le_mul_of_nonneg_right hroot (Real.sqrt_nonneg _)
         _ = _ := by rw [mul_right_comm, ← sq, Real.sq_sqrt hn0, mul_comm]
  have prod : (q:ℝ)*Real.log q ≤ (u*(n:ℝ))^2 := by
    calc _ ≤ q*(u^2*(n:ℝ)) := mul_le_mul_of_nonneg_left logsmall (by positivity)
         _ ≤ n*(u^2*(n:ℝ)) := mul_le_mul_of_nonneg_right (by exact_mod_cast hq) (by positivity)
         _ = _ := by ring
  have sr := Real.sqrt_le_sqrt prod
  rw [Real.sqrt_sq (by positivity : 0 ≤ u*(n:ℝ))] at sr
  have eq : 8*C*u = τ := by dsimp [u]; field_simp
  nlinarith [mul_le_mul_of_nonneg_left sr hC.le,congrArg (fun r : ℝ => r*n) eq]

/-- Six edits per augmentation of two slots gives a total cost proportional
to the initial rank deficit, including the initial deletions from the raw set. -/
theorem raw_edit_budget {α : Type*} [DecidableEq α] {raw start U : Finset α} {d : ℕ}
    (hs : start ⊆ raw) (loss : raw.card - start.card ≤ d+1)
    (size : U.card ≤ raw.card) (cost : symmDiffCard start U ≤ 3*(U.card-start.card)) :
    symmDiffCard raw U ≤ 4*(d+1) := by
  have h : symmDiffCard raw start = raw.card - start.card := by
    simp [symmDiffCard,Finset.sdiff_eq_empty_iff_subset.mpr hs,Finset.card_sdiff_of_subset hs]
  have := edit_triangle raw start U
  omega

end Bermond.StageRepair
