-- Copyright (C) Dave Goel 2026--now.
-- SPDX-License-Identifier: Apache-2.0
module

public import Bermond.Proofs.Sec3GreedyProcess

/-! # Stopping on tracking failure without conditioning the sampler -/

@[expose] public section

namespace Bermond.Greedy

variable {n s C_forb : ℕ} [NeZero n] {c₁ f_min κ : ℝ}
variable (st : Stage1Setup n s c₁ f_min κ C_forb)

open Classical in
noncomputable def stopped (ok : ℕ → State n → Prop) (X : State n → ℝ) : ℕ → State n → ℝ
  | 0,M => if ok 0 M then X M else 0
  | k+1,M => if ok (k+1) M then
      (∑ e ∈ eligibleNextEdges st M, stopped ok X k (insert e M)) / (eligibleNextEdges st M).card
    else 0

theorem mean_nonneg {X : State n → ℝ} (hX : ∀ M, 0 ≤ X M) (k : ℕ) (M : State n) :
    0 ≤ mean st X k M := by
  induction k generalizing M with
  | zero => exact hX _
  | succ k ih => exact div_nonneg (Finset.sum_nonneg (fun _ _ => ih _)) (by positivity)

theorem stopped_le_mean {X : State n → ℝ} (hX : ∀ M, 0 ≤ X M) (ok) (k : ℕ) (M : State n) :
    stopped st ok X k M ≤ mean st X k M := by
  induction k generalizing M with
  | zero => rw [stopped,mean]; split <;> simp [hX]
  | succ k ih =>
    rw [stopped]
    split
    · exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun _ _ => ih _) (by positivity)
    · exact mean_nonneg st hX _ _

/-- A local upper drift bound on live states pays one charge for each number of remaining slots.
A failed child contributes zero, so no assertion about its future transition probabilities is needed. -/
theorem stopped_budget {ok : ℕ → State n → Prop} {B X : State n → ℝ} {cost : ℕ → ℝ}
    (hB : ∀ M, 0 ≤ B M) (hc : ∀ k, 0 ≤ cost k)
    (base : ∀ M, ok 0 M → X M ≤ B M)
    (drift : ∀ k M, ok (k+1) M →
      (∑ e ∈ eligibleNextEdges st M, B (insert e M)) /
        ((eligibleNextEdges st M).card : ℝ) ≤ B M + cost k)
    (k : ℕ) (M : State n) :
    stopped st ok X k M ≤ B M + ∑ t ∈ Finset.range k, cost t := by
  induction k generalizing M with
  | zero => rw [stopped]; split <;> simp_all
  | succ k ih =>
    let A := eligibleNextEdges st M
    let R := ∑ t ∈ Finset.range k, cost t
    have hR : 0 ≤ R := Finset.sum_nonneg fun t _ => hc t
    have nn : 0 ≤ ∑ t ∈ Finset.range (k+1), cost t := Finset.sum_nonneg fun t _ => hc t
    rw [stopped]
    split
    next hok =>
      have h := drift k M hok
      change (∑ e ∈ A, B (insert e M)) / A.card ≤ _ at h
      have hb : (∑ e ∈ A, stopped st ok X k (insert e M)) ≤
          (∑ e ∈ A, B (insert e M)) + A.card*R := by
        calc
          _ ≤ ∑ e ∈ A, (B (insert e M) + R) := Finset.sum_le_sum fun _ _ => ih _
          _ = _ := by simp [Finset.sum_add_distrib]
      change (∑ e ∈ A, stopped st ok X k (insert e M)) / A.card ≤ _
      by_cases ha : A.card = 0
      · simp only [ha,Nat.cast_zero,div_zero]; exact add_nonneg (hB M) nn
      · have hp : (0 : ℝ) < A.card := by exact_mod_cast Nat.pos_of_ne_zero ha
        have hh := div_le_div_of_nonneg_right hb hp.le
        rw [add_div,mul_div_cancel_left₀ _ hp.ne'] at hh
        rw [Finset.sum_range_succ]
        dsimp [R] at hh
        linarith
    next => exact add_nonneg (hB M) nn

/-- Intersecting with a cost threshold loses at most the stopped first moment divided
by that threshold. This binds the finite tracking argument to the frozen event recursion. -/
theorem stopped_markov {ok : ℕ → State n → Prop} {P : State n → Prop} {X : State n → ℝ}
    (terminal : ∀ M, ok 0 M → P M) (hX : ∀ M, 0 ≤ X M) {K : ℝ} (hK : 0 < K)
    (k : ℕ) (M : State n) :
    stopped st ok (fun _ => 1) k M - stopped st ok X k M / K ≤
      greedyEventProb st (fun M => P M ∧ X M ≤ K) k M := by
  classical
  let Q := fun M => @ite ℝ (P M ∧ X M ≤ K) (Classical.propDecidable _) 1 0
  rw [prob_eq_mean, sub_le_iff_le_add,div_eq_inv_mul]
  change stopped st ok (fun _ => 1) k M ≤ mean st Q k M + K⁻¹ * stopped st ok X k M
  induction k generalizing M with
  | zero =>
    simp only [stopped,mean]
    split
    next h =>
      by_cases hx : X M ≤ K
      · simp [Q,terminal M h,hx,mul_nonneg (inv_nonneg.mpr hK.le) (hX M)]
      · have hr := (one_le_div hK).mpr (le_of_not_ge hx)
        simpa [Q,hx,div_eq_inv_mul] using hr
    next => simp [Q]; split <;> norm_num
  | succ k ih =>
    simp only [stopped]
    split
    next =>
      have H := Finset.sum_le_sum (s := eligibleNextEdges st M) (fun e _ => ih (insert e M))
      rw [Finset.sum_add_distrib, ← Finset.mul_sum] at H
      rw [mean, ← mul_div_assoc, ← add_div]
      exact div_le_div_of_nonneg_right H (by positivity)
    next =>
      simp only [mul_zero,add_zero]
      exact mean_nonneg st (by intro M; dsimp [Q]; split <;> norm_num) _ _

end Bermond.Greedy
