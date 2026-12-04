-- Copyright (C) Dave Goel 2026--now.
-- SPDX-License-Identifier: Apache-2.0
module

public import Bermond.Defs.Stage1
public import Mathlib.Tactic.Linarith

/-! # Finite expectations for the frozen uniform greedy recursion -/

@[expose] public section

namespace Bermond.Greedy

variable {n s C_forb : ℕ} [NeZero n] {c₁ f_min κ : ℝ}
variable (st : Stage1Setup n s c₁ f_min κ C_forb)

abbrev State (n : ℕ) := Finset (Sym2 (Fin (n-4)))

/-- Expectation over completed runs. A dead end before the prescribed horizon has zero mass. -/
noncomputable def mean (X : State n → ℝ) : ℕ → State n → ℝ
  | 0, M => X M
  | t+1, M => (∑ e ∈ eligibleNextEdges st M, mean X t (insert e M)) /
      ((eligibleNextEdges st M).card : ℝ)

open Classical in
theorem prob_eq_mean (P : State n → Prop) (t : ℕ) (M : State n) :
    greedyEventProb st P t M = mean st (fun K => if P K then 1 else 0) t M := by
  induction t generalizing M with
  | zero => rfl
  | succ t ih =>
    rw [greedyEventProb, mean]
    split
    next h => simp [Finset.card_eq_zero.mp h]
    next => simp only [ih]

theorem mean_mono {X Y : State n → ℝ} (h : ∀ K, X K ≤ Y K) (t : ℕ) (M : State n) :
    mean st X t M ≤ mean st Y t M := by
  induction t generalizing M with
  | zero => exact h M
  | succ t ih =>
    exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun _ _ => ih _) (by positivity)

theorem mean_add (X Y : State n → ℝ) (t : ℕ) (M : State n) :
    mean st (fun K => X K + Y K) t M = mean st X t M + mean st Y t M := by
  induction t generalizing M with
  | zero => rfl
  | succ t ih => simp only [mean, ih, Finset.sum_add_distrib, add_div]

theorem mean_mul (a : ℝ) (X : State n → ℝ) (t : ℕ) (M : State n) :
    mean st (fun K => a * X K) t M = a * mean st X t M := by
  induction t generalizing M with
  | zero => rfl
  | succ t ih => simp only [mean, ih, ← Finset.mul_sum, mul_div_assoc]

theorem mean_add_steps (X : State n → ℝ) (t u : ℕ) (M : State n) :
    mean st X (t+u) M = mean st (mean st X u) t M := by
  induction t generalizing M with
  | zero => simp [mean]
  | succ t ih => simp only [Nat.succ_add, mean, ih]

/-- Propagate a budget up the finite tree, charging at most one increment per remaining step. -/
theorem mean_budget {P : ℕ → State n → Prop} {X : State n → ℝ}
    {B : ℕ → State n → ℝ} {cost : ℕ → ℝ}
    (base : ∀ M, P 0 M → X M ≤ B 0 M)
    (step : ∀ k M, P (k+1) M →
      (∑ e ∈ eligibleNextEdges st M, B k (insert e M)) /
        ((eligibleNextEdges st M).card : ℝ) ≤ B (k+1) M + cost k)
    (propagate : ∀ k M, P (k+1) M → ∀ e ∈ eligibleNextEdges st M, P k (insert e M))
    (nonneg : ∀ k, 0 ≤ cost k) (t : ℕ) (M : State n) (hM : P t M) :
    mean st X t M ≤ B t M + ∑ k ∈ Finset.range t, cost k := by
  induction t generalizing M with
  | zero => simpa [mean] using base M hM
  | succ t ih =>
    let A := eligibleNextEdges st M
    let R := ∑ k ∈ Finset.range t, cost k
    have hR : 0 ≤ R := Finset.sum_nonneg fun k _ => nonneg k
    have h := step t M hM
    have bound : (∑ e ∈ A, mean st X t (insert e M)) ≤
        (∑ e ∈ A, B t (insert e M)) + A.card * R := by
      calc
        _ ≤ ∑ e ∈ A, (B t (insert e M) + R) :=
          Finset.sum_le_sum fun e he => ih _ (propagate t M hM e he)
        _ = _ := by simp [Finset.sum_add_distrib]
    change (∑ e ∈ A, mean st X t (insert e M)) / A.card ≤ _
    rw [Finset.sum_range_succ]
    by_cases ha : A.card = 0
    · change (∑ e ∈ A, B t (insert e M)) / A.card ≤ _ at h
      simp only [ha,Nat.cast_zero,div_zero] at h ⊢
      dsimp [R] at hR
      linarith
    · have pos : (0 : ℝ) < A.card := by exact_mod_cast Nat.pos_of_ne_zero ha
      have hh := div_le_div_of_nonneg_right bound pos.le
      rw [add_div, mul_div_cancel_left₀ _ pos.ne'] at hh
      change (∑ e ∈ A, B t (insert e M)) / A.card ≤ _ at h
      dsimp [R] at hh
      linarith

open Classical in
/-- Markov truncation on a tracked event, without conditioning on success or normalizing its mass. -/
theorem truncate_cost (P : State n → Prop) (X : State n → ℝ) (K : ℝ) (hK : 0 < K)
    (hX : ∀ M, P M → 0 ≤ X M) (t : ℕ) (M : State n) :
    greedyEventProb st P t M - mean st (fun S => if P S then X S else 0) t M / K ≤
      greedyEventProb st (fun S => P S ∧ X S ≤ K) t M := by
  let C := fun S => if P S then X S else 0
  let Q := fun S => @ite ℝ (P S ∧ X S ≤ K) (Classical.propDecidable _) 1 0
  have pt (S : State n) : (if P S then (1 : ℝ) else 0) ≤ Q S + K⁻¹ * C S := by
    by_cases hp : P S
    · by_cases hs : X S ≤ K
      · simp [Q,C,hp,hs,mul_nonneg (inv_nonneg.mpr hK.le) (hX _ hp)]
      · have hh : 1 ≤ X S / K := (one_le_div hK).mpr (le_of_not_ge hs)
        simpa [Q,C,hp,hs,div_eq_inv_mul] using hh
    · simp [Q,C,hp]
  have h := mean_mono st pt t M
  rw [mean_add,mean_mul] at h
  rw [prob_eq_mean,prob_eq_mean]
  rw [sub_le_iff_le_add,div_eq_inv_mul]
  simpa only [Q,C] using h

end Bermond.Greedy
