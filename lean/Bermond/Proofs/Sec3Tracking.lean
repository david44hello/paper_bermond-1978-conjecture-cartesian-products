-- Copyright (C) Dave Goel 2026--now.
-- SPDX-License-Identifier: Apache-2.0
module

public import Bermond.Proofs.Sec3GreedyStopped
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

namespace Bermond.Greedy.Tracking

open Finset Real

variable {E : Type*} {J : Type*} [Fintype J]

/-- Equal-weight average, with value zero on an empty set. -/
noncomputable def avg (S : Finset E) (f : E → ℝ) := (∑ e ∈ S, f e) / (S.card : ℝ)

theorem avg_mono (S : Finset E) {f g : E → ℝ} (h : ∀ e ∈ S, f e ≤ g e) :
    avg S f ≤ avg S g := div_le_div_of_nonneg_right (sum_le_sum h) (by positivity)

private theorem avg_const (S : Finset E) (h : S.Nonempty) (a : ℝ) :
    avg S (fun _ => a) = a := by
  simp [avg,nsmul_eq_mul,Finset.card_ne_zero.mpr h]

private theorem avg_add (S : Finset E) (a b : E → ℝ) :
    avg S (fun x => a x+b x) = avg S a + avg S b := by simp [avg,sum_add_distrib,add_div]

private theorem avg_mul (S : Finset E) (a : ℝ) (b : E → ℝ) :
    avg S (fun x => a*b x) = a*avg S b := by simp [avg, ← mul_sum,mul_div_assoc]

private theorem avg_sum (S : Finset E) (f : J → E → ℝ) :
    avg S (fun x => ∑ j, f j x) = ∑ j, avg S (f j) := by
  unfold avg
  rw [sum_comm]
  simp only [div_eq_mul_inv, Finset.sum_mul]

/-- The conditional exponential moment of a bounded one-step change with
upper drift bound. No independence between coordinates is required. -/
theorem avg_exp_increment (S : Finset E) (hS : S.Nonempty) (u : E → ℝ)
    (lam D delta : ℝ) (hl : 0 ≤ lam) (_hD : 0 ≤ D) (hld : lam*D ≤ 1)
    (hu : ∀ e ∈ S, |u e| ≤ D) (havg : avg S u ≤ delta) :
    avg S (fun e => exp (lam*u e)) ≤ exp (lam*delta + (lam*D)^2) := by
  calc
    _ ≤ avg S (fun e => (1 + lam*u e) + (lam*D)^2) := by
      apply avg_mono
      intro e he
      have h : |lam*u e| ≤ lam*D := by
        simpa [abs_mul,abs_of_nonneg hl] using (mul_le_mul_of_nonneg_left (hu e he) hl)
      have rest := Real.norm_exp_sub_one_sub_id_le
        (show ‖lam*u e‖ ≤ 1 from h.trans hld)
      rw [Real.norm_eq_abs,Real.norm_eq_abs] at rest
      have hsq := pow_le_pow_left₀ (abs_nonneg (lam*u e)) h 2
      linarith [le_abs_self (exp (lam*u e) - 1 - lam*u e)]
    _ = 1 + lam*avg S u + (lam*D)^2 := by
      rw [avg_add,avg_add,avg_const _ hS,avg_mul,avg_const _ hS]
    _ ≤ _ := by linarith [Real.add_one_le_exp (lam*delta + (lam*D)^2),mul_le_mul_of_nonneg_left havg hl]

variable {n s C_forb : ℕ} [NeZero n] {c₁ f_min κ : ℝ}
variable (st : Stage1Setup n s c₁ f_min κ C_forb)

variable (dev : ℕ → State n → J → ℝ) (b : ℕ → ℝ) (lam : ℝ)

def within (k : ℕ) (M : State n) : Prop := ∀ j, dev k M j ≤ b k
noncomputable def potential (k : ℕ) (M : State n) : ℝ :=
  ∑ j, exp (lam*(dev k M j-b k))

omit [NeZero n] in
private theorem alarm {k : ℕ} {M : State n} (hl : 0 ≤ lam) (h : ¬ within dev b k M) :
    1 ≤ potential dev b lam k M := by
  classical
  obtain ⟨j,hj⟩ := not_forall.mp h
  have hi : 1 ≤ exp (lam*(dev k M j - b k)) := Real.one_le_exp (mul_nonneg hl (by linarith))
  exact hi.trans (single_le_sum (f := fun j => exp (lam*(dev k M j-b k)))
    (fun _ _ => (exp_pos _).le) (mem_univ j))

/-- If the deterministic guard grows by the maximum drift plus the exponential
moment correction, its expected potential cannot grow before the first exit. -/
theorem potential_step (k : ℕ) (M : State n) (D delta : ℝ)
    (hl : 0 ≤ lam) (hD : 0 ≤ D) (hld : lam*D ≤ 1)
    (hS : (eligibleNextEdges st M).Nonempty)
    (hu : ∀ j e, e ∈ eligibleNextEdges st M →
      |dev (k+1) (insert e M) j - dev k M j| ≤ D)
    (drift : ∀ j, avg (eligibleNextEdges st M)
      (fun e => dev (k+1) (insert e M) j - dev k M j) ≤ delta)
    (budget : delta + lam * D^2 ≤ b (k+1) - b k) :
    avg (eligibleNextEdges st M) (fun e => potential dev b lam (k+1) (insert e M)) ≤
      potential dev b lam k M := by
  classical
  unfold potential
  rw [avg_sum]
  apply sum_le_sum
  intro j _
  let S := eligibleNextEdges st M
  let u (e : Sym2 (Fin (n-4))) := dev (k+1) (insert e M) j - dev k M j
  let v := lam*(dev k M j - b (k+1))
  have heq e : exp (lam*(dev (k+1) (insert e M) j - b (k+1))) = exp v * exp (lam*u e) := by
    rw [← exp_add]; congr 1; dsimp [u,v]; ring
  simp_rw [heq]
  rw [avg_mul]
  calc _ ≤ exp v * exp (lam*delta + (lam*D)^2) :=
          mul_le_mul_of_nonneg_left (avg_exp_increment S hS u lam D delta hl hD hld (hu j) (drift j)) (exp_pos _).le
       _ ≤ _ := by rw [← exp_add, exp_le_exp]; dsimp [v]; nlinarith [mul_le_mul_of_nonneg_left budget hl]

/-- Finite optional stopping with the remaining time as index. A guard failure
costs one unit of potential. A safe leaf retains its full unit of probability. -/
theorem stopped_guard_bound (T : ℕ) (valid ok : ℕ → State n → Prop)
    (pot : ℕ → State n → ℝ)
    (terminal : ∀ M, valid 0 M → ok 0 M → 0 ≤ pot 0 M)
    (failure : ∀ t ≤ T, ∀ M, valid t M → ¬ ok t M → 1 ≤ pot t M)
    (step : ∀ t < T, ∀ M, valid (t+1) M → ok (t+1) M →
      (eligibleNextEdges st M).Nonempty ∧
      (∀ e ∈ eligibleNextEdges st M, valid t (insert e M)) ∧
      avg (eligibleNextEdges st M) (fun e => pot t (insert e M)) ≤ pot (t+1) M)
    {t : ℕ} (ht : t ≤ T) {M : State n} (hM : valid t M) :
    1 - pot t M ≤ stopped st ok (fun _ => 1) t M := by
  classical
  induction t generalizing M with
  | zero =>
    rw [stopped]
    split
    next h => linarith [terminal M hM h]
    next h => linarith [failure 0 ht M hM h]
  | succ t ih =>
    rw [stopped]
    split
    next hok =>
      obtain ⟨hS,hnext,hpot⟩ := step t (by omega) M hM hok
      let S := eligibleNextEdges st M
      let F (e : Sym2 (Fin (n-4))) := pot t (insert e M)
      have ha : avg S (fun e => 1-F e) = 1-avg S F := by
        unfold avg
        rw [sum_sub_distrib,sum_const,nsmul_eq_mul,mul_one,sub_div,div_self (by exact_mod_cast hS.card_ne_zero)]
      calc 1 - pot (t+1) M ≤ 1 - avg S F := sub_le_sub_left hpot 1
           _ = avg S (fun e => 1 - F e) := ha.symm
           _ ≤ _ := avg_mono S fun e he => ih (by omega) (hnext e he)
    next h => linarith [failure (t+1) ht M hM h]

/-- The first-exit bound for the deterministic tracking envelope before time T.
The guard in the stopped process refers to elapsed time T minus remaining time. -/
theorem guarded_tracking (T : ℕ) (valid : ℕ → State n → Prop) (hl : 0 ≤ lam)
    (step : ∀ k < T, ∀ M, valid k M → within dev b k M →
      (eligibleNextEdges st M).Nonempty ∧
      (∀ e ∈ eligibleNextEdges st M, valid (k+1) (insert e M)) ∧
      avg (eligibleNextEdges st M) (fun e => potential dev b lam (k+1) (insert e M)) ≤
        potential dev b lam k M)
    {M : State n} (hM : valid 0 M) :
    1 - potential dev b lam 0 M ≤
      stopped st (fun t => within dev b (T-t)) (fun _ => 1) T M := by
  have h := stopped_guard_bound st T (fun t => valid (T-t)) (fun t => within dev b (T-t))
    (fun t => potential dev b lam (T-t))
    (fun i _ _ => sum_nonneg fun _ _ => (exp_pos _).le)
    (fun _ _ _ _ he => alarm dev b lam hl he) (by
      intro t ht S v g
      have r := step (T-(t+1)) (by omega) S v g
      simpa only [show T - (t+1) + 1 = T-t by omega] using r)
    (le_refl T) (show valid (T-T) M by simpa using hM)
  simpa using h

end Bermond.Greedy.Tracking
