-- Copyright (C) Dave Goel 2026--now.
-- SPDX-License-Identifier: Apache-2.0
module

public import Bermond.Proofs.Sec3Tracking

@[expose] public section

namespace Bermond.Greedy.Tracking

open Real Finset

/-- Explicit envelope for a drift proportional to the current deviation. -/
noncomputable def envelope (a R n : ℝ) (k : ℕ) := a*n*exp (R*(k:ℝ)/n)

theorem envelope_budget {a C D lam n : ℝ} (ha : 0 < a) (hn : 0 < n) (hC : 0 ≤ C)
    (hinit : 1 ≤ a*n) (hnoise : lam*D^2 ≤ a) (k : ℕ) :
    C*(envelope a (2*C+1) n k+1)/n + lam*D^2 ≤
      envelope a (2*C+1) n (k+1) - envelope a (2*C+1) n k := by
  let R := 2*C+1
  let b := envelope a R n k
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have h1 : 1 ≤ exp (R*k/n) := Real.one_le_exp (by positivity)
  have hab : a*n ≤ b := by
    dsimp [b,envelope]
    simpa using mul_le_mul_of_nonneg_left h1 (mul_nonneg ha.le hn.le)
  have hb : 1 ≤ b := hinit.trans hab
  have step : envelope a R n (k+1) = b*exp (R/n) := by
    simp only [envelope,Nat.cast_add,Nat.cast_one,b]
    rw [mul_add,mul_one,add_div,Real.exp_add]
    ring
  change C*(b+1)/n + lam*D^2 ≤ envelope a R n (k+1) - b
  rw [step]
  have hex := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (R/n)) (show 0 ≤ b by linarith)
  have hbudget : C*(b+1)/n + lam*D^2 ≤ b*(R/n) := by
    rw [← mul_div_assoc]
    apply (le_div_iff₀ hn).mpr
    rw [add_mul,div_mul_cancel₀ _ hn.ne']
    dsimp [R]
    nlinarith [mul_le_mul_of_nonneg_right hnoise hn.le, mul_nonneg hC (sub_nonneg.mpr hb)]
  linarith

theorem envelope_cap {a R n : ℝ} (ha : 0 ≤ a) (hn : 0 < n) (hR : 0 ≤ R)
    {k : ℕ} (hk : (k:ℝ) ≤ n) : envelope a R n k ≤ a*exp R*n := by
  have h : R*(k:ℝ)/n ≤ R := (div_le_iff₀ hn).mpr (mul_le_mul_of_nonneg_left hk hR)
  calc _ ≤ a*n*exp R := mul_le_mul_of_nonneg_left (exp_le_exp.mpr h) (by positivity)
       _ = _ := by ring

/-- The polynomial union bound for any fixed positive exponential rate. -/
theorem quadratic_exp_tail {K c n : ℝ} (_hK : 0 ≤ K) (hc : 0 < c) (hn : 0 < n)
    (hlarge : K*(Nat.factorial 7 : ℝ)/c^7 ≤ n) :
    K*n^2*exp (-(c*n)) ≤ 1/n^4 := by
  have h := Real.pow_div_factorial_le_exp (c*n) (mul_pos hc hn).le 7
  rw [Real.exp_neg]
  apply (le_div_iff₀ (by positivity : 0 < n^4)).mpr
  have hpow : K*n^6 ≤ exp (c*n) := by
    calc K*n^6 ≤ (c*n)^7/(Nat.factorial 7 : ℝ) := by
           apply (le_div_iff₀ (by positivity)).mpr
           rw [mul_pow]
           have h' := (div_le_iff₀ (by positivity : 0 < c^7)).mp hlarge
           have h'' := mul_le_mul_of_nonneg_right h' (show 0 ≤ n^6 by positivity)
           nlinarith only [h'']
         _ ≤ _ := h
  calc _ = (K*n^6)/exp (c*n) := by ring
       _ ≤ 1 := (div_le_one (exp_pos _)).mpr hpow

/-- Choose the guard and the exponential parameter uniformly in the number of sites. -/
theorem choose_envelope (C D K I τ : ℝ) (hC : 0 ≤ C) (hD : 0 ≤ D) (hK : 0 ≤ K)
    (hI : 0 ≤ I) (hτ : 0 < τ) :
    ∃ (a lam : ℝ) (n₀ : ℕ), 0 < a ∧ 0 < lam ∧ lam*D ≤ 1 ∧
      ∀ (n : ℕ), n₀ ≤ n →
        0 < (n : ℝ) ∧
        (∀ k : ℕ, k ≤ n → envelope a (2*C+1) n k ≤ τ*n) ∧
        (∀ k : ℕ, C*(envelope a (2*C+1) n k+1)/n + lam*D^2 ≤
          envelope a (2*C+1) n (k+1) - envelope a (2*C+1) n k) ∧
        K*(n:ℝ)^2 * exp (lam*(I - envelope a (2*C+1) n 0)) ≤ 1/(n:ℝ)^4 := by
  let a := τ / exp (2*C+1)
  have ha : 0 < a := div_pos hτ (exp_pos _)
  let lam := min (1 / (D+1)) (a / (D^2+1))
  have hl : 0 < lam := lt_min (by positivity) (by positivity)
  have hld : lam*D ≤ 1 := calc
    _ ≤ lam*(D+1) := by nlinarith
    _ ≤ 1 := (le_div_iff₀ (by positivity)).mp (min_le_left ..)
  have hlD : lam*D^2 ≤ a := calc
    _ ≤ lam*(D^2+1) := by nlinarith
    _ ≤ a := (le_div_iff₀ (by positivity)).mp (min_le_right ..)
  let c := lam*a/2
  have hc : 0 < c := by dsimp [c]; positivity
  obtain ⟨n₀,hn₀⟩ := exists_nat_gt (max ((1+2*I)/a) (K*(Nat.factorial 7 : ℝ)/c^7))
  refine ⟨a,lam,n₀,ha,hl,hld,?_⟩
  intro n hn
  have h₁ : (1+2*I)/a < (n:ℝ) :=
    (le_max_left ..).trans_lt (hn₀.trans_le (by exact_mod_cast hn))
  have h₂ : K*(Nat.factorial 7 : ℝ)/c^7 ≤ n :=
    (le_max_right ..).trans (hn₀.le.trans (by exact_mod_cast hn))
  have h₃ := (div_lt_iff₀ ha).mp h₁
  have hnpos : 0 < (n:ℝ) := (div_pos (by positivity) ha).trans h₁
  refine ⟨hnpos,?_,?_,?_⟩
  · intro k hk
    calc _ ≤ a*exp (2*C+1)*n := envelope_cap ha.le hnpos (by positivity) (by exact_mod_cast hk)
         _ = _ := by simp [a,(exp_pos _).ne']
  · exact envelope_budget ha hnpos hC (by nlinarith) hlD
  · calc _ ≤ K*(n:ℝ)^2*exp (-(c*n)) := by
           apply mul_le_mul_of_nonneg_left _ (by positivity)
           apply exp_le_exp.mpr
           simp only [envelope,Nat.cast_zero,mul_zero,zero_div,exp_zero,mul_one]
           dsimp [c]
           nlinarith [mul_le_mul_of_nonneg_left (show 2*I ≤ a*n by linarith [mul_comm a (n:ℝ)]) hl.le]
         _ ≤ _ := quadratic_exp_tail hK hc hnpos h₂


/-- A relative-error tracking estimate with a polynomial failure bound, on the
exact stopped sampler. The finite index type can contain both signs of a scalar. -/
theorem stopped_mass_from_drift {J : Type*} [Fintype J]
    {n s C_forb : ℕ} [NeZero n] {c₁ f_min κ : ℝ}
    (st : Stage1Setup n s c₁ f_min κ C_forb)
    (T : ℕ) (valid : ℕ → State n → Prop) (dev : ℕ → State n → J → ℝ)
    (b : ℕ → ℝ) (lam C D K I : ℝ) (hl : 0 < lam) (hD : 0 ≤ D) (hld : lam*D ≤ 1)
    (hcount : (Fintype.card J : ℝ) ≤ K*(n:ℝ)^2)
    (initial : ∀ j, dev 0 st.M₀ j ≤ I) (vseed : valid 0 st.M₀)
    (tail : K*(n:ℝ)^2 * exp (lam*(I - b 0)) ≤ 1/(n:ℝ)^4)
    (budget : ∀ k < T, C*(b k+1)/n + lam*D^2 ≤ b (k+1)-b k)
    (data : ∀ k < T, ∀ M, valid k M → within dev b k M →
      (eligibleNextEdges st M).Nonempty ∧
      (∀ e ∈ eligibleNextEdges st M, valid (k+1) (insert e M)) ∧
      (∀ j e, e ∈ eligibleNextEdges st M → |dev (k+1) (insert e M) j - dev k M j| ≤ D) ∧
      (∀ j, avg (eligibleNextEdges st M) (fun e => dev (k+1) (insert e M) j - dev k M j)
        ≤ C*(b k+1)/n)) :
    1 - 1/(n:ℝ)^4 ≤ stopped st (fun t => within dev b (T-t)) (fun _ => 1) T st.M₀ := by
  have h := guarded_tracking st dev b lam T valid hl.le (by
    intro k hk M hv hw
    obtain ⟨hs,hv',hinc,hd⟩ := data k hk M hv hw
    exact ⟨hs,hv',potential_step st dev b lam k M D _ hl.le hD hld hs hinc hd (budget k hk)⟩) vseed
  refine (sub_le_sub_left (le_trans ?_ tail) 1).trans h
  calc
    potential dev b lam 0 st.M₀ ≤ ∑ _j : J, exp (lam*(I-b 0)) := by
      apply Finset.sum_le_sum
      intro j _
      exact exp_le_exp.mpr (mul_le_mul_of_nonneg_left (sub_le_sub_right (initial j) _) hl.le)
    _ = (Fintype.card J:ℝ)*exp (lam*(I-b 0)) := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right hcount (exp_pos _).le

end Bermond.Greedy.Tracking
