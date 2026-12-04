-- Copyright (C) Dave Goel 2026--now.
-- SPDX-License-Identifier: Apache-2.0
module

public import Bermond.Proofs.Sec5FixedOddDefs
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Tactic.Linarith

/-! # Parity-matched omissions, with uniform quota and free-set floors -/

@[expose] public section

namespace Bermond.FixedOdd

/-- Ordinary colors are indexed by `j.succ`; exactly one cut omits each. -/
def participants {k m : ℕ} (skipCut : Fin k → Fin m) (h : Fin m) : Finset (Fin (k+1)) :=
  (Finset.univ.filter (fun j => skipCut j ≠ h)).map (Fin.succEmb k)

@[simp] theorem succ_participates {k m : ℕ} (skipCut : Fin k → Fin m) (h : Fin m) (j : Fin k) :
    j.succ ∈ participants skipCut h ↔ skipCut j ≠ h := by simp [participants]

@[simp] theorem zero_not_participating {k m : ℕ} (skipCut : Fin k → Fin m) (h : Fin m) :
    (0 : Fin (k+1)) ∉ participants skipCut h := by simp [participants]

private theorem realize {m k : ℕ} (a : Fin m → ℕ) (total : ∑ h, a h = k) :
    ∃ skipCut : Fin k → Fin m, ∀ h, (Finset.univ.filter fun j => skipCut j = h).card = a h := by
  classical
  let e := Fintype.equivOfCardEq (α := Fin k) (β := (h : Fin m) × Fin (a h)) (by simp [total])
  refine ⟨fun j => (e j).1,fun h => ?_⟩
  have eq := Finset.card_bij (s := (Finset.univ : Finset (Fin (a h))))
    (t := Finset.univ.filter fun j => (e j).1 = h)
    (fun t _ => e.symm ⟨h,t⟩) (by simp) (by
      intro x _ y _ eq
      simpa using e.symm.injective eq) (by
      intro j hj
      have he : (e j).1 = h := (Finset.mem_filter.mp hj).2
      generalize hq : e j = q at he
      obtain ⟨g,t⟩ := q
      change g = h at he
      subst g
      exact ⟨t,Finset.mem_univ _,e.symm_apply_eq.mpr hq.symm⟩)
  simpa using eq.symm

/-- Paired increments distribute the omissions within two of their mean,
while every active cut has an even quota. The last inequalities are the
integer forms of the Stage-1 floors `1/12` and `1/(2m)`. -/
theorem balanced_omissions (m k n : ℕ) (odd : Odd m) (hm : 3 ≤ m)
    (large : 12*m ≤ k) (lo : 2*(k+1)+1 ≤ n) (hi : n ≤ 6*(k+1)) :
    ∃ skipCut : Fin k → Fin m, ∀ h,
      let q := (participants skipCut h).card
      Even q ∧ n ≤ 12*q ∧ n ≤ 2*m*(n-2*q) ∧
      m*(k-q) ≤ k+2*m ∧ k ≤ m*(k-q)+2*m := by
  classical
  let p := k%2
  let t := (k-m*p)/2
  let b := t/m
  let r := t%m
  have hp : p ≤ 1 := by dsimp [p]; omega
  have hmp : m*p ≤ k := by nlinarith [Nat.mul_le_mul_left m hp]
  have hpar : (k-m*p)%2 = 0 := by
    obtain ⟨u,hu⟩ := odd
    rcases (show p=0 ∨ p=1 by omega) with e|e
    · have he : k%2 = 0 := e
      simp [e,he]
    · have he : k%2 = 1 := e
      simp only [e,mul_one] at *
      omega
  have repr : k = m*p + 2*t := by dsimp [t]; omega
  have qr : m*b+r = t := Nat.div_add_mod t m
  have hr : r < m := Nat.mod_lt _ (by omega)
  let a (h : Fin m) := p + 2*b + 2*(if h.val < r then 1 else 0)
  have total : ∑ h, a h = k := by
    have count : (∑ h : Fin m, if h.val < r then 1 else 0 : ℕ) = r := by
      rw [Finset.sum_boole]
      simp [Fin.card_filter_val_lt, Nat.min_eq_right hr.le]
    simp only [a,Finset.sum_add_distrib,← Finset.mul_sum,count,Finset.sum_const,
      Finset.card_univ,Fintype.card_fin,smul_eq_mul]
    nlinarith
  obtain ⟨skipCut,hcount⟩ := realize a total
  refine ⟨skipCut,fun h => ?_⟩
  let q := (participants skipCut h).card
  have sum : a h + q = k := by
    have eq := Finset.card_filter_add_card_filter_not (s := Finset.univ) (fun j => skipCut j = h)
    simpa [q,participants,hcount] using eq
  let d := if h.val < r then 1 else 0
  have hd : d ≤ 1 := by dsimp [d]; split <;> omega
  have ah : a h = p+2*b+2*d := rfl
  have aup : m*a h ≤ k+2*m := by nlinarith [Nat.mul_le_mul_left m hd]
  have alo : k ≤ m*a h+2*m := by nlinarith [Nat.zero_le (m*d)]
  have qbig : k+1 ≤ 2*q := by
    by_contra! bad
    have hb := Nat.mul_le_mul_left m bad
    have hk := Nat.mul_le_mul_right k hm
    have hsmall : m*k ≤ 2*k+4*m := by nlinarith
    omega
  have slack : n ≤ 2*m*(n-2*q) := by
    have hq : 2*q ≤ n := by omega
    have he := Nat.sub_add_cancel hq
    have hc : 2*m*(2*(k+1)+1) ≤ 2*m*n := Nat.mul_le_mul_left _ lo
    have extra := Nat.mul_le_mul_left (n-(2*(k+1)+1)) (show 1 ≤ 2*m by omega)
    have diff := Nat.sub_add_cancel lo
    nlinarith
  change Even q ∧ n ≤ 12*q ∧ n ≤ 2*m*(n-2*q) ∧ m*(k-q) ≤ k+2*m ∧ k ≤ m*(k-q)+2*m
  have aq : k-q = a h := by omega
  rw [aq]
  refine ⟨?_,by omega,slack,aup,alo⟩
  rw [Nat.even_iff]
  have hkmod : k%2 = p := rfl
  omega

end Bermond.FixedOdd
