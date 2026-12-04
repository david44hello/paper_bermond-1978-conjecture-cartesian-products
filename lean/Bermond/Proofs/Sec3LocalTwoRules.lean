-- Copyright (C) Dave Goel 2026--now.
-- SPDX-License-Identifier: Apache-2.0
module

public import Bermond.Defs.SignedSwitch
public import Mathlib.Algebra.CharP.Two
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-! # The crossing and sign rule for permuted, reversed common intervals -/

@[expose] public section

namespace Bermond.LocalTwo

open scoped CharTwo

def cmp {N : ℕ} (x y : Fin N) : ZMod 2 := if x < y then 1 else 0

def crossing {N : ℕ} (a b c d : Fin N) : ZMod 2 :=
  cmp a c + cmp a d + cmp b c + cmp b d

private theorem interlace_ordered {N : ℕ} {a b c d : Fin N} (hab : a < b) (hcd : c < d) :
    pairInterlace s(a,b) s(c,d) ↔ (a<c ∧ c<b ∧ b<d) ∨ (c<a ∧ a<d ∧ d<b) := by
  constructor
  · rintro ⟨i,j,k,l,e,f,hij,hkl,h⟩
    rcases Sym2.eq_iff.mp e with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · rcases Sym2.eq_iff.mp f with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact h
      · exact False.elim ((lt_asymm hcd) hkl)
    · exact False.elim ((lt_asymm hab) hij)
  · exact fun h => ⟨_,_,_,_,rfl,rfl,hab,hcd,h⟩

theorem crossing_iff {N : ℕ} {a b c d : Fin N} (ab : a < b) (cd : c < d)
    (ac : a ≠ c) (ad : a ≠ d) (bc : b ≠ c) (bd : b ≠ d) :
    pairInterlace s(a,b) s(c,d) ↔ crossing a b c d = 1 := by
  rw [interlace_ordered ab cd]
  unfold crossing cmp
  split_ifs <;> by_cases he : (a<c ∧ c<b ∧ b<d) ∨ (c<a ∧ a<d ∧ d<b) <;>
    simp only [he,true_iff,false_iff] <;> first | decide | omega

theorem crossing_swap_left {N : ℕ} (a b c d : Fin N) :
    crossing b a c d = crossing a b c d := by unfold crossing; abel

theorem crossing_swap_right {N : ℕ} (a b c d : Fin N) :
    crossing a b d c = crossing a b c d := by unfold crossing; abel

theorem interlace_iff_crossing {N : ℕ} {a b c d : Fin N} (ab : a ≠ b) (cd : c ≠ d)
    (ac : a ≠ c) (ad : a ≠ d) (bc : b ≠ c) (bd : b ≠ d) :
    pairInterlace s(a,b) s(c,d) ↔ crossing a b c d = 1 := by
  rcases lt_or_gt_of_ne ab with h | h <;> rcases lt_or_gt_of_ne cd with k | k
  · exact crossing_iff h k ac ad bc bd
  · rw [Sym2.eq_swap (a := c) (b := d), ← crossing_swap_right]
    exact crossing_iff h k ad ac bd bc
  · rw [Sym2.eq_swap (a := a) (b := b), ← crossing_swap_left]
    exact crossing_iff h k bc bd ac ad
  · have e : s(a,b) = s(b,a) := Sym2.eq_swap
    have f : s(c,d) = s(d,c) := Sym2.eq_swap
    rw [e,f,← crossing_swap_left,← crossing_swap_right]
    exact crossing_iff h k bd bc ad ac

def bit (b : Bool) : ZMod 2 := if b then 1 else 0

/-- Reversing exactly one endpoint toggles its same-sign bit. -/
theorem same_sign_toggle (a b u v : Bool) :
    bit ((xor a u) == (xor b v)) = bit (a == b) + bit u + bit v := by
  cases a <;> cases b <;> cases u <;> cases v <;> decide

/-- Pairwise comparison correction for two interval labels. -/
def cmpShift {L : Type*} [DecidableEq L] [LT L] [DecidableLT L]
    (rev : L → Bool) (precedes : L → L → Bool) (i j : L) : ZMod 2 :=
  if i = j then bit (rev i) else bit (precedes i j) + bit (decide (i < j))

/-- The comparison correction is independent of the actual sites within each
interval, including when both sites lie in the same reversed interval. -/
theorem cmp_shift {N K J : ℕ} (label : Fin N → Fin J) (pos : Fin N → Fin K)
    (rev : Fin J → Bool) (precedes : Fin J → Fin J → Bool)
    {x y : Fin N} (hne : x ≠ y)
    (order : label x ≠ label y → (x < y ↔ label x < label y))
    (within : label x = label y → (pos x < pos y ↔
      if rev (label x) then y < x else x < y))
    (between : label x ≠ label y → (pos x < pos y ↔ precedes (label x) (label y) = true)) :
    cmp (pos x) (pos y) = cmp x y + cmpShift rev precedes (label x) (label y) := by
  by_cases h : label x = label y
  · have hw := within h
    unfold cmp cmpShift bit
    rw [ite_eq_left h]
    cases e : rev (label x) <;> simp [e] at hw ⊢
    · simp [hw]
    · rcases lt_or_gt_of_ne hne with hlt | hgt
      · simp [hw, hlt, hlt.not_gt]
      · simp [hw, hgt, hgt.not_gt]
  · have hb := between h
    have ho := order h
    unfold cmp cmpShift bit
    simp [h,hb,ho,add_comm,add_left_comm]

def shift4 {L : Type*} (shift : L → L → ZMod 2) (a b c d : L) : ZMod 2 :=
  shift a c + shift a d + shift b c + shift b d

/-- Summing the four comparison changes gives the crossing correction. -/
theorem crossing_shift {N K : ℕ} {L : Type*} (label : Fin N → L)
    (pos : Fin N → Fin K) (shift : L → L → ZMod 2) (a b c d : Fin N)
    (ac : cmp (pos a) (pos c) = cmp a c + shift (label a) (label c))
    (ad : cmp (pos a) (pos d) = cmp a d + shift (label a) (label d))
    (bc : cmp (pos b) (pos c) = cmp b c + shift (label b) (label c))
    (bd : cmp (pos b) (pos d) = cmp b d + shift (label b) (label d)) :
    crossing (pos a) (pos b) (pos c) (pos d) =
      crossing a b c d + shift4 shift (label a) (label b) (label c) (label d) := by
  unfold crossing shift4
  rw [ac,ad,bc,bd]; abel

/-- Singularity of the symmetric binary two-chord matrix determines the
crossing entry from the two diagonal bits. -/
theorem det_two_zero_iff (d₁ d₂ s : ZMod 2) :
    (!![d₁,s;s,d₂] : Matrix (Fin 2) (Fin 2) (ZMod 2)).det = 0 ↔ s = d₁*d₂ := by
  rw [Matrix.det_fin_two]
  change d₁*d₂ - s*s = 0 ↔ _
  have hs : s*s = s := by fin_cases s <;> rfl
  rw [hs,sub_eq_zero,eq_comm]

/-- The rule's complete input consists of two diagonal bits and four interval labels. -/
def rule {L : Type*} (rev : L → Bool) (shift : L → L → ZMod 2)
    (d₁ d₂ : Bool) (a b c d : L) : Bool :=
  decide ((bit d₁ + bit (rev a) + bit (rev b)) *
    (bit d₂ + bit (rev c) + bit (rev d)) + shift4 shift a b c d = 1)

theorem rule_correct {N : ℕ} {L : Type*} (label : Fin N → L) (rev : L → Bool)
    (shift : L → L → ZMod 2) (sgn : Fin N → Bool) {a b c d : Fin N}
    (ab : a < b) (cd : c < d) (ac : a ≠ c) (ad : a ≠ d) (bc : b ≠ c) (bd : b ≠ d)
    (cross' : ZMod 2)
    (hx : cross' = crossing a b c d + shift4 shift (label a) (label b) (label c) (label d))
    (hf :
      let diag (x y : Fin N) := bit ((xor (sgn x) (rev (label x))) == (xor (sgn y) (rev (label y))))
      (!![diag a b,cross';cross',diag c d] : Matrix (Fin 2) (Fin 2) (ZMod 2)).det = 0) :
    pairInterlace s(a,b) s(c,d) ↔
      rule rev shift (decide (sgn a = sgn b)) (decide (sgn c = sgn d))
        (label a) (label b) (label c) (label d) = true := by
  rw [crossing_iff ab cd ac ad bc bd]
  dsimp only at hf
  rw [det_two_zero_iff,same_sign_toggle,same_sign_toggle] at hf
  have h := congrArg (fun z => z + shift4 shift (label a) (label b) (label c) (label d)) hx
  rw [hf] at h
  simp only [add_assoc,CharTwo.add_self_eq_zero,add_zero] at h
  have db (x y : Bool) : decide (x = y) = (x == y) := by cases x <;> cases y <;> rfl
  simpa [rule,db,add_assoc] using congrArg (fun z => z = 1) h.symm |>.to_iff

end Bermond.LocalTwo
