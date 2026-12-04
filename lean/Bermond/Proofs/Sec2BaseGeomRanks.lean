-- Copyright (C) Dave Goel 2026--now.
-- SPDX-License-Identifier: Apache-2.0
module

public import Bermond.Proofs.Sec2BaseRanks

@[expose] public section

namespace Bermond.BaseWiring

abbrev climbs (n x : ℕ) := (n - x) % 2 = 1

/-- First rank of the three blue boundary vertices in a working column. -/
def blueStart (x : ℕ) := 1 + 3 * (x - 4)

/-- First rank of the red strip in a working column. -/
def redStart (m x : ℕ) := (x - 3) * (m - 1)

private theorem climbs_iff {n x : ℕ} (hx : x ≤ n) :
    ((n : ℤ) - x) % 2 = 1 ↔ climbs n x := by
  unfold climbs
  omega

theorem blueZeroRank {m n x : ℕ} (hx : 4 ≤ x) :
    blueRank m n 0 x = ((blueStart x + 1 : ℕ) : ℤ) := by
  by_cases hq : ((n : ℤ) - x) % 2 = 1 <;>
    simp [blueRank, blueStart, Nat.cast_sub hx, hq, show (x : ℤ) ≠ 1 by omega,
      show ¬(x : ℤ) ≤ 3 by omega, show (4 : ℤ) ≤ x by omega]

theorem blueOneRank {m n x : ℕ} (hx : 4 ≤ x) (hxn : x ≤ n) :
    blueRank m n 1 x = ((blueStart x + (if climbs n x then 2 else 0) : ℕ) : ℤ) := by
  by_cases hq : climbs n x <;>
    simp [blueRank, blueStart, show (x : ℤ) ≠ 1 by omega, show (4 : ℤ) ≤ x by omega,
      climbs_iff hxn, hq, Nat.cast_sub hx]

theorem blueTopRank {m n x : ℕ} (hm : 3 ≤ m) (hx : 4 ≤ x) (hxn : x ≤ n) :
    blueRank m n (↑(m - 1 : ℕ)) x =
      ((blueStart x + (if climbs n x then 0 else 2) : ℕ) : ℤ) := by
  have hm' : 1 ≤ m := by omega
  by_cases hq : climbs n x <;>
    simp [blueRank, blueStart, Nat.cast_sub hm', Nat.cast_sub hx, climbs_iff hxn, hq,
      show (x : ℤ) ≠ 1 by omega, show (4 : ℤ) ≤ x by omega,
      show (m : ℤ) - 1 ≠ 0 by omega, show (m : ℤ) - 1 ≠ 1 by omega]

theorem redStripRank {m n h x : ℕ} (hx : 4 ≤ x) (hxn : x ≤ n)
    (hh : 1 ≤ h) (hhm : h < m) :
    redRank m n h x =
      ((redStart m x + (if climbs n x then h - 1 else m - 1 - h) : ℕ) : ℤ) := by
  have hm : 1 ≤ m := by omega
  have h3 : 3 ≤ x := by omega
  simp only [redRank, ite_eq_left (show (3 : ℤ) ≤ x by omega),
    ite_eq_right (show (h : ℤ) ≠ 0 by omega), climbs_iff hxn, redStart]
  split <;> simp [Nat.cast_sub h3, Nat.cast_sub hm, Nat.cast_sub hh,
    Nat.cast_sub (by omega : h ≤ m - 1)]

theorem phase_eq_climbs {n : ℕ} (i : Fin (n - 4)) :
    (xor (decide (Even n)) (altPortSign n i) = true) ↔ climbs n (i.val + 4) := by
  by_cases hn : Even n <;> by_cases hx : Even (i.val + 4) <;>
    simp [altPortSign, hn, hx, climbs] <;> simp only [Nat.even_iff] at hn hx <;> omega

end Bermond.BaseWiring
