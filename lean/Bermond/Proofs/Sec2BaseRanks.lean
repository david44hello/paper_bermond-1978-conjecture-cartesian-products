-- Copyright (C) Dave Goel 2026--now.
-- SPDX-License-Identifier: Apache-2.0
module

public import Bermond.Defs.SignedSwitch
public import Mathlib.Tactic.Ring

@[expose] public section

namespace Bermond
namespace BaseWiring

/-- Positions on the red tour, beginning at the nonzero end of the cut in column three. -/
def redRank (m n h x : ℤ) : ℤ :=
  let strip := (n - 3) * (m - 1)
  let tailPos := strip + 1 + 3 * (m - 2)
  if 3 ≤ x then
    if h = 0 then tailPos + 5 + (n - 1 - x)
    else (x - 3) * (m - 1) + (if (n-x) % 2 = 1 then h-1 else m-1-h)
  else if h = 0 then tailPos + (if x = 2 then 0 else 4-x)
  else if h = m-1 then (if x = 0 then strip else tailPos+3-x)
  else strip+1+3*(m-2-h)+(if h % 2 = 1 then x else 2-x)

/-- Positions on the blue tour, beginning at the retained horizontal edge in column three. -/
def blueRank (m n h x : ℤ) : ℤ :=
  let strand := 1 + 3*(n-4)
  let lastPort := if n % 2 = 0 then m-1 else 1
  let snakeLen := 1+(m-3)*(n-1)
  if x = 1 then strand+3+(m-1-h)
  else if h = 0 ∧ x ≤ 3 then strand+(if x=0 then 1 else m+1+x)
  else if (h=0 ∨ h=1 ∨ h=m-1) ∧ 4 ≤ x then
    let j := if h=0 then 1 else if h=1 then 2 else 0
    1+3*(x-4)+(if (n-x)%2=1 then j else 2-j)
  else if (h=1 ∨ h=m-1) ∧ x=0 then strand+(if h=1 then 0 else 2)
  else if (h=1 ∨ h=m-1) ∧ x=3 then (if h=lastPort then strand+m+5 else 0)
  else
    let s := if h=1 then 0 else if h=m-1 then snakeLen
      else 1+(h-2)*(n-1)+(if h%2=0 then (if x=0 then n-2 else x-2)
        else (if x=0 then 0 else n-x))
    strand+m+6+(if n%2=1 then s else snakeLen-s)

inductive Dir | up | down | right | left
  deriving DecidableEq
open Dir
 
instance : Fintype Dir where
  elems := {up, down, right, left}
  complete d := by cases d <;> simp

def layout (a b c d : Dir) : Dir → Dir
  | up => a | down => b | right => c | left => d

def next (p a : ℤ) := if a+1=p then 0 else a+1
def prev (p a : ℤ) := if a=0 then p-1 else a-1

def move (m n h x : ℤ) : Dir → ℤ × ℤ
  | up => (next m h, x)
  | down => (prev m h, x)
  | right => (h, next n x)
  | left => (h, prev n x)

def step (p a b : ℤ) : Prop := a+1=b ∨ a+1=b+p

def localSteps (m n h x : ℤ) (f : Dir → Dir) : Prop :=
  let b := fun d => Function.uncurry (blueRank m n) (move m n h x (f d))
  let r := fun d => Function.uncurry (redRank m n) (move m n h x (f d))
  step (m*n) (blueRank m n h x) (b up) ∧
  step (m*n) (b down) (blueRank m n h x) ∧
  step (m*n) (redRank m n h x) (r right) ∧
  step (m*n) (r left) (redRank m n h x)

def certified (m n h x : ℤ) : Prop :=
  ∃ f : Dir → Dir, Function.Bijective f ∧ localSteps m n h x f

end BaseWiring
end Bermond
