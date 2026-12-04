-- Copyright (C) Dave Goel 2026--now.
-- SPDX-License-Identifier: Apache-2.0
module

public import Bermond.Proofs.Sec2SlabColorsTiles

/-! # The graphs in the slab switch, indexed by the upper row of each cut -/

@[expose] public section

namespace Bermond.SlabPart

open SimpleGraph

variable {V : Type*}

/-- Only the first interface switches the blue carrier. -/
def blueCut (E : SimpleGraph V) (i : ℕ) : SimpleGraph V :=
  if i = 1 then E else ⊥

/-- The successive red switches start at upper row two. -/
def redCut (O A : SimpleGraph V) (i : ℕ) : SimpleGraph V :=
  if i < 2 then ⊥ else if i % 2 = 0 then O else A

def cutGraph (E O A : SimpleGraph V) (i : ℕ) : SimpleGraph V :=
  blueCut E i ⊔ redCut O A i

def colorCut (C E O A : SimpleGraph V) (i : ℕ) : SimpleGraph V :=
  cutGraph E O A i ⊓ C

/-- Horizontal copies at the two ends of each cut. Cut zero is empty in the schedule. -/
def horiz (m : ℕ) (cut : ℕ → SimpleGraph V) : SimpleGraph (Fin m × V) where
  Adj p q := p.1 = q.1 ∧ ((cut p.1).Adj p.2 q.2 ∨
    (p.1.val + 1 < m ∧ (cut (p.1.val + 1)).Adj p.2 q.2))
  symm := ⟨by
    rintro ⟨i,x⟩ ⟨j,y⟩ ⟨rfl,h | ⟨hk,h⟩⟩
    · exact ⟨rfl, Or.inl h.symm⟩
    · exact ⟨rfl, Or.inr ⟨hk,h.symm⟩⟩⟩
  loopless := ⟨by rintro p ⟨_,h | ⟨_,h⟩⟩ <;> exact h.ne rfl⟩

/-- Vertical edges over the endpoints on each non-wrapping cut. -/
def vert (m : ℕ) (cut : ℕ → SimpleGraph V) : SimpleGraph (Fin m × V) where
  Adj p q := p.2 = q.2 ∧
    ((p.1.val + 1 = q.1.val ∧ p.2 ∈ (cut q.1).support) ∨
     (q.1.val + 1 = p.1.val ∧ p.2 ∈ (cut p.1).support))
  symm := ⟨by
    rintro ⟨i,x⟩ ⟨j,y⟩ ⟨rfl,h | h⟩
    · exact ⟨rfl, Or.inr h⟩
    · exact ⟨rfl, Or.inl h⟩⟩
  loopless := ⟨by rintro p ⟨_,⟨h,_⟩ | ⟨h,_⟩⟩ <;> exact Nat.succ_ne_self _ h⟩

def carrierGraph (m : ℕ) (B : SimpleGraph (Fin m × V)) (cut : ℕ → SimpleGraph V) :
    SimpleGraph (Fin m × V) :=
  (B \ vert m cut) ⊔ horiz m cut

def blueGraph (m : ℕ) (B : SimpleGraph (Fin m × V)) (E : SimpleGraph V) :=
  carrierGraph m B (blueCut E)

def redGraph (m : ℕ) (R : SimpleGraph (Fin m × V)) (O A : SimpleGraph V) :=
  carrierGraph m R (redCut O A)

def ordinaryGraph (m : ℕ) (C E O A : SimpleGraph V) :=
  SlabColors.stripGraph m C (colorCut C E O A)

end Bermond.SlabPart
