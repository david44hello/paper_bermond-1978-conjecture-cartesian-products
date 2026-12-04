-- Copyright (C) Dave Goel 2026--now.
-- SPDX-License-Identifier: Apache-2.0
module

public import Bermond.Defs.Stage1

/-! # Switches on all cuts of a cyclic slab -/

@[expose] public section

namespace Bermond.FixedOdd

open SimpleGraph

variable {m : ℕ} [NeZero m] {V : Type*}

/-- The two horizontal copies of the chosen edges on cut `h → h+1`. -/
def horizontalAt (h : Fin m) (E : SimpleGraph V) : SimpleGraph (Fin m × V) where
  Adj p q := p.1 = q.1 ∧ (p.1 = h ∨ p.1 = h+1) ∧ E.Adj p.2 q.2
  symm := ⟨fun _ _ ⟨e,row,edge⟩ => ⟨e.symm,e ▸ row,edge.symm⟩⟩
  loopless := ⟨fun _ hr => hr.2.2.ne rfl⟩

/-- The vertical edges exchanged on cut `h → h+1`. -/
def verticalAt (h : Fin m) (E : SimpleGraph V) : SimpleGraph (Fin m × V) where
  Adj p q := p.1 ≠ q.1 ∧ p.2 = q.2 ∧ p.2 ∈ E.support ∧
    ((p.1 = h ∧ q.1 = h+1) ∨ (q.1 = h ∧ p.1 = h+1))
  symm := ⟨fun _ _ ⟨ne,e,inc,rows⟩ => ⟨ne.symm,e.symm,e ▸ inc,rows.symm⟩⟩
  loopless := ⟨fun _ hr => hr.1 rfl⟩

def carrier (B : SimpleGraph (Fin m × V)) (E : Fin m → SimpleGraph V) :=
  (B \ ⨆ h, verticalAt h (E h)) ⊔ ⨆ h, horizontalAt h (E h)

def ordinary (C : SimpleGraph V) (E : Fin m → SimpleGraph V) :=
  (((⊥ : SimpleGraph (Fin m)) □ C) \ ⨆ h, horizontalAt h (E h)) ⊔ ⨆ h, verticalAt h (E h)

/-- The first and wrapping cuts are owned by blue. -/
def Blue (h : Fin m) : Prop := h.val = 0 ∨ h.val+1 = m

instance (h : Fin m) : Decidable (Blue h) := by unfold Blue; infer_instance

def blueSchedule [DecidableEq V] (E : Fin m → Finset (Sym2 V)) (h : Fin m) : SimpleGraph V :=
  if Blue h then graphOfEdges (E h) else ⊥

def redSchedule [DecidableEq V] (E : Fin m → Finset (Sym2 V)) (h : Fin m) : SimpleGraph V :=
  if Blue h then ⊥ else graphOfEdges (E h)

end Bermond.FixedOdd
