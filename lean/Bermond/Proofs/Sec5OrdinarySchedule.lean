-- Copyright (C) Dave Goel 2026--now.
-- SPDX-License-Identifier: Apache-2.0
module

public import Bermond.Proofs.Sec5OrdinaryCycle
public import Bermond.Proofs.Sec5FixedOddQuotas
public import Bermond.Proofs.Sec2SlabPartBase

@[expose] public section

namespace Bermond.FixedOdd

open SimpleGraph SlabPart
variable {m k n : ℕ} [NeZero m] {H : SimpleGraph (Fin n)}

/-- Restrict the physical matching on each cut to the edges of a single ordinary color. -/
def colorSchedule {V : Type*} [DecidableEq V] (C : SimpleGraph V)
    (E : Fin m → Finset (Sym2 V)) (h : Fin m) := graphOfEdges (E h) ⊓ C

/-- The selected edges in the Stage-1 schedule, with the omission of each color fixed. -/
def RainbowCuts (D : HamiltonDecomp H (k+1)) (skip : Fin k → Fin m)
    (E : Fin m → Finset (Sym2 (Fin n))) : Prop :=
  ∀ h, IsRainbowMatching D.cycles (participants skip h) (fun _ => 1) (workingCols n) (E h)

omit [NeZero m] in
theorem RainbowCuts.owner {D : HamiltonDecomp H (k+1)} {skip : Fin k → Fin m} {E}
    (rain : RainbowCuts D skip E) {h : Fin m} {x y : Fin n} (he : (graphOfEdges (E h)).Adj x y) :
    ∃ j : Fin (k+1), j.val ≠ 0 ∧ (D.cycles j).Adj x y := by
  obtain ⟨j,hj,hc⟩ := (rain h).2.2.1 _ he.2
  exact ⟨j,fun hz => zero_not_participating skip h (show (0 : Fin (k+1)) ∈ _ from
    (show j=0 from Fin.ext hz) ▸ hj),hc⟩

theorem rainbow_ordinary_hamilton (hm : 3 ≤ m) (D : HamiltonDecomp H (k+1))
    (skip : Fin k → Fin m) (E : Fin m → Finset (Sym2 (Fin n)))
    (rain : RainbowCuts D skip E) (sep : ∀ h, Disjoint (E h) (E (h+1))) (j : Fin k) :
    IsHamiltonCycleGraph (ordinary (D.cycles j.succ) (colorSchedule (D.cycles j.succ) E)) := by
  classical
  apply ordinary_hamilton hm _ (D.isCycle j.succ) _ (skip j)
  · ext x y
    change ((graphOfEdges (E (skip j))).Adj x y ∧ (D.cycles j.succ).Adj x y) ↔ False
    rw [iff_false]
    rintro ⟨h,hc⟩
    obtain ⟨i,hi,he⟩ := (rain (skip j)).2.2.1 _ h.2
    obtain rfl := SlabPart.cycle_owner D (show (D.cycles i).Adj x y from he) hc
    exact (succ_participates ..).mp hi rfl
  · intro h hn
    have hj := (succ_participates skip h j).mpr hn.symm
    obtain ⟨S,hs,card⟩ := (rain h).2.2.2 j.succ hj
    obtain ⟨e,rfl⟩ := Finset.card_eq_one.mp card
    have he := (hs e).mp (Finset.mem_singleton_self _)
    refine ⟨e,he.2,?_⟩
    ext x y
    change ((x ≠ y ∧ s(x,y) ∈ E h) ∧ (D.cycles j.succ).Adj x y) ↔
      x ≠ y ∧ s(x,y) ∈ ({e} : Finset _)
    rw [hs]
    tauto
  · intro h
    apply SimpleGraph.disjoint_left.mpr
    intro x y ha hb
    exact Finset.disjoint_left.mp (sep h) ha.1.2 hb.1.2

end Bermond.FixedOdd
