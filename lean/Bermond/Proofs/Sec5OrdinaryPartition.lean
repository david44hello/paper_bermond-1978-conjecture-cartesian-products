-- Copyright (C) Dave Goel 2026--now.
-- SPDX-License-Identifier: Apache-2.0
module

public import Bermond.Proofs.Sec5OrdinaryTrades
public import Bermond.Proofs.Sec5FixedOddGeometry

@[expose] public section

namespace Bermond.FixedOdd

open SimpleGraph SlabPart

variable {m n k : ℕ} [NeZero m] {hm : 3 ≤ m} {hn : 5 ≤ n} {H : SimpleGraph (Fin n)}

/-- The actual two switched base tours and all ordinary cyclically scheduled graphs. -/
def scheduledPieces (W : BaseWiringWitness m n hm hn) (D : HamiltonDecomp H (k+1))
    (E : Fin m → Finset (Sym2 (Fin n))) : Piece (k+1) → SimpleGraph (Fin m × Fin n) :=
  Piece.graph (carrier W.blue (blueSchedule E)) (carrier W.red (redSchedule E))
    (fun j => ordinary (D.cycles j) (colorSchedule (D.cycles j) E))

private theorem cut_sub (S : Fin m → SimpleGraph (Fin n)) (G : SimpleGraph (Fin m × Fin n))
    (owned : ∀ h x, x ∈ (S h).support → G.Adj (h,x) (h+1,x)) :
    Axes verticalAt S ≤ G := by
  rintro ⟨i,x⟩ ⟨j,y⟩ he
  obtain ⟨h,hh⟩ := iSup_adj.mp he
  change i ≠ j ∧ x=y ∧ x∈(S h).support ∧ ((i=h ∧ j=h+1) ∨ (j=h ∧ i=h+1)) at hh
  rcases hh with ⟨_,rfl,hs,⟨a,b⟩ | ⟨a,b⟩⟩
  · rw [a,b]
    exact owned h x hs
  · rw [a,b]
    exact (owned h x hs).symm

omit [NeZero m] in
private theorem floors_eq (C : SimpleGraph (Fin n)) : floors m C = (⊥ : SimpleGraph (Fin m)) □ C := by
  ext p q
  change (p.1=q.1 ∧ C.Adj p.2 q.2) ↔ _
  simp [boxProd_adj,and_comm]

/-- The exchanges on all cyclic cuts preserve the edge partition. Adjacent cuts
must select disjoint sets of edges; their endpoint sets may overlap. -/
theorem scheduled_partition (W : BaseWiringWitness m n hm hn) (D : HamiltonDecomp H (k+1))
    (ref : D.cycles 0 = cycleGraph n) (skip : Fin k → Fin m) (E : Fin m → Finset (Sym2 (Fin n)))
    (rain : RainbowCuts D skip E) (sep : ∀ h, Disjoint (E h) (E (h+1))) :
    EdgePartition (cycleGraph m □ H) (scheduledPieces W D E) := by
  let initial := Piece.graph W.blue W.red (fun j => floors m (D.cycles j))
  have eqv : scheduledPieces W D E = fun i => (initial i \ removals D E i) ⊔ additions D E i := by
    funext i
    cases i with
    | blue => rfl
    | red => rfl
    | ordinary j _ =>
      change (((⊥ : SimpleGraph (Fin m)) □ D.cycles j) \ _) ⊔ _ = (floors m (D.cycles j) \ _) ⊔ _
      rw [floors_eq]
      rfl
  rw [eqv]
  refine (initialPartition W D (by omega) ref).exchange (removals D E) (additions D E) ?_
    (cut_trade_coverage rain) (cut_trade_unique hm rain sep)
  have working (h : Fin m) {x : Fin n} (hs : x ∈ (graphOfEdges (E h)).support) : 4 ≤ x.val := by
    obtain ⟨y,he⟩ := hs
    exact (Finset.mem_filter.mp ((rain h).2.1 _ he.2 _ (Sym2.mem_mk_left ..))).2
  have original (h : Fin m) (x : Col n) : (owner W h).Adj (h,x.val) (h+1,x.val) := by
    have he := current_vertical W (fun _ => ∅) h rfl x
    rcases he with he | he
    · exact he.1
    · obtain ⟨_,hh⟩ := iSup_adj.mp he
      exact (row_ne_next h (by omega) hh.1).elim
  intro i
  cases i with
  | blue =>
    apply cut_sub
    intro h x hs
    by_cases hb : Blue h
    · have hw : x ∈ (graphOfEdges (E h)).support := by simpa [blueSchedule,hb] using hs
      simpa [owner,hb,initial,Piece.graph] using original h ⟨x,working h hw⟩
    · simp [blueSchedule,hb] at hs
  | red =>
    apply cut_sub
    intro h x hs
    by_cases hb : Blue h
    · simp [redSchedule,hb] at hs
    · have hw : x ∈ (graphOfEdges (E h)).support := by simpa [redSchedule,hb] using hs
      simpa [owner,hb,initial,Piece.graph] using original h ⟨x,working h hw⟩
  | ordinary j _ =>
    intro p q he
    obtain ⟨h,hh⟩ := iSup_adj.mp he
    exact ⟨hh.1,hh.2.2.2⟩

/-- Package the edge partition and its Hamilton cycles. -/
def scheduled_decomp (W : BaseWiringWitness m n hm hn) (D : HamiltonDecomp H (k+1))
    (ref : D.cycles 0 = cycleGraph n) (skip : Fin k → Fin m) (E : Fin m → Finset (Sym2 (Fin n)))
    (rain : RainbowCuts D skip E) (sep : ∀ h, Disjoint (E h) (E (h+1)))
    (blue : IsHamiltonCycleGraph (carrier W.blue (blueSchedule E)))
    (red : IsHamiltonCycleGraph (carrier W.red (redSchedule E))) :
    HamiltonDecomp (cycleGraph m □ H) (k+2) := by
  apply (scheduled_partition W D ref skip E rain sep).decomp (by omega)
  intro i
  cases i with
  | blue => exact blue
  | red => exact red
  | ordinary j hj =>
    revert hj
    refine Fin.cases (by simp) (fun j _ => ?_) j
    exact rainbow_ordinary_hamilton hm D skip E rain sep j

/-- Direct interface for the pairwise disjoint matchings returned by construct_schedule. -/
theorem decomposable_of_schedule (W : BaseWiringWitness m n hm hn) (D : HamiltonDecomp H (k+1))
    (ref : D.cycles 0 = cycleGraph n) (skip : Fin k → Fin m) (E : Fin m → Finset (Sym2 (Fin n)))
    (rain : ∀ h, IsRainbowMatching D.cycles (participants skip h) (fun _ => 1) (workingCols n) (E h))
    (apart : Pairwise fun i j => Disjoint (E i) (E j))
    (blue : IsHamiltonCycleGraph (carrier W.blue (blueSchedule E)))
    (red : IsHamiltonCycleGraph (carrier W.red (redSchedule E))) :
    IsHamiltonDecomposable (cycleGraph m □ H) (k+2) :=
  ⟨scheduled_decomp W D ref skip E rain (fun h => apart (row_ne_next h (by omega))) blue red⟩

end Bermond.FixedOdd
