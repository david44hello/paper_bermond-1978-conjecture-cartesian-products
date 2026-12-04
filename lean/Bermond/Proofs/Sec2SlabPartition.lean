-- Copyright (C) Dave Goel 2026--now.
-- SPDX-License-Identifier: Apache-2.0
module

public import Bermond.Proofs.Sec2SlabPartTrades

/-! # Explicit edge partition for the decoupled slab lift -/

@[expose] public section

namespace Bermond.SlabPart

open SimpleGraph

variable {m n s : ℕ} {hm : 3 ≤ m} {hn : 5 ≤ n} {H : SimpleGraph (Fin n)}

/-- The ordinary strip deletes the selected bounding-layer copies and takes the cut verticals. -/
theorem ordinary_eq_exchange (C E O A : SimpleGraph (Fin n)) :
    ordinaryGraph m C E O A =
      (floors m C \ horiz m (colorCut C E O A)) ⊔ vert m (colorCut C E O A) := by
  ext p q
  change ((p.1 = q.1 ∧ SlabColors.Horizontal m C (colorCut C E O A) p.1 p.2 q.2) ∨ _) ↔
    (((p.1 = q.1 ∧ C.Adj p.2 q.2) ∧ ¬ (p.1 = q.1 ∧ _)) ∨ _)
  refine or_congr ?_ Iff.rfl
  constructor
  · rintro ⟨hr,hc,hl,hu⟩
    refine ⟨⟨hr,hc⟩,?_⟩
    rintro ⟨_,h | ⟨hi,h⟩⟩
    · exact hl h
    · exact hu hi h
  · rintro ⟨⟨hr,hc⟩,hh⟩
    exact ⟨hr,hc,fun h => hh ⟨hr,.inl h⟩,fun hi h => hh ⟨hr,.inr ⟨hi,h⟩⟩⟩

def switchedFamily (W : BaseWiringWitness m n hm hn) (D : HamiltonDecomp H s)
    (E O A : SimpleGraph (Fin n)) : Piece s → SimpleGraph (Fin m × Fin n) :=
  Piece.graph (blueGraph m W.blue E) (redGraph m W.red O A)
    (fun j => ordinaryGraph m (D.cycles j) E O A)

theorem switchedPartition (W : BaseWiringWitness m n hm hn) (D : HamiltonDecomp H s)
    (hs : 0 < s) (hC : D.cycles ⟨0,hs⟩ = cycleGraph n)
    {E O A : SimpleGraph (Fin n)} (F : CutFacts m D.cycles E O A) :
    EdgePartition (cycleGraph m □ H) (switchedFamily W D E O A) := by
  let base := Piece.graph W.blue W.red (fun j => floors m (D.cycles j))
  let take := Piece.graph (vert m (blueCut E)) (vert m (redCut O A))
    (fun j => horiz m (colorCut (D.cycles j) E O A))
  let give := Piece.graph (horiz m (blueCut E)) (horiz m (redCut O A))
    (fun j => vert m (colorCut (D.cycles j) E O A))
  have eq : switchedFamily W D E O A = fun i => (base i \ take i) ⊔ give i := by
    funext i
    cases i with
    | blue => rfl
    | red => rfl
    | ordinary j _ => exact ordinary_eq_exchange _ _ _ _
  rw [eq]
  refine (initialPartition W D hs hC).exchange take give ?_ (trade_coverage F) (receiver_unique D F)
  obtain ⟨blue,red⟩ := vertical_sub_carriers W F
  intro i
  cases i with
  | blue => exact blue
  | red => exact red
  | ordinary j _ =>
    intro p q h
    rcases h with ⟨hl,hlow | ⟨_,hhigh⟩⟩
    · exact ⟨hl,hlow.2⟩
    · exact ⟨hl,hhigh.2⟩

/-- Partition instantiated with the printed rainbow and even-path-forest hypotheses.
Only the edge-disjointness field of the latter enters ownership of shared layers. -/
theorem rainbowPartition (W : BaseWiringWitness m n hm hn) (D : HamiltonDecomp H s)
    (hm_odd : Odd m) (hs : 0 < s) (hH₁ : D.cycles ⟨0,hs⟩ = cycleGraph n)
    {colors : Finset (Fin s)} {k : Fin s → ℕ} (hC : colors = Finset.univ.erase ⟨0,hs⟩)
    {Me Mo Ma : Finset (Sym2 (Fin (n-4)))}
    (he : IsRainbowMatching D.cycles colors k (workingCols n) (liftWorkingMatching Me))
    (ho : IsRainbowMatching D.cycles colors k (workingCols n) (liftWorkingMatching Mo))
    (heo : Disjoint Me Mo)
    (ha : 5 ≤ m → IsRainbowMatching D.cycles colors k (workingCols n) (liftWorkingMatching Ma) ∧
      IsEvenPathForest (liftWorkingMatching Ma) (liftWorkingMatching Mo)) :
    EdgePartition (cycleGraph m □ H) (switchedFamily W D (workingGraph Me) (workingGraph Mo)
      (workingGraph Ma)) :=
  switchedPartition W D hs hH₁ (cutFacts_of_rainbow hm_odd hs hC he ho heo
    (fun h => ⟨(ha h).1,(ha h).2.1⟩))

/-- Package the partition as the frozen decomposition after proving Hamiltonicity of its pieces. -/
def slabDecompOfCycles (W : BaseWiringWitness m n hm hn) (D : HamiltonDecomp H s)
    {E O A : SimpleGraph (Fin n)} (hs : 0 < s)
    (P : EdgePartition (cycleGraph m □ H) (switchedFamily W D E O A))
    (blue : IsHamiltonCycleGraph (blueGraph m W.blue E))
    (red : IsHamiltonCycleGraph (redGraph m W.red O A))
    (ordinary : ∀ j : Fin s, j.val ≠ 0 → IsHamiltonCycleGraph (ordinaryGraph m (D.cycles j) E O A)) :
    HamiltonDecomp (cycleGraph m □ H) (s+1) :=
  P.decomp hs (fun i => match i with
    | .blue => blue
    | .red => red
    | .ordinary j hj => ordinary j hj)

end Bermond.SlabPart
