-- Copyright (C) Dave Goel 2026--now.
-- SPDX-License-Identifier: Apache-2.0
module

public import Bermond.Proofs.Sec5FixedOddStage
public import Bermond.Proofs.Sec5FixedOddQuotas
public import Bermond.Proofs.Sec5FixedOddCap
public import Bermond.Proofs.Sec5FixedOddCandidates
public import Bermond.Proofs.Sec5FixedOddDegree

/-! # A single Stage-1 switch on an actual carrier tour -/

@[expose] public section

namespace Bermond.FixedOdd

open SimpleGraph

variable {m n : ℕ} [NeZero m]

/-- The unswitched cap certifies many distinct reference-color pairs whose two
working ports belong to one gap. Either end of either port may be used. -/
def CapPairs (B : SimpleGraph (Fin m × Fin n)) (h : Fin m) (ref : SimpleGraph (Fin n)) : Prop :=
  ∃ A : Finset (Sym2 (Fin n)), (n-5)/2 ≤ A.card ∧
    ∀ e ∈ A, ∃ x y : Col n, e = s(x.val,y.val) ∧ ref.Adj x.val y.val ∧
      ∃ b c : Bool, (gaps B h).Reachable
        (if b then low h x else high h x) (if c then low h y else high h y)

private theorem match_preimage {X Y : Type*} [DecidableEq X] [DecidableEq Y]
    (f : X → Y) (inj : Function.Injective f) (M : Finset (Sym2 X))
    (hm : IsMatching (M.image (Sym2.map f))) : IsMatching M := by
  have mem {e} (he : e ∈ M) := Finset.mem_image_of_mem (Sym2.map f) he
  refine ⟨fun e he hd => hm.1 _ (mem he) ((Sym2.isDiag_map inj).mpr hd),?_⟩
  intro e he g hg hn v hv hw
  exact hm.2 _ (mem he) _ (mem hg) (fun eq => hn (Sym2.map.injective inj eq)) _
    (Sym2.mem_map.mpr ⟨v,hv,rfl⟩) (Sym2.mem_map.mpr ⟨v,hw,rfl⟩)

/-- One uniform threshold gives both a rainbow matching in physical columns
and an updated Hamilton carrier. `F` contains the previously inserted edges. -/
theorem single_cut (stage : Stage1Input) (m : ℕ) (hm : 3 ≤ m) [NeZero m] :
    ∃ s₀ : ℕ, ∀ {n s : ℕ} [NeZero n] (_hs : s₀ ≤ s) (hs2 : 2 ≤ s)
    (_lo : 2*s+1 ≤ n) (_hi : n ≤ 6*s) (_large : 60+6*m ≤ n)
    (H : SimpleGraph (Fin n)) (D : HamiltonDecomp H s) (h : Fin m)
    (B : SimpleGraph (Fin m × Fin n)) (J : Finset (Fin s)) (F : Finset (Sym2 (Fin n))),
    let ref := D.cycles ⟨0,by omega⟩
    ⟨0,by omega⟩ ∉ J → Even J.card → n ≤ 12*J.card → n ≤ 2*m*(n-2*J.card) →
    (∀ j ∈ J, forbCountInColor (D.cycles j) F ≤ m) → maxDegOfEdges F m →
    IsHamiltonCycleGraph B → (∀ x : Col n, B.Adj (low h x) (high h x)) →
    CapPairs B h ref →
    (∀ i : Fin m, ∀ x y, B.Adj (i,x) (i,y) → ref.Adj x y ∨ s(x,y) ∈ F) →
    ∃ E : Finset (Sym2 (Fin n)), IsRainbowMatching D.cycles J (fun _ => 1) (workingCols n) E ∧
      Disjoint E F ∧ IsHamiltonCycleGraph ((B \ verticalAt h (graphOfEdges E)) ⊔ horizontalAt h (graphOfEdges E)) := by
  classical
  obtain ⟨s₀,run⟩ := uniform_cut_matching stage m hm
  refine ⟨s₀,?_⟩
  intro n s _ hs hs2 lo hi large H D h B J F
  dsimp only
  intro hz parity quota slack colors forbidden old vert caps horiz
  let : NeZero (n-4) := ⟨by omega⟩
  let : NeZero (m*n) := ⟨Nat.ne_of_gt (Nat.mul_pos (by omega) (by omega))⟩
  obtain ⟨T⟩ := cutTour_exists hm (by omega) old vert
  obtain ⟨A,hcard,hA⟩ := caps
  have sep {j : Fin s} (hj : j ∈ J) : Disjoint (D.cycles ⟨0,by omega⟩) (D.cycles j) :=
    D.pairwiseDisjoint (fun he => hz (he ▸ hj))
  have cand j (hj : j ∈ J) := nonperimeter_candidates large T.col (D.isCycle j) F A (colors j hj)
    hcard (by
      intro e he
      obtain ⟨x,y,rfl,href,b,c,pc⟩ := hA e he
      refine ⟨T.perimeter_of_cap hm (by omega) old vert x y
        (fun eq => href.ne (congrArg Subtype.val eq)) b c ?_,SimpleGraph.disjoint_left.mp (sep hj) _ _ href⟩
      simpa [CutTour.endAt,SlabPorts.side] using pc)
  obtain ⟨M,hr,hforb,hd⟩ := run hs hs2 lo hi (by omega) H D T.col T.dir J F hz parity quota slack
    colors forbidden (by
      intro j hj
      obtain ⟨S,hS,_,size⟩ := cand j hj
      exact ⟨S,hS,size⟩)
  let E := T.phys M
  have mr : IsMatching E := hr.1
  have mM : IsMatching M := match_preimage _ (Subtype.val_injective.comp T.col.injective) M mr
  refine ⟨E,hr,Finset.disjoint_left.mpr hforb,?_⟩
  apply single_trade_cycle (by omega) B h (graphOfEdges E) old (SlabColors.graphOfEdges_thin mr)
  · rintro ⟨i,x⟩ ⟨j,y⟩ ⟨_,rfl,⟨z,he⟩,rows⟩
    have hw := hr.2.1 _ he.2 x (Sym2.mem_mk_left ..)
    have hx : 4 ≤ x.val := (Finset.mem_filter.mp hw).2
    change (i=h ∧ j=h+1) ∨ (j=h ∧ i=h+1) at rows
    change B.Adj (i,x) (j,x)
    rcases rows with ⟨ih,jh⟩ | ⟨jh,ih⟩ <;> rw [ih,jh]
    · exact vert ⟨x,hx⟩
    · exact (vert ⟨x,hx⟩).symm
  · apply SimpleGraph.disjoint_left.mpr
    rintro ⟨i,x⟩ ⟨j,y⟩ ⟨rfl,_,he⟩ hb
    rcases horiz i x y hb with hbase | hf
    · obtain ⟨j,hj,hc⟩ := hr.2.2.1 _ he.2
      exact SimpleGraph.disjoint_left.mp (sep hj) _ _ hbase hc
    · exact hforb _ he.2 hf
  · exact T.traded_preconnected hm (by omega) M mM hd

end Bermond.FixedOdd
