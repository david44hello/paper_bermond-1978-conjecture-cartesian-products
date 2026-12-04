-- Copyright (C) Dave Goel 2026--now.
-- SPDX-License-Identifier: Apache-2.0
module

public import Bermond.Proofs.Sec5OrdinarySchedule
public import Bermond.Proofs.Sec2SlabPortsBlue

@[expose] public section

namespace Bermond.FixedOdd

open SimpleGraph SlabPart

variable {m n k : ℕ} [NeZero m] {H : SimpleGraph (Fin n)}
abbrev Axes {V : Type*} (axis : Fin m → SimpleGraph V → SimpleGraph (Fin m × V))
    (E : Fin m → SimpleGraph V) := ⨆ h, axis h (E h)

omit [NeZero m] in
private theorem side_edge (E : Fin m → Finset (Sym2 (Fin n))) (h : Fin m) (x y : Fin n) :
    ((blueSchedule E h).Adj x y ∨ (redSchedule E h).Adj x y) ↔ (graphOfEdges (E h)).Adj x y := by
  by_cases hb : Blue h <;> simp [blueSchedule,redSchedule,hb]

omit [NeZero m] in
private theorem axis_trade {D : HamiltonDecomp H (k+1)} {skip : Fin k → Fin m} {E}
    (rain : RainbowCuts D skip E) (p q : Fin m × Fin n)
    (axis : Fin m → SimpleGraph (Fin n) → SimpleGraph (Fin m × Fin n))
    (extract : ∀ {h G}, (axis h G).Adj p q → ∃ x y, G.Adj x y ∧
      ∀ K : SimpleGraph (Fin n), K.Adj x y → (axis h K).Adj p q) :
    ((Axes axis (blueSchedule E)).Adj p q ∨ (Axes axis (redSchedule E)).Adj p q) ↔
      ∃ j : Fin (k+1), j.val ≠ 0 ∧ (Axes axis (colorSchedule (D.cycles j) E)).Adj p q := by
  have forward (S : Fin m → SimpleGraph (Fin n))
      (sub : ∀ h, S h ≤ graphOfEdges (E h)) (ha : (Axes axis S).Adj p q) :
      ∃ j : Fin (k+1), j.val ≠ 0 ∧ (Axes axis (colorSchedule (D.cycles j) E)).Adj p q := by
    obtain ⟨h,hh⟩ := iSup_adj.mp ha
    obtain ⟨x,y,he,extend⟩ := extract hh
    have full := sub h he
    obtain ⟨j,hj,hjxy⟩ := rain.owner full
    exact (show ∃ j : Fin (k+1), j.val ≠ 0 ∧ (Axes axis (colorSchedule (D.cycles j) E)).Adj p q from
      ⟨j,hj,iSup_adj.mpr ⟨h,extend _ ⟨full,hjxy⟩⟩⟩)
  constructor
  · rintro (hb | hr)
    · exact forward _ (fun h _ _ he => (side_edge E h _ _).mp (.inl he)) hb
    · exact forward _ (fun h _ _ he => (side_edge E h _ _).mp (.inr he)) hr
  · rintro ⟨j,_,ha⟩
    obtain ⟨h,hh⟩ := iSup_adj.mp ha
    obtain ⟨x,y,he,extend⟩ := extract hh
    rcases (side_edge E h x y).mpr he.1 with hb | hr
    · exact .inl (iSup_adj.mpr ⟨h,extend _ hb⟩)
    · exact .inr (iSup_adj.mpr ⟨h,extend _ hr⟩)

def removals (D : HamiltonDecomp H (k+1)) (E : Fin m → Finset (Sym2 (Fin n))) :=
  Piece.graph (Axes verticalAt (blueSchedule E)) (Axes verticalAt (redSchedule E))
    (fun j => Axes horizontalAt (colorSchedule (D.cycles j) E))

def additions (D : HamiltonDecomp H (k+1)) (E : Fin m → Finset (Sym2 (Fin n))) :=
  Piece.graph (Axes horizontalAt (blueSchedule E)) (Axes horizontalAt (redSchedule E))
    (fun j => Axes verticalAt (colorSchedule (D.cycles j) E))

theorem cut_trade_coverage {D : HamiltonDecomp H (k+1)} {skip : Fin k → Fin m} {E}
    (rain : RainbowCuts D skip E) (p q : Fin m × Fin n) :
    (∃ i, (removals D E i).Adj p q) ↔ ∃ i, (additions D E i).Adj p q := by
  have hh := axis_trade rain p q horizontalAt (fun ha =>
    ⟨_,_,ha.2.2,fun K he => ⟨ha.1,ha.2.1,he⟩⟩)
  have vv := axis_trade rain p q verticalAt (fun ha => by
    obtain ⟨y,hy⟩ := ha.2.2.1
    exact ⟨_,_,hy,fun K he => ⟨ha.1,ha.2.1,⟨y,he⟩,ha.2.2.2⟩⟩)
  constructor
  · rintro ⟨i,hi⟩
    cases i with
    | blue => obtain ⟨j,hn,h⟩ := vv.mp (.inl hi); exact ⟨.ordinary j hn,h⟩
    | red => obtain ⟨j,hn,h⟩ := vv.mp (.inr hi); exact ⟨.ordinary j hn,h⟩
    | ordinary j hj =>
      rcases hh.mpr ⟨j,hj,hi⟩ with h | h
      · exact ⟨.blue,h⟩
      · exact ⟨.red,h⟩
  · rintro ⟨i,hi⟩
    cases i with
    | blue => obtain ⟨j,hn,h⟩ := hh.mp (.inl hi); exact ⟨.ordinary j hn,h⟩
    | red => obtain ⟨j,hn,h⟩ := hh.mp (.inr hi); exact ⟨.ordinary j hn,h⟩
    | ordinary j hj =>
      rcases vv.mpr ⟨j,hj,hi⟩ with h | h
      · exact ⟨.blue,h⟩
      · exact ⟨.red,h⟩

private theorem axes_apart {p q : Fin m × Fin n} {S T : Fin m → SimpleGraph (Fin n)}
    (a : (Axes horizontalAt S).Adj p q) (b : (Axes verticalAt T).Adj p q) : False := by
  obtain ⟨_,ha⟩ := iSup_adj.mp a
  obtain ⟨_,hb⟩ := iSup_adj.mp b
  exact hb.1 ha.1

private theorem sides_apart (E : Fin m → Finset (Sym2 (Fin n)))
    (sep : ∀ h, Disjoint (E h) (E (h+1))) {p q : Fin m × Fin n}
    (a : (Axes horizontalAt (blueSchedule E)).Adj p q)
    (b : (Axes horizontalAt (redSchedule E)).Adj p q) : False := by
  obtain ⟨i,hi⟩ := iSup_adj.mp a
  obtain ⟨j,hj⟩ := iSup_adj.mp b
  have bi : Blue i := by by_contra h; simpa [blueSchedule,h] using hi.2.2
  have rj : ¬Blue j := by intro h; simpa [redSchedule,h] using hj.2.2
  have ei := ((side_edge E i _ _).mp (.inl hi.2.2)).2
  have ej := ((side_edge E j _ _).mp (.inr hj.2.2)).2
  have diff : i ≠ j := fun e => rj (e ▸ bi)
  rcases hi.2.1 with he | he <;> rcases hj.2.1 with hf | hf
  · exact diff (he.symm.trans hf)
  · exact Finset.disjoint_left.mp (sep j) ej ((he.symm.trans hf) ▸ ei)
  · exact Finset.disjoint_left.mp (sep i) ei ((hf.symm.trans he) ▸ ej)
  · exact diff (add_right_cancel (he.symm.trans hf))

private theorem cut_row_edge {h : Fin m} {S : SimpleGraph (Fin n)} {p q : Fin m × Fin n}
    (a : (verticalAt h S).Adj p q) : s(h,h+1) = s(p.1,q.1) := by
  rcases a.2.2.2 with ⟨e,f⟩ | ⟨e,f⟩
  · exact Sym2.eq_iff.mpr (.inl ⟨e.symm,f.symm⟩)
  · exact Sym2.eq_iff.mpr (.inr ⟨e.symm,f.symm⟩)

theorem cut_trade_unique (hm : 3 ≤ m) {D : HamiltonDecomp H (k+1)} {skip : Fin k → Fin m} {E}
    (rain : RainbowCuts D skip E) (sep : ∀ h, Disjoint (E h) (E (h+1)))
    {p q : Fin m × Fin n} {i j : Piece (k+1)}
    (a : (additions D E i).Adj p q) (b : (additions D E j).Adj p q) : i=j := by
  cases i <;> cases j
  all_goals try first
    | rfl
    | exact (sides_apart E sep a b).elim
    | exact (sides_apart E sep b a).elim
    | exact (axes_apart a b).elim
    | exact (axes_apart b a).elim
  rename_i i hi j hj
  obtain ⟨h,ha⟩ := iSup_adj.mp a
  obtain ⟨l,hb⟩ := iSup_adj.mp b
  have eq : h=l := SlabPorts.edge_index_inj hm id Function.injective_id
    ((cut_row_edge ha).trans (cut_row_edge hb).symm)
  subst l
  obtain ⟨y,hy⟩ := ha.2.2.1
  obtain ⟨z,hz⟩ := hb.2.2.1
  obtain rfl : y=z := SlabColors.graphOfEdges_thin (rain h).1 hy.1 hz.1
  obtain rfl := cycle_owner D hy.2 hz.2
  rfl

end Bermond.FixedOdd
