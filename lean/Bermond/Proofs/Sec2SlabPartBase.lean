-- Copyright (C) Dave Goel 2026--now.
-- SPDX-License-Identifier: Apache-2.0
module

public import Bermond.Proofs.Sec2SlabPartExchange
public import Bermond.Proofs.Sec2SlabPartSchedule

/-! # Ownership before the switches, including the vertical carrier edges -/

@[expose] public section

namespace Bermond.SlabPart

open SimpleGraph

variable {m n s : ℕ} {hm : 3 ≤ m} {hn : 5 ≤ n} {H : SimpleGraph (Fin n)}

def floors {V : Type*} (m : ℕ) (C : SimpleGraph V) : SimpleGraph (Fin m × V) where
  Adj p q := p.1 = q.1 ∧ C.Adj p.2 q.2
  symm := ⟨fun _ _ h => ⟨h.1.symm,h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.2.ne rfl⟩

theorem cycle_owner (D : HamiltonDecomp H s) {x y i j}
    (hi : (D.cycles i).Adj x y) (hj : (D.cycles j).Adj x y) : i = j := by
  by_contra h
  exact SimpleGraph.disjoint_left.mp (D.pairwiseDisjoint h) x y hi hj

theorem initialPartition (W : BaseWiringWitness m n hm hn) (D : HamiltonDecomp H s)
    (hs : 0 < s) (hC : D.cycles ⟨0,hs⟩ = cycleGraph n) :
    EdgePartition (cycleGraph m □ H) (Piece.graph W.blue W.red (fun j => floors m (D.cycles j))) := by
  have base (p q : Fin m × Fin n) :
      W.blue.Adj p q ∨ W.red.Adj p q ↔
      ((cycleGraph m).Adj p.1 q.1 ∧ p.2 = q.2) ∨
      ((D.cycles ⟨0,hs⟩).Adj p.2 q.2 ∧ p.1 = q.1) := by
    change (W.blue ⊔ W.red).Adj p q ↔ _
    rw [W.sup_eq,hC,boxProd_adj]
  have colors (x y : Fin n) : H.Adj x y ↔ ∃ j, (D.cycles j).Adj x y := by
    conv_lhs => rw [← D.iSup_eq]
    exact SimpleGraph.iSup_adj
  have apart {p q : Fin m × Fin n} {j : Fin s} (hj : j.val ≠ 0)
      (hb : W.blue.Adj p q ∨ W.red.Adj p q) (ho : (floors m (D.cycles j)).Adj p q) : False := by
    rcases (base p q).mp hb with hv | hh
    · exact hv.1.ne ho.1
    · exact hj (congrArg Fin.val (cycle_owner D ho.2 hh.1))
  constructor
  · intro p q
    rw [boxProd_adj]
    constructor
    · rintro (hv | ⟨hh,hl⟩)
      · rcases (base p q).mpr (.inl hv) with h | h
        · exact ⟨.blue,h⟩
        · exact ⟨.red,h⟩
      · obtain ⟨j,hj⟩ := (colors _ _).mp hh
        by_cases hz : j.val = 0
        · obtain rfl : j = ⟨0,hs⟩ := Fin.ext hz
          rcases (base p q).mpr (.inr ⟨hj,hl⟩) with h | h
          · exact ⟨.blue,h⟩
          · exact ⟨.red,h⟩
        · exact ⟨.ordinary j hz,hl,hj⟩
    · have inc (h : W.blue.Adj p q ∨ W.red.Adj p q) := (base p q).mp h
      rintro ⟨k,h⟩
      cases k with
      | blue =>
        rcases inc (.inl h) with hv | ⟨hc,hl⟩
        · exact .inl hv
        · exact .inr ⟨(colors _ _).mpr ⟨_,hc⟩,hl⟩
      | red =>
        rcases inc (.inr h) with hv | ⟨hc,hl⟩
        · exact .inl hv
        · exact .inr ⟨(colors _ _).mpr ⟨_,hc⟩,hl⟩
      | ordinary j _ => exact .inr ⟨(colors _ _).mpr ⟨j,h.2⟩,h.1⟩
  · intro p q i j hi hj
    cases i <;> cases j
    all_goals first
      | rfl
      | exact (SimpleGraph.disjoint_left.mp W.disjoint p q hi hj).elim
      | exact (SimpleGraph.disjoint_left.mp W.disjoint p q hj hi).elim
      | exact (apart (by assumption) (.inl hi) hj).elim
      | exact (apart (by assumption) (.inr hi) hj).elim
      | exact (apart (by assumption) (.inl hj) hi).elim
      | exact (apart (by assumption) (.inr hj) hi).elim
      | congr 1; exact cycle_owner D hi.2 hj.2

theorem vertical_sub_carriers (W : BaseWiringWitness m n hm hn)
    {C : Fin s → SimpleGraph (Fin n)} {E O A : SimpleGraph (Fin n)}
    (F : CutFacts m C E O A) :
    vert m (blueCut E) ≤ W.blue ∧ vert m (redCut O A) ≤ W.red := by
  have blue (i j : Fin m) (x : Fin n) (hij : i.val+1 = j.val)
      (hx : x ∈ (blueCut E j).support) : W.blue.Adj (i,x) (j,x) := by
    obtain ⟨y,hy⟩ := hx
    have hw := F.working j.isLt (Or.inl hy)
    have hj : j.val = 1 := by
      by_contra h
      simp [blueCut,h] at hy
    have hi : i = ⟨0,by omega⟩ := Fin.ext (by dsimp; omega)
    have hj' : j = ⟨1,by omega⟩ := Fin.ext hj
    rw [hi,hj']
    exact W.blue_cut01 x hw
  have red (i j : Fin m) (x : Fin n) (hij : i.val+1 = j.val)
      (hx : x ∈ (redCut O A j).support) : W.red.Adj (i,x) (j,x) := by
    obtain ⟨y,hy⟩ := hx
    have hw := F.working j.isLt (Or.inr hy)
    have hj : 2 ≤ j.val := by
      by_contra! h
      simp [redCut,h] at hy
    have eq : j = ⟨i.val+1,by omega⟩ := Fin.ext hij.symm
    rw [eq]
    exact W.red_interior i x (by omega) (by omega) hw
  constructor
  all_goals
    rintro ⟨i,x⟩ ⟨j,y⟩ ⟨rfl,⟨hij,hx⟩ | ⟨hji,hx⟩⟩
    first | exact blue i j x hij hx | exact red i j x hij hx
    first | exact (blue j i x hji hx).symm | exact (red j i x hji hx).symm

/-- Every transferred horizontal edge belongs to a non-reference color, even
when a vertex meets switches at both neighboring cuts. -/
theorem horizontal_disjoint_from_carriers (W : BaseWiringWitness m n hm hn)
    (D : HamiltonDecomp H s) (hs : 0 < s) (hC : D.cycles ⟨0,hs⟩ = cycleGraph n)
    {E O A : SimpleGraph (Fin n)} (F : CutFacts m D.cycles E O A) :
    Disjoint (horiz m (blueCut E) ⊔ horiz m (redCut O A)) (W.blue ⊔ W.red) := by
  rw [W.sup_eq]
  apply SimpleGraph.disjoint_left.mpr
  intro p q hp hbase
  have excluded {cut : ℕ → SimpleGraph (Fin n)}
      (sub : ∀ i, cut i ≤ cutGraph E O A i) (h : (horiz m cut).Adj p q) : False := by
    rcases boxProd_adj.mp hbase with v | ⟨hc,_⟩
    · exact v.1.ne h.1
    · rw [← hC] at hc
      have diff {i : ℕ} (hi : i < m) (hh : (cut i).Adj p.2 q.2) : False := by
        obtain ⟨j,hj,hedge⟩ := F.colored hi (sub i hh)
        exact hj (congrArg Fin.val (cycle_owner D hedge hc))
      rcases h.2 with h | ⟨hi,h⟩
      · exact diff p.1.isLt h
      · exact diff hi h
  rcases hp with hb | hr
  · exact excluded (fun _ => le_sup_left) hb
  · exact excluded (fun _ => le_sup_right) hr

end Bermond.SlabPart
