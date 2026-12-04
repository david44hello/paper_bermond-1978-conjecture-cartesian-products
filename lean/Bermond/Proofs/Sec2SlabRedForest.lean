-- Copyright (C) Dave Goel 2026--now.
-- SPDX-License-Identifier: Apache-2.0
module

public import Bermond.Proofs.Sec2SlabPartDefs
public import Bermond.Proofs.Sec2SlabFree

/-! # Component-wise compression inside the physical switched red graph -/

@[expose] public section

namespace Bermond
namespace SlabRed

open SimpleGraph SlabPart

variable {m n : ℕ} {hm : 3 ≤ m} {hn : 5 ≤ n}
variable (B : BaseWiringWitness m n hm hn)
variable (A O : Finset (Sym2 (Fin n)))

/-- The switched red graph on the original product vertices, with the two
matchings given as edge sets. -/
abbrev physical := redGraph m B.red (graphOfEdges O) (graphOfEdges A)

private theorem cut_even {j : ℕ} (hj : 2 ≤ j) (he : j % 2 = 0) :
    redCut (graphOfEdges O) (graphOfEdges A) j = graphOfEdges O := by
  simp [redCut, Nat.not_lt.mpr hj, he]

private theorem cut_odd {j : ℕ} (hj : 2 ≤ j) (he : j % 2 ≠ 0) :
    redCut (graphOfEdges O) (graphOfEdges A) j = graphOfEdges A := by
  simp [redCut, Nat.not_lt.mpr hj, he]

/-- Both matching colors occur horizontally on every interior layer. -/
theorem interior_edge (l : Fin m) (lo : 2 ≤ l.val) (hi : l.val+1 < m)
    {x y : Fin n} (e : (graphOfEdges (A ∪ O)).Adj x y) :
    (physical B A O).Adj (l,x) (l,y) := by
  obtain ⟨hne,he⟩ := e
  apply Or.inr
  refine ⟨rfl, ?_⟩
  change (redCut (graphOfEdges O) (graphOfEdges A) l.val).Adj x y ∨
    (l.val+1 < m ∧ (redCut (graphOfEdges O) (graphOfEdges A) (l.val+1)).Adj x y)
  rcases Finset.mem_union.mp he with ha | ho
  · by_cases hp : l.val % 2 = 0
    · right; refine ⟨hi, ?_⟩
      rw [cut_odd A O (j := l.val+1) (by omega) (by omega)]
      exact ⟨hne,ha⟩
    · left; rw [cut_odd A O lo hp]; exact ⟨hne,ha⟩
  · by_cases hp : l.val % 2 = 0
    · left; rw [cut_even A O lo hp]; exact ⟨hne,ho⟩
    · right; refine ⟨hi, ?_⟩
      rw [cut_even A O (j := l.val+1) (by omega) (by omega)]
      exact ⟨hne,ho⟩

/-- The compressed matching edges occur on both physical caps, including at
height three. -/
theorem cap_edges (odd : Odd m) {x y : Fin n} (e : (graphOfEdges O).Adj x y) :
    (physical B A O).Adj (⟨1,by omega⟩,x) (⟨1,by omega⟩,y) ∧
    (physical B A O).Adj (⟨m-1,by omega⟩,x) (⟨m-1,by omega⟩,y) := by
  obtain ⟨u,hu⟩ := odd
  constructor
  · apply Or.inr
    refine ⟨rfl,Or.inr ⟨by dsimp; omega, ?_⟩⟩
    simpa [redCut] using e
  · apply Or.inr
    refine ⟨rfl,Or.inl ?_⟩
    change (redCut (graphOfEdges O) (graphOfEdges A) (m-1)).Adj x y
    rw [cut_even A O (j := m-1) (by omega) (by omega)]
    exact e

private theorem off_support {M : Finset (Sym2 (Fin n))} {x : Fin n}
    (free : ∀ e ∈ M, x ∉ e) : x ∉ (graphOfEdges M).support := by
  rintro ⟨y,hxy⟩
  exact free _ hxy.2 (Sym2.mem_mk_left x y)

/-- The original vertical edge persists at any column free of the active
matching on this cut. Cut indices here are the indices of their upper layers. -/
theorem vertical_edge {i : ℕ} (lo : 1 ≤ i) (hi : i+1 < m) (x : Fin n)
    (hx : 4 ≤ x.val)
    (free : x ∉ (redCut (graphOfEdges O) (graphOfEdges A) (i+1)).support) :
    (physical B A O).Adj (⟨i,by omega⟩,x) (⟨i+1,hi⟩,x) := by
  left
  refine ⟨B.red_interior ⟨i,by omega⟩ x lo hi hx, ?_⟩
  rintro ⟨_, ⟨_,hs⟩ | ⟨bad,_⟩⟩
  · exact free hs
  · change i+1+1 = i at bad
    omega

private theorem inside_row (l : Fin m) (lo : 2 ≤ l.val) (hi : l.val+1 < m)
    {x y : Fin n} (h : (graphOfEdges (A ∪ O)).Reachable x y) :
    (physical B A O).Reachable (l,x) (l,y) := by
  obtain ⟨p⟩ := h
  induction p with
  | nil => exact Reachable.refl _
  | cons adj _ ih => exact (interior_edge B A O l lo hi adj).reachable.trans ih

/-- Start at a bottom port `o` free of the odd matching. Within the component
move to `a` to climb the auxiliary cuts, returning to `o` on the next row. -/
theorem from_free_port (o a : Fin n) (ho : 4 ≤ o.val) (ha : 4 ≤ a.val)
    (fo : ∀ e ∈ O, o ∉ e) (fa : ∀ e ∈ A, a ∉ e)
    (oa : (graphOfEdges (A ∪ O)).Reachable o a)
    (i : ℕ) (lo : 2 ≤ i) (hi : i+1 < m) {x : Fin n}
    (ox : (graphOfEdges (A ∪ O)).Reachable o x) :
    (physical B A O).Reachable (⟨1,by omega⟩,o) (⟨i,by omega⟩,x) := by
  suffices h : (physical B A O).Reachable (⟨1,by omega⟩,o) (⟨i,by omega⟩,o) from
    h.trans (inside_row B A O ⟨i,by omega⟩ lo hi ox)
  induction i, lo using Nat.le_induction with
  | base =>
    apply (vertical_edge B A O (i := 1) (by decide) (by omega) o ho ?_).reachable
    exact off_support fo
  | succ i lo ih =>
    have prev := ih (by omega)
    by_cases hp : (i+1) % 2 = 0
    · apply prev.trans (vertical_edge B A O (i := i) (by omega) (by omega) o ho ?_).reachable
      rw [cut_even A O (by omega) hp]; exact off_support fo
    · have over := inside_row B A O ⟨i,by omega⟩ lo (by dsimp; omega) oa
      have climb := vertical_edge B A O (i := i) (by omega) (by omega) a ha (by
        rw [cut_odd A O (by omega) hp]; exact off_support fa)
      have back := inside_row B A O ⟨i+1,by omega⟩ (by dsimp; omega) hi oa.symm
      exact ((prev.trans over).trans climb.reachable).trans back

private theorem working_of_reachable
    (W : ∀ e ∈ A ∪ O, ∀ v ∈ e, 4 ≤ (v : Fin n).val)
    {x y : Fin n} (hx : 4 ≤ x.val) (xy : (graphOfEdges (A ∪ O)).Reachable x y) :
    4 ≤ y.val := by
  obtain ⟨p⟩ := xy
  induction p with
  | nil => exact hx
  | cons e _ ih => exact ih (W _ e.2 _ (Sym2.mem_mk_right ..))

/-- Compression inside the physical red graph for every even-path component.
Each working interior vertex attaches to a free bottom port of its own component,
and each free working port reaches its own top copy. -/
theorem forest_compression (hm5 : 5 ≤ m) (odd : Odd m)
    (W : ∀ e ∈ A ∪ O, ∀ v ∈ e, 4 ≤ (v : Fin n).val)
    (hf : IsEvenPathForest A O) :
    (∀ (l : Fin m) (x : Fin n), 2 ≤ l.val → l.val+1 < m → 4 ≤ x.val →
      ∃ o : Fin n, 4 ≤ o.val ∧ (∀ e ∈ O, o ∉ e) ∧
        (graphOfEdges (A ∪ O)).Reachable x o ∧
        (physical B A O).Reachable (l,x) (⟨1,by omega⟩,o)) ∧
    (∀ o : Fin n, 4 ≤ o.val → (∀ e ∈ O, o ∉ e) →
      (physical B A O).Reachable (⟨1,by omega⟩,o) (⟨m-1,by omega⟩,o)) := by
  let F := graphOfEdges (A ∪ O)
  constructor
  · intro l x lo hi hx
    obtain ⟨⟨a,ea,fa⟩,⟨o,eo,fo⟩⟩ := evenForest_free_sites hf (F.connectedComponentMk x)
    have xa := (ConnectedComponent.exact ea).symm
    have xo := (ConnectedComponent.exact eo).symm
    have ho := working_of_reachable A O W hx xo
    have ha := working_of_reachable A O W hx xa
    refine ⟨o,ho,fo,xo,?_⟩
    exact (from_free_port B A O o a ho ha fo fa (xo.symm.trans xa) l.val lo hi xo.symm).symm
  · intro o ho fo
    obtain ⟨⟨a,ea,fa⟩,_⟩ := evenForest_free_sites hf (F.connectedComponentMk o)
    have oa := (ConnectedComponent.exact ea).symm
    have ha := working_of_reachable A O W ho oa
    have body := from_free_port B A O o a ho ha fo fa oa (m-2) (by omega) (by omega)
      (Reachable.refl o)
    obtain ⟨k,hk⟩ := odd
    have last := vertical_edge B A O (i := m-2) (by omega) (by omega) o ho (by
      rw [cut_even A O (j := m-2+1) (by omega) (by omega)]; exact off_support fo)
    have et : m-2+1 = m-1 := by omega
    simpa only [et] using body.trans last.reachable

private theorem lifted_working (M : Finset (Sym2 (Fin (n-4)))) :
    ∀ e ∈ liftWorkingMatching M, ∀ v ∈ e, 4 ≤ (v : Fin n).val := by
  intro e he v hv
  obtain ⟨f,_,rfl⟩ := Finset.mem_image.mp he
  obtain ⟨i,_,rfl⟩ := Sym2.mem_map.mp hv
  dsimp [workingColEquiv]
  omega

private theorem lift_free (M : Finset (Sym2 (Fin (n-4)))) (i : Fin (n-4)) :
    (∀ e ∈ M, i ∉ e) ↔ (∀ e ∈ liftWorkingMatching M, workingColEquiv n i ∉ e) := by
  constructor
  · intro free e he hi
    obtain ⟨f,hf,rfl⟩ := Finset.mem_image.mp he
    obtain ⟨j,hj,eq⟩ := Sym2.mem_map.mp hi
    have ji : j = i := Fin.ext (Nat.add_right_cancel (congrArg Fin.val eq))
    exact free f hf (ji ▸ hj)
  · intro free e he hi
    exact free _ (Finset.mem_image_of_mem _ he) (Sym2.mem_map.mpr ⟨i,hi,rfl⟩)

/-- Port-indexed form for the lifted working matchings of the slab theorem.
The first conclusion gives port crossings and the second supplies interior coverage. -/
theorem working_forest_compression (MA MO : Finset (Sym2 (Fin (n-4))))
    (hm5 : 5 ≤ m) (odd : Odd m) (hf : IsEvenPathForest (liftWorkingMatching MA)
      (liftWorkingMatching MO)) :
    let G := physical B (liftWorkingMatching MA) (liftWorkingMatching MO)
    (∀ i : Fin (n-4), (∀ e ∈ MO, i ∉ e) →
      G.Reachable (⟨1,by omega⟩,workingColEquiv n i) (⟨m-1,by omega⟩,workingColEquiv n i)) ∧
    (∀ (l : Fin m) (i : Fin (n-4)), 2 ≤ l.val → l.val+1 < m →
      ∃ j : Fin (n-4), (∀ e ∈ MO, j ∉ e) ∧
        G.Reachable (l,workingColEquiv n i) (⟨1,by omega⟩,workingColEquiv n j)) := by
  have w (i : Fin (n-4)) : 4 ≤ (workingColEquiv n i).val := by dsimp [workingColEquiv]; omega
  obtain ⟨cover,cross⟩ := forest_compression B _ _ hm5 odd (by
    intro e he
    rcases Finset.mem_union.mp he with ha | ho
    · exact lifted_working MA e ha
    · exact lifted_working MO e ho) hf
  constructor
  · exact fun i free => cross _ (w i) ((lift_free MO i).mp free)
  · intro l i lo hi
    obtain ⟨o,ho,fo,_,reach⟩ := cover l _ lo hi (w i)
    let j : Fin (n-4) := ⟨o.val-4,by have := o.isLt; omega⟩
    have eq : workingColEquiv n j = o := Fin.ext (by dsimp [j,workingColEquiv]; omega)
    exact ⟨j,(lift_free MO j).mpr (eq ▸ fo),eq ▸ reach⟩

end SlabRed
end Bermond
