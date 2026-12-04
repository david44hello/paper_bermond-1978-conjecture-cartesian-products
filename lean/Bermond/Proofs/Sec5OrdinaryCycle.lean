-- Copyright (C) Dave Goel 2026--now.
-- SPDX-License-Identifier: Apache-2.0
module

public import Bermond.Proofs.Sec5OrdinaryRotate
public import Bermond.Proofs.Sec2SlabColorsGaps

@[expose] public section

namespace Bermond.FixedOdd

open SimpleGraph SlabColors
open scoped Fin.CommRing

variable {V : Type*} [Fintype V] [DecidableEq V]

def SingleIn (C E : SimpleGraph V) : Prop := ∃ e ∈ C.edgeSet, E = graphOfEdges {e}

omit [Fintype V] in
private theorem single_facts {C E : SimpleGraph V} (h : SingleIn C E) :
    E ≤ C ∧ Thin E ∧ E.support.Nonempty := by
  obtain ⟨⟨a,b⟩,ha,rfl⟩ := h
  have hab : C.Adj a b := ha
  refine ⟨?_,?_,a,b,hab.ne,Finset.mem_singleton_self _⟩
  · intro x y hxy
    have he := Finset.mem_singleton.mp hxy.2
    exact (show s(x,y) ∈ C.edgeSet from he ▸ ha)
  · apply graphOfEdges_thin
    constructor
    · intro e he
      obtain rfl := Finset.mem_singleton.mp he
      exact fun hd => hab.ne (Sym2.mk_isDiag_iff.mp hd)
    · intro e he f hf hn
      exact False.elim (hn ((Finset.mem_singleton.mp he).trans (Finset.mem_singleton.mp hf).symm))

/-- After cutting one edge of a Hamilton cycle the remaining path spans the row. -/
private theorem one_gap {C E : SimpleGraph V} (hc : IsHamiltonCycleGraph C) (sel : SingleIn C E)
    {T : Type*} (f : V → T) (hor : ∀ x y, C.Adj x y → ¬E.Adj x y → f x = f y) (x y : V) :
    f x = f y := by
  obtain ⟨⟨a,b⟩,ha,rfl⟩ := sel
  have hab : C.Adj a b := ha
  have cycs : C.IsCycles := fun {v} _ => cycle_neighbor_count hc v
  have nb : ¬C.IsBridge s(a,b) := fun h => (isBridge_iff.mp h) (cycs.reachable_deleteEdges hab)
  obtain ⟨w⟩ := ((cycle_preconnected hc) x y).reachable_deleteEdges_of_not_isBridge nb
  induction w with
  | nil => rfl
  | cons h _ ih =>
    obtain ⟨he,hn⟩ := deleteEdges_adj.mp h
    exact (hor _ _ he (fun hg => hn (by simpa using hg.2))).trans ih

/-- Splice one row at a time. A deleted edge of the preceding row is replaced
by the two verticals and the spanning path in the newly adjoined row. -/
private theorem splice_labels {C : SimpleGraph V} (hc : IsHamiltonCycleGraph C)
    (cut : ℕ → SimpleGraph V) (empty : cut 0 = ⊥) (r : ℕ)
    (single : ∀ i, 0 < i → i ≤ r → SingleIn C (cut i))
    {T : Type*} (f : ℕ → V → T) (root : V)
    (hor : ∀ i < r+1, ∀ x y, Horizontal (r+1) C cut i x y → f i x = f i y)
    (vert : ∀ i, i+1 < r+1 → ∀ x ∈ (cut (i+1)).support, f i x = f (i+1) x) :
    ∀ i < r+1, ∀ x, f i x = f 0 root := by
  induction r with
  | zero =>
    intro i hi x
    obtain rfl : i=0 := by omega
    obtain ⟨w⟩ := cycle_preconnected hc x root
    induction w with
    | nil => rfl
    | cons h _ ih => exact (hor 0 (by decide) _ _ ⟨h,by simp [empty],by omega⟩).trans ih
  | succ r ih =>
    have sel := single (r+1) (by omega) (by omega)
    have lastEq := one_gap hc sel (f (r+1)) (fun x y hx he =>
      hor (r+1) (by omega) x y ⟨hx,he,by omega⟩)
    have old := ih (fun i hi hr => single i hi (by omega)) (by
      intro i hi x y h
      by_cases htop : i = r
      · subst i
        by_cases he : (cut (r+1)).Adj x y
        · exact (vert r (by omega) x ⟨y,he⟩).trans
            ((lastEq x y).trans (vert r (by omega) y ⟨x,he.symm⟩).symm)
        · exact hor r (by omega) x y ⟨h.1,h.2.1,fun _ => he⟩
      · exact hor i (by omega) x y ⟨h.1,h.2.1,fun _ => h.2.2 (by omega)⟩)
      (fun i hi => vert i (by omega))
    intro i hi x
    by_cases bound : i < r+1
    · exact old i bound x
    · obtain rfl : i = r+1 := by omega
      obtain ⟨y,hy⟩ := (single_facts sel).2.2
      exact (lastEq x y).trans ((vert r (by omega) y hy).symm.trans (old r (by omega) y))

private theorem splice_connected {C : SimpleGraph V} (hc : IsHamiltonCycleGraph C)
    (cut : ℕ → SimpleGraph V) (empty : cut 0 = ⊥) (r : ℕ)
    (single : ∀ i, 0 < i → i ≤ r → SingleIn C (cut i)) :
    (stripGraph (r+1) C cut).Preconnected := by
  let G := stripGraph (r+1) C cut
  let row (i : ℕ) : Fin (r+1) := if h : i < r+1 then ⟨i,h⟩ else 0
  have val {i : ℕ} (h : i < r+1) : (row i).val = i := by simp only [row,dite_eq_left h]
  intro p q
  let f := fun i x => G.connectedComponentMk (row i,x)
  have eqv := splice_labels hc cut empty r single f p.2 (by
    intro i hi x y ha
    apply ConnectedComponent.connectedComponentMk_eq_of_adj
    exact Or.inl ⟨rfl, by simpa only [val hi] using ha⟩) (by
    intro i hi x hx
    apply ConnectedComponent.connectedComponentMk_eq_of_adj
    exact Or.inr ⟨rfl,Or.inl ⟨by rw [val (by omega),val hi],by simpa only [val hi] using hx⟩⟩)
  have he := (eqv _ p.1.isLt p.2).trans (eqv _ q.1.isLt q.2).symm
  apply ConnectedComponent.exact
  simpa only [f,show row p.1.val=p.1 from Fin.ext (val p.1.isLt),
    show row q.1.val=q.1 from Fin.ext (val q.1.isLt),Prod.eta] using he

/-- With one omitted cut and one ordinary edge on every other cut, the cyclic
schedule gives a Hamilton cycle. Consecutive selections may share a vertex. -/
theorem ordinary_hamilton {m : ℕ} [NeZero m] (hm : 3 ≤ m) (C : SimpleGraph V)
    (hc : IsHamiltonCycleGraph C) (E : Fin m → SimpleGraph V) (miss : Fin m)
    (empty : E miss = ⊥) (one : ∀ h ≠ miss, SingleIn C (E h))
    (sep : ∀ h, Disjoint (E h) (E (h+1))) : IsHamiltonCycleGraph (ordinary C E) := by
  let cut := cutsAfter E miss
  have h0 : cut 0 = ⊥ := by simpa [cut,cutsAfter] using empty
  have selected {i : ℕ} (hi : 0 < i) (him : i < m) : SingleIn C (cut i) := by
    apply one
    intro h
    have hz : (i : Fin m) = 0 := add_left_cancel (a := miss) (by simpa using h)
    have hv := congrArg Fin.val hz
    simp [Fin.val_natCast,Nat.mod_eq_of_lt him] at hv
    omega
  have sf (i : ℕ) (hi : i < m) : cut i ≤ C ∧ Thin (cut i) := by
    by_cases hz : i=0
    · subst i
      rw [h0]
      exact ⟨bot_le,fun {_ _ _} h => False.elim h⟩
    · exact ⟨(single_facts (selected (by omega) hi)).1,(single_facts (selected (by omega) hi)).2.1⟩
  have hs : IsHamiltonCycleGraph (stripGraph m C cut) := by
    apply hamilton_of_preconnected_degree
    · rw [Fintype.card_prod,Fintype.card_fin]
      exact hc.1.trans (Nat.le_mul_of_pos_left _ (by omega))
    · obtain ⟨r,hr⟩ : ∃ r, m = r+1 := ⟨m-1,by omega⟩
      have eq : ∀ i : ℕ, 0 < i → i ≤ r → SingleIn C (cut i) := fun _ hi hr' => selected hi (by omega)
      rw [hr]
      exact splice_connected hc cut h0 r eq
    · rintro ⟨i,x⟩
      refine (strip_neighbor_count C cut h0 (fun i hi => (sf i hi).1)
        (fun i hi => (sf i hi).2) ?_ i x).trans (cycle_neighbor_count hc x)
      intro k hk a b h₁ h₂
      apply SimpleGraph.disjoint_left.mp (sep (miss+(k:Fin m))) a b h₁
      simpa [cut,cutsAfter, Nat.cast_add, add_assoc] using h₂
  exact ⟨hs.1,hs.2.map (fun e => e.trans (ordinaryStripIso (by omega) C E miss empty))⟩

end Bermond.FixedOdd
