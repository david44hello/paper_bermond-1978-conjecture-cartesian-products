-- Copyright (C) Dave Goel 2026--now.
-- SPDX-License-Identifier: Apache-2.0
module

public import Bermond.Proofs.Sec2SlabColorsTiles
public import Mathlib.Combinatorics.SimpleGraph.Matching
public import Mathlib.Combinatorics.SimpleGraph.Hamiltonian

/-! # Reconstruction from degree two and the neighbor slots of a switched strip -/

@[expose] public section

namespace Bermond
namespace SlabColors

open SimpleGraph

variable {V : Type*}

theorem cycle_degree {n : ℕ} (hn : 3 ≤ n) (i : Fin n) :
    ((cycleGraph n).neighborSet i).ncard = 2 := by
  obtain ⟨k,rfl⟩ : ∃ k, n = k+3 := ⟨n-3, by omega⟩
  simpa [← Set.toFinset_card, SimpleGraph.degree, SimpleGraph.neighborFinset] using
    cycleGraph_degree_three_le (v := i)

theorem cycle_neighbor_count [Fintype V] {C : SimpleGraph V} (hc : IsHamiltonCycleGraph C)
    (v : V) : (C.neighborSet v).ncard = 2 := by
  obtain ⟨hn,⟨e⟩⟩ := hc
  rw [← cycle_degree hn (e.symm v)]
  exact Set.ncard_congr' (e.symm.mapNeighborSet v)

theorem hamilton_of_preconnected_degree [Fintype V] {C : SimpleGraph V}
    (hn : 3 ≤ Fintype.card V) (hc : C.Preconnected)
    (hd : ∀ v, (C.neighborSet v).ncard = 2) : IsHamiltonCycleGraph C := by
  classical
  have hne : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  let v : V := Classical.choice hne
  have cycs : C.IsCycles := fun {x} _ => hd x
  obtain ⟨p,hp,hv⟩ := cycs.exists_cycle_toSubgraph_verts_eq_connectedComponentSupp
    (c := C.connectedComponentMk v) (v := v) rfl (Set.nonempty_of_ncard_ne_zero (by rw [hd]; decide))
  have ham := Walk.isHamiltonianCycle_iff_isCycle_and_forall_mem_support.mpr
    ⟨hp,fun w => p.mem_verts_toSubgraph.mp (hv ▸ ConnectedComponent.sound (hc w v))⟩
  obtain ⟨f⟩ := (cycleGraph_isContained_iff hn).mpr ⟨v,p,hp,ham.length_eq⟩
  let e := Equiv.ofBijective f (Fintype.bijective_iff_injective_and_card f |>.mpr
    ⟨f.injective, Fintype.card_fin _⟩)
  refine ⟨hn, ⟨{ toEquiv := e, map_rel_iff' := ?_ }⟩⟩
  intro x y
  change C.Adj (f x) (f y) ↔ _
  have subset : f '' ((cycleGraph _).neighborSet x) ⊆ C.neighborSet (f x) :=
    fun _ ⟨_,ha,eq⟩ => eq ▸ f.toHom.map_rel' ha
  have eq := Set.eq_of_subset_of_ncard_le subset (by
    rw [hd,Set.ncard_image_of_injective _ (show Function.Injective (⇑f) from f.injective),cycle_degree hn])
  refine ⟨fun h => ?_, f.toHom.map_rel'⟩
  obtain ⟨z,hz,he⟩ := eq.symm.subset h
  exact f.injective he ▸ hz

/-- Every vertical neighbor replaces exactly one of the two horizontal slots. -/
def Thin (G : SimpleGraph V) : Prop := ∀ ⦃x y z⦄, G.Adj x y → G.Adj x z → y = z

theorem graphOfEdges_thin [DecidableEq V] {M : Finset (Sym2 V)} (hm : IsMatching M) :
    Thin (graphOfEdges M) := by
  intro x y z hxy hxz
  by_cases he : s(x,y) = s(x,z)
  · rcases Sym2.eq_iff.mp he with ⟨_,h⟩ | ⟨h,k⟩
    · exact h
    · exact k.trans h
  · exact False.elim (hm.2 _ hxy.2 _ hxz.2 he x (by simp) (by simp))

private def Slot {m : ℕ} (C : SimpleGraph V) (cut : ℕ → SimpleGraph V)
    (i : Fin m) (x y : V) (p : Fin m × V) : Prop :=
  (Horizontal m C cut i x y ∧ p = (i,y)) ∨
  ((cut i).Adj x y ∧ p.1.val + 1 = i.val ∧ p.2 = x) ∨
  ((cut (i.val+1)).Adj x y ∧ i.val+1 = p.1.val ∧ p.2 = x)

theorem strip_neighbor_count {m : ℕ} (C : SimpleGraph V) (cut : ℕ → SimpleGraph V)
    (empty : cut 0 = ⊥) (sub : ∀ j < m, cut j ≤ C) (thin : ∀ j < m, Thin (cut j))
    (sep : ∀ i, i+1 < m → ∀ ⦃x y⦄, (cut i).Adj x y → ¬ (cut (i+1)).Adj x y)
    (i : Fin m) (x : V) :
    ((stripGraph m C cut).neighborSet (i,x)).ncard = (C.neighborSet x).ncard := by
  classical
  have total (y : V) (hy : C.Adj x y) : ∃ p, Slot C cut i x y p := by
    by_cases hl : (cut i).Adj x y
    · have hi : i.val ≠ 0 := fun h => by simp [h,empty] at hl
      exact ⟨(⟨i.val-1,by omega⟩,x), Or.inr (Or.inl ⟨hl,by dsimp; omega,rfl⟩)⟩
    by_cases hr : i.val+1 < m ∧ (cut (i.val+1)).Adj x y
    · exact ⟨(⟨i.val+1,hr.1⟩,x), Or.inr (Or.inr ⟨hr.2,rfl,rfl⟩)⟩
    · exact ⟨(i,y),Or.inl ⟨⟨hy,hl,fun hk ha => hr ⟨hk,ha⟩⟩,rfl⟩⟩
  have valid {y p} (h : Slot C cut i x y p) : (stripGraph m C cut).Adj (i,x) p := by
    rcases h with ⟨h,rfl⟩ | ⟨h,hi,hx⟩ | ⟨h,hi,hx⟩
    · exact Or.inl ⟨rfl,h⟩
    · exact Or.inr ⟨hx.symm,Or.inr ⟨hi,⟨_,h⟩⟩⟩
    · exact Or.inr ⟨hx.symm,Or.inl ⟨hi,hi ▸ (show x ∈ (cut (i.val+1)).support from ⟨_,h⟩)⟩⟩
  have unique_slot {y p q} (hp : Slot C cut i x y p) (hq : Slot C cut i x y q) : p = q := by
    obtain ⟨j,z⟩ := p
    obtain ⟨k,w⟩ := q
    have hs := @sep i.val
    simp only [Slot,Horizontal,Prod.mk.injEq] at hp hq
    grind [Fin.ext_iff]
  have unique_source {y z p} (hp : Slot C cut i x y p) (hq : Slot C cut i x z p) : y = z := by
    obtain ⟨j,w⟩ := p
    have hl := @thin i.val i.isLt x y z
    have hr (h : i.val+1 < m) := @thin (i.val+1) h x y z
    simp only [Slot,Horizontal,Prod.mk.injEq] at hp hq
    grind
  symm
  apply Set.ncard_congr (fun y hy => (total y hy).choose)
  · exact fun y hy => valid (total y hy).choose_spec
  · intro y z hy hz h
    exact unique_source (total y hy).choose_spec (h ▸ (total z hz).choose_spec)
  · rintro ⟨j,z⟩ h
    have witness : ∃ y, C.Adj x y ∧ Slot C cut i x y (j,z) := by
      rcases h with ⟨rfl,h⟩ | ⟨rfl,⟨h,⟨y,hy⟩⟩ | ⟨h,⟨y,hy⟩⟩⟩
      · exact ⟨_,h.1,Or.inl ⟨h,rfl⟩⟩
      · exact ⟨y,sub j j.isLt hy, Or.inr (Or.inr ⟨by rw [h]; exact hy,h,rfl⟩)⟩
      · exact ⟨y,sub i i.isLt hy, Or.inr (Or.inl ⟨hy,h,rfl⟩)⟩
    obtain ⟨y,hy,hp⟩ := witness
    exact ⟨y,hy,unique_slot (total y hy).choose_spec hp⟩

end SlabColors
end Bermond

