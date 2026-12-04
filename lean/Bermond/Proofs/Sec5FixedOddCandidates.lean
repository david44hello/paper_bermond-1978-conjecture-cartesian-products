-- Copyright (C) Dave Goel 2026--now.
-- SPDX-License-Identifier: Apache-2.0
module

public import Bermond.Proofs.Sec5FixedOddTour
public import Mathlib.Data.Fintype.Fin

/-! # Counting nonperimeter edges after a switch -/

@[expose] public section

namespace Bermond.FixedOdd

open SimpleGraph

/-- Every cap pair certified as consecutive on the current port order rules out
one possible perimeter edge for an ordinary color. The bound includes deletion
of all edges incident to the four excluded columns and the forbidden set. -/
theorem nonperimeter_candidates {n f : ℕ} [NeZero n] [NeZero (n-4)] (hn : 60+6*f ≤ n)
    (ord : Fin (n-4) ≃ Col n) {C : SimpleGraph (Fin n)} (hc : IsHamiltonCycleGraph C)
    (F A : Finset (Sym2 (Fin n))) (forb : forbCountInColor C F ≤ f)
    (caps : (n-5)/2 ≤ A.card)
    (hcap : ∀ e ∈ A, IsPerimeterEdge (fun i => (ord i).val) e ∧ e ∉ C.edgeSet) :
    ∃ S : Finset (Sym2 (Fin n)), (∀ e ∈ S, e ∈ C.edgeSet ∧ e ∉ F ∧
      (∀ x ∈ e, 4 ≤ x.val) ∧ ¬ IsPerimeterEdge (fun i => (ord i).val) e) ∧
      (n-5)/2 ≤ S.card+4+f ∧ n ≤ 3*S.card := by
  classical
  obtain ⟨φ⟩ : Nonempty (cycleGraph n ≃g C) := by
    have iso := hc.2
    change Nonempty (cycleGraph (Fintype.card (Fin n)) ≃g C) at iso
    rwa [Fintype.card_fin] at iso
  let edge (k : Fin n) := s(φ k,φ (k+1))
  let P := Finset.univ.image edge
  have ecard : P.card = n := by
    rw [Finset.card_image_of_injective _ (SlabPorts.edge_index_inj (by omega) _ φ.injective)]
    simp
  have inC {e : Sym2 (Fin n)} (he : e ∈ P) : e ∈ C.edgeSet := by
    obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp he
    exact φ.toHom.map_rel' (cycleGraph_adj'.mpr (Or.inr (by simp [Nat.mod_eq_of_lt (show 1<n by omega)])))
  let small := Finset.univ.filter fun x : Fin n => x.val < 4
  let X := small.image (fun x => edge (φ.symm x)) ∪ small.image (fun x => edge (φ.symm x - 1))
  have xcard : X.card ≤ 8 := by
    have hs : small.card = 4 := by simp [small,Fin.card_filter_val_lt,Nat.min_eq_right (show 4≤n by omega)]
    calc X.card ≤ (small.image (fun x => edge (φ.symm x))).card +
        (small.image (fun x => edge (φ.symm x-1))).card := Finset.card_union_le ..
      _ ≤ small.card+small.card := Nat.add_le_add Finset.card_image_le Finset.card_image_le
      _ = 8 := by rw [hs]
  have covered {e : Sym2 (Fin n)} (he : e ∈ P) {x : Fin n} (hx : x ∈ e) (bad : x.val < 4) :
      e ∈ X := by
    obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp he
    have hx' : x ∈ small := Finset.mem_filter.mpr ⟨Finset.mem_univ _,bad⟩
    rcases Sym2.mem_iff.mp hx with rfl | rfl
    · apply Finset.mem_union_left
      exact Finset.mem_image.mpr ⟨_,hx',by simp⟩
    · apply Finset.mem_union_right
      exact Finset.mem_image.mpr ⟨_,hx',by simp⟩
  let per := Finset.univ.image fun i : Fin (n-4) => s((ord i).val,(ord (i+1)).val)
  have pcard : per.card ≤ n-4 := by simpa [per] using
    (Finset.card_image_le (s := Finset.univ) (f := fun i : Fin (n-4) => s((ord i).val,(ord (i+1)).val)))
  have hin {e} (he : IsPerimeterEdge (fun i => (ord i).val) e) : e ∈ per := by
    obtain ⟨i,rfl⟩ := he
    exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
  have asub : A ⊆ per := fun e he => hin (hcap e he).1
  let B := F.filter fun e => e ∈ C.edgeSet
  have bcard : B.card ≤ f := forb
  let Z := X ∪ B ∪ (per \ A)
  refine ⟨P \ Z,?_,?_⟩
  · intro e he
    obtain ⟨hp,hz⟩ := Finset.mem_sdiff.mp he
    have col := inC hp
    refine ⟨col,fun hf => hz (Finset.mem_union_left _ (Finset.mem_union_right X
      (Finset.mem_filter.mpr ⟨hf,col⟩))),?_,?_⟩
    · intro x hxe
      by_contra! h
      exact hz (Finset.mem_union_left _ (Finset.mem_union_left _ (covered hp hxe h)))
    · intro hper
      exact hz (Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hin hper,fun ha => (hcap _ ha).2 col⟩))
  · have hsum := Finset.card_le_card_sdiff_add_card (s := P) (t := Z)
    have hz : Z.card ≤ X.card+B.card+(per\A).card :=
      (Finset.card_union_le ..).trans (Nat.add_le_add_right (Finset.card_union_le ..) _)
    rw [Finset.card_sdiff_of_subset asub] at hz
    have acard := Finset.card_le_card asub
    constructor <;> omega

end Bermond.FixedOdd
