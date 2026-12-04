-- Copyright (C) Dave Goel 2026--now.
-- SPDX-License-Identifier: Apache-2.0
module

public import Bermond.Proofs.Sec3GreedyState

/-! # The exact physical free set and the two vertices removed by a draw -/

@[expose] public section

namespace Bermond.Greedy

variable {n s C_forb : ℕ} [NeZero n] {c₁ f_min κ : ℝ}
variable (st : Stage1Setup n s c₁ f_min κ C_forb)

def free (M : State n) : Finset (Fin n) := workingCols n \ matchingVerts (M.image (toW st))

noncomputable def draws (M : State n) : Finset (Sym2 (Fin n)) := (eligibleNextEdges st M).image (toW st)

theorem draws_card (M : State n) : (draws st M).card = (eligibleNextEdges st M).card :=
  Finset.card_image_of_injective _ (toW_injective st)

theorem mem_free_col {M : State n} (x : Fin (n-4)) : col st x ∈ free st M ↔ x ∉ matchingVerts M := by
  have hw : col st x ∈ workingCols n := Finset.mem_filter.mpr ⟨Finset.mem_univ _,(st.C_init x).property⟩
  rw [free,Finset.mem_sdiff,and_iff_right hw]
  apply not_congr
  constructor
  · intro hx
    obtain ⟨e,he,hx⟩ := Finset.mem_biUnion.mp hx
    obtain ⟨g,hg,rfl⟩ := Finset.mem_image.mp he
    obtain ⟨y,hy,eq⟩ := Sym2.mem_map.mp (Sym2.mem_toFinset.mp hx)
    obtain rfl := col_injective st eq
    exact Finset.mem_biUnion.mpr ⟨g,hg,Sym2.mem_toFinset.mpr hy⟩
  · intro hx
    obtain ⟨g,hg,hx⟩ := Finset.mem_biUnion.mp hx
    exact Finset.mem_biUnion.mpr ⟨toW st g,Finset.mem_image_of_mem _ hg,
      Sym2.mem_toFinset.mpr (Sym2.mem_map.mpr ⟨x,Sym2.mem_toFinset.mp hx,rfl⟩)⟩

theorem free_eq_image (M : State n) :
    free st M = (Finset.univ \ matchingVerts M).image (col st) := by
  ext y
  constructor
  · intro h
    have hw : 4 ≤ y.val := (Finset.mem_filter.mp (Finset.mem_sdiff.mp h).1).2
    let x := st.C_init.symm ⟨y,hw⟩
    have heq : col st x = y := congrArg Subtype.val (st.C_init.apply_symm_apply ⟨y,hw⟩)
    exact Finset.mem_image.mpr ⟨x,Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,
      (mem_free_col st x).mp (heq ▸ h)⟩,heq⟩
  · intro h
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp h
    exact (mem_free_col st x).mpr (Finset.mem_sdiff.mp hx).2

theorem matched_card {α : Type*} [DecidableEq α] (M : Finset (Sym2 α)) (h : IsMatching M) :
    (matchingVerts M).card = 2*M.card := by
  unfold matchingVerts
  rw [Finset.card_biUnion (by
    intro e he f hf hne
    exact Finset.disjoint_left.mpr fun x hx hy =>
      h.2 e he f hf hne x (Sym2.mem_toFinset.mp hx) (Sym2.mem_toFinset.mp hy))]
  calc
    _ = ∑ _e ∈ M, 2 := Finset.sum_congr rfl fun e he => Sym2.card_toFinset_of_not_isDiag e (h.1 e he)
    _ = _ := by simp [Nat.mul_comm]

theorem free_card {M : State n} (hM : IsMatching M) :
    (free st M).card + 2*M.card = n-4 := by
  rw [free_eq_image,Finset.card_image_of_injective _ (col_injective st),← matched_card M hM]
  simpa using Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (matchingVerts M))

theorem free_insert (M : State n) (e : Sym2 (Fin (n-4))) :
    free st (insert e M) = free st M \ (toW st e).toFinset := by
  ext x
  simp [free, matchingVerts, and_left_comm,and_comm]

theorem endpoints_free {M : State n} {e} (he : e ∈ eligibleNextEdges st M) :
    (toW st e).toFinset ⊆ free st M := by
  intro x hx
  obtain ⟨u,hu,rfl⟩ := Sym2.mem_map.mp (Sym2.mem_toFinset.mp hx)
  exact (mem_free_col st _).mpr (((eligible_iff st _ _).mp he).2.1 u hu)

theorem draws_simple {M : State n} {g} (hg : g ∈ draws st M) : ¬g.IsDiag := by
  obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hg
  exact fun hd => ((eligible_iff st M e).mp he).1 ((Sym2.isDiag_map (col_injective st)).mp hd)

theorem free_card_step {M : State n} {e} (he : e ∈ eligibleNextEdges st M) :
    (free st (insert e M)).card + 2 = (free st M).card := by
  rw [free_insert,← Sym2.card_toFinset_of_not_isDiag _ (draws_simple st (Finset.mem_image_of_mem _ he))]
  exact Finset.card_sdiff_add_card_eq_card (endpoints_free st he)

end Bermond.Greedy
