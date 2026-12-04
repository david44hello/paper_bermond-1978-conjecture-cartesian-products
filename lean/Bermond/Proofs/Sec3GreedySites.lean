-- Copyright (C) Dave Goel 2026--now.
-- SPDX-License-Identifier: Apache-2.0
module

public import Bermond.Proofs.Sec3GreedyCycle
public import Bermond.Proofs.Sec3GreedyFamilies

/-! # Vertex exposure probabilities from active degrees -/

@[expose] public section

namespace Bermond.Greedy

variable {n s C_forb : ℕ} [NeZero n] {c₁ f_min κ : ℝ}
variable (st : Stage1Setup n s c₁ f_min κ C_forb)

open Classical in
noncomputable def neighbors (C : SimpleGraph (Fin n)) (z : Fin n) (F : Finset (Fin n)) :=
  F.filter (fun y => C.Adj z y)

omit [NeZero n] in
theorem neighbor_count (C : SimpleGraph (Fin n)) (z : Fin n) (F : Finset (Fin n)) :
    (neighbors C z F).card = degInto C z F := by
  classical
  unfold neighbors degInto
  congr 1

theorem neighborhood_sum (I : Finset (Fin s)) (z : Fin n) (F : Finset (Fin n)) :
    (I.biUnion (fun j => neighbors (st.decomp.cycles j) z F)).card =
      colorUnionDeg st.decomp.cycles I z F := by
  classical
  rw [Finset.card_biUnion (by
    intro i hi j hj hij
    apply Finset.disjoint_left.mpr
    intro w hw hw'
    have h₁ : (st.decomp.cycles i).Adj z w := (Finset.mem_filter.mp hw).2
    have h₂ : (st.decomp.cycles j).Adj z w := (Finset.mem_filter.mp hw').2
    exact hij (color_unique (e := s(z,w)) st h₁ h₂))]
  simp only [neighbor_count,colorUnionDeg]

theorem all_misses_bound (M : State n) :
    ((active st M).biUnion (misses st)).card ≤ C_forb := by
  classical
  by_cases h : ∃ j ∈ active st M, st.k j = 2
  · obtain ⟨j,hj,hk⟩ := h
    have sub : (active st M).biUnion (misses st) ⊆ misses st j := by
      intro e he
      obtain ⟨i,hi,he⟩ := Finset.mem_biUnion.mp he
      by_cases hki : st.k i = 2
      · obtain rfl := st.hk_at_most_one_two i (Finset.mem_filter.mp hi).1 j (Finset.mem_filter.mp hj).1 hki hk
        exact he
      · simp [misses,hki] at he
    exact (Finset.card_le_card sub).trans (misses_bound st (Finset.mem_filter.mp hj).1)
  · have eq : (active st M).biUnion (misses st) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro e he
      obtain ⟨i,hi,he⟩ := Finset.mem_biUnion.mp he
      have hn : st.k i ≠ 2 := fun hk => h ⟨i,hi,hk⟩
      simp [misses,hn] at he
    simp [eq]

/-- A free site loses at most the forbidden degree plus the total number of
missing doubled-color arc edges. Every allowed incident edge is a unique choice. -/
theorem site_count {M : State n} {u : Fin n} (hu : u ∈ free st M) :
    let d := colorUnionDeg st.decomp.cycles (active st M) u (free st M)
    let a := ((draws st M).filter fun e => u ∈ e).card
    a ≤ d ∧ d ≤ a + 2*C_forb := by
  classical
  let F := free st M
  let N := (active st M).biUnion (fun j => neighbors (st.decomp.cycles j) u F)
  let star := N.image (fun v => s(u,v))
  let B := (draws st M).filter (fun e => u ∈ e)
  let H := st.F_forb.filter (fun e => u ∈ e)
  let R := (active st M).biUnion (misses st)
  have count : star.card = colorUnionDeg st.decomp.cycles (active st M) u F := by
    rw [Finset.card_image_of_injective _ (fun _ _ hh => Sym2.congr_right.mp hh)]
    exact neighborhood_sum st _ _ _
  have sub : B ⊆ star := by
    intro e he
    obtain ⟨he,hu'⟩ := Finset.mem_filter.mp he
    obtain ⟨v,rfl⟩ := Sym2.mem_iff_exists.mp hu'
    obtain ⟨hf,_,j,hj,hc,_⟩ := (mem_draws st _).mp he
    exact Finset.mem_image.mpr ⟨v,Finset.mem_biUnion.mpr ⟨j,hj,Finset.mem_filter.mpr
      ⟨hf v (Sym2.mem_mk_right u v),hc⟩⟩,rfl⟩
  have cover : star ⊆ (B ∪ H) ∪ R := by
    intro e he
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp he
    obtain ⟨j,hj,hv⟩ := Finset.mem_biUnion.mp hv
    obtain ⟨hf,hc⟩ := Finset.mem_filter.mp hv
    by_cases hforb : s(u,v) ∈ st.F_forb
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr
        ⟨hforb,Sym2.mem_mk_left _ _⟩))
    by_cases hr : s(u,v) ∈ misses st j
    · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨j,hj,hr⟩)
    have hd : s(u,v) ∈ draws st M := by
      apply (mem_draws st _).mpr
      refine ⟨?_,hforb,j,hj,hc,?_⟩
      · intro w hw
        rcases Sym2.mem_iff.mp hw with rfl | rfl
        · exact hu
        · exact hf
      · intro hk hseed
        by_contra hn
        apply hr
        simp [misses,hk,hseed,(show s(u,v) ∈ (st.decomp.cycles j).edgeSet from hc),hn]
    have hb : s(u,v) ∈ B := Finset.mem_filter.mpr ⟨hd,Sym2.mem_mk_left u v⟩
    exact Finset.mem_union_left _ (Finset.mem_union_left _ hb)
  change B.card ≤ _ ∧ _ ≤ B.card + _
  rw [← count]
  have h₁ := (Finset.card_le_card cover).trans (Finset.card_union_le ..)
  have h₂ := Finset.card_union_le B H
  have h₃ : H.card ≤ C_forb := st.hforb_deg u
  have h₄ : R.card ≤ C_forb := all_misses_bound st M
  exact ⟨Finset.card_le_card sub,by omega⟩

end Bermond.Greedy
