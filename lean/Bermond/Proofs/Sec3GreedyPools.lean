-- Copyright (C) Dave Goel 2026--now.
-- SPDX-License-Identifier: Apache-2.0
module

public import Bermond.Proofs.Sec3GreedyFree
public import Bermond.Proofs.Sec3GreedyHazards

/-! # The physical eligible edge pools under the exact frozen sampler -/

@[expose] public section

namespace Bermond.Greedy

variable {n s C_forb : ℕ} [NeZero n] {c₁ f_min κ : ℝ}
variable (st : Stage1Setup n s c₁ f_min κ C_forb)

theorem mem_draws {M : State n} (g : Sym2 (Fin n)) :
    g ∈ draws st M ↔ (∀ v ∈ g, v ∈ free st M) ∧ g ∉ st.F_forb ∧
      ∃ j ∈ active st M, g ∈ (st.decomp.cycles j).edgeSet ∧
        (st.k j = 2 → st.M₀.card = 2 → g ∈ st.I₂) := by
  constructor
  · intro h
    obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp h
    obtain ⟨_,_,hf,j,hj,hc,hu,hI⟩ := (eligible_iff st _ _).mp he
    exact ⟨fun v hv => endpoints_free st he (Sym2.mem_toFinset.mpr hv),hf,j,
      Finset.mem_filter.mpr ⟨hj,hu⟩,hc,hI⟩
  · rintro ⟨hfree,hforb,j,hj,hc,hI⟩
    obtain ⟨x,y,rfl⟩ := (show ∃ x y, g = s(x,y) from Sym2.ind (fun x y => ⟨x,y,rfl⟩) g)
    have pre {z : Fin n} (hz : z ∈ free st M) : ∃ u, col st u = z := by
      rw [free_eq_image] at hz
      obtain ⟨u,_,hu⟩ := Finset.mem_image.mp hz
      exact ⟨u,hu⟩
    obtain ⟨u,rfl⟩ := pre (hfree x (Sym2.mem_mk_left x y))
    obtain ⟨v,rfl⟩ := pre (hfree y (Sym2.mem_mk_right _ _))
    refine Finset.mem_image.mpr ⟨s(u,v),(eligible_iff st _ _).mpr ?_,rfl⟩
    obtain ⟨hm,hk⟩ := Finset.mem_filter.mp hj
    refine ⟨?_,?_,hforb,j,hm,hc,hk,hI⟩
    · intro hdiag
      exact (show (st.decomp.cycles j).Adj (col st u) (col st v) from hc).ne
        (congrArg (col st) (Sym2.mk_isDiag_iff.mp hdiag))
    · intro z hz
      exact (mem_free_col st z).mp (hfree _ (Sym2.mem_map.mpr ⟨z,hz,rfl⟩))

open Classical in
noncomputable def pool (C : SimpleGraph (Fin n)) (F : Finset (Fin n)) :=
  Finset.univ.filter fun g : Sym2 (Fin n) => g ∈ C.edgeSet ∧ ∀ v ∈ g, v ∈ F

omit [NeZero n] in
theorem pool_card (C : SimpleGraph (Fin n)) (F : Finset (Fin n)) :
    (pool C F).card = inducedEdgeCount C F := by
  classical
  unfold pool inducedEdgeCount
  congr 1
  ext e
  simp

omit [NeZero n] in
theorem mem_pool {C : SimpleGraph (Fin n)} {F : Finset (Fin n)} {g : Sym2 (Fin n)} :
    g ∈ pool C F ↔ g ∈ C.edgeSet ∧ ∀ v ∈ g, v ∈ F := by classical simp [pool]

open Classical in
noncomputable def misses (j : Fin s) : Finset (Sym2 (Fin n)) :=
  if st.k j = 2 ∧ st.M₀.card = 2 then
    (Finset.univ.filter fun g => g ∈ (st.decomp.cycles j).edgeSet) \ st.I₂ else ∅

theorem choices_image {M : State n} {j : Fin s} (hj : j ∈ active st M) :
    (choices st M j).image (toW st) =
      pool (st.decomp.cycles j) (free st M) \ (st.F_forb ∪ misses st j) := by
  classical
  ext g
  constructor
  · intro h
    obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp h
    obtain ⟨he,hc⟩ := Finset.mem_filter.mp he
    obtain ⟨hf,hn,l,_,hl,hi⟩ := (mem_draws st _).mp (Finset.mem_image_of_mem _ he)
    have hlj := color_unique st hl hc
    subst l
    refine Finset.mem_sdiff.mpr ⟨mem_pool.mpr ⟨hc,hf⟩,?_⟩
    simp only [Finset.mem_union,not_or]
    refine ⟨hn,?_⟩
    by_cases h : st.k j = 2 ∧ st.M₀.card = 2
    · simp [misses,h,hi h.1 h.2]
    · simp [misses,h]
  · intro h
    obtain ⟨hg,hn⟩ := Finset.mem_sdiff.mp h
    obtain ⟨hc,hf⟩ := mem_pool.mp hg
    have allow (hk : st.k j = 2) (hs : st.M₀.card = 2) : g ∈ st.I₂ := by
      by_contra ha
      apply hn (Finset.mem_union_right _ ?_)
      simp [misses,hk,hs,hc,ha]
    have hg' := (mem_draws st g).mpr ⟨hf,fun h => hn (Finset.mem_union_left _ h),j,hj,hc,allow⟩
    obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hg'
    exact Finset.mem_image.mpr ⟨e,Finset.mem_filter.mpr ⟨he,hc⟩,rfl⟩

theorem choice_loss {M : State n} {j : Fin s} (hj : j ∈ active st M) :
    (choices st M j).card ≤ inducedEdgeCount (st.decomp.cycles j) (free st M) ∧
    inducedEdgeCount (st.decomp.cycles j) (free st M) ≤
      (choices st M j).card + C_forb + (misses st j).card := by
  classical
  let P := pool (st.decomp.cycles j) (free st M)
  let B := st.F_forb.filter fun g => g ∈ (st.decomp.cycles j).edgeSet
  have hB : B.card ≤ C_forb := st.hforb_color j (Finset.mem_filter.mp hj).1
  have hsub : P ⊆ ((choices st M j).image (toW st) ∪ B) ∪ misses st j := by
    intro e he
    by_cases hf : e ∈ st.F_forb
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hf,(mem_pool.mp he).1⟩))
    by_cases hm : e ∈ misses st j
    · exact Finset.mem_union_right _ hm
    · apply Finset.mem_union_left _ (Finset.mem_union_left _ ?_)
      rw [choices_image st hj]
      exact Finset.mem_sdiff.mpr ⟨he,by simpa using And.intro hf hm⟩
  have im := Finset.card_image_of_injective (choices st M j) (toW_injective st)
  constructor
  · rw [← pool_card,← im,choices_image st hj]
    exact Finset.card_le_card Finset.sdiff_subset
  · have h := (Finset.card_le_card hsub).trans (Finset.card_union_le ..)
    have hu := Finset.card_union_le ((choices st M j).image (toW st)) B
    rw [← pool_card]
    change P.card ≤ _
    omega

end Bermond.Greedy
