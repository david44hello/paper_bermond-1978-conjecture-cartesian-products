-- Copyright (C) Dave Goel 2026--now.
-- SPDX-License-Identifier: Apache-2.0
module

public import Bermond.Proofs.Sec3GreedyProcess

/-! # Matching and color-slot invariants of every completed greedy run -/

@[expose] public section

namespace Bermond.Greedy

variable {n s C_forb : ℕ} [NeZero n] {c₁ f_min κ : ℝ}
variable (st : Stage1Setup n s c₁ f_min κ C_forb)

abbrev col (i : Fin (n-4)) : Fin n := (st.C_init i).val
abbrev toW := Sym2.map (col st)

theorem col_injective : Function.Injective (col st) :=
  Subtype.val_injective.comp st.C_init.injective

theorem toW_injective : Function.Injective (toW st) := Sym2.map.injective (col_injective st)

open Classical in
noncomputable def used (M : State n) (j : Fin s) :=
  (M.filter fun e => toW st e ∈ (st.decomp.cycles j).edgeSet).card

theorem color_unique {e : Sym2 (Fin n)} {j k : Fin s}
    (hj : e ∈ (st.decomp.cycles j).edgeSet) (hk : e ∈ (st.decomp.cycles k).edgeSet) : j = k := by
  by_contra hne
  exact Set.disjoint_left.mp (SimpleGraph.disjoint_edgeSet.mpr (st.decomp.pairwiseDisjoint hne)) hj hk

theorem eligible_iff (M : State n) (e : Sym2 (Fin (n-4))) :
    e ∈ eligibleNextEdges st M ↔ ¬ e.IsDiag ∧ (∀ v ∈ e, v ∉ matchingVerts M) ∧
      toW st e ∉ st.F_forb ∧ ∃ j ∈ st.C_colors, toW st e ∈ (st.decomp.cycles j).edgeSet ∧
        used st M j < st.k j ∧ (st.k j = 2 → st.M₀.card = 2 → toW st e ∈ st.I₂) := by
  classical
  simp [eligibleNextEdges,used,toW,col]

theorem fresh {M : State n} {e} (he : e ∈ eligibleNextEdges st M) : e ∉ M := by
  obtain ⟨x,y,rfl⟩ := (show ∃ x y, e = s(x,y) from Sym2.ind (fun x y => ⟨x,y,rfl⟩) e)
  intro hm
  exact ((eligible_iff st M _).mp he).2.1 x (by simp)
    (Finset.mem_biUnion.mpr ⟨_,hm,Sym2.mem_toFinset.mpr (Sym2.mem_mk_left x y)⟩)

structure Valid (M : State n) : Prop where
  matching : IsMatching M
  seed : st.M₀ ⊆ M
  allowed : ∀ e ∈ M, toW st e ∉ st.F_forb ∧ ∃ j ∈ st.C_colors, toW st e ∈ (st.decomp.cycles j).edgeSet
  quota : ∀ j ∈ st.C_colors, used st M j ≤ st.k j

theorem valid_seed : Valid st st.M₀ := by
  classical
  refine ⟨st.hM₀_match,Finset.Subset.rfl,st.hM₀_eligible,?_⟩
  intro j hj
  obtain ⟨S,hS,hcard⟩ := st.hM₀_quotas j hj
  have heq : st.M₀.filter (fun e => toW st e ∈ (st.decomp.cycles j).edgeSet) = S := by
    ext e
    rw [Finset.mem_filter,hS]
  simpa [used,heq] using hcard

theorem valid_insert {M : State n} (hM : Valid st M) {e} (he : e ∈ eligibleNextEdges st M) :
    Valid st (insert e M) := by
  classical
  obtain ⟨hne,hfree,hforb,j,hj,hcolor,hleft,_⟩ := (eligible_iff st M _).mp he
  have apart {f} (hf : f ∈ M) {x} (hx : x ∈ e) : x ∉ f :=
    fun hxf => hfree x hx (Finset.mem_biUnion.mpr ⟨f,hf,Sym2.mem_toFinset.mpr hxf⟩)
  refine ⟨⟨?_,?_⟩,hM.seed.trans (Finset.subset_insert _ _),?_,?_⟩
  · intro f hf
    rcases Finset.mem_insert.mp hf with rfl | hf
    · exact hne
    · exact hM.matching.1 _ hf
  · intro f hf g hg hfg x hx hy
    rcases Finset.mem_insert.mp hf with rfl | hfm <;> rcases Finset.mem_insert.mp hg with rfl | hgm
    · exact hfg rfl
    · exact apart hgm hx hy
    · exact apart hfm hy hx
    · exact hM.matching.2 _ hfm _ hgm hfg x hx hy
  · intro f hf
    rcases Finset.mem_insert.mp hf with rfl | hf
    · exact ⟨hforb,j,hj,hcolor⟩
    · exact hM.allowed _ hf
  · intro k hk
    by_cases hc : toW st e ∈ (st.decomp.cycles k).edgeSet
    · obtain rfl := color_unique st hcolor hc
      simpa [used,Finset.filter_insert,hc,fresh st he] using Nat.succ_le_of_lt hleft
    · simpa [used,Finset.filter_insert,hc] using hM.quota k hk

theorem sum_used {M : State n} (hM : Valid st M) :
    ∑ j ∈ st.C_colors, used st M j = M.card := by
  classical
  simp only [used,Finset.card_filter]
  rw [Finset.sum_comm]
  calc
    _ = ∑ _e ∈ M, 1 := by
      apply Finset.sum_congr rfl
      intro e he
      obtain ⟨j,hj,hc⟩ := (hM.allowed e he).2
      rw [Finset.sum_eq_single j]
      · simp [hc]
      · intro k hk hkj
        simp [show toW st e ∉ (st.decomp.cycles k).edgeSet from fun h => hkj (color_unique st h hc)]
      · exact fun h => (h hj).elim
    _ = _ := by simp

theorem full_quotas {M : State n} (hM : Valid st M) (hcard : M.card = st.targetSize) :
    ∀ j ∈ st.C_colors, used st M j = st.k j := by
  intro j hj
  by_contra hne
  have less := Finset.sum_lt_sum (fun k hk => hM.quota k hk)
    ⟨j,hj,lt_of_le_of_ne (hM.quota j hj) hne⟩
  rw [sum_used st hM,hcard] at less
  exact (lt_irrefl _ less)

theorem full_rainbow {M : State n} (hM : Valid st M) (hcard : M.card = st.targetSize) :
    IsRainbowMatching st.decomp.cycles st.C_colors st.k (workingCols n) (M.image (toW st)) := by
  classical
  refine ⟨⟨?_,?_⟩,?_,?_,?_⟩
  · rintro _ he
    obtain ⟨e,hem,rfl⟩ := Finset.mem_image.mp he
    exact fun hd => hM.matching.1 e hem ((Sym2.isDiag_map (col_injective st)).mp hd)
  · intro a ha b hb hab x hx hy
    obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨f,hf,rfl⟩ := Finset.mem_image.mp hb
    obtain ⟨u,hu,rfl⟩ := Sym2.mem_map.mp hx
    obtain ⟨v,hv,hvu⟩ := Sym2.mem_map.mp hy
    obtain rfl := col_injective st hvu
    exact hM.matching.2 _ he _ hf (fun h => hab (congrArg _ h)) _ hu hv
  · intro a ha x hx
    obtain ⟨e,_,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨u,_,rfl⟩ := Sym2.mem_map.mp hx
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(st.C_init u).property⟩
  · intro a ha
    obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp ha
    exact (hM.allowed e he).2
  · intro j hj
    let S := M.filter (fun e => toW st e ∈ (st.decomp.cycles j).edgeSet)
    refine ⟨S.image (toW st),?_,?_⟩
    · intro a
      constructor
      · intro ha
        obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp ha
        exact ⟨Finset.mem_image_of_mem _ (Finset.mem_filter.mp he).1,(Finset.mem_filter.mp he).2⟩
      · rintro ⟨hm,hc⟩
        obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hm
        exact Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨he,hc⟩)
    · rw [Finset.card_image_of_injective _ (toW_injective st)]
      exact full_quotas st hM hcard j hj

end Bermond.Greedy
