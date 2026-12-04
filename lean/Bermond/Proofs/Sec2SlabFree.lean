-- Copyright (C) Dave Goel 2026--now.
-- SPDX-License-Identifier: Apache-2.0
module

public import Bermond.Defs.SignedSwitch

@[expose] public section

namespace Bermond

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A matching cannot cover every vertex of an odd component of its ambient graph. -/
theorem free_in_odd_component (E M : Finset (Sym2 V)) (hsub : M ⊆ E) (hM : IsMatching M)
    (c : (graphOfEdges E).ConnectedComponent) (hodd : Odd c.supp.ncard) :
    ∃ v : V, (graphOfEdges E).connectedComponentMk v = c ∧ ∀ e ∈ M, v ∉ e := by
  classical
  let S := c.supp.toFinset
  have memS (v : V) : v ∈ S ↔ (graphOfEdges E).connectedComponentMk v = c := by
    simp [S, SimpleGraph.ConnectedComponent.mem_supp_iff]
  let T := M.filter fun e => ∃ v ∈ S, v ∈ e
  have touches {e : Sym2 V} (he : e ∈ T) {v : V} (hv : v ∈ e) : v ∈ S := by
    obtain ⟨hem,w,hw,hwmem⟩ := Finset.mem_filter.mp he
    by_cases hvw : v = w
    · exact hvw ▸ hw
    · have hpair := (Sym2.mem_and_mem_iff hvw).mp ⟨hv,hwmem⟩
      have adj : (graphOfEdges E).Adj v w := ⟨hvw, hpair ▸ hsub hem⟩
      exact (memS v).mpr ((SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj adj).trans
        ((memS w).mp hw))
  by_contra! h
  have cover : T.biUnion Sym2.toFinset = S := by
    ext v
    constructor
    · intro hv
      obtain ⟨e,he,hv⟩ := Finset.mem_biUnion.mp hv
      exact touches he (Sym2.mem_toFinset.mp hv)
    · intro hv
      obtain ⟨e,he,hin⟩ := h v ((memS v).mp hv)
      exact Finset.mem_biUnion.mpr ⟨e,Finset.mem_filter.mpr ⟨he,v,hv,hin⟩,Sym2.mem_toFinset.mpr hin⟩
  have hdis : (T : Set (Sym2 V)).PairwiseDisjoint Sym2.toFinset := by
    intro e he f hf hef
    apply Finset.disjoint_left.mpr
    intro v hv hfv
    exact hM.2 e (Finset.mem_filter.mp he).1 f (Finset.mem_filter.mp hf).1 hef v
      (Sym2.mem_toFinset.mp hv) (Sym2.mem_toFinset.mp hfv)
  have hcount : S.card = T.card * 2 := by
    rw [← cover, Finset.card_biUnion hdis]
    calc
      _ = ∑ _e ∈ T, 2 := Finset.sum_congr rfl fun e he =>
        Sym2.card_toFinset_of_not_isDiag e (hM.1 e (Finset.mem_filter.mp he).1)
      _ = _ := by simp
  have hs : c.supp.ncard = S.card := Set.ncard_eq_toFinset_card' _
  obtain ⟨k,hk⟩ := hodd
  omega

/-- In an even-path forest every component has a free site for each of the two matchings. -/
theorem evenForest_free_sites {A O : Finset (Sym2 V)} (hf : IsEvenPathForest A O)
    (c : (graphOfEdges (A ∪ O)).ConnectedComponent) :
    (∃ v : V, (graphOfEdges (A ∪ O)).connectedComponentMk v = c ∧ ∀ e ∈ A, v ∉ e) ∧
    (∃ v : V, (graphOfEdges (A ∪ O)).connectedComponentMk v = c ∧ ∀ e ∈ O, v ∉ e) := by
  classical
  obtain ⟨_,hA,hO,_,ho⟩ := hf
  have hc : Odd c.supp.ncard := by
    have hs := ho c
    have heq : (Finset.univ.filter fun v : V =>
        (graphOfEdges (A ∪ O)).connectedComponentMk v = c) = c.supp.toFinset := by
      ext v
      simp [SimpleGraph.ConnectedComponent.mem_supp_iff]
    rw [heq,← Set.ncard_eq_toFinset_card'] at hs
    exact hs
  exact ⟨free_in_odd_component _ _ Finset.subset_union_left hA c hc,
         free_in_odd_component _ _ Finset.subset_union_right hO c hc⟩

end Bermond
