-- Copyright (C) Dave Goel 2026--now.
-- SPDX-License-Identifier: Apache-2.0
module

public import Bermond.Proofs.Sec3StageRepairLocalization
public import Bermond.Proofs.Sec3StageRepairSlots
public import Bermond.Proofs.Sec3GreedyCycle
public import Bermond.Proofs.Sec3LocalTwo

/-! # One deterministic augmentation in the original Stage 1 setup -/

@[expose] public section

namespace Bermond
namespace StageRepair

variable {n s b : ℕ} [NeZero n] {c f κ : ℝ} (st : Stage1Setup n s c f κ b)

def siteOrder {N : ℕ} (o : Fin N ↪ Fin (n-4)) : Fin N ↪ Fin n :=
  o.trans ⟨toVertex st,toVertex_injective st⟩

theorem candidate_exceptions {N : ℕ} (o : Fin N ↪ Fin (n-4)) {j : Fin s}
    (hj : j ∈ st.C_colors) : ∃ E : Finset (Fin N), E.card ≤ 4*b ∧ ∀ y,
      Sym2.map (siteOrder st o) y ∈ (st.decomp.cycles j).edgeSet →
      Disjoint y.toFinset E → Sym2.map o y ∈ candidates st j := by
  classical
  let F := st.F_forb.filter (fun e => e ∈ (st.decomp.cycles j).edgeSet)
  let B := F ∪ Greedy.misses st j
  let C := siteOrder st o
  let E := Finset.univ.filter (fun x => C x ∈ matchingVerts B)
  have hb : B.card ≤ 2*b := by
    have h1 : F.card ≤ b := st.hforb_color j hj
    have h2 := Greedy.misses_bound st hj
    have h3 := Finset.card_union_le F (Greedy.misses st j)
    dsimp only [B]; omega
  have esub : E.image C ⊆ matchingVerts B := by
    rintro z h
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp h
    exact (Finset.mem_filter.mp hx).2
  have ec := Finset.card_le_card esub
  rw [Finset.card_image_of_injective _ C.injective] at ec
  refine ⟨E,by have := sites_card B; omega,?_⟩
  intro y hy dis
  change Sym2.map C y ∈ (st.decomp.cycles j).edgeSet at hy
  have eq : toEdge st (Sym2.map o y) = Sym2.map C y := Sym2.map_map _
  have clear : Sym2.map C y ∉ B := by
    intro h
    obtain ⟨x,y⟩ := y
    apply Finset.disjoint_left.mp dis (show x ∈ (s(x,y)).toFinset by simp)
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,mem_sites.mpr ⟨_,h,by simp⟩⟩
  rw [mem_candidates,eq]
  refine ⟨hy,fun hf => clear (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hf,hy⟩)),?_⟩
  intro hk hs
  by_contra no
  exact clear (Finset.mem_union_right _ (by simp [Greedy.misses,hk,hs,hy,no]))

/-- With the strict pool and its quantitative visibility estimate in hand, these
are all the local inputs needed to increase the rank by two. -/
theorem extend_partial [NeZero (n-4)] {N : ℕ} [NeZero N] {U : Edges (n-4)}
    (v : Greedy.Valid st U) (arc : ArcOK st U) (ev : Even U.card)
    (det : (signedCrossingMatrix st.σ U).det = 1) (hshort : U.card < st.targetSize)
    (hdense : 3*st.targetSize + 20*st.M₀.card ≤ 10*U.card)
    (circ : SwitchedFreeCircle st.σ U N) (hn : 9 ≤ N)
    (pools : ∀ j ∈ missing st U, ∃ P₀ : Edges N,
      (∀ p ∈ P₀, ¬p.IsDiag ∧ Sym2.map circ.order p ∈ candidates st j) ∧
      Visibility st.decomp.cycles (siteOrder st circ.order) circ.portSign st.C_colors
        P₀ (24+4*b) st.targetSize) :
    ∃ T : Edges (n-4), Greedy.Valid st T ∧ ArcOK st T ∧ Even T.card ∧
      (signedCrossingMatrix st.σ T).det = 1 ∧ T.card = U.card+2 ∧ symmDiffCard U T ≤ 6 := by
  classical
  let Y (i : U) := candidates st (owner st i)
  have sc (j : Fin s) (hj : j ∈ missing st U) :
      Scarce st.σ U st.M₀ (candidates st j) Y st.targetSize := by
    obtain ⟨P₀,hp,vis⟩ := pools j hj
    apply scarce_of_localization circ (siteOrder st circ.order) st.decomp.cycles st.C_colors
      (fun i => owner st i) (fun i _ => (owner_spec st v i.prop).1) (unlocked_injective st v)
      P₀ (candidates st j) Y (4*b) st.targetSize hp
      (fun i _ => candidate_exceptions st circ.order (owner_spec st v i.prop).1) _ vis
    intro V _ hvm hvd hd
    obtain ⟨K,nn,⟨other⟩⟩ := nearby_circle circ hn V hvm hvd hd
    exact lem_3_4_part2_common_interval_comparison_proved st.σ U V v.matching hvm det hvd hd circ other
  have hmc := missing_count st v
  obtain ⟨k,hk⟩ := ev
  obtain ⟨l,hl⟩ := st.hq_even
  change st.targetSize = l+l at hl
  obtain ⟨a,ha,b',hb,hab⟩ := Finset.one_lt_card.mp (show 1 < (missing st U).card by omega)
  obtain ⟨i,j,hij,_,_,W,T,e₁,e₂,hs,hc,hd,_,ht⟩ := augment_two st.σ U st.M₀
    (candidates st a) (candidates st b') Y st.targetSize v.matching det ⟨k,hk⟩ v.seed hdense (sc a ha) (sc b' hb)
  obtain ⟨valid,harc⟩ := valid_after_exchange st v arc ha hb hab hij hs e₁ e₂
  exact ⟨T,valid,harc,⟨k+1,by omega⟩,ht,hc,hd⟩

end StageRepair
end Bermond

