-- Copyright (C) Dave Goel 2026--now.
-- SPDX-License-Identifier: Apache-2.0
module

public import Bermond.Proofs.Sec3GreedyFree
public import Bermond.Proofs.Sec3GreedyHazards
public import Bermond.Proofs.Sec2SlabColorsDegree

@[expose] public section

namespace Bermond.Greedy

open Finset Classical SimpleGraph

variable {n s C_forb : ℕ} [NeZero n] {c₁ f_min κ : ℝ}
variable (st : Stage1Setup n s c₁ f_min κ C_forb)

/-- Number of neighbors of a physical site in the current free set across all
colors with an unfilled slot. -/
noncomputable def activeDegree (M : State n) (z : Fin n) : ℕ :=
  ∑ j ∈ active st M, degInto (st.decomp.cycles j) z (free st M)

noncomputable def activePairs (M : State n) (z : Fin n) : Finset (Fin s × Fin n) :=
  ((active st M) ×ˢ (free st M)).filter fun p => (st.decomp.cycles p.1).Adj z p.2

theorem mem_activePairs {M : State n} {z : Fin n} {p : Fin s × Fin n} :
    p ∈ activePairs st M z ↔ p.1 ∈ active st M ∧ p.2 ∈ free st M ∧
      (st.decomp.cycles p.1).Adj z p.2 := by
  simp [activePairs,and_assoc]

theorem activePairs_card (M : State n) (z : Fin n) :
    (activePairs st M z).card = activeDegree st M z := by
  simp only [activePairs, activeDegree, degInto, card_filter, sum_product]

theorem activePairs_site_inj (M : State n) (z : Fin n) :
    Set.InjOn (Prod.snd : Fin s × Fin n → Fin n) ↑(activePairs st M z) := by
  intro p hp q hq he
  obtain ⟨_,_,hp'⟩ := (mem_activePairs st).mp hp
  obtain ⟨_,_,hq'⟩ := (mem_activePairs st).mp hq
  apply Prod.ext _ he
  exact color_unique st (e := s(z,p.2)) hp' (he ▸ hq')

theorem activeDegree_le_sites (M : State n) (z : Fin n) : activeDegree st M z ≤ (free st M).card := by
  rw [← activePairs_card]
  exact card_le_card_of_injOn Prod.snd (fun _ h => ((mem_activePairs st).mp h).2.1)
    (activePairs_site_inj st M z)

theorem active_cycle_degree (j : Fin s) (z : Fin n) : (st.decomp.cycles j).degree z = 2 := by
  simpa [← Set.toFinset_card,SimpleGraph.degree,SimpleGraph.neighborFinset] using
    SlabColors.cycle_neighbor_count (st.decomp.isCycle j) z

theorem activeDegree_le_twice (M : State n) (z : Fin n) :
    activeDegree st M z ≤ 2*(active st M).card := by
  calc _ ≤ ∑ _j ∈ active st M, 2 := by
           apply sum_le_sum
           intro j _
           rw [← active_cycle_degree st j z]
           exact card_le_card fun u hu => ((st.decomp.cycles j).mem_neighborFinset z _).mpr (mem_filter.mp hu).2
       _ = _ := by simp [Nat.mul_comm]

theorem active_insert_iff {M : State n} (hm : Valid st M) {e} (he : e ∈ eligibleNextEdges st M)
    (j : Fin s) : j ∈ active st (insert e M) ↔ j ∈ active st M ∧ e ∉ choices st M j := by
  have fresh' := fresh st he
  by_cases hc : toW st e ∈ (st.decomp.cycles j).edgeSet
  · have full (hj : j ∈ st.C_colors) := quota_le_used_add_one st hm hj
    simp only [active,mem_filter,choices,he,hc,and_self,not_true_eq_false,and_false,iff_false,not_and]
    intro hj
    have hused : used st (insert e M) j = used st M j + 1 := by
      simp [used, filter_insert,hc,fresh']
    rw [hused]
    exact not_lt_of_ge (full hj)
  · simp [active,choices,used,filter_insert,hc]
    symm
    apply mem_filter

/-- Indexed eligible edges that remove the physical site u. -/
noncomputable def siteChoices (M : State n) (u : Fin n) :=
  (eligibleNextEdges st M).filter fun e => u ∈ toW st e

theorem siteChoices_card (M : State n) (u : Fin n) :
    (siteChoices st M u).card = ((draws st M).filter fun g => u ∈ g).card := by
  simp [draws,filter_image,siteChoices,card_image_of_injective _ (toW_injective st)]

noncomputable def pairChoices (M : State n) (p : Fin s × Fin n) :=
  siteChoices st M p.2 ∪ choices st M p.1

theorem activePairs_insert {M : State n} (hm : Valid st M) {e} (he : e ∈ eligibleNextEdges st M)
    (z : Fin n) :
    activePairs st (insert e M) z = (activePairs st M z).filter fun p => e ∉ pairChoices st M p := by
  ext p
  simp only [mem_filter,mem_activePairs,active_insert_iff st hm he,free_insert,mem_sdiff,
    Sym2.mem_toFinset, pairChoices,mem_union,siteChoices,mem_filter,he,true_and]
  tauto

theorem activeDegree_drop {M : State n} (hm : Valid st M) {e} (he : e ∈ eligibleNextEdges st M)
    (z : Fin n) :
    activeDegree st (insert e M) z +
      ((activePairs st M z).filter fun p => e ∈ pairChoices st M p).card = activeDegree st M z := by
  rw [← activePairs_card, ← activePairs_card, activePairs_insert st hm he, add_comm]
  exact card_filter_add_card_filter_not ..

/-- Joint site/color hits for one ordered incidence are a subset of the two
edges of that color incident to its site. -/
theorem active_joint_le (M : State n) (j : Fin s) (u : Fin n) :
    (siteChoices st M u ∩ choices st M j).card ≤ 2 := by
  let G := st.decomp.cycles j
  rw [← active_cycle_degree st j u, ← SimpleGraph.card_incidenceFinset_eq_degree]
  apply card_le_card_of_injOn (toW st) _ (toW_injective st).injOn
  intro e he
  obtain ⟨hs,hc⟩ := mem_inter.mp he
  exact G.mem_incidenceFinset.mpr ⟨(mem_filter.mp hc).2,(mem_filter.mp hs).2⟩

theorem activeDegree_step {M : State n} (hm : Valid st M) {e} (he : e ∈ eligibleNextEdges st M)
    (z : Fin n) : |(activeDegree st (insert e M) z : ℝ) - activeDegree st M z| ≤ 4 := by
  let P := activePairs st M z
  let A := P.filter fun p => e ∈ siteChoices st M p.2
  let B := P.filter fun p => e ∈ choices st M p.1
  have inj := activePairs_site_inj st M z
  have ha : A.card ≤ 2 := by
    rw [← Sym2.card_toFinset_of_not_isDiag (toW st e) (draws_simple st (mem_image_of_mem _ he))]
    apply card_le_card_of_injOn Prod.snd _ (inj.mono (filter_subset ..))
    intro p hp
    exact Sym2.mem_toFinset.mpr (mem_filter.mp (mem_filter.mp hp).2).2
  obtain ⟨j,_,hj,_,_⟩ := ((eligible_iff st M e).mp he).2.2.2
  have hb : B.card ≤ 2 := by
    rw [← active_cycle_degree st j z]
    apply card_le_card_of_injOn Prod.snd _ (inj.mono (filter_subset ..))
    intro p hp
    obtain ⟨hp,hc⟩ := mem_filter.mp hp
    have hcol := color_unique st (mem_filter.mp hc).2 hj
    exact ((st.decomp.cycles j).mem_neighborFinset z _).mpr (hcol ▸ ((mem_activePairs st).mp hp).2.2)
  have eq : P.filter (fun p => e ∈ pairChoices st M p) = A ∪ B := by ext; simp [P,A,B,pairChoices,and_or_left]
  have drop := activeDegree_drop st hm he z
  change _ + (P.filter _).card = _ at drop
  rw [eq] at drop
  have h := card_union_le A B
  have hc : ((A ∪ B).card : ℝ) ≤ 4 := by exact_mod_cast (show (A ∪ B).card ≤ 4 by omega)
  have hh : (activeDegree st (insert e M) z : ℝ) + (A ∪ B).card = activeDegree st M z := by exact_mod_cast drop
  rw [abs_le]
  constructor <;> linarith [show (0:ℝ) ≤ (A ∪ B).card by positivity]

end Bermond.Greedy
