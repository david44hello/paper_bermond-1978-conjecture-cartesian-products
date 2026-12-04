-- Copyright (C) Dave Goel 2026--now.
-- SPDX-License-Identifier: Apache-2.0
module

public import Bermond.Proofs.Sec3GreedyCycle
public import Bermond.Proofs.Sec3GreedyFamilies
public import Bermond.Proofs.Sec3GreedyRectangles

@[expose] public section

namespace Bermond.Greedy

open Finset SimpleGraph

abbrev PairIndex (n s : ℕ) := Σ _j : Fin s, Fin n × Fin n

variable {n s : ℕ} {H : SimpleGraph (Fin n)} (D : HamiltonDecomp H s) (C : Finset (Fin s))

open Classical in
noncomputable def pairTriples (z w : Fin n) (F : Finset (Fin n)) : Finset (PairIndex n s) :=
  C.sigma (fun j => (F.filter ((D.cycles j).Adj z)) ×ˢ (F.filter ((D.cycles j).Adj w)))

def pairSites (t : PairIndex n s) : Finset (Fin n) := {t.2.1,t.2.2}

noncomputable def pairTests (z w : Fin n) : Finset (PairIndex n s) :=
  (pairTriples D C z w univ).filter fun t => t.2.1 ≠ t.2.2

noncomputable def loopCount (z w : Fin n) : ℕ :=
  ((pairTriples D C z w univ).filter fun t => t.2.1 = t.2.2).card

theorem mem_pairTriples {z w : Fin n} {F : Finset (Fin n)} {t : PairIndex n s} :
    t ∈ pairTriples D C z w F ↔ t.1 ∈ C ∧ t.2.1 ∈ F ∧ (D.cycles t.1).Adj z t.2.1 ∧
      t.2.2 ∈ F ∧ (D.cycles t.1).Adj w t.2.2 := by
  classical
  simp [pairTriples,and_assoc]

theorem pairTriples_card (z w : Fin n) (F : Finset (Fin n)) :
    (pairTriples D C z w F).card = ∑ j ∈ C, degInto (D.cycles j) z F * degInto (D.cycles j) w F := by
  classical
  simp [pairTriples,degInto,card_sigma]

theorem pairSites_two {z w : Fin n} {t : PairIndex n s} (ht : t ∈ pairTests D C z w) :
    (pairSites t).card = 2 := by
  exact card_pair (mem_filter.mp ht).2

theorem pairTests_mem {z w : Fin n} {t : PairIndex n s} :
    t ∈ pairTests D C z w ↔ t.1 ∈ C ∧ (D.cycles t.1).Adj z t.2.1 ∧
      (D.cycles t.1).Adj w t.2.2 ∧ t.2.1 ≠ t.2.2 := by
  classical
  simp only [pairTests,mem_filter,mem_pairTriples,mem_univ,true_and]
  tauto

private theorem unique_color {j k : Fin s} {a b : Fin n}
    (h₁ : (D.cycles j).Adj a b) (h₂ : (D.cycles k).Adj a b) : j = k := by
  by_contra h
  exact SimpleGraph.disjoint_left.mp (D.pairwiseDisjoint h) a b h₁ h₂

theorem pairTests_multiplicity (z w u : Fin n) :
    ((pairTests D C z w).filter fun t => u ∈ pairSites t).card ≤ 4 := by
  classical
  let T := pairTests D C z w
  let L := T.filter fun t => t.2.1 = u
  let R := T.filter fun t => t.2.2 = u
  have bound (U : Finset (PairIndex n s)) (f : PairIndex n s → Fin n) (b : Fin n)
      (ht : ∀ t ∈ U, (D.cycles t.1).Adj b (f t))
      (hi : ∀ t ∈ U, ∀ t' ∈ U, t.1 = t'.1)
      (inj : Set.InjOn f U) : U.card ≤ 2 := by
    by_cases hu : U.Nonempty
    · obtain ⟨t,ht'⟩ := hu
      calc U.card ≤ ((D.cycles t.1).neighborFinset b).card := card_le_card_of_injOn f (by
             intro y hy
             exact SimpleGraph.mem_neighborFinset _ _ _ |>.mpr (hi y hy t ht' ▸ ht y hy)) inj
           _ = 2 := degree_two _ (D.isCycle _) _
    · simp [not_nonempty_iff_eq_empty.mp hu]
  have left_props {t : PairIndex n s} (h : t ∈ L) :
      t.2.1 = u ∧ (D.cycles t.1).Adj z u ∧ (D.cycles t.1).Adj w t.2.2 := by
    obtain ⟨ht,hu⟩ := mem_filter.mp h
    have hp := (pairTests_mem D C).mp ht
    exact ⟨hu,hu ▸ hp.2.1,hp.2.2.1⟩
  have right_props {t : PairIndex n s} (h : t ∈ R) :
      t.2.2 = u ∧ (D.cycles t.1).Adj w u ∧ (D.cycles t.1).Adj z t.2.1 := by
    obtain ⟨ht,hu⟩ := mem_filter.mp h
    have hp := (pairTests_mem D C).mp ht
    exact ⟨hu,hu ▸ hp.2.2.1,hp.2.1⟩
  have left_unique (t) (h : t ∈ L) (t') (h' : t' ∈ L) :=
    unique_color D (left_props h).2.1 (left_props h').2.1
  have right_unique (t) (h : t ∈ R) (t') (h' : t' ∈ R) :=
    unique_color D (right_props h).2.1 (right_props h').2.1
  have lc := bound L (fun t => t.2.2) w (fun _ h => (left_props h).2.2) left_unique (by
    rintro ⟨i,x,y⟩ h ⟨j,x',y'⟩ h' he
    have hi := left_unique _ h _ h'
    have hx := (left_props h).1.trans (left_props h').1.symm
    change i = j at hi
    cases hi; cases hx; cases he; rfl)
  have rc := bound R (fun t => t.2.1) z (fun _ h => (right_props h).2.2) right_unique (by
    rintro ⟨i,x,y⟩ h ⟨j,x',y'⟩ h' he
    have hi := right_unique _ h _ h'
    have hy := (right_props h).1.trans (right_props h').1.symm
    change i = j at hi
    cases hi; cases hy; cases he; rfl)
  have sub : (T.filter fun t => u ∈ pairSites t) ⊆ L ∪ R := by
    intro t ht
    obtain ⟨hh,h⟩ := mem_filter.mp ht
    rcases (show u = t.2.1 ∨ u = t.2.2 by simpa [pairSites] using h) with h | h
    · exact mem_union_left _ (mem_filter.mpr ⟨hh,h.symm⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hh,h.symm⟩)
  exact (card_le_card sub).trans ((card_union_le _ _).trans (by omega))

theorem pair_decomp (z w : Fin n) (F : Finset (Fin n)) :
    (pairTriples D C z w F).card ≤ (live (pairTests D C z w) pairSites F).card + loopCount D C z w := by
  classical
  let T := pairTriples D C z w F
  have sub : T ⊆ live (pairTests D C z w) pairSites F ∪
      ((pairTriples D C z w univ).filter fun t => t.2.1=t.2.2) := by
    intro t ht
    obtain ⟨hc,hx,hz,hy,hw⟩ := (mem_pairTriples D C).mp ht
    by_cases he : t.2.1 = t.2.2
    · exact mem_union_right _ (mem_filter.mpr ⟨(mem_pairTriples D C).mpr ⟨hc,mem_univ _,hz,mem_univ _,hw⟩,he⟩)
    · apply mem_union_left
      exact mem_filter.mpr ⟨(pairTests_mem D C).mpr ⟨hc,hz,hw,he⟩,by intro v hv; rcases (show v = t.2.1 ∨ v = t.2.2 by simpa [pairSites] using hv) with rfl | rfl <;> assumption⟩
  exact (card_le_card sub).trans (card_union_le ..)

theorem degInto_univ (j : Fin s) (z : Fin n) : degInto (D.cycles j) z univ = 2 := by
  classical
  have eq : (univ.filter ((D.cycles j).Adj z)) = (D.cycles j).neighborFinset z := by ext; simp
  simpa only [degInto,eq,SimpleGraph.card_neighborFinset_eq_degree] using degree_two (D.cycles j) (D.isCycle j) z

theorem pairTests_card_le (z w : Fin n) :
    (pairTests D C z w).card ≤ 4*C.card := by
  calc _ ≤ (pairTriples D C z w univ).card := card_le_card (filter_subset ..)
       _ = _ := by simp [pairTriples_card,degInto_univ,mul_comm]

end Bermond.Greedy
