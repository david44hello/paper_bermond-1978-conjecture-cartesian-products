-- Copyright (C) Dave Goel 2026--now.
-- SPDX-License-Identifier: Apache-2.0
module

public import Bermond.Proofs.Sec3ActiveDriftPairs
public import Mathlib.Algebra.BigOperators.Field

@[expose] public section

namespace Bermond.Greedy

open Finset Classical

variable {n s C_forb : ℕ} [NeZero n] {c₁ f_min κ : ℝ}
variable (st : Stage1Setup n s c₁ f_min κ C_forb)

noncomputable def activeRate (M : State n) : ℝ :=
  2 / (free st M).card + 1 / (active st M).card

noncomputable def activeTarget (M : State n) : ℝ :=
  2 * ((active st M).card : ℝ) * (free st M).card / n

noncomputable def activeMeanDrop (M : State n) (z : Fin n) : ℝ :=
  (∑ e ∈ eligibleNextEdges st M, ((activeDegree st M z : ℝ) - activeDegree st (insert e M) z)) /
    (eligibleNextEdges st M).card

theorem activeMeanDrop_eq {M : State n} (hm : Valid st M) (z : Fin n) :
    activeMeanDrop st M z = ∑ p ∈ activePairs st M z,
      ((pairChoices st M p).card : ℝ) / (eligibleNextEdges st M).card := by
  let E := eligibleNextEdges st M
  let P := activePairs st M z
  have drop (e) (he : e ∈ E) :
      (activeDegree st M z : ℝ) - activeDegree st (insert e M) z =
      ((P.filter fun p => e ∈ pairChoices st M p).card : ℝ) := by
    apply sub_eq_iff_eq_add.mpr
    exact_mod_cast (activeDegree_drop st hm he z).symm.trans (Nat.add_comm ..)
  unfold activeMeanDrop
  rw [sum_congr rfl drop]
  simp only [card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  rw [sum_comm, sum_div]
  apply sum_congr rfl
  intro p _
  have sub : pairChoices st M p ⊆ E := by
    intro e he
    rcases mem_union.mp he with he | he <;> exact (mem_filter.mp he).1
  have eq : E.filter (· ∈ pairChoices st M p) = pairChoices st M p := by
    ext e
    exact mem_filter.trans ⟨And.right,fun h => ⟨sub h,h⟩⟩
  rw [← sum_filter,eq]
  simp

/-- Site- and color-dependent errors accumulate only over live incidences.
Joint hits cost at most four draws per active color before normalization. -/
theorem activeDegree_drift_weighted {M : State n} (hm : Valid st M) (z : Fin n)
    (hE : (eligibleNextEdges st M).Nonempty) (δv : Fin n → ℝ) (δc : Fin s → ℝ)
    (hv : ∀ u ∈ free st M,
      |(((draws st M).filter fun g => u ∈ g).card : ℝ) / (eligibleNextEdges st M).card -
        2/(free st M).card| ≤ δv u)
    (hc : ∀ j ∈ active st M, |((choices st M j).card : ℝ)/(eligibleNextEdges st M).card -
        1/(active st M).card| ≤ δc j) :
    |activeMeanDrop st M z - activeRate st M * activeDegree st M z| ≤
      (∑ p ∈ activePairs st M z, (δv p.2 + δc p.1)) +
      4*(active st M).card/(eligibleNextEdges st M).card := by
  let size : ℝ := (eligibleNextEdges st M).card
  have hpos : 0 < size := by dsimp only [size]; exact_mod_cast card_pos.mpr hE
  let P := activePairs st M z
  have point (p) (hp : p ∈ P) :
      |((pairChoices st M p).card : ℝ)/size - activeRate st M| ≤ δv p.2 + δc p.1 + 2/size := by
    obtain ⟨hj,hu,_⟩ := (mem_activePairs st).mp hp
    have hv' := hv p.2 hu
    rw [← siteChoices_card] at hv'
    have hc' := hc p.1 hj
    let X := siteChoices st M p.2
    let Y := choices st M p.1
    change |(X.card : ℝ)/size - _| ≤ _ at hv'
    change |(Y.card : ℝ)/size - _| ≤ _ at hc'
    have inc : (((X ∪ Y).card : ℝ) + (X ∩ Y).card) / size = (X.card + (Y.card : ℝ))/size := by
      congr 1
      exact_mod_cast card_union_add_card_inter X Y
    rw [add_div,add_div] at inc
    have bound : ((X ∩ Y).card : ℝ)/size ≤ 2/size :=
      div_le_div_of_nonneg_right (by exact_mod_cast active_joint_le st M p.1 p.2) hpos.le
    have nn : 0 ≤ ((X ∩ Y).card : ℝ)/size := by positivity
    have nn' := div_nonneg (by norm_num : (0:ℝ) ≤ 2) hpos.le
    change |((X ∪ Y).card:ℝ)/size - (2/(free st M).card + 1/(active st M).card)| ≤ _
    rw [abs_le] at hv' hc' ⊢
    constructor <;> linarith
  have scale : activeRate st M * activeDegree st M z = ∑ _p ∈ P, activeRate st M := by
    simp [P,activePairs_card,mul_comm]
  rw [activeMeanDrop_eq st hm,scale,← sum_sub_distrib]
  calc _ ≤ _ := abs_sum_le_sum_abs ..
       _ ≤ ∑ p ∈ P, (δv p.2 + δc p.1 + 2/size) := sum_le_sum point
       _ = (∑ p ∈ P, (δv p.2+δc p.1)) + (P.card:ℝ)*2/size := by
         rw [sum_add_distrib]; simp [mul_div_assoc]
       _ ≤ _ := by
         apply add_le_add le_rfl
         apply div_le_div_of_nonneg_right _ hpos.le
         rw [show P.card = activeDegree st M z from activePairs_card st M z]
         have h : (activeDegree st M z : ℝ) ≤ 2*(active st M).card := by
           exact_mod_cast activeDegree_le_twice st M z
         linarith

theorem activeDegree_drift {M : State n} (hm : Valid st M) (z : Fin n)
    (hE : (eligibleNextEdges st M).Nonempty) (δv δc : ℝ)
    (hv : ∀ u ∈ free st M,
      |(((draws st M).filter fun g => u ∈ g).card : ℝ) / (eligibleNextEdges st M).card -
        2/(free st M).card| ≤ δv)
    (hc : ∀ j ∈ active st M, |((choices st M j).card : ℝ)/(eligibleNextEdges st M).card -
        1/(active st M).card| ≤ δc) :
    |activeMeanDrop st M z - activeRate st M * activeDegree st M z| ≤
      activeDegree st M z*(δv+δc) + 4*(active st M).card/(eligibleNextEdges st M).card := by
  simpa [activePairs_card,mul_add] using activeDegree_drift_weighted st hm z hE (fun _ => δv) (fun _ => δc) hv hc

theorem activeTarget_step {M : State n} (hm : Valid st M) {e} (he : e ∈ eligibleNextEdges st M) :
    activeTarget st M - activeTarget st (insert e M) =
      activeRate st M * activeTarget st M - 4/n := by
  have h₁ := active_card st hm
  have h₂ := active_card st (valid_insert st hm he)
  rw [card_insert_of_notMem (fresh st he)] at h₂
  have h₃ := free_card_step st he
  have hc : ((active st (insert e M)).card : ℝ) = (active st M).card-1 := by
    have h : ((active st (insert e M)).card : ℝ) + 1 = (active st M).card := by
      exact_mod_cast (show (active st (insert e M)).card+1 = (active st M).card by omega)
    linarith
  have hf : ((free st (insert e M)).card : ℝ) = (free st M).card-2 := by
    have h : ((free st (insert e M)).card : ℝ) + 2 = (free st M).card := by exact_mod_cast h₃
    linarith
  have ca : ((active st M).card:ℝ) ≠ 0 := by exact_mod_cast (show (active st M).card ≠ 0 by omega)
  have cf : ((free st M).card:ℝ) ≠ 0 := by exact_mod_cast (show (free st M).card ≠ 0 by omega)
  have cn : (n:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne n
  simp only [activeRate, activeTarget,hc,hf]
  field_simp
  ring

/-- Error relative to the discrete target change, ready for centered tracking. -/
theorem activeDegree_centered_drift {M : State n} (hm : Valid st M) (z : Fin n)
    {e} (he : e ∈ eligibleNextEdges st M) (η : ℝ)
    (hη : |activeMeanDrop st M z - activeRate st M * activeDegree st M z| ≤ η) :
    |activeMeanDrop st M z - (activeTarget st M - activeTarget st (insert e M))| ≤
      η + activeRate st M * |(activeDegree st M z : ℝ) - activeTarget st M| + 4/n := by
  let D : ℝ := activeDegree st M z
  let T := activeTarget st M
  let r := activeRate st M
  let μ := activeMeanDrop st M z
  have hr : 0 ≤ r := by dsimp [r,activeRate]; positivity
  have hn : (0:ℝ) ≤ 4/n := by positivity
  rw [activeTarget_step st hm he]
  change |μ-(r*T-4/n)| ≤ η + r*|D-T| + 4/n
  calc _ = |((μ-r*D) + r*(D-T)) + 4/n| := by congr 1; ring
       _ ≤ |(μ-r*D) + r*(D-T)| + |4/(n:ℝ)| := abs_add_le .. 
       _ ≤ (|μ-r*D| + |r*(D-T)|) + |4/(n:ℝ)| := by gcongr; exact abs_add_le .. 
       _ ≤ _ := by rw [abs_mul,abs_of_nonneg hr,abs_of_nonneg hn]; gcongr

end Bermond.Greedy
