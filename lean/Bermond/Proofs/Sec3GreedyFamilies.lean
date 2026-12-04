-- Copyright (C) Dave Goel 2026--now.
-- SPDX-License-Identifier: Apache-2.0
module

public import Bermond.Defs.Stage1
public import Mathlib.Data.Finset.Sym
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Tactic.Linarith

/-! # Endpoint exposure for indexed scalar tests -/

@[expose] public section

namespace Bermond.Greedy

variable {V J : Type*} [DecidableEq V] [DecidableEq J]

open Classical in
noncomputable def bit (p : Prop) : ℝ := if p then 1 else 0

omit [DecidableEq J] in
open Classical in
theorem sum_bit (S : Finset J) (P : J → Prop) :
    (∑ j ∈ S, bit (P j)) = ((S.filter P).card : ℝ) := by
  simp only [bit,Finset.card_filter,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero]

/-- The exact inclusion-exclusion correction for a sampled, non-loop edge. -/
theorem endpoint_count (S : Finset V) (e : Sym2 V) (hne : ¬e.IsDiag) :
    (∑ v ∈ S, bit (v ∈ e)) =
      bit (∃ v ∈ S, v ∈ e) + bit (e ∈ S.sym2) := by
  classical
  induction e using Sym2.inductionOn with
  | _ x y =>
    have hxy : x ≠ y := fun h => hne (Sym2.mk_isDiag_iff.mpr h)
    have pt (v : V) : bit (v ∈ s(x,y)) =
        (if x = v then 1 else 0) + (if y = v then 1 else 0) := by
      by_cases hx : x = v <;> by_cases hy : y = v <;> simp_all [bit,Sym2.mem_iff,eq_comm]
    simp only [pt,Finset.sum_add_distrib,Finset.sum_ite_eq,Finset.mk_mem_sym2_iff]
    have hit : (∃ v ∈ S, v ∈ s(x,y)) ↔ x ∈ S ∨ y ∈ S := by
      simp only [Sym2.mem_iff]
      constructor
      · rintro ⟨v,hv,rfl | rfl⟩
        · exact .inl hv
        · exact .inr hv
      · rintro (h | h)
        · exact ⟨x,h,.inl rfl⟩
        · exact ⟨y,h,.inr rfl⟩
    rw [propext hit]
    by_cases hx : x ∈ S <;> by_cases hy : y ∈ S <;> simp [bit,hx,hy]

/-- Hit probability of one test when sampling uniformly from `A`. Simplicity bounds
double hits by the number of unordered pairs of test sites, independently of degrees. -/
theorem test_hit_drift (A : Finset (Sym2 V)) (S : Finset V)
    (hA : A.Nonempty) (simple : ∀ e ∈ A, ¬e.IsDiag) (p δ : ℝ)
    (site : ∀ v ∈ S, |(∑ e ∈ A, bit (v ∈ e)) / A.card - p| ≤ δ) :
    |(∑ e ∈ A, bit (∃ v ∈ S, v ∈ e)) / A.card - S.card*p| ≤
      S.card*δ + (Nat.choose (S.card+1) 2 : ℝ) / A.card := by
  classical
  have hpos : (0 : ℝ) < A.card := by exact_mod_cast Finset.card_pos.mpr hA
  have count : (∑ v ∈ S, ∑ e ∈ A, bit (v ∈ e)) =
      (∑ e ∈ A, bit (∃ v ∈ S, v ∈ e)) + ∑ e ∈ A, bit (e ∈ S.sym2) := by
    rw [Finset.sum_comm,← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun e he => endpoint_count S e (simple e he)
  have bound := Finset.sum_le_sum site
  have dev : |(∑ v ∈ S, ∑ e ∈ A, bit (v ∈ e)) / A.card - S.card*p| ≤ S.card*δ := by
    rw [Finset.sum_div,← nsmul_eq_mul,← Finset.sum_const,← Finset.sum_sub_distrib]
    exact (Finset.abs_sum_le_sum_abs ..).trans (by simpa using bound)
  have double : (∑ e ∈ A, bit (e ∈ S.sym2)) ≤ (Nat.choose (S.card+1) 2 : ℝ) := by
    rw [sum_bit,← Finset.card_sym2]
    apply Nat.cast_le.mpr
    apply Finset.card_le_card
    intro e he
    simp only [Finset.mem_filter] at he
    exact he.2
  have nonneg : 0 ≤ (∑ e ∈ A, bit (e ∈ S.sym2)) / A.card := by rw [sum_bit]; positivity
  have upper := div_le_div_of_nonneg_right double hpos.le
  rw [count,add_div,abs_le] at dev
  rw [abs_le]
  constructor <;> linarith

/-- Indices whose whole test footprint survives. Distinct indices can have identical footprints. -/
def live (T : Finset J) (sites : J → Finset V) (F : Finset V) : Finset J :=
  T.filter (fun j => sites j ⊆ F)

/-- Deleting `U` destroys at most `d * |U|` tests when each site occurs in at most `d` tests. -/
theorem live_tail (T : Finset J) (sites : J → Finset V) (F U : Finset V) (d : ℕ)
    (thin : ∀ v ∈ U, (T.filter fun j => v ∈ sites j).card ≤ d) :
    (live T sites F).card ≤ (live T sites (F \ U)).card + U.card*d := by
  classical
  have sub : live T sites F ⊆ live T sites (F \ U) ∪
      U.biUnion (fun v => T.filter fun j => v ∈ sites j) := by
    intro j hj
    obtain ⟨hj,hF⟩ := Finset.mem_filter.mp hj
    by_cases h : ∃ v ∈ sites j, v ∈ U
    · obtain ⟨v,hv,hu⟩ := h
      exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨v,hu,Finset.mem_filter.mpr ⟨hj,hv⟩⟩)
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hj,fun v hv =>
        Finset.mem_sdiff.mpr ⟨hF hv,fun hu => h ⟨v,hv,hu⟩⟩⟩)
  have hbu : (U.biUnion (fun v => T.filter fun j => v ∈ sites j)).card ≤ U.card*d :=
    Finset.card_biUnion_le.trans (by simpa using Finset.sum_le_sum thin)
  exact (Finset.card_le_card sub).trans ((Finset.card_union_le ..).trans (Nat.add_le_add_left hbu _))

end Bermond.Greedy
