-- Copyright (C) Dave Goel 2026--now.
-- SPDX-License-Identifier: Apache-2.0
module

public import Bermond.Defs.Stage1
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Ring

/-! # Recover all greedy rectangle estimates from scalar row correlations -/

@[expose] public section

namespace Bermond.Greedy

/-- A single row-pair bound controls every column subset without a union bound on rectangles. -/
theorem rectangle_sq_le {V J : Type*} (S : Finset V) (I C : Finset J) (hI : I ⊆ C)
    (X : V → J → ℝ) (D : ℝ) (loops : V → V → ℝ)
    (bound : ∀ z ∈ S, ∀ w ∈ S, (∑ j ∈ C, X z j * X w j) ≤ D + loops z w) :
    (∑ z ∈ S, ∑ j ∈ I, X z j)^2 ≤ (I.card : ℝ) *
      ((S.card : ℝ)^2 * D + ∑ z ∈ S, ∑ w ∈ S, loops z w) := by
  classical
  let Y := fun j => ∑ z ∈ S, X z j
  have cs := Finset.sum_mul_sq_le_sq_mul_sq I (fun _ => (1 : ℝ)) Y
  simp only [one_mul,one_pow,Finset.sum_const,nsmul_eq_mul,mul_one] at cs
  have gram : (∑ j ∈ C, (Y j)^2) = ∑ z ∈ S, ∑ w ∈ S, ∑ j ∈ C, X z j * X w j := by
    simp only [Y,pow_two,Finset.sum_mul,Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro z _
    rw [Finset.sum_comm]
    simp only [mul_comm]
  calc
    _ = (∑ j ∈ I, Y j)^2 := by rw [Finset.sum_comm]
    _ ≤ (I.card : ℝ) * ∑ j ∈ I, (Y j)^2 := cs
    _ ≤ (I.card : ℝ) * ∑ j ∈ C, (Y j)^2 := by
      gcongr
    _ = (I.card : ℝ) * (∑ z ∈ S, ∑ w ∈ S, ∑ j ∈ C, X z j * X w j) := by rw [gram]
    _ ≤ (I.card : ℝ) * ∑ z ∈ S, ∑ w ∈ S, (D + loops z w) := by
      gcongr with z hz w hw
      exact bound z hz w hw
    _ = _ := by simp only [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul]; ring

/-- Center the color-degree rows. The row-sum and induced-pair errors enter linearly. -/
theorem centered_gram_le {J : Type*} (C : Finset J) (a b : J → ℝ) (f err L : ℝ)
    (hf : 0 ≤ f) (hf' : f ≤ 1)
    (ha : |(∑ j ∈ C, a j) - 2 * C.card * f| ≤ err)
    (hb : |(∑ j ∈ C, b j) - 2 * C.card * f| ≤ err)
    (hab : (∑ j ∈ C, a j*b j) ≤ 4*C.card*f^2 + err + L) :
    (∑ j ∈ C, (a j-2*f)*(b j-2*f)) ≤ 5*err + L := by
  have expand : (∑ j ∈ C, (a j-2*f)*(b j-2*f)) =
      (∑ j ∈ C, a j*b j) - 2*f*(∑ j ∈ C, a j) - 2*f*(∑ j ∈ C, b j) +
        C.card*(4*f^2) := by
    have point (j : J) : (a j-2*f)*(b j-2*f) =
        a j*b j - (2*f)*a j - (2*f)*b j + 4*f^2 := by ring
    simp only [point,Finset.sum_add_distrib,Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const,nsmul_eq_mul]
    ring
  have herr := (abs_nonneg _).trans ha
  rw [expand]
  have h₁ := (abs_le.mp ha).1
  have h₂ := (abs_le.mp hb).1
  nlinarith [mul_nonneg hf (sub_nonneg.mpr h₁), mul_nonneg hf (sub_nonneg.mpr h₂),
    mul_nonneg (sub_nonneg.mpr hf') herr]

/-- Specialization to the exact frozen incidence sum. -/
theorem incidence_rectangle_sq_le {n s : ℕ} (H : Fin s → SimpleGraph (Fin n))
    (C I : Finset (Fin s)) (hI : I ⊆ C) (S F : Finset (Fin n)) (f D : ℝ)
    (loops : Fin n → Fin n → ℝ)
    (h : ∀ z ∈ S, ∀ w ∈ S, (∑ j ∈ C,
      ((degInto (H j) z F : ℝ)-2*f)*((degInto (H j) w F : ℝ)-2*f)) ≤ D+loops z w) :
    ((incidenceSum H I S F : ℝ) - 2*f*S.card*I.card)^2 ≤ (I.card : ℝ) *
      ((S.card : ℝ)^2*D + ∑ z ∈ S, ∑ w ∈ S, loops z w) := by
  have eq : (∑ z ∈ S, ∑ j ∈ I, ((degInto (H j) z F : ℝ) - 2*f)) =
      (incidenceSum H I S F : ℝ) - 2*f*S.card*I.card := by
    simp only [incidenceSum,Nat.cast_sum,Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul]
    ring
  rw [← eq]
  exact rectangle_sq_le S I C hI _ _ _ h

end Bermond.Greedy
