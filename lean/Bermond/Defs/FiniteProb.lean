-- Copyright (C) Dave Goel 2026--now.
-- SPDX-License-Identifier: Apache-2.0
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Lightweight Finite Product Probability Space

Elementary finite-sum probability primitives (zero `MeasureTheory` overhead)
for independent Bernoulli/multinomial sampling on finite spaces:
- `FinProb`: a finite probability mass function `w : Ω → ℝ` summing to `1`;
- `FinProb.prob` and `FinProb.expect`;
- `bernoulliProd`: independent product of `m` Bernoulli`(p i)` coins on `Fin m → Bool`.
-/

@[expose] public section

namespace Bermond

/-- A finite probability distribution on a finite type `Ω`. -/
structure FinProb (Ω : Type*) [Fintype Ω] where
  weight : Ω → ℝ
  nonneg : ∀ ω, 0 ≤ weight ω
  sum_one : ∑ ω : Ω, weight ω = 1

namespace FinProb

/-- Probability of a predicate `E : Ω → Prop` under a finite distribution `μ`. -/
noncomputable def prob {Ω : Type*} [Fintype Ω] (μ : FinProb Ω) (E : Ω → Prop) : ℝ := by
  classical
  exact ∑ ω ∈ Finset.univ.filter E, μ.weight ω

/-- Expectation of a real-valued random variable `X : Ω → ℝ` under `μ`. -/
def expect {Ω : Type*} [Fintype Ω] (μ : FinProb Ω) (X : Ω → ℝ) : ℝ :=
  ∑ ω : Ω, μ.weight ω * X ω

end FinProb

/-- Weight function of independent Bernoulli`(p i)` coordinates on `ι → Bool`. -/
def bernoulliWeight {ι : Type*} [Fintype ι] (p : ι → ℝ) (ω : ι → Bool) : ℝ :=
  ∏ i : ι, if ω i then p i else 1 - p i

/-- Sum of `bernoulliWeight` over all `ω : ι → Bool` equals `1`. -/
theorem bernoulliWeight_sum_one {ι : Type*} [Fintype ι] [DecidableEq ι] (p : ι → ℝ) :
    ∑ ω : ι → Bool, bernoulliWeight p ω = 1 := by
  unfold bernoulliWeight
  rw [← Fintype.prod_sum (fun i (b : Bool) => if b then p i else 1 - p i)]
  simp

/-- Nonnegativity of `bernoulliWeight` when `0 ≤ p i ≤ 1` for all `i`. -/
theorem bernoulliWeight_nonneg {ι : Type*} [Fintype ι] (p : ι → ℝ)
    (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∀ i, p i ≤ 1) (ω : ι → Bool) :
    0 ≤ bernoulliWeight p ω := by
  apply Finset.prod_nonneg
  intro i _
  cases ω i
  · simp only [Bool.false_eq_true, ↓reduceIte]; linarith [hp1 i]
  · simp only [↓reduceIte]; exact hp0 i

/-- Independent product Bernoulli distribution on `ι → Bool`. -/
def bernoulliProd {ι : Type*} [Fintype ι] [DecidableEq ι] (p : ι → ℝ)
    (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∀ i, p i ≤ 1) : FinProb (ι → Bool) where
  weight := bernoulliWeight p
  nonneg := bernoulliWeight_nonneg p hp0 hp1
  sum_one := bernoulliWeight_sum_one p

/-- `c`-Lipschitz predicate for a real-valued function on `ι → Bool`. -/
def IsCoordLipschitz {ι : Type*} [DecidableEq ι] (Z : (ι → Bool) → ℝ) (c : ℝ) : Prop :=
  ∀ (ω : ι → Bool) (i : ι) (b : Bool),
    |Z ω - Z (Function.update ω i b)| ≤ c

/-- `r`-certifiable predicate for a natural-valued function on `ι → Bool`
(Talagrand 1995 / Molloy–Reed). -/
def IsCertifiable {ι : Type*} (Z : (ι → Bool) → ℕ) (r : ℕ) : Prop :=
  ∀ (ω : ι → Bool) (s : ℕ), s ≤ Z ω →
    ∃ I : Finset ι, I.card ≤ r * s ∧
      ∀ ω' : ι → Bool, (∀ i ∈ I, ω' i = ω i) → s ≤ Z ω'

end Bermond
