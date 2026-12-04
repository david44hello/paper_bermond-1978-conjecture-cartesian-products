-- Copyright (C) Dave Goel 2026--now.
-- SPDX-License-Identifier: Apache-2.0
module

public import Bermond.Proofs.Sec3GreedyRates
public import Bermond.Proofs.Sec3GreedyDrift
public import Bermond.Proofs.Sec3Tracking

/-! # Uniform error estimates for fixed bounded-footprint families -/

@[expose] public section

namespace Bermond.Greedy

variable {n s C_forb : ℕ} [NeZero n] {c₁ f_min κ : ℝ}
variable (st : Stage1Setup n s c₁ f_min κ C_forb)

structure Static (n : ℕ) where
  Index : Type
  tests : Finset Index
  sites : Index → Finset (Fin n)
  k : ℕ
  arity : k = 1 ∨ k = 2 ∨ k = 4
  size : ∀ j ∈ tests, (sites j).card = k
  sparse : ∀ v, (tests.filter fun j => v ∈ sites j).card ≤ 8
  total : tests.card ≤ 4*n

noncomputable def Static.dev (S : Static n) (M : State n) : ℝ :=
  (live S.tests S.sites (free st M)).card - (S.tests.card : ℝ)*(density st M)^S.k

theorem density_le_one (M : State n) : density st M ≤ 1 := by
  have h := Finset.card_le_univ (free st M)
  rw [Fintype.card_fin] at h
  apply (div_le_one (by exact_mod_cast NeZero.pos n : (0:ℝ)<n)).mpr
  exact_mod_cast h

theorem density_step {M : State n} {e} (he : e ∈ eligibleNextEdges st M) :
    density st (insert e M) = density st M - 2/(n:ℝ) := by
  have h : ((free st (insert e M)).card : ℝ) + 2 = (free st M).card := by exact_mod_cast free_card_step st he
  simp only [density,← sub_div,eq_sub_of_add_eq h]

private theorem unit_pow_lip (k : ℕ) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (ha' : a ≤ 1) (hb' : b ≤ 1) :
    |a^k-b^k| ≤ |a-b| * k := by
  have h := abs_pow_sub_pow_le a b k
  rw [abs_of_nonneg ha,abs_of_nonneg hb] at h
  exact h.trans (mul_le_of_le_one_right (by positivity) (pow_le_one₀ (le_max_of_le_left ha) (max_le ha' hb')))

theorem Static.initial (S : Static n) : |S.dev st st.M₀| ≤ 192 := by
  classical
  have hn : (0 : ℝ) < n := by exact_mod_cast NeZero.pos n
  let F := free st st.M₀
  let U := Finset.univ \ F
  have seed : st.M₀.card ≤ 4 := by
    rcases st.hM₀_cases with ⟨_,h⟩ | ⟨_,_,_,⟨h,_⟩ | ⟨h,_⟩⟩ <;> simp [*]
  have cf := free_card st st.hM₀_match
  have cu : U.card ≤ 12 := by
    have := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ F)
    simp only [Finset.card_univ,Fintype.card_fin] at this
    change U.card + (free st st.M₀).card = n at this
    have := st.hW_pos
    omega
  have uF : Finset.univ \ U = F := by ext x; simp [U]
  have h := live_tail S.tests S.sites Finset.univ U 8 (fun v _ => S.sparse v)
  have all : live S.tests S.sites Finset.univ = S.tests := by ext j; simp [live]
  rw [uF,all] at h
  have subset : (live S.tests S.sites F).card ≤ S.tests.card := Finset.card_filter_le ..
  have gap : (S.tests.card:ℝ) - (live S.tests S.sites F).card ≤ 96 := by
    exact_mod_cast (show (S.tests.card:ℤ) - (live S.tests S.sites F).card ≤ 96 by omega)
  let f := density st st.M₀
  have hf : 0 ≤ f := by dsimp [f,density]; positivity
  have h1 : f ≤ 1 := density_le_one st _
  have hfc : 1-f ≤ 12/(n:ℝ) := by
    have card : F.card + 12 ≥ n := by dsimp [F]; have := st.hW_pos; omega
    dsimp [f,density]
    field_simp
    exact_mod_cast (show (n:ℤ)-(F.card:ℤ) ≤ 12 by omega)
  have k4 : S.k ≤ 4 := by rcases S.arity with h | h | h <;> omega
  have lip := unit_pow_lip S.k zero_le_one hf le_rfl h1
  rw [one_pow,abs_of_nonneg (sub_nonneg.mpr h1),abs_of_nonneg (sub_nonneg.mpr (pow_le_one₀ hf h1))] at lip
  have tt : (S.tests.card:ℝ) ≤ 4*n := by exact_mod_cast S.total
  have kr : (S.k : ℝ) ≤ 4 := by exact_mod_cast k4
  have err : (S.tests.card:ℝ)*(1-f^S.k) ≤ 192 := calc
    _ ≤ (4*(n:ℝ))*((12/n)*4) := by
      exact mul_le_mul tt (lip.trans (mul_le_mul hfc kr (Nat.cast_nonneg _) (by positivity)))
        (sub_nonneg.mpr (pow_le_one₀ hf h1)) (by positivity)
    _ = _ := by field_simp; ring
  rw [Static.dev,abs_le]
  change -192 ≤ (live S.tests S.sites F).card - (S.tests.card:ℝ)*f^S.k ∧ _
  have jj : ((live S.tests S.sites F).card : ℝ) ≤ S.tests.card := by exact_mod_cast subset
  have pow := mul_le_mul_of_nonneg_left (pow_le_one₀ hf h1 (n := S.k)) (Nat.cast_nonneg S.tests.card : (0:ℝ) ≤ _)
  constructor <;> dsimp only [F,f] at * <;> linarith

theorem Static.increment (S : Static n) {M : State n} {e} (he : e ∈ eligibleNextEdges st M) :
    |S.dev st (insert e M) - S.dev st M| ≤ 48 := by
  classical
  have hn : (0 : ℝ) < n := by exact_mod_cast NeZero.pos n
  have drop := live_step_bound S.tests S.sites (free st M) 8 S.sparse (toW st e)
    (draws_simple st (Finset.mem_image_of_mem _ he))
  rw [← free_insert] at drop
  norm_num at drop
  have k4 : (S.k : ℝ) ≤ 4 := by rcases S.arity with h | h | h <;> rw [h] <;> norm_num
  have lip := unit_pow_lip S.k (a := density st (insert e M)) (b := density st M)
    (by unfold density; positivity) (by unfold density; positivity) (density_le_one st _) (density_le_one st _)
  have eq : |density st (insert e M) - density st M| = 2/(n:ℝ) := by
    rw [density_step st he,sub_sub_cancel_left,abs_neg,abs_of_nonneg (by positivity)]
  rw [eq] at lip
  have tt : (S.tests.card:ℝ) ≤ 4*n := by exact_mod_cast S.total
  have bound : (S.tests.card : ℝ)*|density st (insert e M)^S.k - density st M^S.k| ≤ 32 := calc
    _ ≤ (4*(n:ℝ))*(2/n*4) := mul_le_mul tt (lip.trans (mul_le_mul_of_nonneg_left k4 (by positivity))) (abs_nonneg _) (by positivity)
    _ = _ := by field_simp; ring
  unfold Static.dev
  rw [show ∀ a b c d : ℝ, a-b-(c-d) = (a-c)-(b-d) by intros; ring,← mul_sub]
  exact (abs_sub ..).trans (by rw [abs_mul,abs_of_nonneg (show (0:ℝ) ≤ S.tests.card from Nat.cast_nonneg _)]; linarith)

end Bermond.Greedy
