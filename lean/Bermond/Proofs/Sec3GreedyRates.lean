-- Copyright (C) Dave Goel 2026--now.
-- SPDX-License-Identifier: Apache-2.0
module

public import Bermond.Proofs.Sec3GreedySites

@[expose] public section

namespace Bermond.Greedy

variable {n s C_forb : ℕ} [NeZero n] {c₁ f_min κ : ℝ}
variable (st : Stage1Setup n s c₁ f_min κ C_forb)

noncomputable def density (M : State n) : ℝ := (free st M).card / (n : ℝ)

structure Rates (M : State n) (b K : ℝ) : Prop where
  nonempty : (eligibleNextEdges st M).Nonempty
  site (u : Fin n) (hu : u ∈ free st M) :
    |(((draws st M).filter fun e => u ∈ e).card : ℝ) / (eligibleNextEdges st M).card -
      2/(free st M).card| ≤ K*(b+1)/(n:ℝ)^2
  color (j : Fin s) (hj : j ∈ active st M) :
    |((choices st M j).card : ℝ) / (eligibleNextEdges st M).card - 1/(active st M).card| ≤
      K*(b+1)/(n:ℝ)^2
  inv : 1/((eligibleNextEdges st M).card : ℝ) ≤ K/(n:ℝ)^2
  port : 2/((free st M).card : ℝ) ≤ K/n

/-- The scalar normalization constant depends only on the two density floors and
the fixed forbidden-edge budget. -/
noncomputable def rateConst (a r : ℝ) (c : ℕ) : ℝ :=
  let g := a*r^2/2
  max (2/r) (max (1/g) (max (2*(1+2*c)/g) ((1+2/r)*(1+2*c)/g)))

private theorem scale_error {m b d : ℝ} (lo : m ≤ b) (hi : b ≤ m + d)
    (t e : ℝ) (hb : |b-t| ≤ e) : |m-t| ≤ e+d := by
  rw [abs_le] at *
  constructor <;> linarith

theorem rates_of_observables (M : State n) (a r b : ℝ) (ha : 0 < a) (hr : 0 < r) (hb : 0 ≤ b)
    (slots : a*(n:ℝ) ≤ (active st M).card) (floor : r ≤ density st M)
    (small : b + 2*C_forb ≤ (n:ℝ)*r^2/2)
    (edges : ∀ j ∈ active st M, |(inducedEdgeCount (st.decomp.cycles j) (free st M) : ℝ) -
      n*(density st M)^2| ≤ b)
    (degrees : ∀ u ∈ free st M, |(colorUnionDeg st.decomp.cycles (active st M) u (free st M) : ℝ) -
      2*(active st M).card*density st M| ≤ b) :
    Rates st M b (rateConst a r C_forb) ∧
      ((n : ℝ)*r^2/2)*(active st M).card ≤ (eligibleNextEdges st M).card := by
  let f := density st M
  let h : ℝ := (active st M).card
  let E : ℝ := (eligibleNextEdges st M).card
  let d : ℝ := b+2*C_forb
  let g := a*r^2/2
  let K := rateConst a r C_forb
  have hn : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
  have hp : 0 < h := (mul_pos ha hn).trans_le slots
  have fp : 0 < f := hr.trans_le floor
  have gp : 0 < g := by dsimp [g]; positivity
  have cc (j) (hj : j ∈ active st M) : |((choices st M j).card : ℝ)-n*f^2| ≤ d :=
    scale_error (by exact_mod_cast (choice_loss st hj).1) (by exact_mod_cast choice_approx st hj)
      _ _ (edges j hj)
  have total : |E-h*n*f^2| ≤ h*d := by
    simpa only [mul_assoc] using eligible_count_error st M (n*f^2) d cc
  have sq := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr.le floor 2) hn.le
  have lo : h*((n:ℝ)*r^2/2) ≤ E := by
    have h₁ := (abs_le.mp total).1
    have h₂ := mul_le_mul_of_nonneg_left (show n*r^2/2 ≤ n*f^2-d by dsimp [d,f]; linarith) hp.le
    linarith only [h₁,h₂]
  have lower : g*(n:ℝ)^2 ≤ E := by
    have t := mul_le_mul_of_nonneg_right slots (show 0 ≤ (n:ℝ)*r^2/2 by positivity)
    dsimp only [g]
    change a*(n:ℝ)*_ ≤ h*_ at t
    nlinarith only [lo,t]
  have ep : 0 < E := (mul_pos gp (sq_pos_of_pos hn)).trans_le lower
  have ne : (eligibleNextEdges st M).Nonempty := Finset.card_pos.mp (by dsimp only [E] at ep; exact_mod_cast ep)
  have dl : d ≤ (1+2*C_forb)*(b+1) := by dsimp [d]; nlinarith [mul_nonneg hb (Nat.cast_nonneg C_forb : (0:ℝ) ≤ C_forb)]
  have fr : (n:ℝ)*f = (free st M).card := by dsimp [f,density]; field_simp
  have hle : h ≤ n := by
    have hs := st.hn_lo
    have hc := Finset.card_le_univ (active st M)
    simp only [Fintype.card_fin] at hc
    dsimp only [h]
    exact_mod_cast (show (active st M).card ≤ n by omega)
  have hratio : 2*h/(n*f) ≤ 2/r := by
    apply (div_le_div_iff₀ (mul_pos hn fp) hr).mpr
    nlinarith [mul_le_mul_of_nonneg_right hle hr.le,mul_le_mul_of_nonneg_left floor hn.le]
  have scale (c : ℝ) (hc : 0 ≤ c) (ck : c*(1+2*C_forb)/g ≤ K) :
      c*d/E ≤ K*(b+1)/(n:ℝ)^2 := by
    calc
      _ ≤ (c*((1+2*C_forb)*(b+1)))/(g*(n:ℝ)^2) := by
        apply div_le_div₀ _ (mul_le_mul_of_nonneg_left dl hc) (by positivity) lower
        positivity
      _ = (c*(1+2*C_forb)/g)*(b+1)/(n:ℝ)^2 := by ring
      _ ≤ _ := by gcongr
  have dc (u) (hu : u ∈ free st M) :
      |(((draws st M).filter fun e => u ∈ e).card : ℝ)-2*h*f| ≤ d := by
    have H := site_count st hu
    exact scale_error (by exact_mod_cast H.1) (by exact_mod_cast H.2) _ _ (degrees u hu)
  have nonemptyF : (free st M).Nonempty := Finset.card_pos.mp (by
    have : (0:ℝ) < (free st M).card := fr ▸ mul_pos hn fp
    exact_mod_cast this)
  have nonemptyH : (active st M).Nonempty := Finset.card_pos.mp (by dsimp only [h] at hp; exact_mod_cast hp)
  obtain ⟨j₀,hj₀⟩ := nonemptyH
  obtain ⟨u₀,hu₀⟩ := nonemptyF
  have kport : 2/r ≤ K := le_max_left ..
  have kinv : 1/g ≤ K := (le_max_left ..).trans (le_max_right ..)
  have kcol : 2*(1+2*C_forb)/g ≤ K :=
    (le_max_left ..).trans ((le_max_right ..).trans (le_max_right ..))
  have ksite : (1+2/r)*(1+2*C_forb)/g ≤ K :=
    (le_max_right ..).trans ((le_max_right ..).trans (le_max_right ..))
  refine ⟨⟨ne,?_,?_,?_,?_⟩,by simpa only [mul_comm] using lo⟩
  · intro u hu
    have H := (normalized_hazards ep hp hn fp total (cc _ hj₀) (dc u hu)).2
    rw [fr] at H
    refine H.trans ((div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (by dsimp [d]; positivity)) ep.le).trans
      (scale (1+2/r) (by positivity) ksite))
    rw [← fr]
    linarith
  · intro j hj
    exact (normalized_hazards ep hp hn fp total (cc _ hj) (dc _ hu₀)).1.trans (scale 2 (by norm_num) kcol)
  · calc
      1/E ≤ 1/(g*(n:ℝ)^2) := one_div_le_one_div_of_le (by positivity) lower
      _ = (1/g)/(n:ℝ)^2 := by ring
      _ ≤ _ := by gcongr
  · rw [← fr]
    calc
      2/(n*f) ≤ 2/(n*r) := by gcongr
      _ = (2/r)/n := by ring
      _ ≤ _ := by gcongr

end Bermond.Greedy
