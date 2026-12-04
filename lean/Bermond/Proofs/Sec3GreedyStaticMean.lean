-- Copyright (C) Dave Goel 2026--now.
-- SPDX-License-Identifier: Apache-2.0
module

public import Bermond.Proofs.Sec3GreedyStatic

@[expose] public section

namespace Bermond.Greedy

variable {n s C_forb : ℕ} [NeZero n] {c₁ f_min κ : ℝ}
variable (st : Stage1Setup n s c₁ f_min κ C_forb)

theorem avg_congr_on {α : Type*} {A : Finset α} {f g : α → ℝ}
    (h : ∀ e ∈ A, f e = g e) : Tracking.avg A f = Tracking.avg A g := by
  unfold Tracking.avg
  rw [Finset.sum_congr rfl h]

theorem avg_neg_sub_const {α : Type*} (A : Finset α) (h : A.Nonempty) (f : α → ℝ) (c : ℝ) :
    Tracking.avg A (fun e => -f e - c) = -Tracking.avg A f - c := by
  have hz : (A.card : ℝ) ≠ 0 := by exact_mod_cast h.card_ne_zero
  simp only [Tracking.avg,Finset.sum_sub_distrib,Finset.sum_neg_distrib,Finset.sum_const,nsmul_eq_mul,
    sub_div,neg_div,mul_div_cancel_left₀ _ hz]

theorem avg_physical (M : State n) (f : Sym2 (Fin n) → ℝ) :
    Tracking.avg (eligibleNextEdges st M) (fun e => f (toW st e)) = Tracking.avg (draws st M) f := by
  rw [Tracking.avg,Tracking.avg,draws_card]
  congr 1
  exact (Finset.sum_image (fun x _ y _ h => toW_injective st h)).symm

theorem Static.drift (S : Static n) {M : State n} {b K : ℝ} (hb : 0 ≤ b) (hK : 0 ≤ K)
    (rates : Rates st M b K) (bounded : |S.dev st M| ≤ b) :
    |Tracking.avg (eligibleNextEdges st M) (fun e => S.dev st (insert e M) - S.dev st M)| ≤
      (60*K+112)*(b+1)/n := by
  classical
  let A := draws st M
  let F := free st M
  let L := live S.tests S.sites F
  let f := density st M
  let r : ℝ := 2/n
  let p : ℝ := 2/F.card
  let d := K*(b+1)/(n:ℝ)^2
  let m : ℝ := S.tests.card
  let k : ℝ := S.k
  let μ := Tracking.avg A (fun e => (L.card : ℝ) - (live S.tests S.sites (F \ e.toFinset)).card)
  have hn : (0:ℝ) < n := by exact_mod_cast NeZero.pos n
  obtain ⟨e₀,he₀⟩ := rates.nonempty
  have freeTwo := free_card_step st he₀
  have fpos : 0 < F.card := by dsimp only [F]; omega
  have f0 : 0 < f := div_pos (by exact_mod_cast fpos) hn
  have f1 : f ≤ 1 := density_le_one st M
  have r0 : 0 ≤ r := by dsimp [r]; positivity
  have rf : r ≤ f := by
    apply div_le_div_of_nonneg_right _ hn.le
    exact_mod_cast (show 2 ≤ (free st M).card by omega)
  have pf : p*f = r := by
    have nz : ((free st M).card:ℝ) ≠ 0 := by exact_mod_cast fpos.ne'
    dsimp [p,f,r,density,F]; field_simp [nz]
  have p0 : 0 ≤ p := by dsimp [p]; positivity
  have d0 : 0 ≤ d := by dsimp [d]; positivity
  have k0 : 0 ≤ k := Nat.cast_nonneg _
  have m0 : 0 ≤ m := Nat.cast_nonneg _
  have k4 : k ≤ 4 := by dsimp only [k]; rcases S.arity with h | h | h <;> rw [h] <;> norm_num
  have choose : (Nat.choose (S.k+1) 2 : ℝ) ≤ 10 := by
    rcases S.arity with h | h | h <;> rw [h] <;> norm_num [Nat.choose]
  have m4 : m ≤ 4*n := by dsimp only [m]; exact_mod_cast S.total
  have l4 : (L.card : ℝ) ≤ 4*n := (Nat.cast_le.mpr (Finset.card_filter_le ..)).trans m4
  have an : A.Nonempty := Finset.image_nonempty.mpr rates.nonempty
  have dh := live_drift A S.tests S.sites F S.k S.size an (fun e he => draws_simple st he)
    p d (fun v hv => by
      rw [sum_bit,draws_card]
      have heq : @Finset.filter _ (fun e => v ∈ e) (fun _ => Classical.propDecidable _) A =
          ((draws st M).filter fun e => v ∈ e) := by ext e; simp [A]
      rw [heq]
      exact rates.site v hv)
  change |μ - L.card*(k*p)| ≤ (L.card:ℝ)*(k*d+_/A.card) at dh
  have ae : 1/(A.card:ℝ) ≤ d := by
    rw [draws_card]
    exact rates.inv.trans (by dsimp [d]; gcongr; nlinarith)
  have choose' : (Nat.choose (S.k+1) 2 : ℝ)/A.card ≤ 10*d := calc
    _ = (Nat.choose (S.k+1) 2 : ℝ)*(1/(A.card:ℝ)) := by ring
    _ ≤ _ := mul_le_mul choose ae (by positivity) (by norm_num)
  have drift : |μ - L.card*(k*p)| ≤ 56*K*(b+1)/n := calc
    _ ≤ 4*(n:ℝ)*(4*d+10*d) := dh.trans (mul_le_mul l4
      (add_le_add (mul_le_mul_of_nonneg_right k4 d0) choose') (by positivity) (by positivity))
    _ = _ := by dsimp [d]; field_simp; ring
  have target := power_remainder r0 rf f1 S.k S.arity
  have req : k*r*f^(S.k-1) = k*p*f^S.k := by
    rw [← pf]
    rcases S.arity with h | h | h <;> rw [h] <;> norm_num <;> ring
  rw [req] at target
  have target' : |m*((f-r)^S.k-f^S.k+k*p*f^S.k)| ≤ 112/n := calc
    _ ≤ 4*(n:ℝ)*(7*r^2) := by rw [abs_mul,abs_of_nonneg m0]; exact mul_le_mul m4 target (abs_nonneg _) (by positivity)
    _ = _ := by dsimp [r]; field_simp; ring
  have fluct : |k*p*S.dev st M| ≤ 4*K*b/n := calc
    _ = k*p*|S.dev st M| := by rw [abs_mul,abs_of_nonneg (mul_nonneg k0 p0)]
    _ ≤ 4*(K/n)*b := mul_le_mul (mul_le_mul k4 rates.port p0 (by norm_num)) bounded (abs_nonneg _) (by positivity)
    _ = _ := by ring
  have meanEq : Tracking.avg (eligibleNextEdges st M) (fun e => S.dev st (insert e M)-S.dev st M) =
      -μ - m*((f-r)^S.k-f^S.k) := by
    let drop := fun e : Sym2 (Fin n) => (L.card:ℝ) - (live S.tests S.sites (F \ e.toFinset)).card
    rw [show μ = Tracking.avg A drop from rfl,← avg_physical,← avg_neg_sub_const _ rates.nonempty]
    apply avg_congr_on
    intro e he
    simp only [Static.dev,free_insert,density_step st he,drop,L,F,f,r,m]
    ring
  rw [meanEq]
  have rearr : -μ - m*((f-r)^S.k-f^S.k) =
      -((μ - L.card*(k*p)) + m*((f-r)^S.k - f^S.k+k*p*f^S.k) + k*p*S.dev st M) := by
    change _ = -((μ- L.card*(k*p))+_+k*p*(L.card-m*f^S.k))
    ring
  rw [rearr,abs_neg]
  calc
    _ ≤ |μ-L.card*(k*p)| + |m*((f-r)^S.k-f^S.k+k*p*f^S.k)| + |k*p*S.dev st M| :=
      (abs_add_le ..).trans (add_le_add_left (abs_add_le ..) _)
    _ ≤ 56*K*(b+1)/n + 112/n + 4*K*b/n := add_le_add (add_le_add drift target') fluct
    _ ≤ _ := by field_simp; nlinarith

end Bermond.Greedy
