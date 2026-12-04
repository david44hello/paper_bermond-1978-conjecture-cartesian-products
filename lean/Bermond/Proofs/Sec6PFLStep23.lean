-- Copyright (C) Dave Goel 2026--now.
-- SPDX-License-Identifier: Apache-2.0
module

public import Bermond.Defs.External
public import Bermond.Proofs.GraphTools
public import Bermond.Proofs.ProbTools
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Section 6: Theorem 6.3 Steps 2 & 3 (Joint Probabilistic Event on `DIGRAPH`)

Establishes the joint high-probability event on the Keevash–Staden `DIGRAPH`
probability space `μ : FinProb (KSDigraphOutcome n h)` combining:
- `GoodKS` (from `KS2022Hypothesis`, probability `≥ 3/4`);
- `GoodG1` (semidegree & out-codegree concentration of `G₁ = ksG1 Hstar ω`,
  certifying `MinSemidegreeGe (0.15 * n)` and `IsRobustOutexpander (2 * ν_c) (τ_c / 2)`);
- `GoodHall` (conditional Hall matching of the `h = s - 1` remaining marked arcs
  `X \ {e₀}` to safe ordinary colour-`0` spokes `ksSpoke0 I ω w`);
- `GoodUnalloc` (bounded unallocated host arc degree `≤ P.η_KS * n` per vertex).
-/

@[expose] public section

namespace Bermond

section KSMarginalization

private lemma exp_ge_pow_div_fact {x : ℝ} (hx : 0 ≤ x) (k : ℕ) :
    x ^ k / (k.factorial : ℝ) ≤ Real.exp x := by
  have hsum := Real.sum_le_exp_of_nonneg hx (k + 1)
  have hmem : k ∈ Finset.range (k + 1) := Finset.mem_range.mpr (Nat.lt_succ_self k)
  exact le_trans
    (Finset.single_le_sum (fun i _ => div_nonneg (pow_nonneg hx i) (Nat.cast_nonneg _)) hmem)
    hsum

/-- Sum of `bernoulliWeight` over all outcomes equals `1`. -/
private lemma sum_spoke_weights_eq_one {n h : ℕ} (pSpoke : Fin h → ℝ) :
    ∑ ω2 : Fin n × Fin h → Bool,
      (∏ p : Fin n × Fin h, if ω2 p then pSpoke p.2 else 1 - pSpoke p.2) = 1 := by
  rw [← Fintype.prod_sum (fun (p : Fin n × Fin h) (b : Bool) =>
    if b then pSpoke p.2 else 1 - pSpoke p.2)]
  apply Finset.prod_eq_one
  intro p _
  rw [Fintype.sum_bool]
  simp only [↓reduceIte, Bool.false_eq_true]
  ring

/-- Sum of ternary arc weights over all `Fin n × Fin n → Fin 3` equals `1`. -/
private lemma sum_arc_weights_eq_one {n : ℕ} (p1 p2 : ℝ) :
    ∑ ω1 : Fin n × Fin n → Fin 3,
      (∏ e : Fin n × Fin n, if ω1 e = 0 then p1 else if ω1 e = 1 then p2 else 1 - p1 - p2) = 1 := by
  rw [← Fintype.prod_sum (fun (_ : Fin n × Fin n) (c : Fin 3) =>
    if c = 0 then p1 else if c = 1 then p2 else 1 - p1 - p2)]
  apply Finset.prod_eq_one
  intro _ _
  rw [Fin.sum_univ_three]
  simp only [↓reduceIte, Fin.isValue]
  have h10 : (1 : Fin 3) ≠ 0 := by decide
  have h20 : (2 : Fin 3) ≠ 0 := by decide
  have h21 : (2 : Fin 3) ≠ 1 := by decide
  simp only [h10, h20, h21, ↓reduceIte]
  ring

/-- Marginalization of `μ` (`ksDigraphWeight`) onto the `spoke0` Bernoulli product space. -/
lemma ksDigraph_prob_spoke0 {n h : ℕ} {p1 p2 : ℝ} {pSpoke : Fin h → ℝ}
    (hpS0 : ∀ w, 0 ≤ pSpoke w) (hpS1 : ∀ w, pSpoke w ≤ 1)
    (μ : FinProb (KSDigraphOutcome n h))
    (hμ : ∀ ω, μ.weight ω = ksDigraphWeight p1 p2 pSpoke ω)
    (E : (Fin n × Fin h → Bool) → Prop) :
    μ.prob (fun ω => E ω.2) =
      (bernoulliProd (fun p : Fin n × Fin h => pSpoke p.2)
        (fun p => hpS0 p.2) (fun p => hpS1 p.2)).prob E := by
  classical
  unfold FinProb.prob
  simp_rw [hμ, ksDigraphWeight]
  let A (ω1 : Fin n × Fin n → Fin 3) : ℝ :=
    ∏ e : Fin n × Fin n, if ω1 e = 0 then p1 else if ω1 e = 1 then p2 else 1 - p1 - p2
  let B (ω2 : Fin n × Fin h → Bool) : ℝ :=
    ∏ p : Fin n × Fin h, if ω2 p then pSpoke p.2 else 1 - pSpoke p.2
  have hfilt : (Finset.univ.filter fun ω : KSDigraphOutcome n h => E ω.2) =
      Finset.univ ×ˢ (Finset.univ.filter E) := by
    ext ⟨ω1, ω2⟩; simp
  have h1 : ∑ ω ∈ @Finset.filter (KSDigraphOutcome n h) (fun ω => E ω.2) (Classical.decPred _) Finset.univ,
        A ω.1 * B ω.2 =
      ∑ ω ∈ Finset.univ ×ˢ (Finset.univ.filter E), A ω.1 * B ω.2 := by
    rw [← hfilt]
  change (∑ ω ∈ @Finset.filter (KSDigraphOutcome n h) (fun ω => E ω.2) (Classical.decPred _) Finset.univ,
      A ω.1 * B ω.2) =
    ∑ ω2 ∈ @Finset.filter (Fin n × Fin h → Bool) E (Classical.decPred _) Finset.univ, B ω2
  rw [h1, Finset.sum_product]
  have h2 : ∑ ω1 : Fin n × Fin n → Fin 3, ∑ ω2 ∈ Finset.univ.filter E, A ω1 * B ω2 =
      (∑ ω1 : Fin n × Fin n → Fin 3, A ω1) * ∑ ω2 ∈ Finset.univ.filter E, B ω2 := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun ω1 _ => (Finset.mul_sum _ _ _).symm
  rw [h2, sum_arc_weights_eq_one, one_mul]

/-- Marginalization of `μ` (`ksDigraphWeight`) onto the `Bool` indicator `decide (ω.1 e = k)`
for a chosen ternary colour `k : Fin 3` (`k = 0` gives `p1`, `k = 2` gives `1 - p1 - p2`). -/
lemma ksDigraph_prob_arc_indicator {n h : ℕ} {p1 p2 : ℝ} {pSpoke : Fin h → ℝ}
    (k : Fin 3) {pk : ℝ} (hpk0 : 0 ≤ pk) (hpk1 : pk ≤ 1)
    (hpk_eq : pk = if k = 0 then p1 else if k = 1 then p2 else 1 - p1 - p2)
    (μ : FinProb (KSDigraphOutcome n h))
    (hμ : ∀ ω, μ.weight ω = ksDigraphWeight p1 p2 pSpoke ω)
    (E : (Fin n × Fin n → Bool) → Prop) :
    μ.prob (fun ω => E (fun e => decide (ω.1 e = k))) =
      (bernoulliProd (fun _ : Fin n × Fin n => pk) (fun _ => hpk0) (fun _ => hpk1)).prob E := by
  classical
  unfold FinProb.prob
  simp_rw [hμ, ksDigraphWeight]
  let w3 (c : Fin 3) : ℝ := if c = 0 then p1 else if c = 1 then p2 else 1 - p1 - p2
  let A (ω1 : Fin n × Fin n → Fin 3) : ℝ := ∏ e : Fin n × Fin n, w3 (ω1 e)
  let B (ω2 : Fin n × Fin h → Bool) : ℝ :=
    ∏ p : Fin n × Fin h, if ω2 p then pSpoke p.2 else 1 - pSpoke p.2
  let proj (ω1 : Fin n × Fin n → Fin 3) : Fin n × Fin n → Bool := fun e => decide (ω1 e = k)
  -- First sum out `ω2`:
  have hfilt : (Finset.univ.filter fun ω : KSDigraphOutcome n h => E (proj ω.1)) =
      (Finset.univ.filter fun ω1 => E (proj ω1)) ×ˢ Finset.univ := by
    ext ⟨ω1, ω2⟩; simp
  have hstep1 : (∑ ω ∈ @Finset.filter (KSDigraphOutcome n h) (fun ω => E (proj ω.1))
        (Classical.decPred _) Finset.univ, A ω.1 * B ω.2) =
      ∑ ω1 ∈ Finset.univ.filter (fun ω1 => E (proj ω1)), A ω1 := by
    have hcongr : (∑ ω ∈ @Finset.filter (KSDigraphOutcome n h) (fun ω => E (proj ω.1))
          (Classical.decPred _) Finset.univ, A ω.1 * B ω.2) =
        ∑ ω ∈ (Finset.univ.filter fun ω1 => E (proj ω1)) ×ˢ Finset.univ, A ω.1 * B ω.2 := by
      rw [← hfilt]
    rw [hcongr, Finset.sum_product]
    refine Finset.sum_congr rfl fun ω1 _ => ?_
    dsimp only
    rw [← Finset.mul_sum, sum_spoke_weights_eq_one, mul_one]
  -- Group `ω1` by `b = proj ω1`:
  have hfiber : ∀ b : Fin n × Fin n → Bool,
      (∑ ω1 ∈ Finset.univ.filter (fun ω1 => proj ω1 = b), A ω1) =
        ∏ e : Fin n × Fin n, if b e then pk else 1 - pk := by
    intro b
    have hsum_single : ∀ flag : Bool,
        (∑ c : Fin 3, if decide (c = k) = flag then w3 c else 0) =
          if flag then pk else 1 - pk := by
      intro flag
      rw [Fin.sum_univ_three]
      fin_cases k <;> cases flag <;> simp [w3, hpk_eq] <;> ring
    have hterm : ∀ ω1 : Fin n × Fin n → Fin 3,
        (if proj ω1 = b then A ω1 else 0) =
          ∏ e : Fin n × Fin n, if decide (ω1 e = k) = b e then w3 (ω1 e) else 0 := by
      intro ω1
      by_cases h : proj ω1 = b
      · simp only [h, ↓reduceIte]
        refine Finset.prod_congr rfl fun e _ => ?_
        have he : decide (ω1 e = k) = b e := congrFun h e
        simp [he]
      · simp only [h, ↓reduceIte]
        have hex : ∃ e : Fin n × Fin n, decide (ω1 e = k) ≠ b e := by
          by_contra hall; push Not at hall; exact h (funext hall)
        rcases hex with ⟨e₀, he₀⟩
        exact (Finset.prod_eq_zero (Finset.mem_univ e₀) (by simp [he₀])).symm
    calc ∑ ω1 ∈ Finset.univ.filter (fun ω1 => proj ω1 = b), A ω1
        = ∑ ω1 : Fin n × Fin n → Fin 3, if proj ω1 = b then A ω1 else 0 := Finset.sum_filter _ _
      _ = ∑ ω1 : Fin n × Fin n → Fin 3,
            ∏ e : Fin n × Fin n, if decide (ω1 e = k) = b e then w3 (ω1 e) else 0 :=
          Finset.sum_congr rfl fun ω1 _ => hterm ω1
      _ = ∏ e : Fin n × Fin n, ∑ c : Fin 3, if decide (c = k) = b e then w3 c else 0 :=
          (Fintype.prod_sum (fun (e : Fin n × Fin n) (c : Fin 3) =>
            if decide (c = k) = b e then w3 c else 0)).symm
      _ = ∏ e : Fin n × Fin n, if b e then pk else 1 - pk :=
          Finset.prod_congr rfl fun e _ => hsum_single (b e)
  have hstep2 : (∑ ω1 ∈ Finset.univ.filter (fun ω1 => E (proj ω1)), A ω1) =
      ∑ b ∈ Finset.univ.filter E, ∏ e : Fin n × Fin n, if b e then pk else 1 - pk := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := proj) (t := Finset.univ.filter E)
      (fun ω1 hω1 => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hω1).2⟩)]
    refine Finset.sum_congr rfl fun b hb => ?_
    have hfilt_eq : (Finset.univ.filter fun ω1 => E (proj ω1)).filter (fun ω1 => proj ω1 = b) =
        Finset.univ.filter (fun ω1 => proj ω1 = b) := by
      ext ω1
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_iff_right_iff_imp]
      intro h; rw [h]; exact (Finset.mem_filter.mp hb).2
    rw [hfilt_eq, hfiber b]
  change (∑ ω ∈ @Finset.filter (KSDigraphOutcome n h) (fun ω => E (proj ω.1))
      (Classical.decPred _) Finset.univ, A ω.1 * B ω.2) =
    ∑ b ∈ @Finset.filter (Fin n × Fin n → Bool) E (Classical.decPred _) Finset.univ,
      ∏ e : Fin n × Fin n, if b e then pk else 1 - pk
  rw [hstep1, hstep2]

end KSMarginalization

/-! ## Step 2: Deterministic Second-Moment Expansion → Robust Outexpansion of `G₁` -/

section G1Outexpander

/-- Deterministic robust outexpansion of `G₁` from semidegree and out-codegree bounds. -/
theorem robustOutexpander_of_codeg_bound {n : ℕ} {p ε τ_c ν_c : ℝ}
    (hp_lo : (20 : ℝ) / 100 ≤ p) (hp_hi : p ≤ (26 : ℝ) / 100)
    (hε_pos : 0 < ε) (hτ_pos : 0 < τ_c) (hτ_le : τ_c ≤ (1 : ℝ) / 100)
    (hν_pos : 0 < ν_c) (hν_le : ν_c ≤ τ_c / 100)
    (hε_small : ε ≤ (τ_c / 2) ^ 2 / 10000)
    (hn_big : (10000 : ℝ) / τ_c ^ 2 ≤ (n : ℝ))
    (G₁ : Digraph (Fin n))
    (hout_lo : ∀ u : Fin n, (p - ε) * (n : ℝ) ≤ (G₁.outDeg u : ℝ))
    (hcodeg_hi : ∀ u w : Fin n, u ≠ w →
      letI := Classical.decPred fun v : Fin n => G₁.Adj u v ∧ G₁.Adj w v
      ((Finset.univ.filter fun v : Fin n => G₁.Adj u v ∧ G₁.Adj w v).card : ℝ) ≤
        (p ^ 2 + 4 * ε) * (n : ℝ)) :
    G₁.IsRobustOutexpander (2 * ν_c) (τ_c / 2) := by
  classical
  intro S hS_lo hS_hi
  simp only [Fintype.card_fin] at hS_lo hS_hi ⊢
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    have : 0 < (10000 : ℝ) / τ_c ^ 2 := by positivity
    linarith
  have hS_pos : (0 : ℝ) < (S.card : ℝ) := by
    have : 0 < τ_c / 2 * (n : ℝ) := by positivity
    linarith
  let d (v : Fin n) : ℝ := ((S.filter fun u => G₁.Adj u v).card : ℝ)
  have hsum1_eq : ∑ v : Fin n, d v = ∑ u ∈ S, (G₁.outDeg u : ℝ) := by
    have hnat : ∑ v : Fin n, (S.filter fun u => G₁.Adj u v).card =
        ∑ u ∈ S, G₁.outDeg u := by
      have hL : ∀ v : Fin n, (S.filter fun u => G₁.Adj u v).card =
          ∑ u ∈ S, if G₁.Adj u v then 1 else 0 := fun v => by rw [Finset.card_filter]
      have hR : ∀ u : Fin n, G₁.outDeg u = ∑ v : Fin n, if G₁.Adj u v then 1 else 0 := by
        intro u; unfold Digraph.outDeg; rw [Finset.card_filter]
      simp_rw [hL, hR]
      exact Finset.sum_comm
    dsimp only [d]; exact_mod_cast hnat
  have hsum1_ge : (S.card : ℝ) * (p - ε) * (n : ℝ) ≤ ∑ v : Fin n, d v := by
    rw [hsum1_eq]
    calc (S.card : ℝ) * (p - ε) * (n : ℝ)
        = ∑ _u ∈ S, (p - ε) * (n : ℝ) := by simp [mul_assoc]
      _ ≤ ∑ u ∈ S, (G₁.outDeg u : ℝ) := Finset.sum_le_sum fun u _ => hout_lo u
  have hsum2_eq : ∑ v : Fin n, d v ^ 2 =
      ∑ u ∈ S, ∑ w ∈ S, ((Finset.univ.filter fun v : Fin n => G₁.Adj u v ∧ G₁.Adj w v).card : ℝ) := by
    have hnat : ∑ v : Fin n, (S.filter fun u => G₁.Adj u v).card ^ 2 =
        ∑ u ∈ S, ∑ w ∈ S, (Finset.univ.filter fun v : Fin n => G₁.Adj u v ∧ G₁.Adj w v).card := by
      have hsq : ∀ v : Fin n, (S.filter fun u => G₁.Adj u v).card ^ 2 =
          ∑ u ∈ S, ∑ w ∈ S, if G₁.Adj u v ∧ G₁.Adj w v then 1 else 0 := by
        intro v
        rw [sq, Finset.card_filter, Finset.sum_mul]
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun w _ => ?_
        by_cases h1 : G₁.Adj u v <;> by_cases h2 : G₁.Adj w v <;> simp [h1, h2]
      simp_rw [hsq, Finset.card_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u _ => Finset.sum_comm
    dsimp only [d]; exact_mod_cast hnat
  have hsum2_le : ∑ v : Fin n, d v ^ 2 ≤
      (S.card : ℝ) * (n : ℝ) + (S.card : ℝ) ^ 2 * (p ^ 2 + 4 * ε) * (n : ℝ) := by
    rw [hsum2_eq]
    have hterm : ∀ u ∈ S, ∑ w ∈ S,
        ((Finset.univ.filter fun v : Fin n => G₁.Adj u v ∧ G₁.Adj w v).card : ℝ) ≤
        (n : ℝ) + (S.card : ℝ) * (p ^ 2 + 4 * ε) * (n : ℝ) := by
      intro u hu
      rw [← Finset.add_sum_erase _ _ hu]
      have hdiag : ((Finset.univ.filter fun v : Fin n => G₁.Adj u v ∧ G₁.Adj u v).card : ℝ) ≤ (n : ℝ) := by
        have : (Finset.univ.filter fun v : Fin n => G₁.Adj u v ∧ G₁.Adj u v).card ≤ n := by
          simpa only [Fintype.card_fin] using
            Finset.card_le_univ (Finset.univ.filter fun v : Fin n => G₁.Adj u v ∧ G₁.Adj u v)
        exact_mod_cast this
      have hoff : ∑ w ∈ S.erase u,
          ((Finset.univ.filter fun v : Fin n => G₁.Adj u v ∧ G₁.Adj w v).card : ℝ) ≤
          (S.card : ℝ) * ((p ^ 2 + 4 * ε) * (n : ℝ)) := by
        calc ∑ w ∈ S.erase u,
              ((Finset.univ.filter fun v : Fin n => G₁.Adj u v ∧ G₁.Adj w v).card : ℝ)
            ≤ ∑ _w ∈ S.erase u, ((p ^ 2 + 4 * ε) * (n : ℝ)) := by
              refine Finset.sum_le_sum fun w hw => ?_
              have h := hcodeg_hi u w (Finset.ne_of_mem_erase hw).symm
              convert h using 2; congr 1; ext v; simp
          _ = ((S.erase u).card : ℝ) * ((p ^ 2 + 4 * ε) * (n : ℝ)) := by simp
          _ ≤ (S.card : ℝ) * ((p ^ 2 + 4 * ε) * (n : ℝ)) := by
              have hle : ((S.erase u).card : ℝ) ≤ (S.card : ℝ) := by
                exact_mod_cast Finset.card_erase_le
              exact mul_le_mul_of_nonneg_right hle (by positivity)
      linarith
    calc ∑ u ∈ S, ∑ w ∈ S,
          ((Finset.univ.filter fun v : Fin n => G₁.Adj u v ∧ G₁.Adj w v).card : ℝ)
        ≤ ∑ _u ∈ S, ((n : ℝ) + (S.card : ℝ) * (p ^ 2 + 4 * ε) * (n : ℝ)) :=
          Finset.sum_le_sum hterm
      _ = (S.card : ℝ) * (n : ℝ) + (S.card : ℝ) ^ 2 * (p ^ 2 + 4 * ε) * (n : ℝ) := by
          simp; ring
  have hvar : ∑ v : Fin n, (d v - p * (S.card : ℝ)) ^ 2 ≤
      (S.card : ℝ) * (n : ℝ) + 5 * ε * (S.card : ℝ) ^ 2 * (n : ℝ) := by
    have hexp : ∑ v : Fin n, (d v - p * (S.card : ℝ)) ^ 2 =
        (∑ v : Fin n, d v ^ 2) - 2 * p * (S.card : ℝ) * (∑ v : Fin n, d v) +
        (n : ℝ) * (p * (S.card : ℝ)) ^ 2 := by
      have h1 : ∀ v : Fin n, (d v - p * (S.card : ℝ)) ^ 2 =
          d v ^ 2 - 2 * p * (S.card : ℝ) * d v + (p * (S.card : ℝ)) ^ 2 := fun v => by ring
      simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      simp
    rw [hexp]
    have hmul1 : 2 * p * (S.card : ℝ) * ((S.card : ℝ) * (p - ε) * (n : ℝ)) ≤
        2 * p * (S.card : ℝ) * (∑ v : Fin n, d v) :=
      mul_le_mul_of_nonneg_left hsum1_ge (by positivity)
    have hp_coef : 2 * p * ε * (S.card : ℝ) ^ 2 * (n : ℝ) ≤ ε * (S.card : ℝ) ^ 2 * (n : ℝ) := by
      have h1 : 2 * p ≤ 1 := by linarith
      have hnn : 0 ≤ ε * (S.card : ℝ) ^ 2 * (n : ℝ) := by positivity
      calc 2 * p * ε * (S.card : ℝ) ^ 2 * (n : ℝ)
          = (2 * p) * (ε * (S.card : ℝ) ^ 2 * (n : ℝ)) := by ring
        _ ≤ 1 * (ε * (S.card : ℝ) ^ 2 * (n : ℝ)) := mul_le_mul_of_nonneg_right h1 hnn
        _ = ε * (S.card : ℝ) ^ 2 * (n : ℝ) := one_mul _
    linarith
  let Bad : Finset (Fin n) := Finset.univ.filter fun v => d v < p / 2 * (S.card : ℝ)
  have hBad_sq : (Bad.card : ℝ) * (p ^ 2 / 4 * (S.card : ℝ) ^ 2) ≤
      ∑ v : Fin n, (d v - p * (S.card : ℝ)) ^ 2 := by
    calc (Bad.card : ℝ) * (p ^ 2 / 4 * (S.card : ℝ) ^ 2)
        = ∑ _v ∈ Bad, (p ^ 2 / 4 * (S.card : ℝ) ^ 2) := by simp
      _ ≤ ∑ v ∈ Bad, (d v - p * (S.card : ℝ)) ^ 2 := by
          refine Finset.sum_le_sum fun v hv => ?_
          have hlt : d v < p / 2 * (S.card : ℝ) := (Finset.mem_filter.mp hv).2
          have hgap : p / 2 * (S.card : ℝ) ≤ p * (S.card : ℝ) - d v := by linarith
          have hsq : (p / 2 * (S.card : ℝ)) ^ 2 ≤ (p * (S.card : ℝ) - d v) ^ 2 :=
            pow_le_pow_left₀ (by positivity) hgap 2
          nlinarith [hsq]
      _ ≤ ∑ v : Fin n, (d v - p * (S.card : ℝ)) ^ 2 :=
          Finset.sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _
  have hBad_le : (Bad.card : ℝ) ≤ (τ_c / 4) * (n : ℝ) := by
    have hdenom_pos : 0 < p ^ 2 / 4 * (S.card : ℝ) ^ 2 := by positivity
    have h1 : (Bad.card : ℝ) * (p ^ 2 / 4 * (S.card : ℝ) ^ 2) ≤
        (S.card : ℝ) * (n : ℝ) + 5 * ε * (S.card : ℝ) ^ 2 * (n : ℝ) :=
      le_trans hBad_sq hvar
    have hp2 : (1 : ℝ) / 25 ≤ p ^ 2 := by nlinarith [hp_lo]
    have hterm1 : (S.card : ℝ) * (n : ℝ) ≤ (τ_c / 8) * (n : ℝ) * (p ^ 2 / 4 * (S.card : ℝ) ^ 2) := by
      have hτ2n : (10000 : ℝ) ≤ τ_c ^ 2 * (n : ℝ) := by
        rw [div_le_iff₀ (pow_pos hτ_pos 2)] at hn_big; linarith
      have hS_τ : (5000 : ℝ) ≤ τ_c * (S.card : ℝ) := by
        have := mul_le_mul_of_nonneg_left hS_lo (le_of_lt hτ_pos)
        linarith
      have h1' : (1 : ℝ) ≤ (τ_c / 8) * (p ^ 2 / 4) * (S.card : ℝ) := by
        have h3 : (1 : ℝ) / 800 * (τ_c * (S.card : ℝ)) ≤ (τ_c / 8) * (p ^ 2 / 4) * (S.card : ℝ) := by
          have : 0 ≤ τ_c * (S.card : ℝ) := by positivity
          calc (1 : ℝ) / 800 * (τ_c * (S.card : ℝ))
              = (1 / 8 * (1 / 100)) * (τ_c * (S.card : ℝ)) := by ring
            _ ≤ (1 / 8 * (p ^ 2 / 4)) * (τ_c * (S.card : ℝ)) :=
                mul_le_mul_of_nonneg_right (by linarith) this
            _ = (τ_c / 8) * (p ^ 2 / 4) * (S.card : ℝ) := by ring
        linarith
      have hmul := mul_le_mul_of_nonneg_right h1' (mul_nonneg (le_of_lt hS_pos) (le_of_lt hn_pos))
      linarith
    have hterm2 : 5 * ε * (S.card : ℝ) ^ 2 * (n : ℝ) ≤
        (τ_c / 8) * (n : ℝ) * (p ^ 2 / 4 * (S.card : ℝ) ^ 2) := by
      have hε_τ : 5 * ε ≤ (τ_c / 8) * (p ^ 2 / 4) := by
        have hτsq : τ_c ^ 2 ≤ τ_c / 100 := by nlinarith [hτ_pos, hτ_le]
        have hmul : (τ_c / 8) * ((1 : ℝ) / 100) ≤ (τ_c / 8) * (p ^ 2 / 4) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        linarith
      have hmul := mul_le_mul_of_nonneg_right hε_τ (mul_nonneg (sq_nonneg (S.card : ℝ)) (le_of_lt hn_pos))
      linarith
    have hcomb : (Bad.card : ℝ) * (p ^ 2 / 4 * (S.card : ℝ) ^ 2) ≤
        ((τ_c / 4) * (n : ℝ)) * (p ^ 2 / 4 * (S.card : ℝ) ^ 2) := by linarith
    exact le_of_mul_le_mul_right hcomb hdenom_pos
  have hsub_RN : Finset.univ \ Bad ⊆ G₁.robustOutNeighborhood (2 * ν_c) S := by
    intro v hv
    have hv_not : ¬ d v < p / 2 * (S.card : ℝ) := by
      have h := (Finset.mem_sdiff.mp hv).2
      simpa [Bad] using h
    have hge : p / 2 * (S.card : ℝ) ≤ d v := not_lt.mp hv_not
    unfold Digraph.robustOutNeighborhood
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.card_fin]
    have hcard_eq : ((@Finset.filter (Fin n) (fun u => G₁.Adj u v) (Classical.decPred _) S).card : ℝ) =
        d v := rfl
    rw [hcard_eq]
    have h1 : (2 * ν_c) * (n : ℝ) ≤ (p / 2) * ((τ_c / 2) * (n : ℝ)) := by
      have hc : 2 * ν_c ≤ (p / 2) * (τ_c / 2) := by nlinarith [hp_lo, hν_le, hτ_pos]
      have hmul := mul_le_mul_of_nonneg_right hc (le_of_lt hn_pos)
      linarith
    have h2 : (p / 2) * ((τ_c / 2) * (n : ℝ)) ≤ (p / 2) * (S.card : ℝ) :=
      mul_le_mul_of_nonneg_left hS_lo (by positivity)
    linarith
  have hRN_card : (n : ℝ) - (Bad.card : ℝ) ≤
      ((G₁.robustOutNeighborhood (2 * ν_c) S).card : ℝ) := by
    have hnat : n - Bad.card ≤ (G₁.robustOutNeighborhood (2 * ν_c) S).card := by
      have h1 := Finset.card_le_card hsub_RN
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ Bad), Finset.card_univ, Fintype.card_fin] at h1
      exact h1
    have hBad_le_n : Bad.card ≤ n := by simpa only [Fintype.card_fin] using Finset.card_le_univ Bad
    have hr : ((n - Bad.card : ℕ) : ℝ) ≤ ((G₁.robustOutNeighborhood (2 * ν_c) S).card : ℝ) := by
      exact_mod_cast hnat
    rwa [Nat.cast_sub hBad_le_n] at hr
  have hν_sm : 2 * ν_c * (n : ℝ) ≤ (τ_c / 4) * (n : ℝ) :=
    mul_le_mul_of_nonneg_right (by linarith) (le_of_lt hn_pos)
  linarith

end G1Outexpander

/-! ## Step 3: Greedy `1/3` Mark Thinning, Hall Condition, & Factored Tail Lemmas -/

section ConditionalHall

/-- Greedy `1/3` vertex-disjoint mark thinning. -/
private lemma greedy_disjoint_marks {n h : ℕ}
    (marks : Fin h → Fin n × Fin n)
    (hdeg2 : ∀ v : Fin n, (Finset.univ.filter fun m : Fin h =>
      (marks m).1 = v ∨ (marks m).2 = v).card ≤ 2)
    (A : Finset (Fin h)) :
    ∃ A' : Finset (Fin h), A' ⊆ A ∧ A.card ≤ 3 * A'.card ∧
      ∀ m₁ ∈ A', ∀ m₂ ∈ A', m₁ ≠ m₂ →
        (marks m₁).1 ≠ (marks m₂).1 ∧ (marks m₁).1 ≠ (marks m₂).2 ∧
        (marks m₁).2 ≠ (marks m₂).1 ∧ (marks m₁).2 ≠ (marks m₂).2 := by
  classical
  have hgen : ∀ (k : ℕ) (S : Finset (Fin h)), S.card ≤ k →
      ∃ S' : Finset (Fin h), S' ⊆ S ∧ S.card ≤ 3 * S'.card ∧
        ∀ m₁ ∈ S', ∀ m₂ ∈ S', m₁ ≠ m₂ →
          (marks m₁).1 ≠ (marks m₂).1 ∧ (marks m₁).1 ≠ (marks m₂).2 ∧
          (marks m₁).2 ≠ (marks m₂).1 ∧ (marks m₁).2 ≠ (marks m₂).2 := by
    intro k
    induction k with
    | zero =>
      intro S hS
      have hemp : S = ∅ := Finset.card_eq_zero.mp (by omega)
      subst hemp
      exact ⟨∅, Finset.Subset.refl _, by simp, fun _ h => by simp at h⟩
    | succ k ih =>
      intro S hS
      by_cases hemp : S = ∅
      · subst hemp; exact ⟨∅, Finset.Subset.refl _, by simp, fun _ h => by simp at h⟩
      · obtain ⟨m₀, hm₀⟩ := Finset.nonempty_iff_ne_empty.mpr hemp
        let touch (v : Fin n) : Finset (Fin h) :=
          Finset.univ.filter fun m => (marks m).1 = v ∨ (marks m).2 = v
        let hit : Finset (Fin h) := touch (marks m₀).1 ∪ touch (marks m₀).2
        have hm₀_1 : m₀ ∈ touch (marks m₀).1 := by simp [touch]
        have hm₀_2 : m₀ ∈ touch (marks m₀).2 := by simp [touch]
        have hhit_card : hit.card ≤ 3 := by
          have h1 : (touch (marks m₀).1).card ≤ 2 := hdeg2 (marks m₀).1
          have h2 : (touch (marks m₀).2).card ≤ 2 := hdeg2 (marks m₀).2
          have hinter : 1 ≤ (touch (marks m₀).1 ∩ touch (marks m₀).2).card :=
            Finset.card_pos.mpr ⟨m₀, Finset.mem_inter.mpr ⟨hm₀_1, hm₀_2⟩⟩
          have hu := Finset.card_union_add_card_inter (touch (marks m₀).1) (touch (marks m₀).2)
          dsimp only [hit]; omega
        let S_rem := S \ hit
        have hrem_card : S_rem.card ≤ k := by
          have hsub : S_rem ⊆ S.erase m₀ := by
            intro m hm
            rcases Finset.mem_sdiff.mp hm with ⟨hmS, hm_nh⟩
            exact Finset.mem_erase.mpr ⟨fun h => hm_nh (h ▸ Finset.mem_union_left _ hm₀_1), hmS⟩
          have hle := Finset.card_le_card hsub
          rw [Finset.card_erase_of_mem hm₀] at hle
          omega
        obtain ⟨S', hS'_sub, hS'_card, hS'_disj⟩ := ih S_rem hrem_card
        have hm₀_not : m₀ ∉ S' := fun hm =>
          (Finset.mem_sdiff.mp (hS'_sub hm)).2 (Finset.mem_union_left _ hm₀_1)
        refine ⟨insert m₀ S', ?_, ?_, ?_⟩
        · intro m hm
          rcases Finset.mem_insert.mp hm with rfl | hms
          · exact hm₀
          · exact (Finset.mem_sdiff.mp (hS'_sub hms)).1
        · rw [Finset.card_insert_of_notMem hm₀_not]
          have hs := Finset.le_card_sdiff hit S
          dsimp only [S_rem] at hS'_card; omega
        · intro m₁ hm₁ m₂ hm₂ hne
          rcases Finset.mem_insert.mp hm₁ with rfl | h1 <;>
          rcases Finset.mem_insert.mp hm₂ with rfl | h2
          · exact absurd rfl hne
          · have hnh := (Finset.mem_sdiff.mp (hS'_sub h2)).2
            simp only [hit, touch, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hnh
            push Not at hnh
            exact ⟨hnh.1.1.symm, hnh.1.2.symm, hnh.2.1.symm, hnh.2.2.symm⟩
          · have hnh := (Finset.mem_sdiff.mp (hS'_sub h1)).2
            simp only [hit, touch, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hnh
            push Not at hnh
            exact ⟨hnh.1.1, hnh.2.1, hnh.1.2, hnh.2.2⟩
          · exact hS'_disj m₁ h1 m₂ h2 hne
  exact hgen A.card A (le_refl _)

/-- Deterministic Hall condition from minimum safe degrees and no large empty block. -/
private lemma hall_of_min_deg_and_no_empty_block {h : ℕ}
    (Safe : Fin h → Fin h → Prop) [DecidableRel Safe]
    (hdeg_L : ∀ m : Fin h, (5 : ℝ) / 100 * (h : ℝ) ≤
      ((Finset.univ.filter fun w : Fin h => Safe m w).card : ℝ))
    (hdeg_R : ∀ w : Fin h, (1 : ℝ) / 100 * (h : ℝ) ≤
      ((Finset.univ.filter fun m : Fin h => Safe m w).card : ℝ))
    (hno_empty : ∀ (S T : Finset (Fin h)),
      h < S.card + T.card →
      (1 : ℝ) / 100 * (h : ℝ) ≤ (S.card : ℝ) →
      (1 : ℝ) / 100 * (h : ℝ) ≤ (T.card : ℝ) →
      ∃ m ∈ S, ∃ w ∈ T, Safe m w) :
    ∃ f : Fin h ≃ Fin h, ∀ w : Fin h, Safe (f w) w := by
  classical
  suffices hhall : ∀ S : Finset (Fin h),
      letI := Classical.decPred fun w : Fin h => ∃ m ∈ S, Safe m w
      S.card ≤ (Finset.univ.filter fun w : Fin h => ∃ m ∈ S, Safe m w).card by
    obtain ⟨g, hg⟩ := bipartite_hall_matching (rfl : Fintype.card (Fin h) = Fintype.card (Fin h))
      Safe hhall
    exact ⟨g.symm, fun w => by simpa using hg (g.symm w)⟩
  intro S
  by_contra hlt
  push Not at hlt
  let N : Finset (Fin h) := Finset.univ.filter fun w : Fin h => ∃ m ∈ S, Safe m w
  have hN_lt : N.card < S.card := by
    have hcard_eq : (@Finset.filter (Fin h) (fun w => ∃ m ∈ S, Safe m w)
        (Classical.decPred _) Finset.univ).card = N.card := by congr 1; ext w; simp [N]
    omega
  have hS_ne : S.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨m₀, hm₀⟩ := hS_ne
  have hS_big : (5 : ℝ) / 100 * (h : ℝ) < (S.card : ℝ) := by
    have hsub : (Finset.univ.filter fun w : Fin h => Safe m₀ w) ⊆ N := fun w hw =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, m₀, hm₀, (Finset.mem_filter.mp hw).2⟩
    have h1 : (Finset.univ.filter fun w : Fin h => Safe m₀ w).card ≤ N.card := Finset.card_le_card hsub
    have h2 : ((Finset.univ.filter fun w : Fin h => Safe m₀ w).card : ℝ) ≤ (N.card : ℝ) := by
      exact_mod_cast h1
    have h3 : (N.card : ℝ) < (S.card : ℝ) := by exact_mod_cast hN_lt
    linarith [hdeg_L m₀]
  let T : Finset (Fin h) := Finset.univ \ N
  have hT_card : T.card = h - N.card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ N), Finset.card_univ, Fintype.card_fin]
  have hST_gt : h < S.card + T.card := by
    have hN_le : N.card ≤ h := by simpa only [Fintype.card_fin] using Finset.card_le_univ N
    omega
  have hno_edge : ∀ m ∈ S, ∀ w ∈ T, ¬ Safe m w := by
    intro m hm w hw hsafe
    exact (Finset.mem_sdiff.mp hw).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, m, hm, hsafe⟩)
  have hT_ne : T.Nonempty := by
    have hS_le : S.card ≤ h := by simpa only [Fintype.card_fin] using Finset.card_le_univ S
    exact Finset.card_pos.mp (by omega)
  obtain ⟨w₀, hw₀⟩ := hT_ne
  have hS_le_compl : (S.card : ℝ) ≤ (99 : ℝ) / 100 * (h : ℝ) := by
    have hsub : (Finset.univ.filter fun m : Fin h => Safe m w₀) ⊆ Finset.univ \ S := by
      intro m hm
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hmS =>
        hno_edge m hmS w₀ hw₀ (Finset.mem_filter.mp hm).2⟩
    have h1 : (Finset.univ.filter fun m : Fin h => Safe m w₀).card ≤ h - S.card := by
      have := Finset.card_le_card hsub
      rwa [Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ, Fintype.card_fin] at this
    have hS_le : S.card ≤ h := by simpa only [Fintype.card_fin] using Finset.card_le_univ S
    have h2 : ((Finset.univ.filter fun m : Fin h => Safe m w₀).card : ℝ) ≤ (h : ℝ) - (S.card : ℝ) := by
      have hr : ((Finset.univ.filter fun m : Fin h => Safe m w₀).card : ℝ) ≤ ((h - S.card : ℕ) : ℝ) := by
        exact_mod_cast h1
      rwa [Nat.cast_sub hS_le] at hr
    linarith [hdeg_R w₀]
  have hT_big : (1 : ℝ) / 100 * (h : ℝ) ≤ (T.card : ℝ) := by
    have hN_lt_r : (N.card : ℝ) < (S.card : ℝ) := by exact_mod_cast hN_lt
    have hN_le : N.card ≤ h := by simpa only [Fintype.card_fin] using Finset.card_le_univ N
    have hT_r : (T.card : ℝ) = (h : ℝ) - (N.card : ℝ) := by
      rw [hT_card, Nat.cast_sub hN_le]
    linarith
  obtain ⟨m, hm, w, hw, hsafe⟩ := hno_empty S T hST_gt (by linarith) hT_big
  exact hno_edge m hm w hw hsafe

/-- Part (A) of the joint probabilistic event: `G₁` semidegree & out-codegree failure `< 1/12`. -/
private lemma prob_badG1_lt {n h : ℕ} {P : KSHierarchy}
    (Hstar : Digraph (Fin n)) (p1 p2 : ℝ) (pSpoke : Fin h → ℝ)
    (μ : FinProb (KSDigraphOutcome n h))
    (hμ_w : ∀ ω, μ.weight ω = ksDigraphWeight p1 p2 pSpoke ω)
    (hε_100 : P.ε_KS ≤ (1 : ℝ) / 100)
    (hn_ge1 : 1 ≤ n) (hh_pos : 0 < h)
    (hh_le_n : (h : ℝ) ≤ (n : ℝ))
    (hp1_lo : (46 : ℝ) / 100 ≤ p1) (hp1_hi : p1 ≤ (50 : ℝ) / 100)
    (hTyp : Hstar.IsTypicalOrientation h P.ε_KS P.t_KS)
    (hn_c : 73 * 6 / (P.ε_KS ^ 2 / 2) ^ 3 ≤ (n : ℝ)) :
    let p : ℝ := p1 * ((h : ℝ) / (n : ℝ))
    μ.prob (fun ω =>
      (∃ u : Fin n, P.ε_KS * (n : ℝ) ≤ |((ksG1 Hstar ω).outDeg u : ℝ) - p * (n : ℝ)|) ∨
      (∃ u : Fin n, P.ε_KS * (n : ℝ) ≤ |((ksG1 Hstar ω).inDeg u : ℝ) - p * (n : ℝ)|) ∨
      (∃ u : Fin n, ∃ w : Fin n, u ≠ w ∧
        (p ^ 2 + 4 * P.ε_KS) * (n : ℝ) <
          ((@Finset.filter (Fin n) (fun v => (ksG1 Hstar ω).Adj u v ∧ (ksG1 Hstar ω).Adj w v)
            (Classical.decPred _) Finset.univ).card : ℝ))) < (1 : ℝ) / 12 := by
  classical
  intro p
  have hε_pos : 0 < P.ε_KS := P.hε_pos
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hh_pos_r : (0 : ℝ) < (h : ℝ) := by exact_mod_cast hh_pos
  have hp1_0 : 0 ≤ p1 := by linarith
  have hp1_1 : p1 ≤ 1 := by linarith
  have hp_le1 : p ≤ 1 := by
    dsimp only [p]
    have h1 : (h : ℝ) / (n : ℝ) ≤ 1 := (div_le_one hn_pos).mpr hh_le_n
    calc p1 * ((h : ℝ) / (n : ℝ)) ≤ 1 * 1 := mul_le_mul hp1_1 h1 (by positivity) (by norm_num)
      _ = 1 := one_mul 1
  set c1 : ℝ := P.ε_KS ^ 2 / 2
  have hc1 : 0 < c1 := by positivity
  let μ1 := bernoulliProd (fun _ : Fin n × Fin n => p1) (fun _ => hp1_0) (fun _ => hp1_1)
  have hExp_small : 2 * Real.exp (-(c1 * (n : ℝ))) < (1 : ℝ) / (36 * (n : ℝ) ^ 2) := by
    have h1 : (c1 * (n : ℝ)) ^ 3 / (6 : ℝ) ≤ Real.exp (c1 * (n : ℝ)) := by
      simpa [Nat.factorial] using exp_ge_pow_div_fact (by positivity : 0 ≤ c1 * (n : ℝ)) 3
    have h3 : 73 * 6 ≤ c1 ^ 3 * (n : ℝ) := by
      rw [div_le_iff₀ (pow_pos hc1 3)] at hn_c; linarith
    have hn2 : 0 < (n : ℝ) ^ 2 := pow_pos hn_pos 2
    have h4 : 72 * 6 * (n : ℝ) ^ 2 < c1 ^ 3 * (n : ℝ) ^ 3 := by
      have hmul := mul_le_mul_of_nonneg_right h3 (le_of_lt hn2)
      have hlt : 72 * 6 * (n : ℝ) ^ 2 < 73 * 6 * (n : ℝ) ^ 2 := by linarith
      have hpow : c1 ^ 3 * (n : ℝ) * (n : ℝ) ^ 2 = c1 ^ 3 * (n : ℝ) ^ 3 := by ring
      linarith
    have hmul : 72 * (n : ℝ) ^ 2 < (c1 * (n : ℝ)) ^ 3 / 6 := by rw [mul_pow]; linarith
    have hlt : 72 * (n : ℝ) ^ 2 < Real.exp (c1 * (n : ℝ)) := lt_of_lt_of_le hmul h1
    rw [Real.exp_neg, lt_div_iff₀ (by positivity)]
    have hdiv : 2 * (36 * (n : ℝ) ^ 2) * (Real.exp (c1 * (n : ℝ)))⁻¹ < 1 := by
      rw [← div_eq_mul_inv, div_lt_one (Real.exp_pos _)]; linarith
    linarith
  have hout_tail : ∀ u : Fin n,
      μ.prob (fun ω => P.ε_KS * (n : ℝ) ≤ |((ksG1 Hstar ω).outDeg u : ℝ) - p * (n : ℝ)|) ≤
        2 * Real.exp (-(c1 * (n : ℝ))) := by
    intro u
    let S_e := (Finset.univ.filter fun v : Fin n => Hstar.Adj u v).image (fun v => (u, v))
    let E1 (b : Fin n × Fin n → Bool) : Prop :=
      P.ε_KS * (n : ℝ) ≤ |∑ e ∈ S_e, (1 : ℝ) * ((if b e then (1 : ℝ) else 0) - p1)|
    have hcardH : (Finset.univ.filter fun v : Fin n => Hstar.Adj u v).card = h := by
      have hreg := (hTyp.2.1 u).1; unfold Digraph.outDeg at hreg; convert hreg using 1
    have hEq : (fun ω : KSDigraphOutcome n h =>
        P.ε_KS * (n : ℝ) ≤ |((ksG1 Hstar ω).outDeg u : ℝ) - p * (n : ℝ)|) =
        (fun ω => E1 (fun e => decide (ω.1 e = 0))) := by
      funext ω; apply propext
      have hsum_eq : ∑ e ∈ S_e, (1 : ℝ) * ((if decide (ω.1 e = 0) then (1 : ℝ) else 0) - p1) =
          ((ksG1 Hstar ω).outDeg u : ℝ) - p * (n : ℝ) := by
        dsimp only [S_e]
        rw [Finset.sum_image (fun v₁ _ v₂ _ h => (Prod.mk.inj h).2)]
        simp only [one_mul, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hcardH]
        have hp_eq : (h : ℝ) * p1 = p * (n : ℝ) := by dsimp only [p]; field_simp
        rw [hp_eq]
        congr 1
        rw [Finset.sum_boole]
        unfold Digraph.outDeg ksG1
        have hfc : ((Finset.univ.filter fun v : Fin n => Hstar.Adj u v).filter
            (fun v => decide (ω.1 (u, v) = 0) = true)).card =
            (@Finset.filter (Fin n) (fun v => Hstar.Adj u v ∧ ω.1 (u, v) = 0)
              (Classical.decPred _) Finset.univ).card := by congr 1; ext v; simp
        exact_mod_cast hfc
      simp only [E1, hsum_eq]
    rw [hEq, ksDigraph_prob_arc_indicator (0 : Fin 3) hp1_0 hp1_1 (by simp) μ hμ_w E1]
    have hS_card : S_e.card = h := by
      rw [Finset.card_image_of_injective _ (fun a b h => (Prod.mk.inj h).2)]; exact hcardH
    have hV : ∑ _e ∈ S_e, (1 : ℝ) ^ 2 = (h : ℝ) := by simp [hS_card]
    have hbh := bernoulliProd_hoeffding_weighted (fun _ : Fin n × Fin n => p1)
      (fun _ => hp1_0) (fun _ => hp1_1) S_e (fun _ => (1 : ℝ)) (mul_pos hε_pos hn_pos)
      (by rw [hV]; exact hh_pos_r)
    rw [hV] at hbh
    have hexp_le : Real.exp (-((P.ε_KS * (n : ℝ)) ^ 2) / (2 * (h : ℝ))) ≤
        Real.exp (-(c1 * (n : ℝ))) := by
      apply Real.exp_le_exp.mpr
      have hdiv := div_le_div_of_nonneg_left (sq_nonneg (P.ε_KS * (n : ℝ)))
        (by positivity : 0 < 2 * (h : ℝ)) (by linarith : 2 * (h : ℝ) ≤ 2 * (n : ℝ))
      have hc1_eq : (P.ε_KS * (n : ℝ)) ^ 2 / (2 * (n : ℝ)) = c1 * (n : ℝ) := by
        dsimp only [c1]; field_simp
      rw [neg_div]; linarith
    exact le_trans hbh (by linarith)
  have hin_tail : ∀ u : Fin n,
      μ.prob (fun ω => P.ε_KS * (n : ℝ) ≤ |((ksG1 Hstar ω).inDeg u : ℝ) - p * (n : ℝ)|) ≤
        2 * Real.exp (-(c1 * (n : ℝ))) := by
    intro u
    let S_e := (Finset.univ.filter fun v : Fin n => Hstar.Adj v u).image (fun v => (v, u))
    let E1 (b : Fin n × Fin n → Bool) : Prop :=
      P.ε_KS * (n : ℝ) ≤ |∑ e ∈ S_e, (1 : ℝ) * ((if b e then (1 : ℝ) else 0) - p1)|
    have hcardH : (Finset.univ.filter fun v : Fin n => Hstar.Adj v u).card = h := by
      have hreg := (hTyp.2.1 u).2; unfold Digraph.inDeg at hreg; convert hreg using 1
    have hEq : (fun ω : KSDigraphOutcome n h =>
        P.ε_KS * (n : ℝ) ≤ |((ksG1 Hstar ω).inDeg u : ℝ) - p * (n : ℝ)|) =
        (fun ω => E1 (fun e => decide (ω.1 e = 0))) := by
      funext ω; apply propext
      have hsum_eq : ∑ e ∈ S_e, (1 : ℝ) * ((if decide (ω.1 e = 0) then (1 : ℝ) else 0) - p1) =
          ((ksG1 Hstar ω).inDeg u : ℝ) - p * (n : ℝ) := by
        dsimp only [S_e]
        rw [Finset.sum_image (fun v₁ _ v₂ _ h => (Prod.mk.inj h).1)]
        simp only [one_mul, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hcardH]
        have hp_eq : (h : ℝ) * p1 = p * (n : ℝ) := by dsimp only [p]; field_simp
        rw [hp_eq]
        congr 1
        rw [Finset.sum_boole]
        unfold Digraph.inDeg ksG1
        have hfc : ((Finset.univ.filter fun v : Fin n => Hstar.Adj v u).filter
            (fun v => decide (ω.1 (v, u) = 0) = true)).card =
            (@Finset.filter (Fin n) (fun v => Hstar.Adj v u ∧ ω.1 (v, u) = 0)
              (Classical.decPred _) Finset.univ).card := by congr 1; ext v; simp
        exact_mod_cast hfc
      simp only [E1, hsum_eq]
    rw [hEq, ksDigraph_prob_arc_indicator (0 : Fin 3) hp1_0 hp1_1 (by simp) μ hμ_w E1]
    have hS_card : S_e.card = h := by
      rw [Finset.card_image_of_injective _ (fun a b h => (Prod.mk.inj h).1)]; exact hcardH
    have hV : ∑ _e ∈ S_e, (1 : ℝ) ^ 2 = (h : ℝ) := by simp [hS_card]
    have hbh := bernoulliProd_hoeffding_weighted (fun _ : Fin n × Fin n => p1)
      (fun _ => hp1_0) (fun _ => hp1_1) S_e (fun _ => (1 : ℝ)) (mul_pos hε_pos hn_pos)
      (by rw [hV]; exact hh_pos_r)
    rw [hV] at hbh
    have hexp_le : Real.exp (-((P.ε_KS * (n : ℝ)) ^ 2) / (2 * (h : ℝ))) ≤
        Real.exp (-(c1 * (n : ℝ))) := by
      apply Real.exp_le_exp.mpr
      have hdiv := div_le_div_of_nonneg_left (sq_nonneg (P.ε_KS * (n : ℝ)))
        (by positivity : 0 < 2 * (h : ℝ)) (by linarith : 2 * (h : ℝ) ≤ 2 * (n : ℝ))
      have hc1_eq : (P.ε_KS * (n : ℝ)) ^ 2 / (2 * (n : ℝ)) = c1 * (n : ℝ) := by
        dsimp only [c1]; field_simp
      rw [neg_div]; linarith
    exact le_trans hbh (by linarith)
  have hcodeg_tail : ∀ u w : Fin n, u ≠ w →
      μ.prob (fun ω => (p ^ 2 + 4 * P.ε_KS) * (n : ℝ) <
        ((@Finset.filter (Fin n) (fun v => (ksG1 Hstar ω).Adj u v ∧ (ksG1 Hstar ω).Adj w v)
          (Classical.decPred _) Finset.univ).card : ℝ)) ≤
        2 * Real.exp (-(c1 * (n : ℝ))) := by
    intro u w huw
    let T : Finset (Fin n) := Finset.univ.filter fun v : Fin n => Hstar.Adj u v ∧ Hstar.Adj w v
    have hT_hi : (T.card : ℝ) ≤ ((1 + P.ε_KS) * ((h : ℝ) / (n : ℝ))) ^ 2 * (n : ℝ) := by
      have hspec := hTyp.2.2 {u, w} ∅ (Finset.disjoint_empty_right _)
        (by rw [Finset.union_empty, Finset.card_pair huw]; exact P.ht_ge)
      rw [Finset.union_empty, Finset.card_pair huw] at hspec
      have hcnt : Hstar.commonSignedCount {u, w} ∅ = T.card := by
        unfold Digraph.commonSignedCount; congr 1; ext v; simp [T]
      simpa [hcnt, Fintype.card_fin] using hspec.2
    have hmean_hi : (T.card : ℝ) * p1 ^ 2 ≤ (p ^ 2 + 3 * P.ε_KS) * (n : ℝ) := by
      have h1 : (T.card : ℝ) * p1 ^ 2 ≤ (((1 + P.ε_KS) * ((h : ℝ) / (n : ℝ))) ^ 2 * (n : ℝ)) * p1 ^ 2 :=
        mul_le_mul_of_nonneg_right hT_hi (sq_nonneg p1)
      have h2 : (((1 + P.ε_KS) * ((h : ℝ) / (n : ℝ))) ^ 2 * (n : ℝ)) * p1 ^ 2 =
          (1 + P.ε_KS) ^ 2 * p ^ 2 * (n : ℝ) := by dsimp only [p]; ring
      have h3 : (1 + P.ε_KS) ^ 2 * p ^ 2 ≤ p ^ 2 + 3 * P.ε_KS := by
        have hp2 : p ^ 2 ≤ 1 := by
          have : 0 ≤ p := by dsimp only [p]; positivity
          calc p ^ 2 = p * p := sq p
            _ ≤ 1 * 1 := mul_le_mul hp_le1 hp_le1 this (by norm_num)
            _ = 1 := one_mul 1
        have hε2 : P.ε_KS ^ 2 ≤ P.ε_KS := by
          calc P.ε_KS ^ 2 = P.ε_KS * P.ε_KS := sq P.ε_KS
            _ ≤ P.ε_KS * 1 := mul_le_mul_of_nonneg_left (by linarith) (le_of_lt hε_pos)
            _ = P.ε_KS := mul_one _
        have h4 : (2 * P.ε_KS + P.ε_KS ^ 2) * p ^ 2 ≤ (2 * P.ε_KS + P.ε_KS ^ 2) * 1 :=
          mul_le_mul_of_nonneg_left hp2 (by positivity)
        linarith
      have h4 := mul_le_mul_of_nonneg_right h3 (le_of_lt hn_pos)
      linarith
    by_cases hT0 : T.card = 0
    · have hemp : T = ∅ := Finset.card_eq_zero.mp hT0
      have hzero : ∀ ω : KSDigraphOutcome n h, ¬ ((p ^ 2 + 4 * P.ε_KS) * (n : ℝ) <
          ((@Finset.filter (Fin n) (fun v => (ksG1 Hstar ω).Adj u v ∧ (ksG1 Hstar ω).Adj w v)
            (Classical.decPred _) Finset.univ).card : ℝ)) := by
        intro ω
        have hsub : (@Finset.filter (Fin n) (fun v => (ksG1 Hstar ω).Adj u v ∧ (ksG1 Hstar ω).Adj w v)
            (Classical.decPred _) Finset.univ) = ∅ := by
          ext v
          rw [@Finset.mem_filter _ _ (Classical.decPred _)]
          simp only [Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
          dsimp only [ksG1]
          rintro ⟨⟨h1, _⟩, ⟨h2, _⟩⟩
          have hvT : v ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2⟩
          rw [hemp] at hvT; exact Finset.notMem_empty v hvT
        rw [hsub]; simp; positivity
      calc μ.prob _ ≤ μ.prob (fun _ => False) := μ.prob_mono fun ω h => (hzero ω h).elim
        _ = 0 := by unfold FinProb.prob; simp
        _ ≤ 2 * Real.exp (-(c1 * (n : ℝ))) := by positivity
    · have hTpos : 0 < T.card := Nat.pos_of_ne_zero hT0
      let B (v : Fin n) : Finset (Fin n × Fin n) := {(u, v), (w, v)}
      have hB_disj : (T : Set (Fin n)).PairwiseDisjoint B := by
        intro v₁ _ v₂ _ hne
        change Disjoint (B v₁) (B v₂)
        rw [Finset.disjoint_left]
        intro e he1 he2
        simp only [B, Finset.mem_insert, Finset.mem_singleton] at he1 he2
        rcases he1 with rfl | rfl <;> rcases he2 with h | h <;> exact hne (Prod.mk.inj h).2
      have hB_card : ∀ v ∈ T, (B v).card = 2 := fun v _ =>
        Finset.card_pair (fun h => huw (Prod.mk.inj h).1)
      let E1 (b : Fin n × Fin n → Bool) : Prop :=
        P.ε_KS * (n : ℝ) ≤ |∑ v ∈ T, ((if ∀ e ∈ B v, b e = true then (1 : ℝ) else 0) -
          ∏ _e ∈ B v, p1)|
      have hmono : ∀ ω : KSDigraphOutcome n h, ((p ^ 2 + 4 * P.ε_KS) * (n : ℝ) <
          ((@Finset.filter (Fin n) (fun v => (ksG1 Hstar ω).Adj u v ∧ (ksG1 Hstar ω).Adj w v)
            (Classical.decPred _) Finset.univ).card : ℝ)) →
          E1 (fun e => decide (ω.1 e = 0)) := by
        intro ω hgt
        dsimp only [E1]
        have hsum_eq : ∑ v ∈ T, ((if ∀ e ∈ B v, decide (ω.1 e = 0) = true then (1 : ℝ) else 0) -
              ∏ _e ∈ B v, p1) =
            ((@Finset.filter (Fin n) (fun v => (ksG1 Hstar ω).Adj u v ∧ (ksG1 Hstar ω).Adj w v)
              (Classical.decPred _) Finset.univ).card : ℝ) - (T.card : ℝ) * p1 ^ 2 := by
          rw [Finset.sum_sub_distrib, Finset.sum_boole]
          congr 1
          · have hfc : (T.filter fun v => ∀ e ∈ B v, decide (ω.1 e = 0) = true).card =
                (@Finset.filter (Fin n) (fun v => (ksG1 Hstar ω).Adj u v ∧ (ksG1 Hstar ω).Adj w v)
                  (Classical.decPred _) Finset.univ).card := by
              congr 1; ext v
              rw [Finset.mem_filter, @Finset.mem_filter _ _ (Classical.decPred _)]
              simp only [T, B, ksG1, Finset.mem_filter, Finset.mem_univ, true_and,
                Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq, decide_eq_true_eq]
              tauto
            exact_mod_cast hfc
          · rw [Finset.sum_congr rfl fun v hv => by rw [Finset.prod_const, hB_card v hv]]
            simp
        rw [hsum_eq]
        exact le_trans (by linarith) (le_abs_self _)
      calc μ.prob _ ≤ μ.prob (fun ω => E1 (fun e => decide (ω.1 e = 0))) := μ.prob_mono hmono
        _ = μ1.prob E1 := ksDigraph_prob_arc_indicator (0 : Fin 3) hp1_0 hp1_1 (by simp) μ hμ_w E1
        _ ≤ 2 * Real.exp (-((P.ε_KS * (n : ℝ)) ^ 2) / (2 * (T.card : ℝ))) := by
            have hbh := bernoulliProd_block_hoeffding (fun _ : Fin n × Fin n => p1)
              (fun _ => hp1_0) (fun _ => hp1_1) T hTpos B hB_disj (fun _ _ => true)
              (mul_pos hε_pos hn_pos)
            simpa [E1, μ1] using hbh
        _ ≤ 2 * Real.exp (-(c1 * (n : ℝ))) := by
            have hT_le_n : (T.card : ℝ) ≤ (n : ℝ) := by
              exact_mod_cast (by simpa only [Fintype.card_fin] using Finset.card_le_univ T)
            have hTpos_r : (0 : ℝ) < (T.card : ℝ) := by exact_mod_cast hTpos
            have hdiv := div_le_div_of_nonneg_left (sq_nonneg (P.ε_KS * (n : ℝ)))
              (by positivity : 0 < 2 * (T.card : ℝ)) (by linarith : 2 * (T.card : ℝ) ≤ 2 * (n : ℝ))
            have hc1_eq : (P.ε_KS * (n : ℝ)) ^ 2 / (2 * (n : ℝ)) = c1 * (n : ℝ) := by
              dsimp only [c1]; field_simp
            have hexp : Real.exp (-((P.ε_KS * (n : ℝ)) ^ 2) / (2 * (T.card : ℝ))) ≤
                Real.exp (-(c1 * (n : ℝ))) :=
              Real.exp_le_exp.mpr (by rw [neg_div]; linarith)
            linarith
  have hb1 : μ.prob (fun ω => ∃ u : Fin n, P.ε_KS * (n : ℝ) ≤ |((ksG1 Hstar ω).outDeg u : ℝ) - p * (n : ℝ)|) ≤
      (n : ℝ) * (2 * Real.exp (-(c1 * (n : ℝ)))) := by
    have hu := μ.prob_exists_le_sum (Finset.univ : Finset (Fin n))
      (fun u ω => P.ε_KS * (n : ℝ) ≤ |((ksG1 Hstar ω).outDeg u : ℝ) - p * (n : ℝ)|)
    exact le_trans (by simpa using hu) (by
      calc ∑ u : Fin n, _ ≤ ∑ _u : Fin n, (2 * Real.exp (-(c1 * (n : ℝ)))) :=
            Finset.sum_le_sum fun u _ => hout_tail u
        _ = (n : ℝ) * (2 * Real.exp (-(c1 * (n : ℝ)))) := by simp)
  have hb2 : μ.prob (fun ω => ∃ u : Fin n, P.ε_KS * (n : ℝ) ≤ |((ksG1 Hstar ω).inDeg u : ℝ) - p * (n : ℝ)|) ≤
      (n : ℝ) * (2 * Real.exp (-(c1 * (n : ℝ)))) := by
    have hu := μ.prob_exists_le_sum (Finset.univ : Finset (Fin n))
      (fun u ω => P.ε_KS * (n : ℝ) ≤ |((ksG1 Hstar ω).inDeg u : ℝ) - p * (n : ℝ)|)
    exact le_trans (by simpa using hu) (by
      calc ∑ u : Fin n, _ ≤ ∑ _u : Fin n, (2 * Real.exp (-(c1 * (n : ℝ)))) :=
            Finset.sum_le_sum fun u _ => hin_tail u
        _ = (n : ℝ) * (2 * Real.exp (-(c1 * (n : ℝ)))) := by simp)
  have hb3 : μ.prob (fun ω => ∃ u : Fin n, ∃ w : Fin n, u ≠ w ∧
        (p ^ 2 + 4 * P.ε_KS) * (n : ℝ) <
          ((@Finset.filter (Fin n) (fun v => (ksG1 Hstar ω).Adj u v ∧ (ksG1 Hstar ω).Adj w v)
            (Classical.decPred _) Finset.univ).card : ℝ)) ≤
      (n : ℝ) ^ 2 * (2 * Real.exp (-(c1 * (n : ℝ)))) := by
    let pairs := (Finset.univ : Finset (Fin n × Fin n)).filter fun q => q.1 ≠ q.2
    have hmono : μ.prob (fun ω => ∃ u : Fin n, ∃ w : Fin n, u ≠ w ∧
          (p ^ 2 + 4 * P.ε_KS) * (n : ℝ) <
            ((@Finset.filter (Fin n) (fun v => (ksG1 Hstar ω).Adj u v ∧ (ksG1 Hstar ω).Adj w v)
              (Classical.decPred _) Finset.univ).card : ℝ)) ≤
        μ.prob (fun ω => ∃ q ∈ pairs,
          (p ^ 2 + 4 * P.ε_KS) * (n : ℝ) <
            ((@Finset.filter (Fin n) (fun v => (ksG1 Hstar ω).Adj q.1 v ∧ (ksG1 Hstar ω).Adj q.2 v)
              (Classical.decPred _) Finset.univ).card : ℝ)) := by
      apply μ.prob_mono
      rintro ω ⟨u, w, huw, hgt⟩
      exact ⟨(u, w), Finset.mem_filter.mpr ⟨Finset.mem_univ _, huw⟩, hgt⟩
    have hu := μ.prob_exists_le_sum pairs (fun q ω =>
      (p ^ 2 + 4 * P.ε_KS) * (n : ℝ) <
        ((@Finset.filter (Fin n) (fun v => (ksG1 Hstar ω).Adj q.1 v ∧ (ksG1 Hstar ω).Adj q.2 v)
          (Classical.decPred _) Finset.univ).card : ℝ))
    have hcard_p : (pairs.card : ℝ) ≤ (n : ℝ) ^ 2 := by
      have : pairs.card ≤ n * n := by
        simpa [Fintype.card_prod, Fintype.card_fin] using Finset.card_le_univ pairs
      have hr : (pairs.card : ℝ) ≤ (n : ℝ) * (n : ℝ) := by exact_mod_cast this
      linarith [sq (n : ℝ)]
    calc μ.prob _ ≤ ∑ q ∈ pairs, μ.prob _ := le_trans hmono hu
      _ ≤ ∑ _q ∈ pairs, (2 * Real.exp (-(c1 * (n : ℝ)))) :=
          Finset.sum_le_sum fun q hq => hcodeg_tail q.1 q.2 (Finset.mem_filter.mp hq).2
      _ = (pairs.card : ℝ) * (2 * Real.exp (-(c1 * (n : ℝ)))) := by simp
      _ ≤ (n : ℝ) ^ 2 * (2 * Real.exp (-(c1 * (n : ℝ)))) :=
          mul_le_mul_of_nonneg_right hcard_p (by positivity)
  have htot := le_trans (μ.prob_or_le _ _)
    (add_le_add hb1 (le_trans (μ.prob_or_le _ _) (add_le_add hb2 hb3)))
  have hcoef : (n : ℝ) + (n : ℝ) + (n : ℝ) ^ 2 ≤ 3 * (n : ℝ) ^ 2 := by
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_ge1
    have hle_sq : (n : ℝ) ≤ (n : ℝ) ^ 2 := by
      calc (n : ℝ) = (n : ℝ) * 1 := (mul_one _).symm
        _ ≤ (n : ℝ) * (n : ℝ) := mul_le_mul_of_nonneg_left hn1 (le_of_lt hn_pos)
        _ = (n : ℝ) ^ 2 := (sq _).symm
    linarith
  have hprod_lt : (3 * (n : ℝ) ^ 2) * (2 * Real.exp (-(c1 * (n : ℝ)))) < (1 : ℝ) / 12 := by
    have hmul := mul_lt_mul_of_pos_left hExp_small (by positivity : 0 < 3 * (n : ℝ) ^ 2)
    have hsimp : 3 * (n : ℝ) ^ 2 * ((1 : ℝ) / (36 * (n : ℝ) ^ 2)) = (1 : ℝ) / 12 := by
      field_simp; ring
    linarith
  have hle_prod : ((n : ℝ) + (n : ℝ) + (n : ℝ) ^ 2) * (2 * Real.exp (-(c1 * (n : ℝ)))) ≤
      (3 * (n : ℝ) ^ 2) * (2 * Real.exp (-(c1 * (n : ℝ)))) :=
    mul_le_mul_of_nonneg_right hcoef (by positivity)
  linarith

/-- Part (B) of the joint probabilistic event: unallocated host arc degree failure `< 1/12`. -/
private lemma prob_badUnalloc_lt {n h : ℕ} {P : KSHierarchy}
    (Hstar : Digraph (Fin n)) (p1 p2 : ℝ) (pSpoke : Fin h → ℝ)
    (μ : FinProb (KSDigraphOutcome n h))
    (hμ_w : ∀ ω, μ.weight ω = ksDigraphWeight p1 p2 pSpoke ω)
    (hn_pos_nat : 0 < n) (hh_pos : 0 < h)
    (hh_hi : (h : ℝ) ≤ (50 : ℝ) / 100 * (n : ℝ))
    (hp1_0 : 0 ≤ p1) (hp2_pos : 0 < p2) (hp12_le : p1 + p2 ≤ 1) (hun_le : 1 - p1 - p2 ≤ P.η_KS)
    (hTyp : Hstar.IsTypicalOrientation h P.ε_KS P.t_KS)
    (hn_c : 49 * 2 / (P.η_KS ^ 2 / 8) ^ 2 ≤ (n : ℝ)) :
    μ.prob (fun ω =>
      (∃ x : Fin n, P.η_KS * (n : ℝ) <
        (((@Finset.filter (Fin n) (fun y => Hstar.Adj x y ∧ ω.1 (x, y) = 2)
          (Classical.decPred _) Finset.univ).card : ℕ) : ℝ)) ∨
      (∃ x : Fin n, P.η_KS * (n : ℝ) <
        (((@Finset.filter (Fin n) (fun y => Hstar.Adj y x ∧ ω.1 (y, x) = 2)
          (Classical.decPred _) Finset.univ).card : ℕ) : ℝ))) < (1 : ℝ) / 12 := by
  classical
  have hη_pos : 0 < P.η_KS := P.hη_pos
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos_nat
  have hh_pos_r : (0 : ℝ) < (h : ℝ) := by exact_mod_cast hh_pos
  let p_un : ℝ := 1 - p1 - p2
  have hpu0 : 0 ≤ p_un := by dsimp only [p_un]; linarith
  have hpu1 : p_un ≤ 1 := by dsimp only [p_un]; linarith
  set c_un : ℝ := P.η_KS ^ 2 / 8
  have hcun : 0 < c_un := by positivity
  have hExp_un : 2 * Real.exp (-(c_un * (n : ℝ))) < (1 : ℝ) / (24 * (n : ℝ)) := by
    have h1 : (c_un * (n : ℝ)) ^ 2 / (2 : ℝ) ≤ Real.exp (c_un * (n : ℝ)) := by
      simpa [Nat.factorial] using exp_ge_pow_div_fact (by positivity : 0 ≤ c_un * (n : ℝ)) 2
    have h3 : 49 * 2 ≤ c_un ^ 2 * (n : ℝ) := by
      rw [div_le_iff₀ (pow_pos hcun 2)] at hn_c; linarith
    have h4 : 48 * 2 * (n : ℝ) < c_un ^ 2 * (n : ℝ) ^ 2 := by
      have hmul := mul_le_mul_of_nonneg_right h3 (le_of_lt hn_pos)
      have hlt : 48 * 2 * (n : ℝ) < 49 * 2 * (n : ℝ) := by linarith
      have hsq : c_un ^ 2 * (n : ℝ) * (n : ℝ) = c_un ^ 2 * (n : ℝ) ^ 2 := by ring
      linarith
    have hmul : 48 * (n : ℝ) < (c_un * (n : ℝ)) ^ 2 / 2 := by rw [mul_pow]; linarith
    have hlt : 48 * (n : ℝ) < Real.exp (c_un * (n : ℝ)) := lt_of_lt_of_le hmul h1
    rw [Real.exp_neg, lt_div_iff₀ (by positivity)]
    have hdiv : 2 * (24 * (n : ℝ)) * (Real.exp (c_un * (n : ℝ)))⁻¹ < 1 := by
      rw [← div_eq_mul_inv, div_lt_one (Real.exp_pos _)]; linarith
    linarith
  have hun_mean : (h : ℝ) * p_un ≤ (1 : ℝ) / 2 * P.η_KS * (n : ℝ) := by
    have h1 : (h : ℝ) * p_un ≤ (1 / 2 * (n : ℝ)) * P.η_KS :=
      mul_le_mul (by linarith) hun_le hpu0 (by positivity)
    linarith
  have hun_out : ∀ x : Fin n,
      μ.prob (fun ω => P.η_KS * (n : ℝ) <
        (((@Finset.filter (Fin n) (fun y => Hstar.Adj x y ∧ ω.1 (x, y) = 2)
          (Classical.decPred _) Finset.univ).card : ℕ) : ℝ)) ≤
        2 * Real.exp (-(c_un * (n : ℝ))) := by
    intro x
    let S_e := (Finset.univ.filter fun y : Fin n => Hstar.Adj x y).image (fun y => (x, y))
    let E1 (b : Fin n × Fin n → Bool) : Prop :=
      (1 : ℝ) / 2 * P.η_KS * (n : ℝ) ≤ |∑ e ∈ S_e, (1 : ℝ) * ((if b e then (1 : ℝ) else 0) - p_un)|
    have hcardH : (Finset.univ.filter fun y : Fin n => Hstar.Adj x y).card = h := by
      have hreg := (hTyp.2.1 x).1; unfold Digraph.outDeg at hreg; convert hreg using 1
    have hS_card : S_e.card = h := by
      rw [Finset.card_image_of_injective _ (fun a b h => (Prod.mk.inj h).2)]; exact hcardH
    have hmono : ∀ ω : KSDigraphOutcome n h, (P.η_KS * (n : ℝ) <
          (((@Finset.filter (Fin n) (fun y => Hstar.Adj x y ∧ ω.1 (x, y) = 2)
            (Classical.decPred _) Finset.univ).card : ℕ) : ℝ)) →
          E1 (fun e => decide (ω.1 e = 2)) := by
      intro ω hgt
      dsimp only [E1]
      have hsum_eq : ∑ e ∈ S_e, (1 : ℝ) * ((if decide (ω.1 e = 2) then (1 : ℝ) else 0) - p_un) =
          (((@Finset.filter (Fin n) (fun y => Hstar.Adj x y ∧ ω.1 (x, y) = 2)
            (Classical.decPred _) Finset.univ).card : ℕ) : ℝ) - (h : ℝ) * p_un := by
        dsimp only [S_e]
        rw [Finset.sum_image (fun v₁ _ v₂ _ h => (Prod.mk.inj h).2)]
        simp only [one_mul, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hcardH]
        congr 1
        rw [Finset.sum_boole]
        have hfc : ((Finset.univ.filter fun y : Fin n => Hstar.Adj x y).filter
            (fun y => decide (ω.1 (x, y) = 2) = true)).card =
            (@Finset.filter (Fin n) (fun y => Hstar.Adj x y ∧ ω.1 (x, y) = 2)
              (Classical.decPred _) Finset.univ).card := by congr 1; ext y; simp
        exact_mod_cast hfc
      rw [hsum_eq]
      exact le_trans (by linarith) (le_abs_self _)
    have hV : ∑ _e ∈ S_e, (1 : ℝ) ^ 2 = (h : ℝ) := by simp [hS_card]
    calc μ.prob _ ≤ μ.prob (fun ω => E1 (fun e => decide (ω.1 e = 2))) := μ.prob_mono hmono
      _ = (bernoulliProd (fun _ : Fin n × Fin n => p_un) (fun _ => hpu0) (fun _ => hpu1)).prob E1 :=
          ksDigraph_prob_arc_indicator (2 : Fin 3) hpu0 hpu1 (by simp [p_un]) μ hμ_w E1
      _ ≤ 2 * Real.exp (-(((1 : ℝ) / 2 * P.η_KS * (n : ℝ)) ^ 2) / (2 * (h : ℝ))) := by
          have hbh := bernoulliProd_hoeffding_weighted (fun _ : Fin n × Fin n => p_un)
            (fun _ => hpu0) (fun _ => hpu1) S_e (fun _ => (1 : ℝ))
            (δ := (1 : ℝ) / 2 * P.η_KS * (n : ℝ)) (by positivity)
            (by rw [hV]; exact hh_pos_r)
          rw [hV] at hbh; exact hbh
      _ ≤ 2 * Real.exp (-(c_un * (n : ℝ))) := by
          have hdiv := div_le_div_of_nonneg_left (sq_nonneg ((1 : ℝ) / 2 * P.η_KS * (n : ℝ)))
            (by positivity : 0 < 2 * (h : ℝ)) (by linarith : 2 * (h : ℝ) ≤ 2 * (n : ℝ))
          have hc_eq : ((1 : ℝ) / 2 * P.η_KS * (n : ℝ)) ^ 2 / (2 * (n : ℝ)) = c_un * (n : ℝ) := by
            dsimp only [c_un]; field_simp; ring
          have hexp : Real.exp (-(((1 : ℝ) / 2 * P.η_KS * (n : ℝ)) ^ 2) / (2 * (h : ℝ))) ≤
              Real.exp (-(c_un * (n : ℝ))) :=
            Real.exp_le_exp.mpr (by rw [neg_div]; linarith)
          linarith
  have hun_in : ∀ x : Fin n,
      μ.prob (fun ω => P.η_KS * (n : ℝ) <
        (((@Finset.filter (Fin n) (fun y => Hstar.Adj y x ∧ ω.1 (y, x) = 2)
          (Classical.decPred _) Finset.univ).card : ℕ) : ℝ)) ≤
        2 * Real.exp (-(c_un * (n : ℝ))) := by
    intro x
    let S_e := (Finset.univ.filter fun y : Fin n => Hstar.Adj y x).image (fun y => (y, x))
    let E1 (b : Fin n × Fin n → Bool) : Prop :=
      (1 : ℝ) / 2 * P.η_KS * (n : ℝ) ≤ |∑ e ∈ S_e, (1 : ℝ) * ((if b e then (1 : ℝ) else 0) - p_un)|
    have hcardH : (Finset.univ.filter fun y : Fin n => Hstar.Adj y x).card = h := by
      have hreg := (hTyp.2.1 x).2; unfold Digraph.inDeg at hreg; convert hreg using 1
    have hS_card : S_e.card = h := by
      rw [Finset.card_image_of_injective _ (fun a b h => (Prod.mk.inj h).1)]; exact hcardH
    have hmono : ∀ ω : KSDigraphOutcome n h, (P.η_KS * (n : ℝ) <
          (((@Finset.filter (Fin n) (fun y => Hstar.Adj y x ∧ ω.1 (y, x) = 2)
            (Classical.decPred _) Finset.univ).card : ℕ) : ℝ)) →
          E1 (fun e => decide (ω.1 e = 2)) := by
      intro ω hgt
      dsimp only [E1]
      have hsum_eq : ∑ e ∈ S_e, (1 : ℝ) * ((if decide (ω.1 e = 2) then (1 : ℝ) else 0) - p_un) =
          (((@Finset.filter (Fin n) (fun y => Hstar.Adj y x ∧ ω.1 (y, x) = 2)
            (Classical.decPred _) Finset.univ).card : ℕ) : ℝ) - (h : ℝ) * p_un := by
        dsimp only [S_e]
        rw [Finset.sum_image (fun v₁ _ v₂ _ h => (Prod.mk.inj h).1)]
        simp only [one_mul, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hcardH]
        congr 1
        rw [Finset.sum_boole]
        have hfc : ((Finset.univ.filter fun y : Fin n => Hstar.Adj y x).filter
            (fun y => decide (ω.1 (y, x) = 2) = true)).card =
            (@Finset.filter (Fin n) (fun y => Hstar.Adj y x ∧ ω.1 (y, x) = 2)
              (Classical.decPred _) Finset.univ).card := by congr 1; ext y; simp
        exact_mod_cast hfc
      rw [hsum_eq]
      exact le_trans (by linarith) (le_abs_self _)
    have hV : ∑ _e ∈ S_e, (1 : ℝ) ^ 2 = (h : ℝ) := by simp [hS_card]
    calc μ.prob _ ≤ μ.prob (fun ω => E1 (fun e => decide (ω.1 e = 2))) := μ.prob_mono hmono
      _ = (bernoulliProd (fun _ : Fin n × Fin n => p_un) (fun _ => hpu0) (fun _ => hpu1)).prob E1 :=
          ksDigraph_prob_arc_indicator (2 : Fin 3) hpu0 hpu1 (by simp [p_un]) μ hμ_w E1
      _ ≤ 2 * Real.exp (-(((1 : ℝ) / 2 * P.η_KS * (n : ℝ)) ^ 2) / (2 * (h : ℝ))) := by
          have hbh := bernoulliProd_hoeffding_weighted (fun _ : Fin n × Fin n => p_un)
            (fun _ => hpu0) (fun _ => hpu1) S_e (fun _ => (1 : ℝ))
            (δ := (1 : ℝ) / 2 * P.η_KS * (n : ℝ)) (by positivity)
            (by rw [hV]; exact hh_pos_r)
          rw [hV] at hbh; exact hbh
      _ ≤ 2 * Real.exp (-(c_un * (n : ℝ))) := by
          have hdiv := div_le_div_of_nonneg_left (sq_nonneg ((1 : ℝ) / 2 * P.η_KS * (n : ℝ)))
            (by positivity : 0 < 2 * (h : ℝ)) (by linarith : 2 * (h : ℝ) ≤ 2 * (n : ℝ))
          have hc_eq : ((1 : ℝ) / 2 * P.η_KS * (n : ℝ)) ^ 2 / (2 * (n : ℝ)) = c_un * (n : ℝ) := by
            dsimp only [c_un]; field_simp; ring
          have hexp : Real.exp (-(((1 : ℝ) / 2 * P.η_KS * (n : ℝ)) ^ 2) / (2 * (h : ℝ))) ≤
              Real.exp (-(c_un * (n : ℝ))) :=
            Real.exp_le_exp.mpr (by rw [neg_div]; linarith)
          linarith
  have hu1 := μ.prob_exists_le_sum (Finset.univ : Finset (Fin n)) (fun x ω =>
    P.η_KS * (n : ℝ) <
      (((@Finset.filter (Fin n) (fun y => Hstar.Adj x y ∧ ω.1 (x, y) = 2)
        (Classical.decPred _) Finset.univ).card : ℕ) : ℝ))
  have hu2 := μ.prob_exists_le_sum (Finset.univ : Finset (Fin n)) (fun x ω =>
    P.η_KS * (n : ℝ) <
      (((@Finset.filter (Fin n) (fun y => Hstar.Adj y x ∧ ω.1 (y, x) = 2)
        (Classical.decPred _) Finset.univ).card : ℕ) : ℝ))
  have hsum1 : μ.prob (fun ω => ∃ x : Fin n, P.η_KS * (n : ℝ) <
        (((@Finset.filter (Fin n) (fun y => Hstar.Adj x y ∧ ω.1 (x, y) = 2)
          (Classical.decPred _) Finset.univ).card : ℕ) : ℝ)) ≤
      (n : ℝ) * (2 * Real.exp (-(c_un * (n : ℝ)))) :=
    le_trans (by simpa using hu1) (by
      calc ∑ x : Fin n, _ ≤ ∑ _x : Fin n, (2 * Real.exp (-(c_un * (n : ℝ)))) :=
            Finset.sum_le_sum fun x _ => hun_out x
        _ = (n : ℝ) * (2 * Real.exp (-(c_un * (n : ℝ)))) := by simp)
  have hsum2 : μ.prob (fun ω => ∃ x : Fin n, P.η_KS * (n : ℝ) <
        (((@Finset.filter (Fin n) (fun y => Hstar.Adj y x ∧ ω.1 (y, x) = 2)
          (Classical.decPred _) Finset.univ).card : ℕ) : ℝ)) ≤
      (n : ℝ) * (2 * Real.exp (-(c_un * (n : ℝ)))) :=
    le_trans (by simpa using hu2) (by
      calc ∑ x : Fin n, _ ≤ ∑ _x : Fin n, (2 * Real.exp (-(c_un * (n : ℝ)))) :=
            Finset.sum_le_sum fun x _ => hun_in x
        _ = (n : ℝ) * (2 * Real.exp (-(c_un * (n : ℝ)))) := by simp)
  have htot := le_trans (μ.prob_or_le _ _) (add_le_add hsum1 hsum2)
  have hmul := mul_lt_mul_of_pos_left hExp_un (by positivity : 0 < 2 * (n : ℝ))
  have hsimp : 2 * (n : ℝ) * ((1 : ℝ) / (24 * (n : ℝ))) = (1 : ℝ) / 12 := by field_simp; ring
  linarith

/-- Pure real tail helper: `x * (2 * exp(-(c * x))) < 1 / 40` whenever `160 / c^2 < x`. -/
private lemma exp_lin_tail_lt_fortieth {c x : ℝ} (hc : 0 < c) (hx : 0 < x)
    (hbig : 160 / c ^ 2 < x) :
    x * (2 * Real.exp (-(c * x))) < (1 : ℝ) / 40 := by
  have hlb : (c * x) ^ 2 / 2 ≤ Real.exp (c * x) := by
    simpa [Nat.factorial] using exp_ge_pow_div_fact (by positivity : 0 ≤ c * x) 2
  have hgt : 80 * x < Real.exp (c * x) := by
    have hmul : 160 < c ^ 2 * x := by
      have := (div_lt_iff₀ (sq_pos_of_pos hc)).mp hbig
      linarith
    have hmul2 : 160 * x < c ^ 2 * x * x :=
      mul_lt_mul_of_pos_right hmul hx
    have hsq : (c * x) ^ 2 / 2 = c ^ 2 * x * x / 2 := by ring
    linarith
  rw [Real.exp_neg]
  have : (80 * x) / Real.exp (c * x) < 1 := (div_lt_one (Real.exp_pos _)).mpr hgt
  rw [div_eq_mul_inv] at this
  linarith

/-- Pure real tail helper for quadratic exponent `4^h * (2 * exp(-(1/1000000) h^2)) < 1 / 40`. -/
private lemma exp_quad_tail_lt_fortieth {h : ℕ} (hbig : (1200000000000 : ℝ) ≤ (h : ℝ)) :
    (4 : ℝ) ^ h * (2 * Real.exp (-(1 : ℝ) / 1000000 * (h : ℝ) ^ 2)) < (1 : ℝ) / 40 := by
  have hh_pos : (0 : ℝ) < (h : ℝ) := by linarith
  have h4_le_exp : (4 : ℝ) ^ h ≤ Real.exp (2 * (h : ℝ)) := by
    have h4e : (4 : ℝ) ≤ Real.exp 2 := by
      have := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 2) 4
      simp [Finset.sum_range_succ, Nat.factorial] at this
      linarith
    calc (4 : ℝ) ^ h ≤ (Real.exp 2) ^ h := pow_le_pow_left₀ (by norm_num) h4e h
      _ = Real.exp ((h : ℝ) * 2) := (Real.exp_nat_mul 2 h).symm
      _ = Real.exp (2 * (h : ℝ)) := by ring_nf
  have h2 : (4 : ℝ) ^ h * (2 * Real.exp (-(1 : ℝ) / 1000000 * (h : ℝ) ^ 2)) ≤
      2 * Real.exp (2 * (h : ℝ) - (1 : ℝ) / 1000000 * (h : ℝ) ^ 2) := by
    have hmul := mul_le_mul_of_nonneg_right h4_le_exp
      (by positivity : 0 ≤ 2 * Real.exp (-(1 : ℝ) / 1000000 * (h : ℝ) ^ 2))
    have hcomb : Real.exp (2 * (h : ℝ)) * (2 * Real.exp (-(1 : ℝ) / 1000000 * (h : ℝ) ^ 2)) =
        2 * Real.exp (2 * (h : ℝ) - (1 : ℝ) / 1000000 * (h : ℝ) ^ 2) := by
      rw [mul_left_comm, ← Real.exp_add]; congr 2; ring
    linarith
  have hexp_neg : 2 * (h : ℝ) - (1 : ℝ) / 1000000 * (h : ℝ) ^ 2 ≤ -(100 : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_right hbig (le_of_lt hh_pos)
    have hsq : (h : ℝ) ^ 2 = (h : ℝ) * (h : ℝ) := sq _
    linarith
  have h80 : (80 : ℝ) < Real.exp 100 := by
    have := exp_ge_pow_div_fact (by norm_num : (0 : ℝ) ≤ 100) 1
    simp [Nat.factorial] at this; linarith
  have hle : Real.exp (2 * (h : ℝ) - (1 : ℝ) / 1000000 * (h : ℝ) ^ 2) ≤ (Real.exp 100)⁻¹ := by
    rw [← Real.exp_neg]; exact Real.exp_le_exp.mpr hexp_neg
  have hdiv : 2 * (Real.exp 100)⁻¹ < (1 : ℝ) / 40 := by
    rw [← div_eq_mul_inv, div_lt_iff₀ (Real.exp_pos 100)]; linarith
  linarith

/-- Part (C) of the joint probabilistic event: conditional Hall failure on `spoke0` `< 1/12`. -/
private lemma prob_badHall_lt {n h : ℕ}
    (I : KSIntervals n h) (p1 p2 : ℝ) (pSpoke : Fin h → ℝ)
    (μ : FinProb (KSDigraphOutcome n h))
    (hμ_w : ∀ ω, μ.weight ω = ksDigraphWeight p1 p2 pSpoke ω)
    (marks : Fin h → Fin n × Fin n)
    (hh_lo : (45 : ℝ) / 100 * (n : ℝ) ≤ (h : ℝ))
    (hh_big : (1200000000000 : ℝ) ≤ (h : ℝ))
    (hpSpoke : ∀ w : Fin h, (1 : ℝ) / 3 < pSpoke w ∧ pSpoke w ≤ 1)
    (hmarks_ne : ∀ m : Fin h, (marks m).1 ≠ (marks m).2)
    (hmarks_deg2 : ∀ v : Fin n, (Finset.univ.filter fun m : Fin h =>
      (marks m).1 = v ∨ (marks m).2 = v).card ≤ 2) :
    μ.prob (fun ω => ¬ ∃ matchMark : Fin h ≃ Fin h, ∀ w : Fin h,
      (marks (matchMark w)).1 ∈ ksSpoke0 I ω w ∧
      (marks (matchMark w)).2 ∈ ksSpoke0 I ω w) < (1 : ℝ) / 12 := by
  classical
  have hh_pos : (0 : ℝ) < (h : ℝ) := by linarith
  have hpS0 : ∀ w, 0 ≤ pSpoke w := fun w => by linarith [(hpSpoke w).1]
  have hpS1 : ∀ w, pSpoke w ≤ 1 := fun w => (hpSpoke w).2
  let μS := bernoulliProd (fun p : Fin n × Fin h => pSpoke p.2) (fun p => hpS0 p.2) (fun p => hpS1 p.2)
  let Elig (m w : Fin h) : Prop := (marks m).1 ∉ I.forbidden w ∧ (marks m).2 ∉ I.forbidden w
  let Safe (ω : KSDigraphOutcome n h) (m w : Fin h) : Prop :=
    Elig m w ∧ ω.2 ((marks m).1, w) = true ∧ ω.2 ((marks m).2, w) = true
  have hforb_mark : ∀ m : Fin h,
      ((Finset.univ.filter fun w : Fin h => ¬ Elig m w).card : ℝ) ≤ (26 : ℝ) / 100 * (h : ℝ) := by
    intro m
    have hsub : (Finset.univ.filter fun w : Fin h => ¬ Elig m w) ⊆
        (Finset.univ.filter fun w : Fin h => (marks m).1 ∈ I.forbidden w) ∪
        (Finset.univ.filter fun w : Fin h => (marks m).2 ∈ I.forbidden w) := by
      intro w hw
      have h := (Finset.mem_filter.mp hw).2
      dsimp only [Elig] at h
      by_cases h1 : (marks m).1 ∈ I.forbidden w
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by tauto⟩)
    have hle := le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
    have hr : ((Finset.univ.filter fun w : Fin h => ¬ Elig m w).card : ℝ) ≤
        ((Finset.univ.filter fun w : Fin h => (marks m).1 ∈ I.forbidden w).card : ℝ) +
        ((Finset.univ.filter fun w : Fin h => (marks m).2 ∈ I.forbidden w).card : ℝ) := by
      exact_mod_cast hle
    have h1 := I.forbidden_vert_card (marks m).1
    have h2 := I.forbidden_vert_card (marks m).2
    have heq1 : ((Finset.univ.filter fun w : Fin h => (marks m).1 ∈ I.forbidden w).card : ℝ) =
        ((Finset.univ.filter fun w : Fin h => (marks m).1 ∈ I.Y1 w ∪ I.Y2 w ∪ I.Y1_plus w ∪ I.Y2_plus w).card : ℝ) := rfl
    have heq2 : ((Finset.univ.filter fun w : Fin h => (marks m).2 ∈ I.forbidden w).card : ℝ) =
        ((Finset.univ.filter fun w : Fin h => (marks m).2 ∈ I.Y1 w ∪ I.Y2 w ∪ I.Y1_plus w ∪ I.Y2_plus w).card : ℝ) := rfl
    linarith
  have hforb_hub : ∀ w : Fin h,
      ((Finset.univ.filter fun m : Fin h => ¬ Elig m w).card : ℝ) ≤ (26 : ℝ) / 100 * (n : ℝ) := by
    intro w
    have hsub : (Finset.univ.filter fun m : Fin h => ¬ Elig m w) ⊆
        (I.forbidden w).biUnion (fun v => Finset.univ.filter fun m : Fin h =>
          (marks m).1 = v ∨ (marks m).2 = v) := by
      intro m hm
      have h := (Finset.mem_filter.mp hm).2
      dsimp only [Elig] at h
      by_cases h1 : (marks m).1 ∈ I.forbidden w
      · exact Finset.mem_biUnion.mpr ⟨(marks m).1, h1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl rfl⟩⟩
      · have h2 : (marks m).2 ∈ I.forbidden w := by tauto
        exact Finset.mem_biUnion.mpr ⟨(marks m).2, h2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr rfl⟩⟩
    have hnat : (Finset.univ.filter fun m : Fin h => ¬ Elig m w).card ≤ 2 * (I.forbidden w).card := by
      calc (Finset.univ.filter fun m : Fin h => ¬ Elig m w).card
          ≤ ((I.forbidden w).biUnion _).card := Finset.card_le_card hsub
        _ ≤ ∑ v ∈ I.forbidden w, (Finset.univ.filter fun m : Fin h =>
              (marks m).1 = v ∨ (marks m).2 = v).card := Finset.card_biUnion_le
        _ ≤ ∑ _v ∈ I.forbidden w, 2 := Finset.sum_le_sum fun v _ => hmarks_deg2 v
        _ = 2 * (I.forbidden w).card := by simp [mul_comm]
    have hr : ((Finset.univ.filter fun m : Fin h => ¬ Elig m w).card : ℝ) ≤
        2 * ((I.forbidden w).card : ℝ) := by exact_mod_cast hnat
    have hfw := I.forbidden_hub_card w
    dsimp only [KSIntervals.forbidden] at hr
    linarith
  let BigBlocks : Finset (Finset (Fin h) × Finset (Fin h)) :=
    (Finset.univ ×ˢ Finset.univ).filter fun q =>
      h < q.1.card + q.2.card ∧
      (1 : ℝ) / 100 * (h : ℝ) ≤ (q.1.card : ℝ) ∧
      (1 : ℝ) / 100 * (h : ℝ) ≤ (q.2.card : ℝ)
  let BadHall (ω : KSDigraphOutcome n h) : Prop :=
    (∃ m : Fin h, ((Finset.univ.filter fun w : Fin h => Safe ω m w).card : ℝ) < (5 : ℝ) / 100 * (h : ℝ)) ∨
    (∃ w : Fin h, ((Finset.univ.filter fun m : Fin h => Safe ω m w).card : ℝ) < (1 : ℝ) / 100 * (h : ℝ)) ∨
    (∃ q ∈ BigBlocks, ∀ m ∈ q.1, ∀ w ∈ q.2, ¬ Safe ω m w)
  have hmono_hall : ∀ ω, (¬ ∃ matchMark : Fin h ≃ Fin h, ∀ w : Fin h,
      (marks (matchMark w)).1 ∈ ksSpoke0 I ω w ∧ (marks (matchMark w)).2 ∈ ksSpoke0 I ω w) →
      BadHall ω := by
    intro ω hnot
    by_contra hgood
    dsimp only [BadHall] at hgood
    push Not at hgood
    obtain ⟨f, hf⟩ := hall_of_min_deg_and_no_empty_block (Safe ω) hgood.1 hgood.2.1
      (fun S T h1 h2 h3 => by
        have hmem : (S, T) ∈ BigBlocks := by
          simp only [BigBlocks, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and]
          exact ⟨h1, h2, h3⟩
        exact hgood.2.2 (S, T) hmem)
    apply hnot
    refine ⟨f, fun w => ?_⟩
    rcases hf w with ⟨⟨he1, he2⟩, hs1, hs2⟩
    exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, he1, hs1⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, he2, hs2⟩⟩
  -- (C1) Mark safe degree `< 0.05 * h`:
  have hC1_each : ∀ m : Fin h,
      μ.prob (fun ω => ((Finset.univ.filter fun w : Fin h => Safe ω m w).card : ℝ) <
        (5 : ℝ) / 100 * (h : ℝ)) ≤
        2 * Real.exp (-((3 : ℝ) / 100 * (h : ℝ)) ^ 2 / (2 * (h : ℝ))) := by
    intro m
    let T := Finset.univ.filter fun w : Fin h => Elig m w
    have hT_ge : (74 : ℝ) / 100 * (h : ℝ) ≤ (T.card : ℝ) := by
      have htot := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin h)))
        (p := fun w => Elig m w)
      simp only [Finset.card_univ, Fintype.card_fin] at htot
      have hr : (T.card : ℝ) + ((Finset.univ.filter fun w : Fin h => ¬ Elig m w).card : ℝ) = (h : ℝ) := by
        exact_mod_cast htot
      linarith [hforb_mark m]
    have hT_pos : 0 < T.card := by
      have : (0 : ℝ) < (T.card : ℝ) := by linarith
      exact_mod_cast this
    let B (w : Fin h) : Finset (Fin n × Fin h) := {((marks m).1, w), ((marks m).2, w)}
    have hB_disj : (T : Set (Fin h)).PairwiseDisjoint B := by
      intro w₁ _ w₂ _ hne
      change Disjoint (B w₁) (B w₂)
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      simp only [B, Finset.mem_insert, Finset.mem_singleton] at hp1 hp2
      rcases hp1 with rfl | rfl <;> rcases hp2 with h | h <;> exact hne (Prod.mk.inj h).2
    have hq_ge : ∀ w ∈ T, (1 : ℝ) / 9 ≤ ∏ p ∈ B w, pSpoke p.2 := by
      intro w _
      rw [Finset.prod_pair (fun h => hmarks_ne m (Prod.mk.inj h).1)]
      have hp1 := (hpSpoke w).1
      calc (1 : ℝ) / 9 = ((1 : ℝ) / 3) * ((1 : ℝ) / 3) := by norm_num
        _ ≤ pSpoke w * pSpoke w := mul_le_mul (le_of_lt hp1) (le_of_lt hp1) (by norm_num) (hpS0 w)
    let E1 (b : Fin n × Fin h → Bool) : Prop :=
      (3 : ℝ) / 100 * (h : ℝ) ≤
        |∑ w ∈ T, ((if ∀ p ∈ B w, b p = true then (1 : ℝ) else 0) - ∏ p ∈ B w, pSpoke p.2)|
    have hmono : ∀ ω : KSDigraphOutcome n h, (((Finset.univ.filter fun w : Fin h => Safe ω m w).card : ℝ) <
          (5 : ℝ) / 100 * (h : ℝ)) → E1 ω.2 := by
      intro ω hlt
      dsimp only [E1]
      have hsum_eq : ∑ w ∈ T, ((if ∀ p ∈ B w, ω.2 p = true then (1 : ℝ) else 0) - ∏ p ∈ B w, pSpoke p.2) =
          ((Finset.univ.filter fun w : Fin h => Safe ω m w).card : ℝ) -
            ∑ w ∈ T, ∏ p ∈ B w, pSpoke p.2 := by
        rw [Finset.sum_sub_distrib, Finset.sum_boole]
        congr 1
        have hfc : (T.filter fun w => ∀ p ∈ B w, ω.2 p = true).card =
            (Finset.univ.filter fun w : Fin h => Safe ω m w).card := by
          congr 1; ext w; simp [T, B, Safe]
        exact_mod_cast hfc
      have hmean_ge : (82 : ℝ) / 1000 * (h : ℝ) ≤ ∑ w ∈ T, ∏ p ∈ B w, pSpoke p.2 := by
        calc (82 : ℝ) / 1000 * (h : ℝ) ≤ (T.card : ℝ) * ((1 : ℝ) / 9) := by linarith
          _ = ∑ _w ∈ T, ((1 : ℝ) / 9) := by simp
          _ ≤ ∑ w ∈ T, ∏ p ∈ B w, pSpoke p.2 := Finset.sum_le_sum hq_ge
      rw [hsum_eq]
      exact le_trans (by linarith) (neg_le_abs _)
    calc μ.prob _ ≤ μ.prob (fun ω => E1 ω.2) := μ.prob_mono hmono
      _ = μS.prob E1 := ksDigraph_prob_spoke0 hpS0 hpS1 μ hμ_w E1
      _ ≤ 2 * Real.exp (-((3 : ℝ) / 100 * (h : ℝ)) ^ 2 / (2 * (T.card : ℝ))) := by
          have hbh := bernoulliProd_block_hoeffding (fun p : Fin n × Fin h => pSpoke p.2)
            (fun p => hpS0 p.2) (fun p => hpS1 p.2) T hT_pos B hB_disj (fun _ _ => true)
            (by positivity : 0 < (3 : ℝ) / 100 * (h : ℝ))
          simpa [E1, μS] using hbh
      _ ≤ 2 * Real.exp (-((3 : ℝ) / 100 * (h : ℝ)) ^ 2 / (2 * (h : ℝ))) := by
          have hT_le_h : (T.card : ℝ) ≤ (h : ℝ) := by
            exact_mod_cast (by simpa only [Fintype.card_fin] using Finset.card_le_univ T)
          have hTpos_r : (0 : ℝ) < (T.card : ℝ) := by exact_mod_cast hT_pos
          have hdiv := div_le_div_of_nonneg_left (sq_nonneg ((3 : ℝ) / 100 * (h : ℝ)))
            (by positivity : 0 < 2 * (T.card : ℝ)) (by linarith : 2 * (T.card : ℝ) ≤ 2 * (h : ℝ))
          have hexp : Real.exp (-((3 : ℝ) / 100 * (h : ℝ)) ^ 2 / (2 * (T.card : ℝ))) ≤
              Real.exp (-((3 : ℝ) / 100 * (h : ℝ)) ^ 2 / (2 * (h : ℝ))) :=
            Real.exp_le_exp.mpr (by rw [neg_div, neg_div]; linarith)
          linarith
  -- (C2) Hub safe degree `< 0.01 * h`:
  have hC2_each : ∀ w : Fin h,
      μ.prob (fun ω => ((Finset.univ.filter fun m : Fin h => Safe ω m w).card : ℝ) <
        (1 : ℝ) / 100 * (h : ℝ)) ≤
        2 * Real.exp (-((5 : ℝ) / 1000 * (h : ℝ)) ^ 2 / (2 * (h : ℝ))) := by
    intro w
    let El := Finset.univ.filter fun m : Fin h => Elig m w
    have hEl_ge : (42 : ℝ) / 100 * (h : ℝ) ≤ (El.card : ℝ) := by
      have htot := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin h)))
        (p := fun m => Elig m w)
      simp only [Finset.card_univ, Fintype.card_fin] at htot
      have hr : (El.card : ℝ) + ((Finset.univ.filter fun m : Fin h => ¬ Elig m w).card : ℝ) = (h : ℝ) := by
        exact_mod_cast htot
      linarith [hforb_hub w, hh_lo]
    obtain ⟨T, hT_sub, hT_3, hT_disj⟩ := greedy_disjoint_marks marks hmarks_deg2 El
    have hT_ge : (14 : ℝ) / 100 * (h : ℝ) ≤ (T.card : ℝ) := by
      have hr : (El.card : ℝ) ≤ 3 * (T.card : ℝ) := by exact_mod_cast hT_3
      linarith
    have hT_pos : 0 < T.card := by
      have : (0 : ℝ) < (T.card : ℝ) := by linarith
      exact_mod_cast this
    let B (m : Fin h) : Finset (Fin n × Fin h) := {((marks m).1, w), ((marks m).2, w)}
    have hB_disj : (T : Set (Fin h)).PairwiseDisjoint B := by
      intro m₁ hm₁ m₂ hm₂ hne
      change Disjoint (B m₁) (B m₂)
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      simp only [B, Finset.mem_insert, Finset.mem_singleton] at hp1 hp2
      have hd := hT_disj m₁ hm₁ m₂ hm₂ hne
      rcases hp1 with rfl | rfl <;> rcases hp2 with h | h
      · exact hd.1 (Prod.mk.inj h).1
      · exact hd.2.1 (Prod.mk.inj h).1
      · exact hd.2.2.1 (Prod.mk.inj h).1
      · exact hd.2.2.2 (Prod.mk.inj h).1
    have hq_ge : ∀ m ∈ T, (1 : ℝ) / 9 ≤ ∏ p ∈ B m, pSpoke p.2 := by
      intro m _
      rw [Finset.prod_pair (fun h => hmarks_ne m (Prod.mk.inj h).1)]
      have hp1 := (hpSpoke w).1
      calc (1 : ℝ) / 9 = ((1 : ℝ) / 3) * ((1 : ℝ) / 3) := by norm_num
        _ ≤ pSpoke w * pSpoke w := mul_le_mul (le_of_lt hp1) (le_of_lt hp1) (by norm_num) (hpS0 w)
    let E1 (b : Fin n × Fin h → Bool) : Prop :=
      (5 : ℝ) / 1000 * (h : ℝ) ≤
        |∑ m ∈ T, ((if ∀ p ∈ B m, b p = true then (1 : ℝ) else 0) - ∏ p ∈ B m, pSpoke p.2)|
    have hmono : ∀ ω : KSDigraphOutcome n h, (((Finset.univ.filter fun m : Fin h => Safe ω m w).card : ℝ) <
          (1 : ℝ) / 100 * (h : ℝ)) → E1 ω.2 := by
      intro ω hlt
      dsimp only [E1]
      have hT_le_safe : ((T.filter fun m => ∀ p ∈ B m, ω.2 p = true).card : ℝ) ≤
          ((Finset.univ.filter fun m : Fin h => Safe ω m w).card : ℝ) := by
        have hsub : (T.filter fun m => ∀ p ∈ B m, ω.2 p = true) ⊆
            Finset.univ.filter fun m : Fin h => Safe ω m w := by
          intro m hm
          rcases Finset.mem_filter.mp hm with ⟨hmT, hall⟩
          have hmel := (Finset.mem_filter.mp (hT_sub hmT)).2
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmel,
            hall _ (Finset.mem_insert_self _ _),
            hall _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))⟩
        exact_mod_cast Finset.card_le_card hsub
      have hsum_eq : ∑ m ∈ T, ((if ∀ p ∈ B m, ω.2 p = true then (1 : ℝ) else 0) - ∏ p ∈ B m, pSpoke p.2) =
          ((T.filter fun m => ∀ p ∈ B m, ω.2 p = true).card : ℝ) -
            ∑ m ∈ T, ∏ p ∈ B m, pSpoke p.2 := by
        rw [Finset.sum_sub_distrib, Finset.sum_boole]
      have hmean_ge : (15 : ℝ) / 1000 * (h : ℝ) ≤ ∑ m ∈ T, ∏ p ∈ B m, pSpoke p.2 := by
        calc (15 : ℝ) / 1000 * (h : ℝ) ≤ (T.card : ℝ) * ((1 : ℝ) / 9) := by linarith
          _ = ∑ _m ∈ T, ((1 : ℝ) / 9) := by simp
          _ ≤ ∑ m ∈ T, ∏ p ∈ B m, pSpoke p.2 := Finset.sum_le_sum hq_ge
      rw [hsum_eq]
      exact le_trans (by linarith) (neg_le_abs _)
    calc μ.prob _ ≤ μ.prob (fun ω => E1 ω.2) := μ.prob_mono hmono
      _ = μS.prob E1 := ksDigraph_prob_spoke0 hpS0 hpS1 μ hμ_w E1
      _ ≤ 2 * Real.exp (-((5 : ℝ) / 1000 * (h : ℝ)) ^ 2 / (2 * (T.card : ℝ))) := by
          have hbh := bernoulliProd_block_hoeffding (fun p : Fin n × Fin h => pSpoke p.2)
            (fun p => hpS0 p.2) (fun p => hpS1 p.2) T hT_pos B hB_disj (fun _ _ => true)
            (by positivity : 0 < (5 : ℝ) / 1000 * (h : ℝ))
          simpa [E1, μS] using hbh
      _ ≤ 2 * Real.exp (-((5 : ℝ) / 1000 * (h : ℝ)) ^ 2 / (2 * (h : ℝ))) := by
          have hT_le_h : (T.card : ℝ) ≤ (h : ℝ) := by
            exact_mod_cast (by simpa only [Fintype.card_fin] using Finset.card_le_univ T)
          have hTpos_r : (0 : ℝ) < (T.card : ℝ) := by exact_mod_cast hT_pos
          have hdiv := div_le_div_of_nonneg_left (sq_nonneg ((5 : ℝ) / 1000 * (h : ℝ)))
            (by positivity : 0 < 2 * (T.card : ℝ)) (by linarith : 2 * (T.card : ℝ) ≤ 2 * (h : ℝ))
          have hexp : Real.exp (-((5 : ℝ) / 1000 * (h : ℝ)) ^ 2 / (2 * (T.card : ℝ))) ≤
              Real.exp (-((5 : ℝ) / 1000 * (h : ℝ)) ^ 2 / (2 * (h : ℝ))) :=
            Real.exp_le_exp.mpr (by rw [neg_div, neg_div]; linarith)
          linarith
  -- (C3) Each candidate large empty Hall block:
  have hC3_each : ∀ q ∈ BigBlocks,
      μ.prob (fun ω => ∀ m ∈ q.1, ∀ w ∈ q.2, ¬ Safe ω m w) ≤
        2 * Real.exp (-(1 : ℝ) / 1000000 * (h : ℝ) ^ 2) := by
    intro q hq
    rcases (Finset.mem_filter.mp hq).2 with ⟨hST_gt, hS_ge, hT_ge⟩
    have helig_count : (8 : ℝ) / 10000 * (h : ℝ) ^ 2 ≤
        ((∑ w ∈ q.2, (q.1.filter fun m => Elig m w).card : ℕ) : ℝ) := by
      have hST_r : (h : ℝ) < (q.1.card : ℝ) + (q.2.card : ℝ) := by exact_mod_cast hST_gt
      have hcase : (26 : ℝ) / 100 * (n : ℝ) + (8 : ℝ) / 100 * (h : ℝ) ≤ (q.1.card : ℝ) ∨
          (26 : ℝ) / 100 * (h : ℝ) + (8 : ℝ) / 100 * (h : ℝ) ≤ (q.2.card : ℝ) := by
        by_contra hboth; push Not at hboth; linarith [hh_lo]
      rcases hcase with hS_large | hT_large
      · have heach_w : ∀ w ∈ q.2, (8 : ℝ) / 100 * (h : ℝ) ≤ ((q.1.filter fun m => Elig m w).card : ℝ) := by
          intro w _
          have hsub : (q.1.filter fun m => ¬ Elig m w) ⊆
              Finset.univ.filter fun m : Fin h => ¬ Elig m w := fun m hm =>
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hm).2⟩
          have htot := Finset.card_filter_add_card_filter_not (s := q.1) (p := fun m => Elig m w)
          have hr1 : ((q.1.filter fun m => Elig m w).card : ℝ) +
              ((q.1.filter fun m => ¬ Elig m w).card : ℝ) = (q.1.card : ℝ) := by exact_mod_cast htot
          have hr2 : ((q.1.filter fun m => ¬ Elig m w).card : ℝ) ≤ (26 : ℝ) / 100 * (n : ℝ) :=
            le_trans (by exact_mod_cast Finset.card_le_card hsub) (hforb_hub w)
          linarith
        have hmul := mul_le_mul_of_nonneg_right hT_ge (by positivity : 0 ≤ (8 : ℝ) / 100 * (h : ℝ))
        calc (8 : ℝ) / 10000 * (h : ℝ) ^ 2
            = ((1 : ℝ) / 100 * (h : ℝ)) * ((8 : ℝ) / 100 * (h : ℝ)) := by ring
          _ ≤ (q.2.card : ℝ) * ((8 : ℝ) / 100 * (h : ℝ)) := hmul
          _ = ∑ _w ∈ q.2, ((8 : ℝ) / 100 * (h : ℝ)) := by simp
          _ ≤ ∑ w ∈ q.2, ((q.1.filter fun m => Elig m w).card : ℝ) := Finset.sum_le_sum heach_w
          _ = ((∑ w ∈ q.2, (q.1.filter fun m => Elig m w).card : ℕ) : ℝ) := by push_cast; rfl
      · have hswap : (∑ w ∈ q.2, (q.1.filter fun m => Elig m w).card) =
            ∑ m ∈ q.1, (q.2.filter fun w => Elig m w).card := by
          simp_rw [Finset.card_filter]; exact Finset.sum_comm
        rw [hswap]
        have heach_m : ∀ m ∈ q.1, (8 : ℝ) / 100 * (h : ℝ) ≤ ((q.2.filter fun w => Elig m w).card : ℝ) := by
          intro m _
          have hsub : (q.2.filter fun w => ¬ Elig m w) ⊆
              Finset.univ.filter fun w : Fin h => ¬ Elig m w := fun w hw =>
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hw).2⟩
          have htot := Finset.card_filter_add_card_filter_not (s := q.2) (p := fun w => Elig m w)
          have hr1 : ((q.2.filter fun w => Elig m w).card : ℝ) +
              ((q.2.filter fun w => ¬ Elig m w).card : ℝ) = (q.2.card : ℝ) := by exact_mod_cast htot
          have hr2 : ((q.2.filter fun w => ¬ Elig m w).card : ℝ) ≤ (26 : ℝ) / 100 * (h : ℝ) :=
            le_trans (by exact_mod_cast Finset.card_le_card hsub) (hforb_mark m)
          linarith
        have hmul := mul_le_mul_of_nonneg_right hS_ge (by positivity : 0 ≤ (8 : ℝ) / 100 * (h : ℝ))
        calc (8 : ℝ) / 10000 * (h : ℝ) ^ 2
            = ((1 : ℝ) / 100 * (h : ℝ)) * ((8 : ℝ) / 100 * (h : ℝ)) := by ring
          _ ≤ (q.1.card : ℝ) * ((8 : ℝ) / 100 * (h : ℝ)) := hmul
          _ = ∑ _m ∈ q.1, ((8 : ℝ) / 100 * (h : ℝ)) := by simp
          _ ≤ ∑ m ∈ q.1, ((q.2.filter fun w => Elig m w).card : ℝ) := Finset.sum_le_sum heach_m
          _ = ((∑ m ∈ q.1, (q.2.filter fun w => Elig m w).card : ℕ) : ℝ) := by push_cast; rfl
    let Aw (w : Fin h) : Finset (Fin h) :=
      Classical.choose (greedy_disjoint_marks marks hmarks_deg2 (q.1.filter fun m => Elig m w))
    have hAw_spec : ∀ w : Fin h,
        Aw w ⊆ (q.1.filter fun m => Elig m w) ∧
        (q.1.filter fun m => Elig m w).card ≤ 3 * (Aw w).card ∧
        ∀ m₁ ∈ Aw w, ∀ m₂ ∈ Aw w, m₁ ≠ m₂ →
          (marks m₁).1 ≠ (marks m₂).1 ∧ (marks m₁).1 ≠ (marks m₂).2 ∧
          (marks m₁).2 ≠ (marks m₂).1 ∧ (marks m₁).2 ≠ (marks m₂).2 :=
      fun w => Classical.choose_spec (greedy_disjoint_marks marks hmarks_deg2 (q.1.filter fun m => Elig m w))
    let Pairs : Finset (Fin h × Fin h) := q.2.biUnion fun w => (Aw w).image fun m => (m, w)
    have hPairs_card : (2 : ℝ) / 10000 * (h : ℝ) ^ 2 ≤ (Pairs.card : ℝ) := by
      have hdisj_w : (q.2 : Set (Fin h)).PairwiseDisjoint (fun w => (Aw w).image fun m => (m, w)) := by
        intro w₁ _ w₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro p hp1 hp2
        rcases Finset.mem_image.mp hp1 with ⟨m₁, _, rfl⟩
        rcases Finset.mem_image.mp hp2 with ⟨m₂, _, heq⟩
        exact hne (Prod.mk.inj heq).2.symm
      have hpc : Pairs.card = ∑ w ∈ q.2, (Aw w).card := by
        rw [Finset.card_biUnion (fun a ha b hb hne => hdisj_w ha hb hne)]
        refine Finset.sum_congr rfl fun w _ =>
          Finset.card_image_of_injective _ (fun a b h => (Prod.mk.inj h).1)
      have h3 : ∑ w ∈ q.2, (q.1.filter fun m => Elig m w).card ≤ 3 * Pairs.card := by
        rw [hpc, Finset.mul_sum]
        exact Finset.sum_le_sum fun w _ => (hAw_spec w).2.1
      have hr : ((∑ w ∈ q.2, (q.1.filter fun m => Elig m w).card : ℕ) : ℝ) ≤ 3 * (Pairs.card : ℝ) := by
        exact_mod_cast h3
      linarith
    have hPairs_pos : 0 < Pairs.card := by
      have : (0 : ℝ) < (2 : ℝ) / 10000 * (h : ℝ) ^ 2 := by positivity
      have : (0 : ℝ) < (Pairs.card : ℝ) := by linarith
      exact_mod_cast this
    let B (mw : Fin h × Fin h) : Finset (Fin n × Fin h) :=
      {((marks mw.1).1, mw.2), ((marks mw.1).2, mw.2)}
    have hB_disj : (Pairs : Set (Fin h × Fin h)).PairwiseDisjoint B := by
      intro p₁ hp₁ p₂ hp₂ hne
      change Disjoint (B p₁) (B p₂)
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [B, Finset.mem_insert, Finset.mem_singleton] at hx1 hx2
      rcases Finset.mem_biUnion.mp hp₁ with ⟨w₁, _, hm1⟩
      rcases Finset.mem_image.mp hm1 with ⟨m₁, hm1_A, rfl⟩
      rcases Finset.mem_biUnion.mp hp₂ with ⟨w₂, _, hm2⟩
      rcases Finset.mem_image.mp hm2 with ⟨m₂, hm2_A, rfl⟩
      have hw_eq : w₁ = w₂ := by
        rcases hx1 with rfl | rfl <;> rcases hx2 with h | h <;> exact (Prod.mk.inj h).2
      subst hw_eq
      have hm_ne : m₁ ≠ m₂ := fun h => hne (by subst h; rfl)
      have hd := (hAw_spec w₁).2.2 m₁ hm1_A m₂ hm2_A hm_ne
      rcases hx1 with rfl | rfl <;> rcases hx2 with h | h
      · exact hd.1 (Prod.mk.inj h).1
      · exact hd.2.1 (Prod.mk.inj h).1
      · exact hd.2.2.1 (Prod.mk.inj h).1
      · exact hd.2.2.2 (Prod.mk.inj h).1
    have hq_ge : ∀ mw ∈ Pairs, (1 : ℝ) / 9 ≤ ∏ x ∈ B mw, pSpoke x.2 := by
      intro mw _
      rw [Finset.prod_pair (fun h => hmarks_ne mw.1 (Prod.mk.inj h).1)]
      have hp1 := (hpSpoke mw.2).1
      calc (1 : ℝ) / 9 = ((1 : ℝ) / 3) * ((1 : ℝ) / 3) := by norm_num
        _ ≤ pSpoke mw.2 * pSpoke mw.2 := mul_le_mul (le_of_lt hp1) (le_of_lt hp1) (by norm_num) (hpS0 mw.2)
    let δ_p : ℝ := (1 : ℝ) / 9 * (Pairs.card : ℝ)
    let E1 (b : Fin n × Fin h → Bool) : Prop :=
      δ_p ≤ |∑ mw ∈ Pairs, ((if ∀ x ∈ B mw, b x = true then (1 : ℝ) else 0) - ∏ x ∈ B mw, pSpoke x.2)|
    have hmono : ∀ ω : KSDigraphOutcome n h, (∀ m ∈ q.1, ∀ w ∈ q.2, ¬ Safe ω m w) → E1 ω.2 := by
      intro ω hnone
      dsimp only [E1]
      have hzero : ∀ mw ∈ Pairs, (if ∀ x ∈ B mw, ω.2 x = true then (1 : ℝ) else 0) = 0 := by
        intro mw hmw
        rcases Finset.mem_biUnion.mp hmw with ⟨w, hw, hm⟩
        rcases Finset.mem_image.mp hm with ⟨m, hmA, rfl⟩
        have hmf := Finset.mem_filter.mp ((hAw_spec w).1 hmA)
        have hns := hnone m hmf.1 w hw
        have hnot_all : ¬ ∀ x ∈ B (m, w), ω.2 x = true := fun hall =>
          hns ⟨hmf.2, hall _ (Finset.mem_insert_self _ _),
            hall _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))⟩
        simp only [hnot_all, ↓reduceIte]
      have hsum_eq : ∑ mw ∈ Pairs, ((if ∀ x ∈ B mw, ω.2 x = true then (1 : ℝ) else 0) - ∏ x ∈ B mw, pSpoke x.2) =
          -(∑ mw ∈ Pairs, ∏ x ∈ B mw, pSpoke x.2) := by
        rw [Finset.sum_sub_distrib, Finset.sum_eq_zero hzero, zero_sub]
      have hmean_ge : δ_p ≤ ∑ mw ∈ Pairs, ∏ x ∈ B mw, pSpoke x.2 := by
        calc δ_p = ∑ _mw ∈ Pairs, ((1 : ℝ) / 9) := by simp [δ_p, mul_comm]
          _ ≤ ∑ mw ∈ Pairs, ∏ x ∈ B mw, pSpoke x.2 := Finset.sum_le_sum hq_ge
      rw [hsum_eq, abs_neg]
      exact le_trans hmean_ge (le_abs_self _)
    calc μ.prob _ ≤ μ.prob (fun ω => E1 ω.2) := μ.prob_mono hmono
      _ = μS.prob E1 := ksDigraph_prob_spoke0 hpS0 hpS1 μ hμ_w E1
      _ ≤ 2 * Real.exp (-(δ_p ^ 2) / (2 * (Pairs.card : ℝ))) := by
          have hbh := bernoulliProd_block_hoeffding (fun p : Fin n × Fin h => pSpoke p.2)
            (fun p => hpS0 p.2) (fun p => hpS1 p.2) Pairs hPairs_pos B hB_disj (fun _ _ => true)
            (δ := δ_p) (by dsimp only [δ_p]; positivity)
          simpa [E1, μS] using hbh
      _ ≤ 2 * Real.exp (-(1 : ℝ) / 1000000 * (h : ℝ) ^ 2) := by
          have hPpos_r : (0 : ℝ) < (Pairs.card : ℝ) := by exact_mod_cast hPairs_pos
          have hsimp : -(δ_p ^ 2) / (2 * (Pairs.card : ℝ)) = -((1 : ℝ) / 162 * (Pairs.card : ℝ)) := by
            dsimp only [δ_p]; field_simp; ring
          rw [hsimp]
          have hexp : Real.exp (-((1 : ℝ) / 162 * (Pairs.card : ℝ))) ≤
              Real.exp (-(1 : ℝ) / 1000000 * (h : ℝ) ^ 2) :=
            Real.exp_le_exp.mpr (by linarith)
          linarith
  -- Sum (C1) + (C2) + (C3) < 3 / 40 < 1 / 12:
  have hsumC1 : μ.prob (fun ω => ∃ m : Fin h,
        ((Finset.univ.filter fun w : Fin h => Safe ω m w).card : ℝ) < (5 : ℝ) / 100 * (h : ℝ)) <
      (1 : ℝ) / 40 := by
    have hu := μ.prob_exists_le_sum (Finset.univ : Finset (Fin h)) (fun m ω =>
      ((Finset.univ.filter fun w : Fin h => Safe ω m w).card : ℝ) < (5 : ℝ) / 100 * (h : ℝ))
    have hEq : (fun ω => ∃ m : Fin h, ((Finset.univ.filter fun w : Fin h => Safe ω m w).card : ℝ) < (5 : ℝ) / 100 * (h : ℝ)) =
        (fun ω => ∃ m ∈ (Finset.univ : Finset (Fin h)),
          ((Finset.univ.filter fun w : Fin h => Safe ω m w).card : ℝ) < (5 : ℝ) / 100 * (h : ℝ)) := by
      ext ω; simp
    have h1 : μ.prob (fun ω => ∃ m : Fin h,
          ((Finset.univ.filter fun w : Fin h => Safe ω m w).card : ℝ) < (5 : ℝ) / 100 * (h : ℝ)) ≤
        (h : ℝ) * (2 * Real.exp (-((9 : ℝ) / 20000 * (h : ℝ)))) := by
      rw [hEq]
      refine le_trans hu ?_
      calc ∑ m : Fin h, μ.prob (fun ω => ((Finset.univ.filter fun w : Fin h => Safe ω m w).card : ℝ) < (5 : ℝ) / 100 * (h : ℝ))
          ≤ ∑ _m : Fin h, (2 * Real.exp (-((3 : ℝ) / 100 * (h : ℝ)) ^ 2 / (2 * (h : ℝ)))) :=
            Finset.sum_le_sum fun m _ => hC1_each m
        _ = (h : ℝ) * (2 * Real.exp (-((9 : ℝ) / 20000 * (h : ℝ)))) := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            congr 3; field_simp; ring
    exact lt_of_le_of_lt h1 (exp_lin_tail_lt_fortieth (by norm_num) hh_pos (by linarith))
  have hsumC2 : μ.prob (fun ω => ∃ w : Fin h,
        ((Finset.univ.filter fun m : Fin h => Safe ω m w).card : ℝ) < (1 : ℝ) / 100 * (h : ℝ)) <
      (1 : ℝ) / 40 := by
    have hu := μ.prob_exists_le_sum (Finset.univ : Finset (Fin h)) (fun w ω =>
      ((Finset.univ.filter fun m : Fin h => Safe ω m w).card : ℝ) < (1 : ℝ) / 100 * (h : ℝ))
    have hEq : (fun ω => ∃ w : Fin h, ((Finset.univ.filter fun m : Fin h => Safe ω m w).card : ℝ) < (1 : ℝ) / 100 * (h : ℝ)) =
        (fun ω => ∃ w ∈ (Finset.univ : Finset (Fin h)),
          ((Finset.univ.filter fun m : Fin h => Safe ω m w).card : ℝ) < (1 : ℝ) / 100 * (h : ℝ)) := by
      ext ω; simp
    have h1 : μ.prob (fun ω => ∃ w : Fin h,
          ((Finset.univ.filter fun m : Fin h => Safe ω m w).card : ℝ) < (1 : ℝ) / 100 * (h : ℝ)) ≤
        (h : ℝ) * (2 * Real.exp (-((1 : ℝ) / 80000 * (h : ℝ)))) := by
      rw [hEq]
      refine le_trans hu ?_
      calc ∑ w : Fin h, μ.prob (fun ω => ((Finset.univ.filter fun m : Fin h => Safe ω m w).card : ℝ) < (1 : ℝ) / 100 * (h : ℝ))
          ≤ ∑ _w : Fin h, (2 * Real.exp (-((5 : ℝ) / 1000 * (h : ℝ)) ^ 2 / (2 * (h : ℝ)))) :=
            Finset.sum_le_sum fun w _ => hC2_each w
        _ = (h : ℝ) * (2 * Real.exp (-((1 : ℝ) / 80000 * (h : ℝ)))) := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            congr 3; field_simp; ring
    exact lt_of_le_of_lt h1 (exp_lin_tail_lt_fortieth (by norm_num) hh_pos (by linarith))
  have hsumC3 : μ.prob (fun ω => ∃ q ∈ BigBlocks, ∀ m ∈ q.1, ∀ w ∈ q.2, ¬ Safe ω m w) <
      (1 : ℝ) / 40 := by
    have hu := μ.prob_exists_le_sum BigBlocks (fun q ω => ∀ m ∈ q.1, ∀ w ∈ q.2, ¬ Safe ω m w)
    have hcard_BB : (BigBlocks.card : ℝ) ≤ (4 : ℝ) ^ h := by
      have h1 : BigBlocks.card ≤ 2 ^ h * 2 ^ h := by
        have := Finset.card_le_univ BigBlocks
        simpa [Fintype.card_prod, Fintype.card_finset, Fintype.card_fin] using this
      have h2 : (BigBlocks.card : ℝ) ≤ (2 : ℝ) ^ h * (2 : ℝ) ^ h := by exact_mod_cast h1
      have h3 : (2 : ℝ) ^ h * (2 : ℝ) ^ h = (4 : ℝ) ^ h := by rw [← mul_pow]; norm_num
      linarith
    have h1 : μ.prob (fun ω => ∃ q ∈ BigBlocks, ∀ m ∈ q.1, ∀ w ∈ q.2, ¬ Safe ω m w) ≤
        (4 : ℝ) ^ h * (2 * Real.exp (-(1 : ℝ) / 1000000 * (h : ℝ) ^ 2)) := by
      refine le_trans hu ?_
      calc ∑ q ∈ BigBlocks, _ ≤ ∑ _q ∈ BigBlocks, (2 * Real.exp (-(1 : ℝ) / 1000000 * (h : ℝ) ^ 2)) :=
            Finset.sum_le_sum hC3_each
        _ = (BigBlocks.card : ℝ) * (2 * Real.exp (-(1 : ℝ) / 1000000 * (h : ℝ) ^ 2)) := by simp
        _ ≤ (4 : ℝ) ^ h * (2 * Real.exp (-(1 : ℝ) / 1000000 * (h : ℝ) ^ 2)) :=
            mul_le_mul_of_nonneg_right hcard_BB (by positivity)
    exact lt_of_le_of_lt h1 (exp_quad_tail_lt_fortieth hh_big)
  calc μ.prob _ ≤ μ.prob BadHall := μ.prob_mono hmono_hall
    _ < (1 : ℝ) / 12 := lt_of_le_of_lt (le_trans (μ.prob_or_le _ _)
        (add_le_add (le_of_lt hsumC1) (le_trans (μ.prob_or_le _ _)
          (add_le_add (le_of_lt hsumC2) (le_of_lt hsumC3))))) (by norm_num)

/-- **Joint probabilistic event on `μ` from `KS2022Hypothesis`:** produces a single
realization `ω : KSDigraphOutcome n h` simultaneously satisfying `GoodKS ω`,
`G₁` semidegree/outexpansion, conditional Hall matching `matchMark : Fin h ≃ Fin h`
into `ksSpoke0 I ω w`, and bounded unallocated host arc degrees `≤ P.η_KS * n`. -/
theorem exists_joint_good_ks_outcome
    {P : KSHierarchy} {τ_c ν_c : ℝ}
    (hτ_pos : 0 < τ_c) (hτ_le : τ_c ≤ (1 : ℝ) / 100)
    (hν_pos : 0 < ν_c) (hν_le : ν_c ≤ τ_c / 100)
    (hPε_le : P.ε_KS ≤ min ((1 : ℝ) / 100) ((τ_c / 2) ^ 2 / 10000)) :
    ∃ n_prob : ℕ, ∀ {n h : ℕ} (Hstar : Digraph (Fin n)) (I : KSIntervals n h)
      (p1 p2 : ℝ) (pSpoke : Fin h → ℝ) (μ : FinProb (KSDigraphOutcome n h))
      (GoodKS : KSDigraphOutcome n h → Prop)
      (marks : Fin h → Fin n × Fin n),
      n_prob ≤ n →
      (45 : ℝ) / 100 * (n : ℝ) ≤ (h : ℝ) →
      (h : ℝ) ≤ (50 : ℝ) / 100 * (n : ℝ) →
      Hstar.IsTypicalOrientation h P.ε_KS P.t_KS →
      (46 : ℝ) / 100 ≤ p1 → p1 ≤ (50 : ℝ) / 100 →
      0 < p2 → p1 + p2 ≤ 1 → 1 - p1 - p2 ≤ P.η_KS →
      (∀ w : Fin h, (1 : ℝ) / 3 < pSpoke w ∧ pSpoke w ≤ 1) →
      (∀ ω, μ.weight ω = ksDigraphWeight p1 p2 pSpoke ω) →
      (3 : ℝ) / 4 ≤ μ.prob GoodKS →
      (∀ m : Fin h, (marks m).1 ≠ (marks m).2) →
      (∀ v : Fin n, (Finset.univ.filter fun m : Fin h =>
        (marks m).1 = v ∨ (marks m).2 = v).card ≤ 2) →
      ∃ ω : KSDigraphOutcome n h,
        GoodKS ω ∧
        (ksG1 Hstar ω).MinSemidegreeGe ((15 : ℝ) / 100 * (n : ℝ)) ∧
        (ksG1 Hstar ω).IsRobustOutexpander (2 * ν_c) (τ_c / 2) ∧
        (∃ matchMark : Fin h ≃ Fin h, ∀ w : Fin h,
          (marks (matchMark w)).1 ∈ ksSpoke0 I ω w ∧
          (marks (matchMark w)).2 ∈ ksSpoke0 I ω w) ∧
        (∀ x : Fin n,
          (((@Finset.filter (Fin n) (fun y => Hstar.Adj x y ∧ ω.1 (x, y) = 2)
            (Classical.decPred _) Finset.univ).card : ℕ) : ℝ) ≤ P.η_KS * (n : ℝ) ∧
          (((@Finset.filter (Fin n) (fun y => Hstar.Adj y x ∧ ω.1 (y, x) = 2)
            (Classical.decPred _) Finset.univ).card : ℕ) : ℝ) ≤ P.η_KS * (n : ℝ)) := by
  classical
  have hε_pos : 0 < P.ε_KS := P.hε_pos
  have hε_100 : P.ε_KS ≤ (1 : ℝ) / 100 := le_trans hPε_le (min_le_left _ _)
  have hε_τ : P.ε_KS ≤ (τ_c / 2) ^ 2 / 10000 := le_trans hPε_le (min_le_right _ _)
  let N_G1 : ℕ := Nat.ceil (73 * 6 / (P.ε_KS ^ 2 / 2) ^ 3) + Nat.ceil (10000 / τ_c ^ 2) + 1000
  let N_un : ℕ := Nat.ceil (49 * 2 / (P.η_KS ^ 2 / 8) ^ 2) + 1000
  let N_H : ℕ := 3000000000000
  refine ⟨max (max N_G1 N_un) N_H, ?_⟩
  intro n h Hstar I p1 p2 pSpoke μ GoodKS marks hn_ge hh_lo hh_hi hTyp
    hp1_lo hp1_hi hp2_pos hp12_le hun_le hpSpoke hμ_w hGoodKS_prob hmarks_ne hmarks_deg2
  have hn_G1 : N_G1 ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn_ge
  have hn_un : N_un ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn_ge
  have hn_H : N_H ≤ n := le_trans (le_max_right _ _) hn_ge
  have hn_ge1 : 1 ≤ n := by have : N_H ≤ n := hn_H; dsimp only [N_H] at this; omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hh_big : (1200000000000 : ℝ) ≤ (h : ℝ) := by
    have hnH : (3000000000000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_H
    linarith
  have hh_pos : 0 < h := by
    have : (0 : ℝ) < (h : ℝ) := by linarith
    exact_mod_cast this
  have hn_c1 : 73 * 6 / (P.ε_KS ^ 2 / 2) ^ 3 ≤ (n : ℝ) := by
    have hN : (N_G1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_G1
    dsimp only [N_G1] at hN; rw [Nat.cast_add, Nat.cast_add] at hN
    linarith [Nat.le_ceil (73 * 6 / (P.ε_KS ^ 2 / 2) ^ 3),
      (Nat.cast_nonneg (Nat.ceil (10000 / τ_c ^ 2)) : (0 : ℝ) ≤ _),
      (Nat.cast_nonneg 1000 : (0 : ℝ) ≤ _)]
  have hn_τ : (10000 : ℝ) / τ_c ^ 2 ≤ (n : ℝ) := by
    have hN : (N_G1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_G1
    dsimp only [N_G1] at hN; rw [Nat.cast_add, Nat.cast_add] at hN
    linarith [Nat.le_ceil ((10000 : ℝ) / τ_c ^ 2),
      (Nat.cast_nonneg (Nat.ceil (73 * 6 / (P.ε_KS ^ 2 / 2) ^ 3)) : (0 : ℝ) ≤ _),
      (Nat.cast_nonneg 1000 : (0 : ℝ) ≤ _)]
  have hn_cun : 49 * 2 / (P.η_KS ^ 2 / 8) ^ 2 ≤ (n : ℝ) := by
    have hN : (N_un : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_un
    dsimp only [N_un] at hN; rw [Nat.cast_add] at hN
    linarith [Nat.le_ceil (49 * 2 / (P.η_KS ^ 2 / 8) ^ 2),
      (Nat.cast_nonneg 1000 : (0 : ℝ) ≤ _)]
  set p : ℝ := p1 * ((h : ℝ) / (n : ℝ))
  have hp_lo : (20 : ℝ) / 100 ≤ p := by
    dsimp only [p]
    have hhn : (45 : ℝ) / 100 ≤ (h : ℝ) / (n : ℝ) := (le_div_iff₀ hn_pos).mpr hh_lo
    calc (20 : ℝ) / 100 ≤ (46 : ℝ) / 100 * ((45 : ℝ) / 100) := by norm_num
      _ ≤ p1 * ((h : ℝ) / (n : ℝ)) := mul_le_mul hp1_lo hhn (by norm_num) (by linarith)
  have hp_hi : p ≤ (26 : ℝ) / 100 := by
    dsimp only [p]
    have hhn : (h : ℝ) / (n : ℝ) ≤ (50 : ℝ) / 100 := (div_le_iff₀ hn_pos).mpr hh_hi
    calc p1 * ((h : ℝ) / (n : ℝ)) ≤ (50 : ℝ) / 100 * ((50 : ℝ) / 100) :=
          mul_le_mul hp1_hi hhn (by positivity) (by norm_num)
      _ ≤ (26 : ℝ) / 100 := by norm_num
  have hBadG1 := prob_badG1_lt Hstar p1 p2 pSpoke μ hμ_w hε_100 hn_ge1 hh_pos
    (by linarith) hp1_lo hp1_hi hTyp hn_c1
  have hBadUn := prob_badUnalloc_lt Hstar p1 p2 pSpoke μ hμ_w hn_ge1 hh_pos
    hh_hi (by linarith) hp2_pos hp12_le hun_le hTyp hn_cun
  have hBadHall := prob_badHall_lt I p1 p2 pSpoke μ hμ_w marks hh_lo hh_big
    hpSpoke hmarks_ne hmarks_deg2
  -- Union bound `< 1/4 + 1/12 + 1/12 + 1/12 = 1/2 < 1`:
  let E1 (ω : KSDigraphOutcome n h) : Prop :=
    (∃ u : Fin n, P.ε_KS * (n : ℝ) ≤ |((ksG1 Hstar ω).outDeg u : ℝ) - p * (n : ℝ)|) ∨
    (∃ u : Fin n, P.ε_KS * (n : ℝ) ≤ |((ksG1 Hstar ω).inDeg u : ℝ) - p * (n : ℝ)|) ∨
    (∃ u : Fin n, ∃ w : Fin n, u ≠ w ∧
      (p ^ 2 + 4 * P.ε_KS) * (n : ℝ) <
        ((@Finset.filter (Fin n) (fun v => (ksG1 Hstar ω).Adj u v ∧ (ksG1 Hstar ω).Adj w v)
          (Classical.decPred _) Finset.univ).card : ℝ))
  let E2 (ω : KSDigraphOutcome n h) : Prop :=
    (∃ x : Fin n, P.η_KS * (n : ℝ) <
      (((@Finset.filter (Fin n) (fun y => Hstar.Adj x y ∧ ω.1 (x, y) = 2)
        (Classical.decPred _) Finset.univ).card : ℕ) : ℝ)) ∨
    (∃ x : Fin n, P.η_KS * (n : ℝ) <
      (((@Finset.filter (Fin n) (fun y => Hstar.Adj y x ∧ ω.1 (y, x) = 2)
        (Classical.decPred _) Finset.univ).card : ℕ) : ℝ))
  let E3 (ω : KSDigraphOutcome n h) : Prop :=
    ¬ ∃ matchMark : Fin h ≃ Fin h, ∀ w : Fin h,
      (marks (matchMark w)).1 ∈ ksSpoke0 I ω w ∧ (marks (matchMark w)).2 ∈ ksSpoke0 I ω w
  have hex_ω : ∃ ω : KSDigraphOutcome n h, GoodKS ω ∧ ¬ E1 ω ∧ ¬ E2 ω ∧ ¬ E3 ω := by
    have hnot : μ.prob (fun ω => ¬ (GoodKS ω ∧ ¬ E1 ω ∧ ¬ E2 ω ∧ ¬ E3 ω)) < 1 := by
      have hsub : μ.prob (fun ω => ¬ (GoodKS ω ∧ ¬ E1 ω ∧ ¬ E2 ω ∧ ¬ E3 ω)) ≤
          μ.prob (fun ω => ¬ GoodKS ω ∨ E1 ω ∨ E2 ω ∨ E3 ω) :=
        μ.prob_mono fun ω h => by
          by_cases h0 : GoodKS ω
          · by_cases h1 : E1 ω
            · exact Or.inr (Or.inl h1)
            · by_cases h2 : E2 ω
              · exact Or.inr (Or.inr (Or.inl h2))
              · by_cases h3 : E3 ω
                · exact Or.inr (Or.inr (Or.inr h3))
                · exact absurd ⟨h0, h1, h2, h3⟩ h
          · exact Or.inl h0
      have h0 : μ.prob (fun ω => ¬ GoodKS ω) ≤ (1 : ℝ) / 4 := by rw [μ.prob_not]; linarith
      have htot := le_trans (μ.prob_or_le _ _)
        (add_le_add h0 (le_trans (μ.prob_or_le _ _)
          (add_le_add (le_of_lt hBadG1) (le_trans (μ.prob_or_le _ _)
            (add_le_add (le_of_lt hBadUn) (le_of_lt hBadHall))))))
      linarith
    exact μ.exists_of_not_prob_lt_one hnot
  rcases hex_ω with ⟨ω, hKS_ω, h1, h2, h3⟩
  dsimp only [E1, E2, E3] at h1 h2 h3
  push Not at h1 h2 h3
  have hG1_deg : (ksG1 Hstar ω).MinSemidegreeGe ((15 : ℝ) / 100 * (n : ℝ)) := by
    intro u
    have ha := (abs_lt.mp (h1.1 u)).1
    have hb := (abs_lt.mp (h1.2.1 u)).1
    have hdiff : (15 : ℝ) / 100 * (n : ℝ) ≤ (p - P.ε_KS) * (n : ℝ) :=
      mul_le_mul_of_nonneg_right (by linarith) (le_of_lt hn_pos)
    exact ⟨by linarith, by linarith⟩
  have hG1_exp : (ksG1 Hstar ω).IsRobustOutexpander (2 * ν_c) (τ_c / 2) :=
    robustOutexpander_of_codeg_bound hp_lo hp_hi hε_pos hτ_pos hτ_le hν_pos hν_le
      hε_τ hn_τ (ksG1 Hstar ω)
      (fun u => by have := (abs_lt.mp (h1.1 u)).1; linarith)
      (fun u w huw => h1.2.2 u w huw)
  exact ⟨ω, hKS_ω, hG1_deg, hG1_exp, h3, fun x => ⟨h2.1 x, h2.2 x⟩⟩

end ConditionalHall

end Bermond
