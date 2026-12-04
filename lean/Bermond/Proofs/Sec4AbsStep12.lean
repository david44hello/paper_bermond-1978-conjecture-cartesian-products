-- Copyright (C) Dave Goel 2026--now.
-- SPDX-License-Identifier: Apache-2.0
module

public import Bermond.Defs.Stage1
public import Bermond.Proofs.Sec4Prob
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Section 4: Lemma 4.2 Steps 1, 2, and 4 (Reservoir `B₀`, 3-Copy Latin Regularization, Depth-1 Acyclic Absorption)

Modular building blocks for Lemma 4.2 (`lem:absorber`):
- **Step 1 (`exists_good_reservoir_B0`):** Random reservoir split `B_act = B₀ ⊔ B₁`
  via McDiarmid's inequality (`bernoulliProd_mcdiarmid`) preserving `A/C`-degrees
  and `≥ c_A k²` absorbing triples with fixed witnesses in `B₀`.
- **Step 2 (`Uniform3Graph`, `regularize_3graph_latin`):** Exact `D`-regularization
  of `H₁` via a `3`-copy Latin-square `2`-gadget, keeping `Δ₂ ≤ 2`, `|V_tilde| ≤ 60 k⁴`,
  and at most `4 ε_res k + 1` dummy edges at each `a ∈ A⁽¹⁾`.
- **Step 4 (`acyclic_absorption_step4`):** Pure depth-`1` deterministic acyclic
  absorption turning any acyclic rainbow matching `M₁ ⊆ H₁` of size `k - q_rem`
  (`q_rem ≤ η_abs k`, rich absorbing families, `≤ η_abs k` cycle-closing pairs per color)
  into a full size-`k` acyclic rainbow matching `M'_A`.
-/

@[expose] public section

namespace Bermond

/-- A simple `3`-uniform hypergraph on vertex type `V`, stored as a `Finset` of
`3`-element vertex sets. -/
structure Uniform3Graph (V : Type*) [DecidableEq V] where
  edges : Finset (Finset V)
  card_three : ∀ e ∈ edges, e.card = 3

namespace Uniform3Graph

variable {V : Type*} [DecidableEq V]

def deg (G : Uniform3Graph V) (v : V) : ℕ :=
  (G.edges.filter fun e => v ∈ e).card

def codeg (G : Uniform3Graph V) (u v : V) : ℕ :=
  (G.edges.filter fun e => u ∈ e ∧ v ∈ e).card

def CodegLe (G : Uniform3Graph V) (d : ℕ) : Prop :=
  ∀ u v : V, u ≠ v → G.codeg u v ≤ d

end Uniform3Graph

/-! ## Step 1: Random Reservoir `B₀` via McDiarmid -/

section Step1Reservoir

/-- Pure real tail helper: `A * k^2 * (2 * exp(-(c * k))) < 1/2` for large `k`. -/
private lemma exp_k2_tail_lt_half {A c k : ℝ} (_hA : 0 < A) (hc : 0 < c) (hk : 0 < k)
    (hbig : 24 * A / c ^ 3 < k) :
    A * k ^ 2 * (2 * Real.exp (-(c * k))) < (1 : ℝ) / 2 := by
  have hlb : (c * k) ^ 3 / 6 ≤ Real.exp (c * k) := by
    have hsum := Real.sum_le_exp_of_nonneg (by positivity : 0 ≤ c * k) 4
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, zero_add] at hsum
    have hnn1 : 0 ≤ (c * k) := by positivity
    have hnn2 : 0 ≤ (c * k) ^ 2 / 2 := by positivity
    norm_num at hsum
    linarith
  have hgt : 4 * A * k ^ 2 < Real.exp (c * k) := by
    have h1 : 24 * A < c ^ 3 * k := by
      have := (div_lt_iff₀ (pow_pos hc 3)).mp hbig; linarith
    have h2 : 24 * A * k ^ 2 < (c ^ 3 * k) * k ^ 2 :=
      mul_lt_mul_of_pos_right h1 (sq_pos_of_pos hk)
    have hring : (c ^ 3 * k) * k ^ 2 = 6 * ((c * k) ^ 3 / 6) := by ring
    linarith
  rw [Real.exp_neg]
  have hdiv : (4 * A * k ^ 2) / Real.exp (c * k) < 1 := (div_lt_one (Real.exp_pos _)).mpr hgt
  rw [div_eq_mul_inv] at hdiv
  linarith

set_option maxHeartbeats 800000 in
/-- **Step 1 of Lemma 4.2:** Deterministic reservoir partition `B₀, B₁ ⊆ B`
(`Disjoint B₀ B₁`) preserving `A`/`C`-degrees in `H₁ = Hstar[A ∪ C ∪ B₁]` within
`(1 - p ± ε_res) * D_star` and keeping `≥ c_A * k²` absorbing triples per `(a₀, β)`
whose fixed witnesses lie in `B₀`. -/
theorem exists_good_reservoir_B0 {k : ℕ} {B : Type*} [Fintype B] [DecidableEq B]
    (Hstar : Tripartite3Graph (Fin k) (Fin k) B) (D_star : ℕ)
    (δ₁ C_abs p c_A ε_res : ℝ)
    (hδ : 0 < δ₁) (hC : 0 ≤ C_abs)
    (hp_def : p = δ₁ / 4) (hp_lt : p < 1)
    (hcA_def : c_A = (1 - p) * p ^ 2 * (δ₁ / 2))
    (hε_pos : 0 < ε_res) (hε_le : ε_res ≤ δ₁ / 20)
    (hD_lo : (1 + δ₁) * (k : ℝ) ≤ (D_star : ℝ))
    (hD_hi : D_star ≤ 2 * k)
    (hdegA : ∀ a : Fin k, Hstar.degA a = D_star)
    (hdegC : ∀ c : Fin k, Hstar.degC c = D_star)
    (hdegB : ∀ b : B, Hstar.degB b ≤ k)
    (hcodeg : Hstar.CodegLe 2)
    (hgood : ∀ (a₀ β : Fin k),
      let goodTriples := Hstar.edges.filter fun t =>
        t.1 ≠ a₀ ∧ t.2.1 ≠ β ∧
        ∃ y₁ y₂ : B,
          t.2.2 ≠ y₁ ∧ t.2.2 ≠ y₂ ∧ y₁ ≠ y₂ ∧
          (a₀, t.2.1, y₁) ∈ Hstar.edges ∧
          (t.1, β, y₂) ∈ Hstar.edges
      δ₁ * (k : ℝ) ^ 2 - C_abs * (k : ℝ) ≤ (goodTriples.card : ℝ))
    -- Large-`k` threshold (depending solely on `δ₁, C_abs, ε_res`):
    (hk_big1 : 20 * C_abs / δ₁ + 100 ≤ (k : ℝ))
    (hk_big2 : 24 * 2 / (ε_res ^ 2 / 8) ^ 3 < (k : ℝ))
    (hk_big3 : 24 * 1 / ((0.9 * c_A) ^ 2 / 396) ^ 3 < (k : ℝ)) :
    ∃ (B₀ B₁ : Finset B)
      (wit : Fin k → Fin k → (Fin k × Fin k × B) → B × B),
      Disjoint B₀ B₁ ∧
      (∀ b ∈ B₁, 1 ≤ Hstar.degB b) ∧
      let H₁ : Tripartite3Graph (Fin k) (Fin k) B := ⟨Hstar.edges.filter fun t => t.2.2 ∈ B₁⟩
      (∀ a : Fin k,
        (1 - p - ε_res) * (D_star : ℝ) ≤ (H₁.degA a : ℝ) ∧
        (H₁.degA a : ℝ) ≤ (1 - p + ε_res) * (D_star : ℝ)) ∧
      (∀ c : Fin k,
        (1 - p - ε_res) * (D_star : ℝ) ≤ (H₁.degC c : ℝ) ∧
        (H₁.degC c : ℝ) ≤ (1 - p + ε_res) * (D_star : ℝ)) ∧
      (∀ (a₀ β : Fin k),
        let A_set := H₁.edges.filter fun t =>
          t.1 ≠ a₀ ∧ t.2.1 ≠ β ∧
          let y₁ := (wit a₀ β t).1
          let y₂ := (wit a₀ β t).2
          y₁ ∈ B₀ ∧ y₂ ∈ B₀ ∧ t.2.2 ≠ y₁ ∧ t.2.2 ≠ y₂ ∧ y₁ ≠ y₂ ∧
          (a₀, t.2.1, y₁) ∈ Hstar.edges ∧ (t.1, β, y₂) ∈ Hstar.edges
        c_A * (k : ℝ) ^ 2 ≤ (A_set.card : ℝ)) := by
  classical
  have hp_pos : 0 < p := by rw [hp_def]; positivity
  have h1mp_pos : 0 < 1 - p := by linarith
  have hcA_pos : 0 < c_A := by rw [hcA_def]; positivity
  have hk_ge100 : (100 : ℝ) ≤ (k : ℝ) := by
    have : 0 ≤ 20 * C_abs / δ₁ := by positivity
    linarith
  have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
  have hD_pos : (0 : ℝ) < (D_star : ℝ) := by
    have : (k : ℝ) ≤ (D_star : ℝ) := by nlinarith
    linarith
  -- Restrict sampling to active `B`-vertices `B_act = {b : B | 1 ≤ Hstar.degB b}`:
  let B_act : Finset B := Finset.univ.filter fun b : B => 1 ≤ Hstar.degB b
  let eB : Fin B_act.card ≃ {b : B // b ∈ B_act} := (Fintype.equivFinOfCardEq (Fintype.card_coe B_act)).symm
  let m : ℕ := B_act.card
  let toB (i : Fin m) : B := (eB i).1
  have htoB_inj : Function.Injective toB := fun i j h => eB.injective (Subtype.ext h)
  have hmem_Bact : ∀ t ∈ Hstar.edges, t.2.2 ∈ B_act := fun t ht =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.card_pos.mpr ⟨t, Finset.mem_filter.mpr ⟨ht, rfl⟩⟩⟩
  let idxB (b : B) (hb : b ∈ B_act) : Fin m := eB.symm ⟨b, hb⟩
  have htoB_idxB : ∀ b (hb : b ∈ B_act), toB (idxB b hb) = b := fun b hb => by
    simp [toB, idxB]
  -- Fix witnesses `wit a₀ β t` for every `t ∈ goodTriples a₀ β` (default `(t.2.2, t.2.2)` outside):
  let goodSet (a₀ β : Fin k) : Finset (Fin k × Fin k × B) :=
    Hstar.edges.filter fun t =>
      t.1 ≠ a₀ ∧ t.2.1 ≠ β ∧
      ∃ y₁ y₂ : B,
        t.2.2 ≠ y₁ ∧ t.2.2 ≠ y₂ ∧ y₁ ≠ y₂ ∧
        (a₀, t.2.1, y₁) ∈ Hstar.edges ∧
        (t.1, β, y₂) ∈ Hstar.edges
  let wit (a₀ β : Fin k) (t : Fin k × Fin k × B) : B × B :=
    if ht : t ∈ goodSet a₀ β then
      let hex := (Finset.mem_filter.mp ht).2.2.2
      let y₁ := Classical.choose hex
      let y₂ := Classical.choose (Classical.choose_spec hex)
      (y₁, y₂)
    else (t.2.2, t.2.2)
  have hwit_spec : ∀ a₀ β t (ht : t ∈ goodSet a₀ β),
      t.1 ≠ a₀ ∧ t.2.1 ≠ β ∧
      t.2.2 ≠ (wit a₀ β t).1 ∧ t.2.2 ≠ (wit a₀ β t).2 ∧ (wit a₀ β t).1 ≠ (wit a₀ β t).2 ∧
      (a₀, t.2.1, (wit a₀ β t).1) ∈ Hstar.edges ∧
      (t.1, β, (wit a₀ β t).2) ∈ Hstar.edges := by
    intro a₀ β t ht
    have hmem := Finset.mem_filter.mp ht
    have hspec := Classical.choose_spec (Classical.choose_spec hmem.2.2.2)
    refine ⟨hmem.2.1, hmem.2.2.1, ?_⟩
    simp only [wit, ht, ↓reduceDIte]
    exact hspec
  -- Product Bernoulli`(p)` measure on `Fin m → Bool` (`ω i = true` means `toB i ∈ B₀`):
  let μ := bernoulliProd (fun _ : Fin m => p) (fun _ => le_of_lt hp_pos) (fun _ => le_of_lt hp_lt)
  let B0Of (ω : Fin m → Bool) : Finset B := (Finset.univ.filter fun i : Fin m => ω i = true).image toB
  let B1Of (ω : Fin m → Bool) : Finset B := (Finset.univ.filter fun i : Fin m => ω i = false).image toB
  -- Helper: single-coordinate and 3-distinct-coordinate Bernoulli probabilities:
  have hexp_false : ∀ i : Fin m, μ.expect (fun ω => if ω i = false then (1 : ℝ) else 0) = 1 - p := by
    intro i
    let g : Fin m → Bool → ℝ := fun r x => if r = i then (if x = false then 1 else 0) else 1
    have hpt : ∀ ω : Fin m → Bool, (if ω i = false then (1 : ℝ) else 0) = ∏ r : Fin m, g r (ω r) := fun ω => by
      rw [Finset.prod_eq_single i]
      · simp [g]
      · intro r _ hr; simp [g, hr]
      · intro h; exact absurd (Finset.mem_univ i) h
    simp_rw [hpt]; dsimp only [μ]; rw [bernoulliProd_expect_prod]
    rw [Finset.prod_eq_single i]
    · simp [g]
    · intro r _ hr; simp [g, hr]
    · intro h; exact absurd (Finset.mem_univ i) h
  have hexp_triple : ∀ {i₁ i₂ i₃ : Fin m}, i₁ ≠ i₂ → i₁ ≠ i₃ → i₂ ≠ i₃ →
      μ.expect (fun ω => if ω i₁ = false ∧ ω i₂ = true ∧ ω i₃ = true then (1 : ℝ) else 0) =
        (1 - p) * p ^ 2 := by
    intro i₁ i₂ i₃ h12 h13 h23
    let g : Fin m → Bool → ℝ := fun r x =>
      if r = i₁ then (if x = false then 1 else 0)
      else if r = i₂ then (if x = true then 1 else 0)
      else if r = i₃ then (if x = true then 1 else 0)
      else 1
    have hpt : ∀ ω : Fin m → Bool, (if ω i₁ = false ∧ ω i₂ = true ∧ ω i₃ = true then (1 : ℝ) else 0) =
        ∏ r : Fin m, g r (ω r) := by
      intro ω
      rw [← Finset.prod_subset (Finset.subset_univ ({i₁, i₂, i₃} : Finset (Fin m)))]
      · rw [Finset.prod_insert (by simp [h12, h13]), Finset.prod_pair h23]
        simp only [g, ↓reduceIte, h12.symm, h13.symm, h23.symm]
        cases ω i₁ <;> cases ω i₂ <;> cases ω i₃ <;> simp
      · intro r _ hr
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hr
        simp [g, hr.1, hr.2.1, hr.2.2]
    simp_rw [hpt]; dsimp only [μ]; rw [bernoulliProd_expect_prod]
    rw [← Finset.prod_subset (Finset.subset_univ ({i₁, i₂, i₃} : Finset (Fin m)))]
    · rw [Finset.prod_insert (by simp [h12, h13]), Finset.prod_pair h23]
      simp only [g, ↓reduceIte, h12.symm, h13.symm, h23.symm, Bool.false_eq_true, Bool.true_eq_false,
        mul_one, mul_zero, add_zero]
      ring
    · intro r _ hr
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hr
      simp [g, hr.1, hr.2.1, hr.2.2]
  -- Part A: Concentration of `degA_1 a ω` and `degC_1 c ω` (`< 1/2` union bound):
  let degA1 (a : Fin k) (ω : Fin m → Bool) : ℝ :=
    ((Hstar.edges.filter fun t => t.1 = a ∧ t.2.2 ∈ B1Of ω).card : ℝ)
  let degC1 (c : Fin k) (ω : Fin m → Bool) : ℝ :=
    ((Hstar.edges.filter fun t => t.2.1 = c ∧ t.2.2 ∈ B1Of ω).card : ℝ)
  have hmem_B1_iff : ∀ (ω : Fin m → Bool) (b : B) (hb : b ∈ B_act),
      b ∈ B1Of ω ↔ ω (idxB b hb) = false := by
    intro ω b hb
    simp only [B1Of, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, hi, heq⟩
      have : i = idxB b hb := htoB_inj (heq.trans (htoB_idxB b hb).symm)
      rwa [← this]
    · intro h; exact ⟨idxB b hb, h, htoB_idxB b hb⟩
  have hmem_B0_iff : ∀ (ω : Fin m → Bool) (b : B) (hb : b ∈ B_act),
      b ∈ B0Of ω ↔ ω (idxB b hb) = true := by
    intro ω b hb
    simp only [B0Of, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, hi, heq⟩
      have : i = idxB b hb := htoB_inj (heq.trans (htoB_idxB b hb).symm)
      rwa [← this]
    · intro h; exact ⟨idxB b hb, h, htoB_idxB b hb⟩
  -- McDiarmid for `degA1 a` and `degC1 c`:
  have hprob_degA : ∀ a : Fin k,
      μ.prob (fun ω => ε_res * (D_star : ℝ) ≤ |degA1 a ω - (1 - p) * (D_star : ℝ)|) ≤
        2 * Real.exp (-((ε_res ^ 2 / 8) * (k : ℝ))) := by
    intro a
    let EA := Hstar.edges.filter fun t => t.1 = a
    have hEA_card : EA.card = D_star := hdegA a
    have hdeg_sum : ∀ ω, degA1 a ω = ∑ t ∈ EA, if t.2.2 ∈ B1Of ω then (1 : ℝ) else 0 := by
      intro ω
      have heq : (Hstar.edges.filter fun t => t.1 = a ∧ t.2.2 ∈ B1Of ω) = EA.filter fun t => t.2.2 ∈ B1Of ω := by
        ext t; simp [EA]; tauto
      dsimp only [degA1]; rw [heq, Finset.card_filter, Nat.cast_sum]
      exact Finset.sum_congr rfl fun t _ => by split_ifs <;> norm_num
    have hE : μ.expect (degA1 a) = (1 - p) * (D_star : ℝ) := by
      rw [show degA1 a = fun ω => ∑ t ∈ EA, if t.2.2 ∈ B1Of ω then (1 : ℝ) else 0 from funext hdeg_sum, μ.expect_sum]
      calc ∑ t ∈ EA, μ.expect (fun ω => if t.2.2 ∈ B1Of ω then (1 : ℝ) else 0)
          = ∑ t ∈ EA, (1 - p) := Finset.sum_congr rfl fun t ht => by
              have htb := hmem_Bact t (Finset.mem_filter.mp ht).1
              have hpt : (fun ω => if t.2.2 ∈ B1Of ω then (1 : ℝ) else 0) =
                  (fun ω => if ω (idxB t.2.2 htb) = false then (1 : ℝ) else 0) :=
                funext fun ω => by simp only [hmem_B1_iff ω t.2.2 htb]
              rw [hpt]; exact hexp_false (idxB t.2.2 htb)
        _ = (1 - p) * (D_star : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, hEA_card]; ring
    let c_lip (i : Fin m) : ℝ := ((EA.filter fun t => t.2.2 = toB i).card : ℝ)
    have hc_le2 : ∀ i : Fin m, c_lip i ≤ 2 := by
      intro i
      have h1 : (EA.filter fun t => t.2.2 = toB i).card ≤ 2 := by
        have heq : EA.filter (fun t => t.2.2 = toB i) = Hstar.edges.filter (fun t => t.1 = a ∧ t.2.2 = toB i) := by
          ext t; simp [EA]; tauto
        rw [heq]; exact hcodeg.2.1 a (toB i)
      dsimp only [c_lip]; exact_mod_cast h1
    have hdiff : ∀ ω i, |degA1 a (Function.update ω i true) - degA1 a (Function.update ω i false)| ≤ c_lip i := by
      intro ω i
      rw [hdeg_sum, hdeg_sum, ← Finset.sum_sub_distrib]
      have hzero : ∀ t ∈ EA, t.2.2 ≠ toB i →
          (if t.2.2 ∈ B1Of (Function.update ω i true) then (1 : ℝ) else 0) -
          (if t.2.2 ∈ B1Of (Function.update ω i false) then (1 : ℝ) else 0) = 0 := by
        intro t ht hne
        have htb := hmem_Bact t (Finset.mem_filter.mp ht).1
        have hidx_ne : idxB t.2.2 htb ≠ i := fun h => hne (by rw [← h, htoB_idxB])
        simp only [hmem_B1_iff _ t.2.2 htb, Function.update, hidx_ne, ↓reduceDIte, sub_self]
      rw [← Finset.sum_subset (Finset.filter_subset (fun t => t.2.2 = toB i) EA) (fun t ht hnt =>
        hzero t ht (fun h => hnt (Finset.mem_filter.mpr ⟨ht, h⟩)))]
      calc |∑ t ∈ EA.filter (fun t => t.2.2 = toB i), _|
          ≤ ∑ t ∈ EA.filter (fun t => t.2.2 = toB i), |_| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _t ∈ EA.filter (fun t => t.2.2 = toB i), (1 : ℝ) :=
            Finset.sum_le_sum fun t _ => by split_ifs <;> norm_num
        _ = c_lip i := by simp [c_lip]
    have hV_le : ∑ i : Fin m, c_lip i ^ 2 ≤ 2 * (D_star : ℝ) := by
      have hsum_c : ∑ i : Fin m, c_lip i = (D_star : ℝ) := by
        have hpart : EA = Finset.univ.biUnion fun i : Fin m => EA.filter fun t => t.2.2 = toB i := by
          ext t; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
          constructor
          · intro ht; exact ⟨idxB t.2.2 (hmem_Bact t (Finset.mem_filter.mp ht).1), ht, (htoB_idxB _ _).symm⟩
          · rintro ⟨_, ht, _⟩; exact ht
        have hdisj : ∀ i₁ ∈ (Finset.univ : Finset (Fin m)), ∀ i₂ ∈ Finset.univ, i₁ ≠ i₂ →
            Disjoint (EA.filter fun t => t.2.2 = toB i₁) (EA.filter fun t => t.2.2 = toB i₂) := by
          intro i₁ _ i₂ _ hne; rw [Finset.disjoint_left]; intro t h1 h2
          exact hne (htoB_inj ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2))
        have hcard := congrArg Finset.card hpart
        rw [hEA_card, Finset.card_biUnion hdisj] at hcard
        dsimp only [c_lip]; exact_mod_cast hcard.symm
      calc ∑ i : Fin m, c_lip i ^ 2 ≤ ∑ i : Fin m, 2 * c_lip i :=
            Finset.sum_le_sum fun i _ => by
              have hnn : 0 ≤ c_lip i := Nat.cast_nonneg _
              have h2 := hc_le2 i
              nlinarith [sq (c_lip i)]
        _ = 2 * ∑ i : Fin m, c_lip i := (Finset.mul_sum _ _ _).symm
        _ = 2 * (D_star : ℝ) := by rw [hsum_c]
    have hV_pos : 0 < ∑ i : Fin m, c_lip i ^ 2 := by
      have hne : EA.Nonempty := Finset.card_pos.mp (by rw [hEA_card]; exact_mod_cast hD_pos)
      rcases hne with ⟨t₀, ht₀⟩
      let i₀ := idxB t₀.2.2 (hmem_Bact t₀ (Finset.mem_filter.mp ht₀).1)
      have hci0 : (1 : ℝ) ≤ c_lip i₀ := by
        have : 1 ≤ (EA.filter fun t => t.2.2 = toB i₀).card :=
          Finset.card_pos.mpr ⟨t₀, Finset.mem_filter.mpr ⟨ht₀, (htoB_idxB _ _).symm⟩⟩
        dsimp only [c_lip]; exact_mod_cast this
      have hle := Finset.single_le_sum (f := fun i : Fin m => c_lip i ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i₀)
      nlinarith
    have hm := bernoulliProd_mcdiarmid (fun _ : Fin m => p) (fun _ => le_of_lt hp_pos) (fun _ => le_of_lt hp_lt)
      (degA1 a) c_lip (fun _ => Nat.cast_nonneg _) hdiff (by positivity : 0 < ε_res * (D_star : ℝ)) hV_pos
    have hE' : (bernoulliProd (fun _ : Fin m => p) (fun _ => le_of_lt hp_pos) (fun _ => le_of_lt hp_lt)).expect (degA1 a) =
        (1 - p) * (D_star : ℝ) := hE
    dsimp only at hm
    rw [hE'] at hm
    refine le_trans hm ?_
    have hexp_le : -((ε_res * (D_star : ℝ)) ^ 2) / (2 * ∑ i : Fin m, c_lip i ^ 2) ≤
        -((ε_res ^ 2 / 8) * (k : ℝ)) := by
      have h1 : (ε_res ^ 2 / 8) * (k : ℝ) ≤ (ε_res * (D_star : ℝ)) ^ 2 / (2 * ∑ i : Fin m, c_lip i ^ 2) := by
        rw [le_div_iff₀ (mul_pos zero_lt_two hV_pos)]
        have hkD : (k : ℝ) ≤ (D_star : ℝ) := by nlinarith
        have hmul1 : (ε_res ^ 2 / 8) * (k : ℝ) * (2 * ∑ i : Fin m, c_lip i ^ 2) ≤
            (ε_res ^ 2 / 8) * (D_star : ℝ) * (4 * (D_star : ℝ)) := by
          have ha : (ε_res ^ 2 / 8) * (k : ℝ) ≤ (ε_res ^ 2 / 8) * (D_star : ℝ) :=
            mul_le_mul_of_nonneg_left hkD (by positivity)
          exact mul_le_mul ha (by linarith) (by linarith) (by positivity)
        have hring : (ε_res ^ 2 / 8) * (D_star : ℝ) * (4 * (D_star : ℝ)) = (1 : ℝ) / 2 * (ε_res * (D_star : ℝ)) ^ 2 := by ring
        nlinarith [sq_nonneg (ε_res * (D_star : ℝ))]
      linarith [neg_div (2 * ∑ i : Fin m, c_lip i ^ 2) ((ε_res * (D_star : ℝ)) ^ 2)]
    have := Real.exp_le_exp.mpr hexp_le
    linarith
  have hprob_degC : ∀ c : Fin k,
      μ.prob (fun ω => ε_res * (D_star : ℝ) ≤ |degC1 c ω - (1 - p) * (D_star : ℝ)|) ≤
        2 * Real.exp (-((ε_res ^ 2 / 8) * (k : ℝ))) := by
    intro c
    let EC := Hstar.edges.filter fun t => t.2.1 = c
    have hEC_card : EC.card = D_star := hdegC c
    have hdeg_sum : ∀ ω, degC1 c ω = ∑ t ∈ EC, if t.2.2 ∈ B1Of ω then (1 : ℝ) else 0 := by
      intro ω
      have heq : (Hstar.edges.filter fun t => t.2.1 = c ∧ t.2.2 ∈ B1Of ω) = EC.filter fun t => t.2.2 ∈ B1Of ω := by
        ext t; simp [EC]; tauto
      dsimp only [degC1]; rw [heq, Finset.card_filter, Nat.cast_sum]
      exact Finset.sum_congr rfl fun t _ => by split_ifs <;> norm_num
    have hE : μ.expect (degC1 c) = (1 - p) * (D_star : ℝ) := by
      rw [show degC1 c = fun ω => ∑ t ∈ EC, if t.2.2 ∈ B1Of ω then (1 : ℝ) else 0 from funext hdeg_sum, μ.expect_sum]
      calc ∑ t ∈ EC, μ.expect (fun ω => if t.2.2 ∈ B1Of ω then (1 : ℝ) else 0)
          = ∑ t ∈ EC, (1 - p) := Finset.sum_congr rfl fun t ht => by
              have htb := hmem_Bact t (Finset.mem_filter.mp ht).1
              have hpt : (fun ω => if t.2.2 ∈ B1Of ω then (1 : ℝ) else 0) =
                  (fun ω => if ω (idxB t.2.2 htb) = false then (1 : ℝ) else 0) :=
                funext fun ω => by simp only [hmem_B1_iff ω t.2.2 htb]
              rw [hpt]; exact hexp_false (idxB t.2.2 htb)
        _ = (1 - p) * (D_star : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, hEC_card]; ring
    let c_lip (i : Fin m) : ℝ := ((EC.filter fun t => t.2.2 = toB i).card : ℝ)
    have hc_le2 : ∀ i : Fin m, c_lip i ≤ 2 := by
      intro i
      have h1 : (EC.filter fun t => t.2.2 = toB i).card ≤ 2 := by
        have heq : EC.filter (fun t => t.2.2 = toB i) = Hstar.edges.filter (fun t => t.2.1 = c ∧ t.2.2 = toB i) := by
          ext t; simp [EC]; tauto
        rw [heq]; exact hcodeg.2.2 c (toB i)
      dsimp only [c_lip]; exact_mod_cast h1
    have hdiff : ∀ ω i, |degC1 c (Function.update ω i true) - degC1 c (Function.update ω i false)| ≤ c_lip i := by
      intro ω i
      rw [hdeg_sum, hdeg_sum, ← Finset.sum_sub_distrib]
      have hzero : ∀ t ∈ EC, t.2.2 ≠ toB i →
          (if t.2.2 ∈ B1Of (Function.update ω i true) then (1 : ℝ) else 0) -
          (if t.2.2 ∈ B1Of (Function.update ω i false) then (1 : ℝ) else 0) = 0 := by
        intro t ht hne
        have htb := hmem_Bact t (Finset.mem_filter.mp ht).1
        have hidx_ne : idxB t.2.2 htb ≠ i := fun h => hne (by rw [← h, htoB_idxB])
        simp only [hmem_B1_iff _ t.2.2 htb, Function.update, hidx_ne, ↓reduceDIte, sub_self]
      rw [← Finset.sum_subset (Finset.filter_subset (fun t => t.2.2 = toB i) EC) (fun t ht hnt =>
        hzero t ht (fun h => hnt (Finset.mem_filter.mpr ⟨ht, h⟩)))]
      calc |∑ t ∈ EC.filter (fun t => t.2.2 = toB i), _|
          ≤ ∑ t ∈ EC.filter (fun t => t.2.2 = toB i), |_| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _t ∈ EC.filter (fun t => t.2.2 = toB i), (1 : ℝ) :=
            Finset.sum_le_sum fun t _ => by split_ifs <;> norm_num
        _ = c_lip i := by simp [c_lip]
    have hV_le : ∑ i : Fin m, c_lip i ^ 2 ≤ 2 * (D_star : ℝ) := by
      have hsum_c : ∑ i : Fin m, c_lip i = (D_star : ℝ) := by
        have hpart : EC = Finset.univ.biUnion fun i : Fin m => EC.filter fun t => t.2.2 = toB i := by
          ext t; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
          constructor
          · intro ht; exact ⟨idxB t.2.2 (hmem_Bact t (Finset.mem_filter.mp ht).1), ht, (htoB_idxB _ _).symm⟩
          · rintro ⟨_, ht, _⟩; exact ht
        have hdisj : ∀ i₁ ∈ (Finset.univ : Finset (Fin m)), ∀ i₂ ∈ Finset.univ, i₁ ≠ i₂ →
            Disjoint (EC.filter fun t => t.2.2 = toB i₁) (EC.filter fun t => t.2.2 = toB i₂) := by
          intro i₁ _ i₂ _ hne; rw [Finset.disjoint_left]; intro t h1 h2
          exact hne (htoB_inj ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2))
        have hcard := congrArg Finset.card hpart
        rw [hEC_card, Finset.card_biUnion hdisj] at hcard
        dsimp only [c_lip]; exact_mod_cast hcard.symm
      calc ∑ i : Fin m, c_lip i ^ 2 ≤ ∑ i : Fin m, 2 * c_lip i :=
            Finset.sum_le_sum fun i _ => by
              have hnn : 0 ≤ c_lip i := Nat.cast_nonneg _
              have h2 := hc_le2 i
              nlinarith [sq (c_lip i)]
        _ = 2 * ∑ i : Fin m, c_lip i := (Finset.mul_sum _ _ _).symm
        _ = 2 * (D_star : ℝ) := by rw [hsum_c]
    have hV_pos : 0 < ∑ i : Fin m, c_lip i ^ 2 := by
      have hne : EC.Nonempty := Finset.card_pos.mp (by rw [hEC_card]; exact_mod_cast hD_pos)
      rcases hne with ⟨t₀, ht₀⟩
      let i₀ := idxB t₀.2.2 (hmem_Bact t₀ (Finset.mem_filter.mp ht₀).1)
      have hci0 : (1 : ℝ) ≤ c_lip i₀ := by
        have : 1 ≤ (EC.filter fun t => t.2.2 = toB i₀).card :=
          Finset.card_pos.mpr ⟨t₀, Finset.mem_filter.mpr ⟨ht₀, (htoB_idxB _ _).symm⟩⟩
        dsimp only [c_lip]; exact_mod_cast this
      have hle := Finset.single_le_sum (f := fun i : Fin m => c_lip i ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i₀)
      nlinarith
    have hm := bernoulliProd_mcdiarmid (fun _ : Fin m => p) (fun _ => le_of_lt hp_pos) (fun _ => le_of_lt hp_lt)
      (degC1 c) c_lip (fun _ => Nat.cast_nonneg _) hdiff (by positivity : 0 < ε_res * (D_star : ℝ)) hV_pos
    have hE' : (bernoulliProd (fun _ : Fin m => p) (fun _ => le_of_lt hp_pos) (fun _ => le_of_lt hp_lt)).expect (degC1 c) =
        (1 - p) * (D_star : ℝ) := hE
    dsimp only at hm
    rw [hE'] at hm
    refine le_trans hm ?_
    have hexp_le : -((ε_res * (D_star : ℝ)) ^ 2) / (2 * ∑ i : Fin m, c_lip i ^ 2) ≤
        -((ε_res ^ 2 / 8) * (k : ℝ)) := by
      have h1 : (ε_res ^ 2 / 8) * (k : ℝ) ≤ (ε_res * (D_star : ℝ)) ^ 2 / (2 * ∑ i : Fin m, c_lip i ^ 2) := by
        rw [le_div_iff₀ (mul_pos zero_lt_two hV_pos)]
        have hkD : (k : ℝ) ≤ (D_star : ℝ) := by nlinarith
        have hmul1 : (ε_res ^ 2 / 8) * (k : ℝ) * (2 * ∑ i : Fin m, c_lip i ^ 2) ≤
            (ε_res ^ 2 / 8) * (D_star : ℝ) * (4 * (D_star : ℝ)) := by
          have ha : (ε_res ^ 2 / 8) * (k : ℝ) ≤ (ε_res ^ 2 / 8) * (D_star : ℝ) :=
            mul_le_mul_of_nonneg_left hkD (by positivity)
          exact mul_le_mul ha (by linarith) (by linarith) (by positivity)
        have hring : (ε_res ^ 2 / 8) * (D_star : ℝ) * (4 * (D_star : ℝ)) = (1 : ℝ) / 2 * (ε_res * (D_star : ℝ)) ^ 2 := by ring
        nlinarith [sq_nonneg (ε_res * (D_star : ℝ))]
      linarith [neg_div (2 * ∑ i : Fin m, c_lip i ^ 2) ((ε_res * (D_star : ℝ)) ^ 2)]
    have := Real.exp_le_exp.mpr hexp_le
    linarith
  -- Part B: Concentration of `absCount a₀ β ω` (`< 1/2` union bound over all `k^2` pairs):
  let absCount (a₀ β : Fin k) (ω : Fin m → Bool) : ℝ :=
    ((goodSet a₀ β).filter fun t =>
      t.2.2 ∈ B1Of ω ∧ (wit a₀ β t).1 ∈ B0Of ω ∧ (wit a₀ β t).2 ∈ B0Of ω).card
  have hprob_abs : ∀ (a₀ β : Fin k),
      μ.prob (fun ω => absCount a₀ β ω < c_A * (k : ℝ) ^ 2) ≤
        2 * Real.exp (-(((0.9 * c_A) ^ 2 / 396) * (k : ℝ))) := by
    intro a₀ β
    have hsum_abs : ∀ ω, absCount a₀ β ω = ∑ t ∈ goodSet a₀ β,
        if t.2.2 ∈ B1Of ω ∧ (wit a₀ β t).1 ∈ B0Of ω ∧ (wit a₀ β t).2 ∈ B0Of ω then (1 : ℝ) else 0 := by
      intro ω; dsimp only [absCount]; rw [Finset.card_filter, Nat.cast_sum]
      exact Finset.sum_congr rfl fun t _ => by split_ifs <;> norm_num
    have hE_abs : 1.9 * c_A * (k : ℝ) ^ 2 ≤ μ.expect (absCount a₀ β) := by
      rw [show absCount a₀ β = fun ω => ∑ t ∈ goodSet a₀ β,
        if t.2.2 ∈ B1Of ω ∧ (wit a₀ β t).1 ∈ B0Of ω ∧ (wit a₀ β t).2 ∈ B0Of ω then (1 : ℝ) else 0 from
        funext hsum_abs, μ.expect_sum]
      have hterm : ∀ t ∈ goodSet a₀ β,
          μ.expect (fun ω => if t.2.2 ∈ B1Of ω ∧ (wit a₀ β t).1 ∈ B0Of ω ∧ (wit a₀ β t).2 ∈ B0Of ω
            then (1 : ℝ) else 0) = (1 - p) * p ^ 2 := by
        intro t ht
        have hs := hwit_spec a₀ β t ht
        have hb0 := hmem_Bact t (Finset.mem_filter.mp ht).1
        have hb1 := hmem_Bact (a₀, t.2.1, (wit a₀ β t).1) hs.2.2.2.2.2.1
        have hb2 := hmem_Bact (t.1, β, (wit a₀ β t).2) hs.2.2.2.2.2.2
        have h12 : idxB t.2.2 hb0 ≠ idxB (wit a₀ β t).1 hb1 := fun h =>
          hs.2.2.1 (by rw [← htoB_idxB t.2.2 hb0, ← htoB_idxB (wit a₀ β t).1 hb1, h])
        have h13 : idxB t.2.2 hb0 ≠ idxB (wit a₀ β t).2 hb2 := fun h =>
          hs.2.2.2.1 (by rw [← htoB_idxB t.2.2 hb0, ← htoB_idxB (wit a₀ β t).2 hb2, h])
        have h23 : idxB (wit a₀ β t).1 hb1 ≠ idxB (wit a₀ β t).2 hb2 := fun h =>
          hs.2.2.2.2.1 (by rw [← htoB_idxB (wit a₀ β t).1 hb1, ← htoB_idxB (wit a₀ β t).2 hb2, h])
        have hpt : ∀ ω, (if t.2.2 ∈ B1Of ω ∧ (wit a₀ β t).1 ∈ B0Of ω ∧ (wit a₀ β t).2 ∈ B0Of ω then (1 : ℝ) else 0) =
            (if ω (idxB t.2.2 hb0) = false ∧ ω (idxB (wit a₀ β t).1 hb1) = true ∧
                ω (idxB (wit a₀ β t).2 hb2) = true then (1 : ℝ) else 0) := fun ω => by
          simp only [hmem_B1_iff ω t.2.2 hb0, hmem_B0_iff ω (wit a₀ β t).1 hb1, hmem_B0_iff ω (wit a₀ β t).2 hb2]
        simp_rw [hpt]
        exact hexp_triple h12 h13 h23
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
      have hg_lb : δ₁ * (k : ℝ) ^ 2 - C_abs * (k : ℝ) ≤ ((goodSet a₀ β).card : ℝ) := by
        convert hgood a₀ β
      have hCk : C_abs * (k : ℝ) ≤ 0.05 * δ₁ * (k : ℝ) ^ 2 := by
        have h1 : 20 * C_abs / δ₁ ≤ (k : ℝ) := by linarith
        have h2 : 20 * C_abs ≤ δ₁ * (k : ℝ) := by have := (div_le_iff₀ hδ).mp h1; linarith
        have h3 := mul_le_mul_of_nonneg_right h2 (le_of_lt hk_pos)
        linarith [show δ₁ * (k : ℝ) * (k : ℝ) = δ₁ * (k : ℝ) ^ 2 by ring]
      have hcard_ge : 0.95 * δ₁ * (k : ℝ) ^ 2 ≤ ((goodSet a₀ β).card : ℝ) := by linarith
      have hmul := mul_le_mul_of_nonneg_right hcard_ge (by positivity : 0 ≤ (1 - p) * p ^ 2)
      rw [hcA_def]; linarith
    -- Bounded differences `c_i ≤ c1_i + c2_i + c3_i` with `∑ c_i^2 ≤ 198 * k^3`:
    let c1 (i : Fin m) : ℝ := ((Hstar.edges.filter fun t => t.2.2 = toB i).card : ℝ)
    let c2 (i : Fin m) : ℝ := (((goodSet a₀ β).filter fun t => (wit a₀ β t).1 = toB i).card : ℝ)
    let c3 (i : Fin m) : ℝ := (((goodSet a₀ β).filter fun t => (wit a₀ β t).2 = toB i).card : ℝ)
    let c_lip (i : Fin m) : ℝ := c1 i + c2 i + c3 i
    have hdiff : ∀ ω i, |absCount a₀ β (Function.update ω i true) - absCount a₀ β (Function.update ω i false)| ≤ c_lip i := by
      intro ω i
      rw [hsum_abs, hsum_abs, ← Finset.sum_sub_distrib]
      let Aff := (goodSet a₀ β).filter fun t =>
        t.2.2 = toB i ∨ (wit a₀ β t).1 = toB i ∨ (wit a₀ β t).2 = toB i
      have hzero : ∀ t ∈ goodSet a₀ β, t ∉ Aff →
          (if t.2.2 ∈ B1Of (Function.update ω i true) ∧ (wit a₀ β t).1 ∈ B0Of (Function.update ω i true) ∧
              (wit a₀ β t).2 ∈ B0Of (Function.update ω i true) then (1 : ℝ) else 0) -
          (if t.2.2 ∈ B1Of (Function.update ω i false) ∧ (wit a₀ β t).1 ∈ B0Of (Function.update ω i false) ∧
              (wit a₀ β t).2 ∈ B0Of (Function.update ω i false) then (1 : ℝ) else 0) = 0 := by
        intro t ht hna
        have hne : t.2.2 ≠ toB i ∧ (wit a₀ β t).1 ≠ toB i ∧ (wit a₀ β t).2 ≠ toB i := by
          have := mt (fun h => Finset.mem_filter.mpr ⟨ht, h⟩) hna
          push Not at this; exact this
        have hs := hwit_spec a₀ β t ht
        have hb0 := hmem_Bact t (Finset.mem_filter.mp ht).1
        have hb1 := hmem_Bact (a₀, t.2.1, (wit a₀ β t).1) hs.2.2.2.2.2.1
        have hb2 := hmem_Bact (t.1, β, (wit a₀ β t).2) hs.2.2.2.2.2.2
        have h0n : idxB t.2.2 hb0 ≠ i := fun h => hne.1 (by rw [← h, htoB_idxB])
        have h1n : idxB (wit a₀ β t).1 hb1 ≠ i := fun h => hne.2.1 (by rw [← h, htoB_idxB])
        have h2n : idxB (wit a₀ β t).2 hb2 ≠ i := fun h => hne.2.2 (by rw [← h, htoB_idxB])
        simp only [hmem_B1_iff _ _ hb0, hmem_B0_iff _ _ hb1, hmem_B0_iff _ _ hb2,
          Function.update, h0n, h1n, h2n, ↓reduceDIte, sub_self]
      rw [← Finset.sum_subset (Finset.filter_subset _ _) hzero]
      have hAff_le : (Aff.card : ℝ) ≤ c_lip i := by
        have hsub : Aff ⊆ (Hstar.edges.filter fun t => t.2.2 = toB i) ∪
            ((goodSet a₀ β).filter fun t => (wit a₀ β t).1 = toB i) ∪
            ((goodSet a₀ β).filter fun t => (wit a₀ β t).2 = toB i) := by
          intro t ht; rcases Finset.mem_filter.mp ht with ⟨htg, h0 | h1 | h2⟩
          · exact Finset.mem_union_left _ (Finset.mem_union_left _
              (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp htg).1, h0⟩))
          · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨htg, h1⟩))
          · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨htg, h2⟩)
        have hnat := le_trans (Finset.card_le_card hsub)
          (le_trans (Finset.card_union_le _ _) (Nat.add_le_add_right (Finset.card_union_le _ _) _))
        dsimp only [c_lip, c1, c2, c3]; exact_mod_cast hnat
      calc |∑ t ∈ Aff, _| ≤ ∑ t ∈ Aff, |_| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _t ∈ Aff, (1 : ℝ) := Finset.sum_le_sum fun t _ => by split_ifs <;> norm_num
        _ = (Aff.card : ℝ) := by simp
        _ ≤ c_lip i := hAff_le
    -- Bound `∑ c1^2 ≤ 2 k^3`, `∑ c2^2 ≤ 32 k^3`, `∑ c3^2 ≤ 32 k^3`, hence `∑ c_lip^2 ≤ 198 k^3`:
    have hV_le : ∑ i : Fin m, c_lip i ^ 2 ≤ 198 * (k : ℝ) ^ 3 := by
      have hS1 : ∑ i : Fin m, c1 i ^ 2 ≤ 2 * (k : ℝ) ^ 3 := by
        have hsum1 : ∑ i : Fin m, c1 i ≤ 2 * (k : ℝ) ^ 2 := by
          have hpart : Hstar.edges = Finset.univ.biUnion fun i : Fin m => Hstar.edges.filter fun t => t.2.2 = toB i := by
            ext t; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
            exact ⟨fun ht => ⟨idxB t.2.2 (hmem_Bact t ht), ht, (htoB_idxB _ _).symm⟩, fun ⟨_, ht, _⟩ => ht⟩
          have hdisj : ∀ i₁ ∈ (Finset.univ : Finset (Fin m)), ∀ i₂ ∈ Finset.univ, i₁ ≠ i₂ →
              Disjoint (Hstar.edges.filter fun t => t.2.2 = toB i₁) (Hstar.edges.filter fun t => t.2.2 = toB i₂) := by
            intro i₁ _ i₂ _ hne; rw [Finset.disjoint_left]; intro t h1 h2
            exact hne (htoB_inj ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2))
          have htot : Hstar.edges.card = k * D_star := by
            have hp : Hstar.edges = Finset.univ.biUnion fun a : Fin k => Hstar.edges.filter fun t => t.1 = a := by
              ext t; simp
            rw [hp, Finset.card_biUnion]
            · calc ∑ a : Fin k, (Hstar.edges.filter fun t => t.1 = a).card
                  = ∑ _a : Fin k, D_star := Finset.sum_congr rfl fun a _ => hdegA a
                _ = k * D_star := by simp
            · intro a₁ _ a₂ _ hne; change Disjoint _ _; rw [Finset.disjoint_left]; intro t h1 h2
              exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
          have hcard := congrArg Finset.card hpart
          rw [htot, Finset.card_biUnion hdisj] at hcard
          have hle_nat : ∑ i : Fin m, (Hstar.edges.filter fun t => t.2.2 = toB i).card ≤ 2 * k * k := by
            rw [← hcard]; nlinarith [hD_hi]
          have hr : ∑ i : Fin m, c1 i ≤ 2 * (k : ℝ) * (k : ℝ) := by dsimp only [c1]; exact_mod_cast hle_nat
          linarith [sq (k : ℝ)]
        calc ∑ i : Fin m, c1 i ^ 2 ≤ ∑ i : Fin m, (k : ℝ) * c1 i :=
              Finset.sum_le_sum fun i _ => by
                have h1 : c1 i ≤ (k : ℝ) := by dsimp only [c1]; exact_mod_cast hdegB (toB i)
                have hnn : 0 ≤ c1 i := Nat.cast_nonneg _
                nlinarith [sq (c1 i)]
          _ = (k : ℝ) * ∑ i : Fin m, c1 i := (Finset.mul_sum _ _ _).symm
          _ ≤ (k : ℝ) * (2 * (k : ℝ) ^ 2) := mul_le_mul_of_nonneg_left hsum1 (le_of_lt hk_pos)
          _ = 2 * (k : ℝ) ^ 3 := by ring
      have hS2 : ∑ i : Fin m, c2 i ^ 2 ≤ 32 * (k : ℝ) ^ 3 := by
        let Supp2 := Finset.univ.filter fun i : Fin m => ∃ c : Fin k, (a₀, c, toB i) ∈ Hstar.edges
        have hSupp2_card : Supp2.card ≤ 2 * k := by
          have hsub : Supp2 ⊆ (Hstar.edges.filter fun t => t.1 = a₀).image
              (fun t => if h : t ∈ Hstar.edges then idxB t.2.2 (hmem_Bact t h) else ⟨0, by
                have : 0 < m := by
                  by_contra h0; have hm0 : m = 0 := by omega
                  have hne : (Hstar.edges.filter fun t => t.1 = a₀).Nonempty :=
                    Finset.card_pos.mp (by change 0 < Hstar.degA a₀; rw [hdegA a₀]; exact_mod_cast hD_pos)
                  rcases hne with ⟨t₀, ht₀⟩
                  exact Fin.elim0 (hm0 ▸ idxB t₀.2.2 (hmem_Bact t₀ (Finset.mem_filter.mp ht₀).1))
                exact this⟩) := by
            intro i hi
            rcases (Finset.mem_filter.mp hi).2 with ⟨c, hc⟩
            refine Finset.mem_image.mpr ⟨(a₀, c, toB i), Finset.mem_filter.mpr ⟨hc, rfl⟩, ?_⟩
            simp only [hc, ↓reduceDIte]
            exact htoB_inj (htoB_idxB (toB i) _)
          exact le_trans (Finset.card_le_card hsub) (le_trans Finset.card_image_le
            (by change Hstar.degA a₀ ≤ 2 * k; rw [hdegA a₀]; exact hD_hi))
        have hc2_zero : ∀ i : Fin m, i ∉ Supp2 → c2 i = 0 := by
          intro i hni
          have hemp : ((goodSet a₀ β).filter fun t => (wit a₀ β t).1 = toB i) = ∅ := by
            rw [Finset.filter_eq_empty_iff]; intro t ht heq
            have hs := hwit_spec a₀ β t ht
            apply hni; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, t.2.1, heq ▸ hs.2.2.2.2.2.1⟩
          simp [c2, hemp]
        have hc2_le : ∀ i : Fin m, c2 i ≤ 4 * (k : ℝ) := by
          intro i
          let Cols := Finset.univ.filter fun c : Fin k => (a₀, c, toB i) ∈ Hstar.edges
          have hCols : Cols.card ≤ 2 := by
            have hle : Cols.card ≤ (Hstar.edges.filter fun t => t.1 = a₀ ∧ t.2.2 = toB i).card := by
              refine Finset.card_le_card_of_injOn (fun c => (a₀, c, toB i))
                (fun c hc => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hc).2, rfl, rfl⟩)
                (fun _ _ _ _ h => by cases h; rfl)
            exact le_trans hle (hcodeg.2.1 a₀ (toB i))
          have hsub : ((goodSet a₀ β).filter fun t => (wit a₀ β t).1 = toB i) ⊆
              Cols.biUnion fun c => Hstar.edges.filter fun t => t.2.1 = c := by
            intro t ht; rcases Finset.mem_filter.mp ht with ⟨htg, heq⟩
            have hs := hwit_spec a₀ β t htg
            exact Finset.mem_biUnion.mpr ⟨t.2.1,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq ▸ hs.2.2.2.2.2.1⟩,
              Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp htg).1, rfl⟩⟩
          have hnat : ((goodSet a₀ β).filter fun t => (wit a₀ β t).1 = toB i).card ≤ 4 * k := by
            calc ((goodSet a₀ β).filter fun t => (wit a₀ β t).1 = toB i).card
                ≤ _ := Finset.card_le_card hsub
              _ ≤ ∑ c ∈ Cols, (Hstar.edges.filter fun t => t.2.1 = c).card := Finset.card_biUnion_le
              _ = ∑ _c ∈ Cols, D_star := Finset.sum_congr rfl fun c _ => hdegC c
              _ = Cols.card * D_star := by simp
              _ ≤ 2 * (2 * k) := Nat.mul_le_mul hCols hD_hi
              _ = 4 * k := by ring
          dsimp only [c2]; exact_mod_cast hnat
        calc ∑ i : Fin m, c2 i ^ 2 = ∑ i ∈ Supp2, c2 i ^ 2 := by
              symm; exact Finset.sum_subset (Finset.subset_univ Supp2) fun i _ hni => by rw [hc2_zero i hni]; norm_num
          _ ≤ ∑ _i ∈ Supp2, (4 * (k : ℝ)) ^ 2 := Finset.sum_le_sum fun i _ =>
              pow_le_pow_left₀ (Nat.cast_nonneg _) (hc2_le i) 2
          _ = (Supp2.card : ℝ) * (16 * (k : ℝ) ^ 2) := by rw [Finset.sum_const, nsmul_eq_mul]; ring
          _ ≤ (2 * (k : ℝ)) * (16 * (k : ℝ) ^ 2) := by
              have hSr : (Supp2.card : ℝ) ≤ 2 * (k : ℝ) := by exact_mod_cast hSupp2_card
              exact mul_le_mul_of_nonneg_right hSr (by positivity)
          _ = 32 * (k : ℝ) ^ 3 := by ring
      have hS3 : ∑ i : Fin m, c3 i ^ 2 ≤ 32 * (k : ℝ) ^ 3 := by
        let Supp3 := Finset.univ.filter fun i : Fin m => ∃ a : Fin k, (a, β, toB i) ∈ Hstar.edges
        have hSupp3_card : Supp3.card ≤ 2 * k := by
          have hsub : Supp3 ⊆ (Hstar.edges.filter fun t => t.2.1 = β).image
              (fun t => if h : t ∈ Hstar.edges then idxB t.2.2 (hmem_Bact t h) else ⟨0, by
                have : 0 < m := by
                  by_contra h0; have hm0 : m = 0 := by omega
                  have hne : (Hstar.edges.filter fun t => t.2.1 = β).Nonempty :=
                    Finset.card_pos.mp (by change 0 < Hstar.degC β; rw [hdegC β]; exact_mod_cast hD_pos)
                  rcases hne with ⟨t₀, ht₀⟩
                  exact Fin.elim0 (hm0 ▸ idxB t₀.2.2 (hmem_Bact t₀ (Finset.mem_filter.mp ht₀).1))
                exact this⟩) := by
            intro i hi
            rcases (Finset.mem_filter.mp hi).2 with ⟨a, ha⟩
            refine Finset.mem_image.mpr ⟨(a, β, toB i), Finset.mem_filter.mpr ⟨ha, rfl⟩, ?_⟩
            simp only [ha, ↓reduceDIte]
            exact htoB_inj (htoB_idxB (toB i) _)
          exact le_trans (Finset.card_le_card hsub) (le_trans Finset.card_image_le
            (by change Hstar.degC β ≤ 2 * k; rw [hdegC β]; exact hD_hi))
        have hc3_zero : ∀ i : Fin m, i ∉ Supp3 → c3 i = 0 := by
          intro i hni
          have hemp : ((goodSet a₀ β).filter fun t => (wit a₀ β t).2 = toB i) = ∅ := by
            rw [Finset.filter_eq_empty_iff]; intro t ht heq
            have hs := hwit_spec a₀ β t ht
            apply hni; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, t.1, heq ▸ hs.2.2.2.2.2.2⟩
          simp [c3, hemp]
        have hc3_le : ∀ i : Fin m, c3 i ≤ 4 * (k : ℝ) := by
          intro i
          let As := Finset.univ.filter fun a : Fin k => (a, β, toB i) ∈ Hstar.edges
          have hAs : As.card ≤ 2 := by
            have hle : As.card ≤ (Hstar.edges.filter fun t => t.2.1 = β ∧ t.2.2 = toB i).card := by
              refine Finset.card_le_card_of_injOn (fun a => (a, β, toB i))
                (fun a ha => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp ha).2, rfl, rfl⟩)
                (fun _ _ _ _ h => by cases h; rfl)
            exact le_trans hle (hcodeg.2.2 β (toB i))
          have hsub : ((goodSet a₀ β).filter fun t => (wit a₀ β t).2 = toB i) ⊆
              As.biUnion fun a => Hstar.edges.filter fun t => t.1 = a := by
            intro t ht; rcases Finset.mem_filter.mp ht with ⟨htg, heq⟩
            have hs := hwit_spec a₀ β t htg
            exact Finset.mem_biUnion.mpr ⟨t.1,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq ▸ hs.2.2.2.2.2.2⟩,
              Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp htg).1, rfl⟩⟩
          have hnat : ((goodSet a₀ β).filter fun t => (wit a₀ β t).2 = toB i).card ≤ 4 * k := by
            calc ((goodSet a₀ β).filter fun t => (wit a₀ β t).2 = toB i).card
                ≤ _ := Finset.card_le_card hsub
              _ ≤ ∑ a ∈ As, (Hstar.edges.filter fun t => t.1 = a).card := Finset.card_biUnion_le
              _ = ∑ _a ∈ As, D_star := Finset.sum_congr rfl fun a _ => hdegA a
              _ = As.card * D_star := by simp
              _ ≤ 2 * (2 * k) := Nat.mul_le_mul hAs hD_hi
              _ = 4 * k := by ring
          dsimp only [c3]; exact_mod_cast hnat
        calc ∑ i : Fin m, c3 i ^ 2 = ∑ i ∈ Supp3, c3 i ^ 2 := by
              symm; exact Finset.sum_subset (Finset.subset_univ Supp3) fun i _ hni => by rw [hc3_zero i hni]; norm_num
          _ ≤ ∑ _i ∈ Supp3, (4 * (k : ℝ)) ^ 2 := Finset.sum_le_sum fun i _ =>
              pow_le_pow_left₀ (Nat.cast_nonneg _) (hc3_le i) 2
          _ = (Supp3.card : ℝ) * (16 * (k : ℝ) ^ 2) := by rw [Finset.sum_const, nsmul_eq_mul]; ring
          _ ≤ (2 * (k : ℝ)) * (16 * (k : ℝ) ^ 2) := by
              have hSr : (Supp3.card : ℝ) ≤ 2 * (k : ℝ) := by exact_mod_cast hSupp3_card
              exact mul_le_mul_of_nonneg_right hSr (by positivity)
          _ = 32 * (k : ℝ) ^ 3 := by ring
      calc ∑ i : Fin m, c_lip i ^ 2
          ≤ ∑ i : Fin m, (3 * c1 i ^ 2 + 3 * c2 i ^ 2 + 3 * c3 i ^ 2) :=
            Finset.sum_le_sum fun i _ => by
              dsimp only [c_lip]
              nlinarith [sq_nonneg (c1 i - c2 i), sq_nonneg (c2 i - c3 i), sq_nonneg (c3 i - c1 i)]
        _ = 3 * (∑ i : Fin m, c1 i ^ 2) + 3 * (∑ i : Fin m, c2 i ^ 2) + 3 * (∑ i : Fin m, c3 i ^ 2) := by
            simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
        _ ≤ 198 * (k : ℝ) ^ 3 := by linarith
    have hV_pos : 0 < ∑ i : Fin m, c_lip i ^ 2 := by
      have hne : Hstar.edges.Nonempty := by
        have h1 : (Hstar.edges.filter fun t => t.1 = a₀).Nonempty :=
          Finset.card_pos.mp (by change 0 < Hstar.degA a₀; rw [hdegA a₀]; exact_mod_cast hD_pos)
        rcases h1 with ⟨t₀, ht₀⟩; exact ⟨t₀, (Finset.mem_filter.mp ht₀).1⟩
      rcases hne with ⟨t₀, ht₀⟩
      let i₀ := idxB t₀.2.2 (hmem_Bact t₀ ht₀)
      have hc10 : (1 : ℝ) ≤ c1 i₀ := by
        have : 1 ≤ (Hstar.edges.filter fun t => t.2.2 = toB i₀).card :=
          Finset.card_pos.mpr ⟨t₀, Finset.mem_filter.mpr ⟨ht₀, (htoB_idxB _ _).symm⟩⟩
        dsimp only [c1]; exact_mod_cast this
      have hle := Finset.single_le_sum (f := fun i : Fin m => c_lip i ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i₀)
      have h2nn : 0 ≤ c2 i₀ := Nat.cast_nonneg _
      have h3nn : 0 ≤ c3 i₀ := Nat.cast_nonneg _
      have hcl : 1 ≤ c_lip i₀ := by change 1 ≤ c1 i₀ + c2 i₀ + c3 i₀; linarith
      have hsq1 : (1 : ℝ) ≤ c_lip i₀ ^ 2 := by
        have := mul_le_mul hcl hcl (by norm_num) (by linarith)
        linarith [sq (c_lip i₀)]
      linarith
    have hc_nn : ∀ i : Fin m, 0 ≤ c_lip i := fun i =>
      add_nonneg (add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
    have hm := bernoulliProd_mcdiarmid (fun _ : Fin m => p) (fun _ => le_of_lt hp_pos) (fun _ => le_of_lt hp_lt)
      (absCount a₀ β) c_lip hc_nn hdiff
      (by positivity : 0 < 0.9 * c_A * (k : ℝ) ^ 2) hV_pos
    dsimp only at hm
    have hmono : μ.prob (fun ω => absCount a₀ β ω < c_A * (k : ℝ) ^ 2) ≤
        μ.prob (fun ω => 0.9 * c_A * (k : ℝ) ^ 2 ≤ |absCount a₀ β ω - μ.expect (absCount a₀ β)|) :=
      μ.prob_mono fun ω hlt => by
        have : 0.9 * c_A * (k : ℝ) ^ 2 ≤ μ.expect (absCount a₀ β) - absCount a₀ β ω := by linarith
        linarith [neg_le_abs (absCount a₀ β ω - μ.expect (absCount a₀ β))]
    refine le_trans hmono (le_trans (show μ.prob _ ≤ _ from hm) ?_)
    have hexp_le : -((0.9 * c_A * (k : ℝ) ^ 2) ^ 2) / (2 * ∑ i : Fin m, c_lip i ^ 2) ≤
        -(((0.9 * c_A) ^ 2 / 396) * (k : ℝ)) := by
      have h1 : ((0.9 * c_A) ^ 2 / 396) * (k : ℝ) ≤
          (0.9 * c_A * (k : ℝ) ^ 2) ^ 2 / (2 * ∑ i : Fin m, c_lip i ^ 2) := by
        rw [le_div_iff₀ (mul_pos zero_lt_two hV_pos)]
        have hmul := mul_le_mul_of_nonneg_left (show 2 * ∑ i : Fin m, c_lip i ^ 2 ≤ 396 * (k : ℝ) ^ 3 by linarith)
          (by positivity : 0 ≤ ((0.9 * c_A) ^ 2 / 396) * (k : ℝ))
        have hring : ((0.9 * c_A) ^ 2 / 396) * (k : ℝ) * (396 * (k : ℝ) ^ 3) = (0.9 * c_A * (k : ℝ) ^ 2) ^ 2 := by ring
        linarith
      linarith [neg_div (2 * ∑ i : Fin m, c_lip i ^ 2) ((0.9 * c_A * (k : ℝ) ^ 2) ^ 2)]
    have := Real.exp_le_exp.mpr hexp_le
    linarith
  -- Union bound `< 1/2 + 1/2 = 1` gives a deterministic `ω`!
  let BadDeg (ω : Fin m → Bool) : Prop :=
    (∃ a : Fin k, ε_res * (D_star : ℝ) ≤ |degA1 a ω - (1 - p) * (D_star : ℝ)|) ∨
    (∃ c : Fin k, ε_res * (D_star : ℝ) ≤ |degC1 c ω - (1 - p) * (D_star : ℝ)|)
  let BadAbs (ω : Fin m → Bool) : Prop :=
    ∃ q : Fin k × Fin k, absCount q.1 q.2 ω < c_A * (k : ℝ) ^ 2
  have hBD : μ.prob BadDeg < (1 : ℝ) / 2 := by
    have hu1 := μ.prob_exists_le_sum (Finset.univ : Finset (Fin k))
      (fun a ω => ε_res * (D_star : ℝ) ≤ |degA1 a ω - (1 - p) * (D_star : ℝ)|)
    have hu2 := μ.prob_exists_le_sum (Finset.univ : Finset (Fin k))
      (fun c ω => ε_res * (D_star : ℝ) ≤ |degC1 c ω - (1 - p) * (D_star : ℝ)|)
    have h1 : μ.prob (fun ω => ∃ a : Fin k, ε_res * (D_star : ℝ) ≤ |degA1 a ω - (1 - p) * (D_star : ℝ)|) ≤
        (k : ℝ) * (2 * Real.exp (-((ε_res ^ 2 / 8) * (k : ℝ)))) := by
      have hEq : (fun ω => ∃ a : Fin k, ε_res * (D_star : ℝ) ≤ |degA1 a ω - (1 - p) * (D_star : ℝ)|) =
          (fun ω => ∃ a ∈ (Finset.univ : Finset (Fin k)),
            ε_res * (D_star : ℝ) ≤ |degA1 a ω - (1 - p) * (D_star : ℝ)|) := by ext ω; simp
      rw [hEq]
      refine le_trans hu1 ?_
      calc ∑ a : Fin k, _ ≤ ∑ _a : Fin k, (2 * Real.exp (-((ε_res ^ 2 / 8) * (k : ℝ)))) :=
            Finset.sum_le_sum fun a _ => hprob_degA a
        _ = (k : ℝ) * (2 * Real.exp (-((ε_res ^ 2 / 8) * (k : ℝ)))) := by simp
    have h2 : μ.prob (fun ω => ∃ c : Fin k, ε_res * (D_star : ℝ) ≤ |degC1 c ω - (1 - p) * (D_star : ℝ)|) ≤
        (k : ℝ) * (2 * Real.exp (-((ε_res ^ 2 / 8) * (k : ℝ)))) := by
      have hEq : (fun ω => ∃ c : Fin k, ε_res * (D_star : ℝ) ≤ |degC1 c ω - (1 - p) * (D_star : ℝ)|) =
          (fun ω => ∃ c ∈ (Finset.univ : Finset (Fin k)),
            ε_res * (D_star : ℝ) ≤ |degC1 c ω - (1 - p) * (D_star : ℝ)|) := by ext ω; simp
      rw [hEq]
      refine le_trans hu2 ?_
      calc ∑ c : Fin k, _ ≤ ∑ _c : Fin k, (2 * Real.exp (-((ε_res ^ 2 / 8) * (k : ℝ)))) :=
            Finset.sum_le_sum fun c _ => hprob_degC c
        _ = (k : ℝ) * (2 * Real.exp (-((ε_res ^ 2 / 8) * (k : ℝ)))) := by simp
    have htot : μ.prob BadDeg ≤ 2 * (k : ℝ) ^ 2 * (2 * Real.exp (-((ε_res ^ 2 / 8) * (k : ℝ)))) := by
      have hor := μ.prob_or_le
        (fun ω => ∃ a : Fin k, ε_res * (D_star : ℝ) ≤ |degA1 a ω - (1 - p) * (D_star : ℝ)|)
        (fun ω => ∃ c : Fin k, ε_res * (D_star : ℝ) ≤ |degC1 c ω - (1 - p) * (D_star : ℝ)|)
      have hk_sq : (k : ℝ) ≤ (k : ℝ) ^ 2 := by nlinarith
      have hmul := mul_le_mul_of_nonneg_right hk_sq (by positivity : 0 ≤ 2 * Real.exp (-((ε_res ^ 2 / 8) * (k : ℝ))))
      linarith
    exact lt_of_le_of_lt htot (exp_k2_tail_lt_half (by norm_num) (by positivity) hk_pos hk_big2)
  have hBA : μ.prob BadAbs < (1 : ℝ) / 2 := by
    have hu := μ.prob_exists_le_sum (Finset.univ : Finset (Fin k × Fin k))
      (fun q ω => absCount q.1 q.2 ω < c_A * (k : ℝ) ^ 2)
    have hEq : BadAbs = (fun ω => ∃ q ∈ (Finset.univ : Finset (Fin k × Fin k)),
        absCount q.1 q.2 ω < c_A * (k : ℝ) ^ 2) := by ext ω; simp [BadAbs]
    have htot : μ.prob BadAbs ≤ 1 * (k : ℝ) ^ 2 * (2 * Real.exp (-(((0.9 * c_A) ^ 2 / 396) * (k : ℝ)))) := by
      rw [hEq]
      refine le_trans hu ?_
      calc ∑ q : Fin k × Fin k, _ ≤ ∑ _q : Fin k × Fin k, (2 * Real.exp (-(((0.9 * c_A) ^ 2 / 396) * (k : ℝ)))) :=
            Finset.sum_le_sum fun q _ => hprob_abs q.1 q.2
        _ = 1 * (k : ℝ) ^ 2 * (2 * Real.exp (-(((0.9 * c_A) ^ 2 / 396) * (k : ℝ)))) := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
              nsmul_eq_mul, Nat.cast_mul]; ring
    exact lt_of_le_of_lt htot (exp_k2_tail_lt_half (by norm_num) (by positivity) hk_pos hk_big3)
  have hex : ∃ ω : Fin m → Bool, ¬ BadDeg ω ∧ ¬ BadAbs ω := by
    have hnot : μ.prob (fun ω => ¬ (¬ BadDeg ω ∧ ¬ BadAbs ω)) < 1 := by
      have hsub : μ.prob (fun ω => ¬ (¬ BadDeg ω ∧ ¬ BadAbs ω)) ≤ μ.prob (fun ω => BadDeg ω ∨ BadAbs ω) :=
        μ.prob_mono fun ω h => by by_cases h1 : BadDeg ω; exact Or.inl h1; by_cases h2 : BadAbs ω; exact Or.inr h2; exact absurd ⟨h1, h2⟩ h
      have hor := μ.prob_or_le BadDeg BadAbs
      linarith
    exact μ.exists_of_not_prob_lt_one hnot
  rcases hex with ⟨ω, hD_ok, hA_ok⟩
  dsimp only [BadDeg, BadAbs] at hD_ok hA_ok
  push Not at hD_ok hA_ok
  refine ⟨B0Of ω, B1Of ω, wit, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Finset.disjoint_left]; intro b h0 h1
    rcases Finset.mem_image.mp h0 with ⟨i0, hi0, rfl⟩
    rcases Finset.mem_image.mp h1 with ⟨i1, hi1, heq⟩
    have hi := htoB_inj heq
    have hT := (Finset.mem_filter.mp hi0).2
    have hF := (Finset.mem_filter.mp hi1).2
    rw [hi, hT] at hF; cases hF
  · intro b hb
    rcases Finset.mem_image.mp hb with ⟨i, _, rfl⟩
    exact (Finset.mem_filter.mp (eB i).2).2
  · intro a
    have h := abs_lt.mp (hD_ok.1 a)
    have hdeg_eq : ((Tripartite3Graph.mk (Hstar.edges.filter fun t => t.2.2 ∈ B1Of ω)).degA a : ℝ) = degA1 a ω := by
      unfold Tripartite3Graph.degA; dsimp only [degA1]; congr 2; ext t; simp; tauto
    rw [hdeg_eq]; exact ⟨by linarith, by linarith⟩
  · intro c
    have h := abs_lt.mp (hD_ok.2 c)
    have hdeg_eq : ((Tripartite3Graph.mk (Hstar.edges.filter fun t => t.2.2 ∈ B1Of ω)).degC c : ℝ) = degC1 c ω := by
      unfold Tripartite3Graph.degC; dsimp only [degC1]; congr 2; ext t; simp; tauto
    rw [hdeg_eq]; exact ⟨by linarith, by linarith⟩
  · intro a₀ β
    have h := hA_ok (a₀, β)
    have hsub : ((goodSet a₀ β).filter fun t =>
        t.2.2 ∈ B1Of ω ∧ (wit a₀ β t).1 ∈ B0Of ω ∧ (wit a₀ β t).2 ∈ B0Of ω) ⊆
        (Hstar.edges.filter fun t => t.2.2 ∈ B1Of ω).filter fun t =>
          t.1 ≠ a₀ ∧ t.2.1 ≠ β ∧
          (wit a₀ β t).1 ∈ B0Of ω ∧ (wit a₀ β t).2 ∈ B0Of ω ∧
          t.2.2 ≠ (wit a₀ β t).1 ∧ t.2.2 ≠ (wit a₀ β t).2 ∧ (wit a₀ β t).1 ≠ (wit a₀ β t).2 ∧
          (a₀, t.2.1, (wit a₀ β t).1) ∈ Hstar.edges ∧ (t.1, β, (wit a₀ β t).2) ∈ Hstar.edges := by
      intro t ht
      rcases Finset.mem_filter.mp ht with ⟨htg, hb1, hy1, hy2⟩
      have hs := hwit_spec a₀ β t htg
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp htg).1, hb1⟩,
        hs.1, hs.2.1, hy1, hy2, hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2.1, hs.2.2.2.2.2.1, hs.2.2.2.2.2.2⟩
    have hle : (absCount a₀ β ω) ≤ (((Hstar.edges.filter fun t => t.2.2 ∈ B1Of ω).filter fun t =>
        t.1 ≠ a₀ ∧ t.2.1 ≠ β ∧
        (wit a₀ β t).1 ∈ B0Of ω ∧ (wit a₀ β t).2 ∈ B0Of ω ∧
        t.2.2 ≠ (wit a₀ β t).1 ∧ t.2.2 ≠ (wit a₀ β t).2 ∧ (wit a₀ β t).1 ≠ (wit a₀ β t).2 ∧
        (a₀, t.2.1, (wit a₀ β t).1) ∈ Hstar.edges ∧ (t.1, β, (wit a₀ β t).2) ∈ Hstar.edges).card : ℝ) := by
      dsimp only [absCount]
      exact_mod_cast Finset.card_le_card hsub
    exact le_trans h hle

end Step1Reservoir

end Bermond
