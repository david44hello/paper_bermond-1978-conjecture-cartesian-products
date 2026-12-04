-- Copyright (C) Dave Goel 2026--now.
-- SPDX-License-Identifier: Apache-2.0
module

public import Bermond.Defs.External
public import Bermond.Proofs.Sec4PortFlow
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Section 4: Probabilistic Mixing & Proof of Lemma 4.1 (`lem:port-flow`)

Completes the proof of Lemma 4.1 (`lem_4_1_port_flow_proved`) by certifying the
three quasirandom split events (`Q1` rectangle mixing via McDiarmid on `F_{zw}`
+ Cauchy–Schwarz, `Q2` row minima via McDiarmid on `R_z`, `Q3` column minima via
McDiarmid on `K_c`) under the fair coin distribution `μ`, and invoking
`deterministic_Hstar_of_quasirandom`.
-/

@[expose] public section

namespace Bermond

section FairCoinExpectations

private def fairSgn (b : Bool) : ℝ := if b then 1 else -1

private lemma fairSgn_sq (b : Bool) : fairSgn b * fairSgn b = 1 := by
  cases b <;> norm_num [fairSgn]

private lemma abs_fairSgn (b : Bool) : |fairSgn b| = 1 := by
  cases b <;> norm_num [fairSgn]

/-- On fair coins `μ = bernoulliProd (fun _ => 1/2)`, `E[fairSgn (σ j)] = 0`. -/
private lemma fair_expect_sgn {k' : ℕ} (j : Fin k') :
    let μ := bernoulliProd (fun _ : Fin k' => (1 : ℝ) / 2)
      (fun _ => by norm_num) (fun _ => by norm_num)
    μ.expect (fun σ => fairSgn (σ j)) = 0 := by
  intro μ
  let g : Fin k' → Bool → ℝ := fun i b => if i = j then fairSgn b else 1
  have hpt : ∀ σ : Fin k' → Bool, fairSgn (σ j) = ∏ i : Fin k', g i (σ i) := by
    intro σ
    rw [Finset.prod_eq_single j]
    · simp [g]
    · intro i _ hij; simp [g, hij]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  simp_rw [hpt]
  dsimp only [μ]
  rw [bernoulliProd_expect_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [g, fairSgn]; norm_num)

/-- On fair coins, `E[fairSgn (σ j₁) * fairSgn (σ j₂)] = if j₁ = j₂ then 1 else 0`. -/
private lemma fair_expect_sgn_mul {k' : ℕ} (j₁ j₂ : Fin k') :
    let μ := bernoulliProd (fun _ : Fin k' => (1 : ℝ) / 2)
      (fun _ => by norm_num) (fun _ => by norm_num)
    μ.expect (fun σ => fairSgn (σ j₁) * fairSgn (σ j₂)) = if j₁ = j₂ then 1 else 0 := by
  intro μ
  by_cases h : j₁ = j₂
  · subst h
    simp only [fairSgn_sq, ↓reduceIte]
    simpa [FinProb.expect] using μ.sum_one
  · simp only [h, ↓reduceIte]
    let g : Fin k' → Bool → ℝ := fun i b => if i = j₁ ∨ i = j₂ then fairSgn b else 1
    have hpt : ∀ σ : Fin k' → Bool, fairSgn (σ j₁) * fairSgn (σ j₂) = ∏ i : Fin k', g i (σ i) := by
      intro σ
      have hsub : ({j₁, j₂} : Finset (Fin k')) ⊆ Finset.univ := Finset.subset_univ _
      rw [← Finset.prod_subset hsub]
      · rw [Finset.prod_pair h]; simp [g]
      · intro i _ hi
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
        simp [g, hi.1, hi.2]
    simp_rw [hpt]
    dsimp only [μ]
    rw [bernoulliProd_expect_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ j₁) (by simp [g, fairSgn]; norm_num)

/-- On fair coins, `E[1_{σ i = b}] = 1/2`. -/
private lemma fair_expect_single {k' : ℕ} (i : Fin k') (b : Bool) :
    let μ := bernoulliProd (fun _ : Fin k' => (1 : ℝ) / 2)
      (fun _ => by norm_num) (fun _ => by norm_num)
    μ.expect (fun σ => if σ i = b then (1 : ℝ) else 0) = (1 : ℝ) / 2 := by
  intro μ
  let g : Fin k' → Bool → ℝ := fun j x => if j = i then (if x = b then 1 else 0) else 1
  have hpt : ∀ σ : Fin k' → Bool, (if σ i = b then (1 : ℝ) else 0) = ∏ j : Fin k', g j (σ j) := by
    intro σ
    rw [Finset.prod_eq_single i]
    · simp [g]
    · intro j _ hji; simp [g, hji]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  simp_rw [hpt]
  dsimp only [μ]
  rw [bernoulliProd_expect_prod]
  rw [Finset.prod_eq_single i]
  · cases b <;> (simp [g]; try norm_num)
  · intro j _ hji; simp [g, hji]
  · intro hi; exact absurd (Finset.mem_univ i) hi

/-- On fair coins, for `i ≠ j`, `E[1_{σ i = b₁ ∧ σ j = b₂}] = 1/4`. -/
private lemma fair_expect_pair {k' : ℕ} {i j : Fin k'} (hij : i ≠ j) (b₁ b₂ : Bool) :
    let μ := bernoulliProd (fun _ : Fin k' => (1 : ℝ) / 2)
      (fun _ => by norm_num) (fun _ => by norm_num)
    μ.expect (fun σ => if σ i = b₁ ∧ σ j = b₂ then (1 : ℝ) else 0) = (1 : ℝ) / 4 := by
  intro μ
  let g : Fin k' → Bool → ℝ := fun r x =>
    if r = i then (if x = b₁ then 1 else 0)
    else if r = j then (if x = b₂ then 1 else 0)
    else 1
  have hpt : ∀ σ : Fin k' → Bool,
      (if σ i = b₁ ∧ σ j = b₂ then (1 : ℝ) else 0) = ∏ r : Fin k', g r (σ r) := by
    intro σ
    rw [← Finset.prod_subset (Finset.subset_univ ({i, j} : Finset (Fin k')))]
    · rw [Finset.prod_pair hij]
      simp only [g, ↓reduceIte, hij.symm]
      by_cases h1 : σ i = b₁ <;> by_cases h2 : σ j = b₂ <;> simp [h1, h2]
    · intro r _ hr
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hr
      simp [g, hr.1, hr.2]
  simp_rw [hpt]
  dsimp only [μ]
  rw [bernoulliProd_expect_prod]
  rw [← Finset.prod_subset (Finset.subset_univ ({i, j} : Finset (Fin k')))]
  · rw [Finset.prod_pair hij]
    simp only [g, ↓reduceIte, hij.symm]
    cases b₁ <;> cases b₂ <;> norm_num
  · intro r _ hr
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hr
    simp [g, hr.1, hr.2]

/-- Pure real tail bound: `A * x^2 * (2 * exp(-(c * x))) < η` for `x` large. -/
private lemma exp_poly2_tail_lt {A c η x : ℝ} (hA : 0 < A) (hc : 0 < c) (hη : 0 < η)
    (hx : 0 < x) (hbig : 12 * A / (η * c ^ 3) < x) :
    A * x ^ 2 * (2 * Real.exp (-(c * x))) < η := by
  have hlb : (c * x) ^ 3 / 6 ≤ Real.exp (c * x) := by
    have hsum := Real.sum_le_exp_of_nonneg (by positivity : 0 ≤ c * x) 4
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, zero_add] at hsum
    have hnn1 : 0 ≤ c * x := by positivity
    have hnn2 : 0 ≤ (c * x) ^ 2 / 2 := by positivity
    norm_num at hsum; linarith
  have hgt : 2 * A * x ^ 2 / η < Real.exp (c * x) := by
    have h1 : 12 * A < (η * c ^ 3) * x := by
      have := (div_lt_iff₀ (by positivity : 0 < η * c ^ 3)).mp hbig
      linarith
    have h2 : 12 * A * x ^ 2 < (η * c ^ 3 * x) * x ^ 2 :=
      mul_lt_mul_of_pos_right h1 (sq_pos_of_pos hx)
    have h3 : 2 * A * x ^ 2 < η * ((c * x) ^ 3 / 6) := by
      have hring : (η * c ^ 3 * x) * x ^ 2 = 6 * (η * ((c * x) ^ 3 / 6)) := by ring
      linarith
    have h4 : 2 * A * x ^ 2 / η < (c * x) ^ 3 / 6 := (div_lt_iff₀ hη).mpr (by linarith)
    exact lt_of_lt_of_le h4 hlb
  rw [Real.exp_neg]
  have hdiv : (2 * A * x ^ 2 / η) / Real.exp (c * x) < 1 :=
    (div_lt_one (Real.exp_pos _)).mpr hgt
  have hmul : A * x ^ 2 * (2 * (Real.exp (c * x))⁻¹) =
      η * ((2 * A * x ^ 2 / η) / Real.exp (c * x)) := by
    field_simp
  rw [hmul]
  nlinarith

/-- Finite Cauchy–Schwarz: `(∑ x ∈ s, g x)^2 ≤ s.card * ∑ x ∈ s, (g x)^2`. -/
private lemma sq_sum_le_card_mul_sum_sq' {α : Type*} (s : Finset α) (g : α → ℝ) :
    (∑ x ∈ s, g x) ^ 2 ≤ (s.card : ℝ) * ∑ x ∈ s, g x ^ 2 := by
  have hnn : 0 ≤ ∑ x ∈ s, ∑ y ∈ s, (g x - g y) ^ 2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hexp : ∑ x ∈ s, ∑ y ∈ s, (g x - g y) ^ 2 =
      2 * (s.card : ℝ) * (∑ x ∈ s, g x ^ 2) - 2 * (∑ x ∈ s, g x) ^ 2 := by
    have hpt : ∀ x ∈ s, ∑ y ∈ s, (g x - g y) ^ 2 =
        (s.card : ℝ) * g x ^ 2 - 2 * g x * (∑ y ∈ s, g y) + ∑ y ∈ s, g y ^ 2 := by
      intro x _
      have h1 : ∀ y ∈ s, (g x - g y) ^ 2 = g x ^ 2 - 2 * g x * g y + g y ^ 2 := fun y _ => by ring
      rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
    rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
    have hmid : ∑ x ∈ s, 2 * g x * ∑ y ∈ s, g y = 2 * (∑ x ∈ s, g x) ^ 2 := by
      rw [← Finset.sum_mul, ← Finset.mul_sum, sq]; ring
    rw [hmid]; ring
  linarith

/-- In a Hamilton cycle `C` on `Fin n`, every vertex `u` is incident to at most `2` edges. -/
private lemma cycle_inc_edges_le2 {n : ℕ} {C : SimpleGraph (Fin n)} (hC : IsHamiltonCycleGraph C)
    (u : Fin n) :
    letI := Classical.decPred fun e : Sym2 (Fin n) => e ∈ C.edgeSet
    ((Finset.univ.filter fun e : Sym2 (Fin n) => e ∈ C.edgeSet).filter fun e => u ∈ e).card ≤ 2 := by
  classical
  let E := Finset.univ.filter fun e : Sym2 (Fin n) => e ∈ C.edgeSet
  have hwit : ∀ e ∈ E.filter (fun e => u ∈ e), ∃ w : Fin n, C.Adj u w ∧ e = s(u, w) := by
    intro e he
    rcases Finset.mem_filter.mp he with ⟨heE, hu⟩
    have hadj : e ∈ C.edgeSet := (Finset.mem_filter.mp heE).2
    induction e using Sym2.ind with
    | _ a b =>
      rcases Sym2.mem_iff.mp hu with rfl | rfl
      · exact ⟨b, hadj, rfl⟩
      · exact ⟨a, hadj.symm, Sym2.eq_swap⟩
  let g : Sym2 (Fin n) → Fin n := fun e =>
    if h : e ∈ E.filter (fun e => u ∈ e) then Classical.choose (hwit e h) else u
  have hle : (E.filter fun e => u ∈ e).card ≤ (Finset.univ.filter fun w : Fin n => C.Adj u w).card :=
    Finset.card_le_card_of_injOn g
      (fun e he => by
        have he' := Finset.mem_coe.mp he
        simp only [g, he', ↓reduceDIte]
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Classical.choose_spec (hwit e he')).1⟩)
      (fun e₁ h1 e₂ h2 hg => by
        have h1' := Finset.mem_coe.mp h1; have h2' := Finset.mem_coe.mp h2
        simp only [g, h1', h2', ↓reduceDIte] at hg
        rw [(Classical.choose_spec (hwit e₁ h1')).2, (Classical.choose_spec (hwit e₂ h2')).2, hg])
  have h2 := hamiltonCycleGraph_deg_eq_two hC u
  have hconv : (Finset.univ.filter fun w : Fin n => C.Adj u w).card = 2 := by convert h2
  have hconv2 : ((@Finset.filter (Sym2 (Fin n)) (fun e => e ∈ C.edgeSet) (Classical.decPred _) Finset.univ).filter
      fun e => u ∈ e).card = (E.filter fun e => u ∈ e).card := by congr 1; ext e; simp [E]
  omega

end FairCoinExpectations

section PortFlowProbParts

/-- Common helper: `pairs` are pairwise disjoint, so `V_pairs.card = 2 * k'` and
every `splitA pairs σ` / `splitB pairs σ` is injective and disjoint from `U_W`. -/
private lemma pairs_basic_props {n k' : ℕ}
    (pairs : Fin k' → Fin n × Fin n) (U_W : Finset (Fin n))
    (hp_ne : ∀ i, (pairs i).1 ≠ (pairs i).2)
    (hp_disj : ∀ i j, i ≠ j →
      (pairs i).1 ≠ (pairs j).1 ∧ (pairs i).1 ≠ (pairs j).2 ∧
      (pairs i).2 ≠ (pairs j).1 ∧ (pairs i).2 ≠ (pairs j).2)
    (hp_not_U : ∀ i, (pairs i).1 ∉ U_W ∧ (pairs i).2 ∉ U_W) :
    let V_pairs : Finset (Fin n) := Finset.univ.biUnion fun i : Fin k' => {(pairs i).1, (pairs i).2}
    V_pairs.card = 2 * k' ∧
    Disjoint U_W V_pairs ∧
    (∀ σ : Fin k' → Bool,
      Function.Injective (splitA pairs σ) ∧
      Function.Injective (splitB pairs σ) ∧
      Disjoint U_W (Finset.univ.image (splitB pairs σ)) ∧
      (Finset.univ.image (splitA pairs σ) ∪ Finset.univ.image (splitB pairs σ)) = V_pairs ∧
      Disjoint (Finset.univ.image (splitA pairs σ)) (Finset.univ.image (splitB pairs σ))) := by
  intro V_pairs
  have hdisj_i : ∀ i₁ ∈ (Finset.univ : Finset (Fin k')), ∀ i₂ ∈ Finset.univ, i₁ ≠ i₂ →
      Disjoint ({(pairs i₁).1, (pairs i₁).2} : Finset (Fin n)) {(pairs i₂).1, (pairs i₂).2} := by
    intro i₁ _ i₂ _ hne
    rw [Finset.disjoint_left]; intro v h1 h2
    have hd := hp_disj i₁ i₂ hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
    rcases h1 with rfl | rfl <;> rcases h2 with h | h
    · exact hd.1 h
    · exact hd.2.1 h
    · exact hd.2.2.1 h
    · exact hd.2.2.2 h
  have hVp_card : V_pairs.card = 2 * k' := by
    rw [Finset.card_biUnion hdisj_i]
    calc ∑ i : Fin k', ({(pairs i).1, (pairs i).2} : Finset (Fin n)).card
        = ∑ _i : Fin k', 2 := Finset.sum_congr rfl fun i _ => Finset.card_pair (hp_ne i)
      _ = 2 * k' := by simp [mul_comm]
  have hU_disj : Disjoint U_W V_pairs := by
    rw [Finset.disjoint_left]; intro v hvU hvP
    rcases Finset.mem_biUnion.mp hvP with ⟨i, _, hi⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl
    · exact (hp_not_U i).1 hvU
    · exact (hp_not_U i).2 hvU
  refine ⟨hVp_card, hU_disj, fun σ => ?_⟩
  have hA_inj : Function.Injective (splitA pairs σ) := by
    intro i j heq; by_contra hne
    have hd := hp_disj i j hne
    unfold splitA at heq
    split_ifs at heq
    · exact hd.1 heq
    · exact hd.2.1 heq
    · exact hd.2.2.1 heq
    · exact hd.2.2.2 heq
  have hB_inj : Function.Injective (splitB pairs σ) := by
    intro i j heq; by_contra hne
    have hd := hp_disj i j hne
    unfold splitB at heq
    split_ifs at heq
    · exact hd.2.2.2 heq
    · exact hd.2.2.1 heq
    · exact hd.2.1 heq
    · exact hd.1 heq
  have hUB : Disjoint U_W (Finset.univ.image (splitB pairs σ)) := by
    rw [Finset.disjoint_left]; intro v hvU hvB
    rcases Finset.mem_image.mp hvB with ⟨i, _, rfl⟩
    unfold splitB at hvU
    split_ifs at hvU
    · exact (hp_not_U i).2 hvU
    · exact (hp_not_U i).1 hvU
  have hAB_eq : Finset.univ.image (splitA pairs σ) ∪ Finset.univ.image (splitB pairs σ) = V_pairs := by
    ext v; simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
      V_pairs, Finset.mem_biUnion, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro (⟨i, rfl⟩ | ⟨i, rfl⟩)
      · refine ⟨i, ?_⟩; unfold splitA; split_ifs <;> simp
      · refine ⟨i, ?_⟩; unfold splitB; split_ifs <;> simp
    · rintro ⟨i, rfl | rfl⟩
      · cases hσ : σ i
        · right; exact ⟨i, by simp [splitB, hσ]⟩
        · left; exact ⟨i, by simp [splitA, hσ]⟩
      · cases hσ : σ i
        · left; exact ⟨i, by simp [splitA, hσ]⟩
        · right; exact ⟨i, by simp [splitB, hσ]⟩
  have hAB_disj : Disjoint (Finset.univ.image (splitA pairs σ)) (Finset.univ.image (splitB pairs σ)) := by
    rw [Finset.disjoint_left]; intro v hA hB
    rcases Finset.mem_image.mp hA with ⟨i, _, rfl⟩
    rcases Finset.mem_image.mp hB with ⟨j, _, heq⟩
    by_cases hij : i = j
    · subst hij; unfold splitA splitB at heq
      split_ifs at heq
      · exact hp_ne i heq.symm
      · exact hp_ne i heq
    · have hd := hp_disj i j hij
      unfold splitA splitB at heq
      split_ifs at heq
      · exact hd.2.1 heq.symm
      · exact hd.2.2.2 heq.symm
      · exact hd.1 heq.symm
      · exact hd.2.2.1 heq.symm
  exact ⟨hA_inj, hB_inj, hUB, hAB_eq, hAB_disj⟩

/-- Exact identity decomposing `degInto (D.cycles c) z (B_set σ)` via `Z_{z,c}(σ)`. -/
private lemma degInto_Bset_decomp {n s k' : ℕ}
    (H : SimpleGraph (Fin n)) (D : HamiltonDecomp H s)
    (pairs : Fin k' → Fin n × Fin n) (U_W : Finset (Fin n))
    (hp_ne : ∀ i, (pairs i).1 ≠ (pairs i).2)
    (hp_disj : ∀ i j, i ≠ j →
      (pairs i).1 ≠ (pairs j).1 ∧ (pairs i).1 ≠ (pairs j).2 ∧
      (pairs i).2 ≠ (pairs j).1 ∧ (pairs i).2 ≠ (pairs j).2)
    (hp_not_U : ∀ i, (pairs i).1 ∉ U_W ∧ (pairs i).2 ∉ U_W)
    (σ : Fin k' → Bool) (c : Fin s) (z : Fin n) :
    let V_pairs : Finset (Fin n) := Finset.univ.biUnion fun i : Fin k' => {(pairs i).1, (pairs i).2}
    let S_excl : Finset (Fin n) := Finset.univ \ (U_W ∪ V_pairs)
    let B_set : Finset (Fin n) := U_W ∪ Finset.univ.image (splitB pairs σ)
    let ind (w : Fin n) : ℝ := by classical exact if (D.cycles c).Adj z w then 1 else 0
    let d_coeff (j : Fin k') : ℝ := (1 : ℝ) / 2 * (ind (pairs j).2 - ind (pairs j).1)
    (degInto (D.cycles c) z B_set : ℝ) =
      1 + (1 : ℝ) / 2 * (degInto (D.cycles c) z U_W : ℝ) -
      (1 : ℝ) / 2 * (degInto (D.cycles c) z S_excl : ℝ) +
      ∑ j : Fin k', fairSgn (σ j) * d_coeff j := by
  classical
  intro V_pairs S_excl B_set ind d_coeff
  have hpb := pairs_basic_props pairs U_W hp_ne hp_disj hp_not_U
  have hB_inj := (hpb.2.2 σ).2.1
  have hUB := (hpb.2.2 σ).2.2.1
  -- Express `degInto (D.cycles c) z S` as `∑ w ∈ S, ind w`:
  have hdeg_sum : ∀ S : Finset (Fin n), (degInto (D.cycles c) z S : ℝ) = ∑ w ∈ S, ind w := by
    intro S
    unfold degInto
    have h1 : (@Finset.filter (Fin n) (fun w => (D.cycles c).Adj z w) (Classical.decPred _) S).card =
        (S.filter fun w => (D.cycles c).Adj z w).card := by congr 1
    rw [h1, Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun w _ => by simp [ind]
  have htot2 : (degInto (D.cycles c) z Finset.univ : ℝ) = 2 := by
    unfold degInto
    have h2 := hamiltonCycleGraph_deg_eq_two (D.isCycle c) z
    have h1 : (@Finset.filter (Fin n) (fun w => (D.cycles c).Adj z w) (Classical.decPred _) Finset.univ).card = 2 := by
      convert h2
    exact_mod_cast h1
  -- Partition `Finset.univ = U_W ∪ V_pairs ∪ S_excl`:
  have huniv_sum : (degInto (D.cycles c) z U_W : ℝ) + (degInto (D.cycles c) z V_pairs : ℝ) +
      (degInto (D.cycles c) z S_excl : ℝ) = 2 := by
    rw [← htot2, hdeg_sum, hdeg_sum, hdeg_sum, hdeg_sum]
    have hd1 : Disjoint U_W V_pairs := hpb.2.1
    have hd2 : Disjoint (U_W ∪ V_pairs) S_excl := Finset.disjoint_sdiff
    have hu : (U_W ∪ V_pairs) ∪ S_excl = Finset.univ := by ext w; simp [S_excl]
    rw [← Finset.sum_union hd1, ← Finset.sum_union hd2, hu]
  -- Evaluate `degInto (D.cycles c) z V_pairs` over `j : Fin k'`:
  have hVp_sum : (degInto (D.cycles c) z V_pairs : ℝ) =
      ∑ j : Fin k', (ind (pairs j).1 + ind (pairs j).2) := by
    rw [hdeg_sum, Finset.sum_biUnion]
    · refine Finset.sum_congr rfl fun j _ => Finset.sum_pair (hp_ne j)
    · intro i₁ _ i₂ _ hne
      change Disjoint _ _; rw [Finset.disjoint_left]; intro v h1 h2
      have hd := hp_disj i₁ i₂ hne
      simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
      rcases h1 with rfl | rfl <;> rcases h2 with h | h
      · exact hd.1 h
      · exact hd.2.1 h
      · exact hd.2.2.1 h
      · exact hd.2.2.2 h
  -- Evaluate `degInto (D.cycles c) z (image (splitB pairs σ))`:
  have hBod_sum : (degInto (D.cycles c) z (Finset.univ.image (splitB pairs σ)) : ℝ) =
      (1 : ℝ) / 2 * (degInto (D.cycles c) z V_pairs : ℝ) +
      ∑ j : Fin k', fairSgn (σ j) * d_coeff j := by
    rw [hdeg_sum, Finset.sum_image (fun a _ b _ h => hB_inj h), hVp_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    cases hσ : σ j <;> simp [splitB, fairSgn, d_coeff, hσ] <;> ring
  have hBset_sum : (degInto (D.cycles c) z B_set : ℝ) =
      (degInto (D.cycles c) z U_W : ℝ) +
      (degInto (D.cycles c) z (Finset.univ.image (splitB pairs σ)) : ℝ) := by
    rw [hdeg_sum, hdeg_sum, hdeg_sum]
    exact Finset.sum_union hUB
  linarith

set_option maxHeartbeats 800000 in
/-- **Part 1 + Part 2 of Lemma 4.1 (`Q1` rectangle mixing + `Q2` row minima):**
Bounds the failure probability of the simultaneous `(F_{zw}, R_z)` McDiarmid event `< 2 * η_prob / 3`
and deduces `(Q1)` and `(Q2)` on the good event. -/
private lemma prob_rect_and_row_good {n s k' : ℕ}
    (f_min C_rect C_deg ε η_prob : ℝ) (C_forb : ℕ)
    (hf_min : 0 < f_min) (hCr : 0 < C_rect) (hCd : 0 < C_deg)
    (hε_pos : 0 < ε) (hη_pos : 0 < η_prob)
    (H : SimpleGraph (Fin n)) (D : HamiltonDecomp H s)
    (pairs : Fin k' → Fin n × Fin n)
    (C' : Finset (Fin s)) (U_W F : Finset (Fin n))
    (F_forb : Finset (Sym2 (Fin n)))
    (hk' : k' = s - 1) (hC'_card : C'.card = k')
    (hn_lo : 2 * s + 1 ≤ n) (hn_hi : n ≤ 6 * s)
    (hf_lo : f_min * (n : ℝ) ≤ (F.card : ℝ))
    (hforb : F_forb.card ≤ C_forb)
    (hp_ne : ∀ i, (pairs i).1 ≠ (pairs i).2)
    (hp_disj : ∀ i j, i ≠ j →
      (pairs i).1 ≠ (pairs j).1 ∧ (pairs i).1 ≠ (pairs j).2 ∧
      (pairs i).2 ≠ (pairs j).1 ∧ (pairs i).2 ≠ (pairs j).2)
    (hp_not_U : ∀ i, (pairs i).1 ∉ U_W ∧ (pairs i).2 ∉ U_W)
    (hsym : symmDiffCard U_W F ≤ 4)
    (hexcl : (Finset.univ \ (U_W ∪ Finset.univ.biUnion fun i => {(pairs i).1, (pairs i).2})).card ≤ 10)
    (hdeg_F : ∀ z : Fin n,
      |(colorUnionDeg D.cycles C' z F : ℝ) -
        2 * (k' : ℝ) * ((F.card : ℝ) / (n : ℝ))| ≤ C_deg * ε * (n : ℝ))
    (hrect_F : ∀ (S : Finset (Fin n)) (I : Finset (Fin s)), I ⊆ C' →
      |(incidenceSum D.cycles I S F : ℝ) -
        2 * ((F.card : ℝ) / (n : ℝ)) * (S.card : ℝ) * (I.card : ℝ)| ≤ C_rect * ε * (n : ℝ) ^ 2)
    -- Small-ε and large-k' numeric assumptions:
    (hε_rect : 72 * C_rect * ε ≤ f_min / 80)
    (hε_deg : 6 * C_deg * ε ≤ f_min / 16)
    (hk'_big1 : 16000 / f_min ^ 2 + (1200 + 160 * (C_forb : ℝ)) / f_min + 100 ≤ (k' : ℝ))
    (hk'_big2 : 12 * 144 / ((η_prob / 3) * ((f_min ^ 2 / 4000) ^ 2 / 32) ^ 3) < (k' : ℝ))
    (hk'_big3 : 12 * 12 / ((η_prob / 3) * ((f_min / 16) ^ 2 / 8) ^ 3) < (k' : ℝ)) :
    let f : ℝ := (F.card : ℝ) / (n : ℝ)
    let μ := bernoulliProd (fun _ : Fin k' => (1 : ℝ) / 2)
      (fun _ => by norm_num) (fun _ => by norm_num)
    μ.prob (fun σ =>
      let A_vert := splitA pairs σ
      let B_mate := splitB pairs σ
      let B_set : Finset (Fin n) := U_W ∪ Finset.univ.image B_mate
      ¬ ((∀ (X : Finset (Fin k')) (Y : Finset {c // c ∈ C'}),
            (1 + f) * (X.card : ℝ) * (Y.card : ℝ) - (f / 20) * (k' : ℝ) ^ 2 ≤
              ∑ a ∈ X, ∑ c ∈ Y,
                ((@Finset.filter (Fin n) (fun b => b ≠ B_mate a ∧ s(A_vert a, b) ∉ F_forb ∧
                  (D.cycles c.1).Adj (A_vert a) b) (Classical.decPred _) B_set).card : ℝ)) ∧
         (∀ a : Fin k',
            (1 + 3 * f / 4) * (k' : ℝ) ≤
              ∑ c : {c // c ∈ C'},
                ((@Finset.filter (Fin n) (fun b => b ≠ B_mate a ∧ s(A_vert a, b) ∉ F_forb ∧
                  (D.cycles c.1).Adj (A_vert a) b) (Classical.decPred _) B_set).card : ℝ)))) <
      2 * η_prob / 3 := by
  classical
  intro f μ
  have hk'_ge100 : (100 : ℝ) ≤ (k' : ℝ) := by
    have h1 : (0 : ℝ) < 16000 / f_min ^ 2 := by positivity
    have h2 : (0 : ℝ) < (1200 + 160 * (C_forb : ℝ)) / f_min := by positivity
    linarith
  have hk'_pos_nat : 0 < k' := by
    have : (0 : ℝ) < (k' : ℝ) := by linarith
    exact_mod_cast this
  have hk'_pos : (0 : ℝ) < (k' : ℝ) := by linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    have : 0 < n := by omega
    exact_mod_cast this
  have hk'_nat : 100 ≤ k' := by exact_mod_cast hk'_ge100
  have hn_le_12k : (n : ℝ) ≤ 12 * (k' : ℝ) := by
    have h1 : n ≤ 12 * k' := by omega
    exact_mod_cast h1
  have hf_ge_fmin : f_min ≤ f := (le_div_iff₀ hn_pos).mpr hf_lo
  -- Define `d_coeff`, `Z`, `F_zw`, `R_z`:
  let indAdj (c : Fin s) (z w : Fin n) : ℝ := if (D.cycles c).Adj z w then 1 else 0
  let d_coeff (z : Fin n) (c : Fin s) (j : Fin k') : ℝ :=
    (1 : ℝ) / 2 * (indAdj c z (pairs j).2 - indAdj c z (pairs j).1)
  let Z (z : Fin n) (c : Fin s) (σ : Fin k' → Bool) : ℝ :=
    ∑ j : Fin k', fairSgn (σ j) * d_coeff z c j
  let Fzw (z w : Fin n) (σ : Fin k' → Bool) : ℝ := ∑ c ∈ C', Z z c σ * Z w c σ
  let Rz (z : Fin n) (σ : Fin k' → Bool) : ℝ := ∑ c ∈ C', Z z c σ
  -- Basic bounds: `|Z z c σ| ≤ 1`, `∑_{c ∈ C'} |2 * d_coeff z c j| ≤ 2`:
  have hZ_abs : ∀ z c σ, |Z z c σ| ≤ 1 := by
    intro z c σ
    have h1 : |Z z c σ| ≤ ∑ j : Fin k', |d_coeff z c j| := by
      calc |∑ j : Fin k', fairSgn (σ j) * d_coeff z c j|
          ≤ ∑ j : Fin k', |fairSgn (σ j) * d_coeff z c j| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ j : Fin k', |d_coeff z c j| := Finset.sum_congr rfl fun j _ => by
            rw [abs_mul, abs_fairSgn, one_mul]
    have h2 : ∀ j : Fin k', |d_coeff z c j| ≤ (1 : ℝ) / 2 * (indAdj c z (pairs j).1 + indAdj c z (pairs j).2) := by
      intro j; dsimp only [d_coeff, indAdj]
      split_ifs <;> norm_num
    have hVp_deg : (∑ j : Fin k', (indAdj c z (pairs j).1 + indAdj c z (pairs j).2)) ≤ 2 := by
      let Vp : Finset (Fin n) := Finset.univ.biUnion fun i : Fin k' => {(pairs i).1, (pairs i).2}
      have hsum : ∑ j : Fin k', (indAdj c z (pairs j).1 + indAdj c z (pairs j).2) = ∑ u ∈ Vp, indAdj c z u := by
        rw [Finset.sum_biUnion]
        · exact Finset.sum_congr rfl fun j _ => (Finset.sum_pair (hp_ne j)).symm
        · intro i₁ _ i₂ _ hne; change Disjoint _ _; rw [Finset.disjoint_left]; intro v h1 h2
          have hd := hp_disj i₁ i₂ hne
          simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
          rcases h1 with rfl | rfl <;> rcases h2 with h | h
          · exact hd.1 h
          · exact hd.2.1 h
          · exact hd.2.2.1 h
          · exact hd.2.2.2 h
      rw [hsum]
      calc ∑ u ∈ Vp, indAdj c z u ≤ ∑ u : Fin n, indAdj c z u :=
            Finset.sum_le_univ_sum_of_nonneg fun u => by dsimp only [indAdj]; split_ifs <;> norm_num
        _ = ((Finset.univ.filter fun u => (D.cycles c).Adj z u).card : ℝ) := by
            rw [Finset.card_filter, Nat.cast_sum]; exact Finset.sum_congr rfl fun u _ => by simp [indAdj]
        _ = 2 := by
            have h2 := hamiltonCycleGraph_deg_eq_two (D.isCycle c) z
            have : (Finset.univ.filter fun u => (D.cycles c).Adj z u).card = 2 := by convert h2
            exact_mod_cast this
    calc |Z z c σ| ≤ ∑ j : Fin k', |d_coeff z c j| := h1
      _ ≤ ∑ j : Fin k', (1 : ℝ) / 2 * (indAdj c z (pairs j).1 + indAdj c z (pairs j).2) :=
          Finset.sum_le_sum fun j _ => h2 j
      _ = (1 : ℝ) / 2 * ∑ j : Fin k', (indAdj c z (pairs j).1 + indAdj c z (pairs j).2) := by
          rw [Finset.mul_sum]
      _ ≤ (1 : ℝ) / 2 * 2 := by linarith
      _ = 1 := by norm_num
  have hcol_adj_le1 : ∀ (z u : Fin n), (∑ c ∈ C', indAdj c z u) ≤ 1 := by
    intro z u
    have hcard : (C'.filter fun c => (D.cycles c).Adj z u).card ≤ 1 := by
      refine Finset.card_le_one.mpr ?_
      intro c₁ h1 c₂ h2
      by_contra hne
      have hbot : D.cycles c₁ ⊓ D.cycles c₂ ≤ ⊥ := (D.pairwiseDisjoint hne).le_bot
      exact hbot (show (D.cycles c₁ ⊓ D.cycles c₂).Adj z u from
        ⟨(Finset.mem_filter.mp h1).2, (Finset.mem_filter.mp h2).2⟩)
    have hsum : (∑ c ∈ C', indAdj c z u) = ((C'.filter fun c => (D.cycles c).Adj z u).card : ℝ) := by
      rw [Finset.card_filter, Nat.cast_sum]
      exact Finset.sum_congr rfl fun c _ => by simp [indAdj]
    rw [hsum]; exact_mod_cast hcard
  have hZ_upd : ∀ z c σ j,
      Z z c (Function.update σ j true) - Z z c (Function.update σ j false) = 2 * d_coeff z c j := by
    intro z c σ j
    dsimp only [Z]
    rw [← Finset.sum_sub_distrib, Finset.sum_eq_single j]
    · simp [Function.update, fairSgn]; ring
    · intro i _ hij; simp [Function.update, hij]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  have h2d_sum : ∀ z j, (∑ c ∈ C', |2 * d_coeff z c j|) ≤ 2 := by
    intro z j
    have hpt : ∀ c ∈ C', |2 * d_coeff z c j| ≤ indAdj c z (pairs j).1 + indAdj c z (pairs j).2 := by
      intro c _; dsimp only [d_coeff, indAdj]; split_ifs <;> norm_num
    calc ∑ c ∈ C', |2 * d_coeff z c j|
        ≤ ∑ c ∈ C', (indAdj c z (pairs j).1 + indAdj c z (pairs j).2) := Finset.sum_le_sum hpt
      _ = (∑ c ∈ C', indAdj c z (pairs j).1) + (∑ c ∈ C', indAdj c z (pairs j).2) := Finset.sum_add_distrib
      _ ≤ 1 + 1 := add_le_add (hcol_adj_le1 z (pairs j).1) (hcol_adj_le1 z (pairs j).2)
      _ = 2 := by norm_num
  -- Bounded differences for `Fzw` (`≤ 4`) and `Rz` (`≤ 2`):
  have hFzw_diff : ∀ z w σ j,
      |Fzw z w (Function.update σ j true) - Fzw z w (Function.update σ j false)| ≤ 4 := by
    intro z w σ j
    dsimp only [Fzw]
    rw [← Finset.sum_sub_distrib]
    have hpt : ∀ c ∈ C',
        |Z z c (Function.update σ j true) * Z w c (Function.update σ j true) -
         Z z c (Function.update σ j false) * Z w c (Function.update σ j false)| ≤
        |2 * d_coeff z c j| + |2 * d_coeff w c j| := by
      intro c _
      let x' := Z z c (Function.update σ j true)
      let x := Z z c (Function.update σ j false)
      let y' := Z w c (Function.update σ j true)
      let y := Z w c (Function.update σ j false)
      have hx : |x| ≤ 1 := hZ_abs z c _
      have hy' : |y'| ≤ 1 := hZ_abs w c _
      have hdx : x' - x = 2 * d_coeff z c j := hZ_upd z c σ j
      have hdy : y' - y = 2 * d_coeff w c j := hZ_upd w c σ j
      calc |x' * y' - x * y| = |(x' - x) * y' + x * (y' - y)| := by congr 1; ring
        _ ≤ |(x' - x) * y'| + |x * (y' - y)| := abs_add_le _ _
        _ = |x' - x| * |y'| + |x| * |y' - y| := by rw [abs_mul, abs_mul]
        _ ≤ |x' - x| * 1 + 1 * |y' - y| :=
            add_le_add (mul_le_mul_of_nonneg_left hy' (abs_nonneg _))
              (mul_le_mul_of_nonneg_right hx (abs_nonneg _))
        _ = |2 * d_coeff z c j| + |2 * d_coeff w c j| := by rw [hdx, hdy]; ring
    calc |∑ c ∈ C', (Z z c (Function.update σ j true) * Z w c (Function.update σ j true) -
            Z z c (Function.update σ j false) * Z w c (Function.update σ j false))|
        ≤ ∑ c ∈ C', |Z z c (Function.update σ j true) * Z w c (Function.update σ j true) -
            Z z c (Function.update σ j false) * Z w c (Function.update σ j false)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ c ∈ C', (|2 * d_coeff z c j| + |2 * d_coeff w c j|) := Finset.sum_le_sum hpt
      _ = (∑ c ∈ C', |2 * d_coeff z c j|) + (∑ c ∈ C', |2 * d_coeff w c j|) := Finset.sum_add_distrib
      _ ≤ 2 + 2 := add_le_add (h2d_sum z j) (h2d_sum w j)
      _ = 4 := by norm_num
  have hRz_diff : ∀ z σ j, |Rz z (Function.update σ j true) - Rz z (Function.update σ j false)| ≤ 2 := by
    intro z σ j
    dsimp only [Rz]
    rw [← Finset.sum_sub_distrib]
    calc |∑ c ∈ C', (Z z c (Function.update σ j true) - Z z c (Function.update σ j false))|
        ≤ ∑ c ∈ C', |Z z c (Function.update σ j true) - Z z c (Function.update σ j false)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ = ∑ c ∈ C', |2 * d_coeff z c j| := Finset.sum_congr rfl fun c _ => by rw [hZ_upd]
      _ ≤ 2 := h2d_sum z j
  -- Expectations: `E[Rz z] = 0`, and `∑_{z, w} |E[Fzw z w]| ≤ 4 * (k')^2`:
  have hERz : ∀ z : Fin n, μ.expect (Rz z) = 0 := by
    intro z
    dsimp only [Rz, Z]
    rw [μ.expect_sum]
    refine Finset.sum_eq_zero fun c _ => ?_
    rw [μ.expect_sum]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [show (fun σ : Fin k' → Bool => fairSgn (σ j) * d_coeff z c j) =
      (fun σ : Fin k' → Bool => d_coeff z c j * fairSgn (σ j)) by ext σ; ring]
    rw [μ.expect_mul_const, fair_expect_sgn j, mul_zero]
  have hEFzw_sum : ∑ z : Fin n, ∑ w : Fin n, |μ.expect (Fzw z w)| ≤ 4 * (k' : ℝ) ^ 2 := by
    have hEF : ∀ z w, μ.expect (Fzw z w) = ∑ c ∈ C', ∑ j : Fin k', d_coeff z c j * d_coeff w c j := by
      intro z w
      dsimp only [Fzw]
      rw [μ.expect_sum]
      refine Finset.sum_congr rfl fun c _ => ?_
      have hexp : ∀ σ, Z z c σ * Z w c σ =
          ∑ j₁ : Fin k', ∑ j₂ : Fin k', (d_coeff z c j₁ * d_coeff w c j₂) * (fairSgn (σ j₁) * fairSgn (σ j₂)) := by
        intro σ; dsimp only [Z]
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun j₁ _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j₂ _ => by ring
      simp_rw [hexp]
      rw [μ.expect_sum]
      refine Finset.sum_congr rfl fun j₁ _ => ?_
      rw [μ.expect_sum]
      calc ∑ j₂ : Fin k', μ.expect (fun σ => (d_coeff z c j₁ * d_coeff w c j₂) * (fairSgn (σ j₁) * fairSgn (σ j₂)))
          = ∑ j₂ : Fin k', (d_coeff z c j₁ * d_coeff w c j₂) * (if j₁ = j₂ then 1 else 0) :=
            Finset.sum_congr rfl fun j₂ _ => by rw [μ.expect_mul_const, fair_expect_sgn_mul j₁ j₂]
        _ = d_coeff z c j₁ * d_coeff w c j₁ := by
            rw [Finset.sum_eq_single j₁]
            · simp
            · intro j₂ _ hne; simp [Ne.symm hne]
            · intro h; exact absurd (Finset.mem_univ j₁) h
    have hd_sum_z : ∀ c ∈ C', ∀ j : Fin k', ∑ z : Fin n, |d_coeff z c j| ≤ 2 := by
      intro c _ j
      have hpt : ∀ z : Fin n, |d_coeff z c j| ≤ (1 : ℝ) / 2 * (indAdj c z (pairs j).1 + indAdj c z (pairs j).2) := by
        intro z; dsimp only [d_coeff, indAdj]; split_ifs <;> norm_num
      have hdeg2 : ∀ u : Fin n, ∑ z : Fin n, indAdj c z u = 2 := by
        intro u
        have h2 := hamiltonCycleGraph_deg_eq_two (D.isCycle c) u
        have h1 : (Finset.univ.filter fun z => (D.cycles c).Adj z u).card = 2 := by
          have : (Finset.univ.filter fun z => (D.cycles c).Adj z u) =
              (Finset.univ.filter fun z => (D.cycles c).Adj u z) := by
            ext z; simp [SimpleGraph.adj_comm]
          rw [this]; convert h2
        rw [← (by exact_mod_cast h1 : ((Finset.univ.filter fun z => (D.cycles c).Adj z u).card : ℝ) = 2),
          Finset.card_filter, Nat.cast_sum]
        exact Finset.sum_congr rfl fun z _ => by simp [indAdj]
      calc ∑ z : Fin n, |d_coeff z c j|
          ≤ ∑ z : Fin n, (1 : ℝ) / 2 * (indAdj c z (pairs j).1 + indAdj c z (pairs j).2) :=
            Finset.sum_le_sum fun z _ => hpt z
        _ = (1 : ℝ) / 2 * ((∑ z : Fin n, indAdj c z (pairs j).1) + (∑ z : Fin n, indAdj c z (pairs j).2)) := by
            rw [← Finset.mul_sum, Finset.sum_add_distrib]
        _ = 2 := by rw [hdeg2, hdeg2]; norm_num
    calc ∑ z : Fin n, ∑ w : Fin n, |μ.expect (Fzw z w)|
        ≤ ∑ z : Fin n, ∑ w : Fin n, ∑ c ∈ C', ∑ j : Fin k', |d_coeff z c j| * |d_coeff w c j| := by
          refine Finset.sum_le_sum fun z _ => Finset.sum_le_sum fun w _ => ?_
          rw [hEF z w]
          calc |∑ c ∈ C', ∑ j : Fin k', d_coeff z c j * d_coeff w c j|
              ≤ ∑ c ∈ C', |∑ j : Fin k', d_coeff z c j * d_coeff w c j| := Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ c ∈ C', ∑ j : Fin k', |d_coeff z c j * d_coeff w c j| :=
                Finset.sum_le_sum fun c _ => Finset.abs_sum_le_sum_abs _ _
            _ = ∑ c ∈ C', ∑ j : Fin k', |d_coeff z c j| * |d_coeff w c j| :=
                Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun j _ => abs_mul _ _
      _ = ∑ c ∈ C', ∑ j : Fin k', (∑ z : Fin n, |d_coeff z c j|) * (∑ w : Fin n, |d_coeff w c j|) := by
          trans ∑ z : Fin n, ∑ c ∈ C', ∑ j : Fin k', ∑ w : Fin n, |d_coeff z c j| * |d_coeff w c j|
          · refine Finset.sum_congr rfl fun z _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun c _ => Finset.sum_comm
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun c _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun z _ => (Finset.mul_sum _ _ _).symm
      _ ≤ ∑ c ∈ C', ∑ _j : Fin k', (2 : ℝ) * 2 :=
          Finset.sum_le_sum fun c hc => Finset.sum_le_sum fun j _ =>
            mul_le_mul (hd_sum_z c hc j) (hd_sum_z c hc j) (Finset.sum_nonneg fun _ _ => abs_nonneg _) (by norm_num)
      _ = 4 * (k' : ℝ) ^ 2 := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, hC'_card, nsmul_eq_mul]
          ring
  -- McDiarmid tail bounds for `Fzw` (all `n^2` pairs) and `Rz` (all `n` vertices):
  let c0 : ℝ := f_min ^ 2 / 4000
  have hc0_pos : 0 < c0 := by dsimp only [c0]; positivity
  let BadF (σ : Fin k' → Bool) : Prop :=
    ∃ p : Fin n × Fin n, c0 * (k' : ℝ) ≤ |Fzw p.1 p.2 σ - μ.expect (Fzw p.1 p.2)|
  let BadR (σ : Fin k' → Bool) : Prop :=
    ∃ z : Fin n, (f_min / 16) * (k' : ℝ) ≤ |Rz z σ|
  have hprobF : μ.prob BadF < η_prob / 3 := by
    have hu := μ.prob_exists_le_sum (Finset.univ : Finset (Fin n × Fin n))
      (fun p σ => c0 * (k' : ℝ) ≤ |Fzw p.1 p.2 σ - μ.expect (Fzw p.1 p.2)|)
    have hEq : BadF = (fun σ => ∃ p ∈ (Finset.univ : Finset (Fin n × Fin n)),
        c0 * (k' : ℝ) ≤ |Fzw p.1 p.2 σ - μ.expect (Fzw p.1 p.2)|) := by ext σ; simp [BadF]
    have hV : ∑ _j : Fin k', ((4 : ℝ) ^ 2) = 16 * (k' : ℝ) := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    have heach : ∀ p : Fin n × Fin n,
        μ.prob (fun σ => c0 * (k' : ℝ) ≤ |Fzw p.1 p.2 σ - μ.expect (Fzw p.1 p.2)|) ≤
          2 * Real.exp (-((c0 ^ 2 / 32) * (k' : ℝ))) := by
      intro p
      have hm := bernoulliProd_mcdiarmid (fun _ : Fin k' => (1 : ℝ) / 2)
        (fun _ => by norm_num) (fun _ => by norm_num) (Fzw p.1 p.2) (fun _ => 4)
        (fun _ => by norm_num) (fun σ j => hFzw_diff p.1 p.2 σ j)
        (by positivity : 0 < c0 * (k' : ℝ)) (by rw [hV]; positivity)
      refine le_trans hm (le_of_eq ?_)
      rw [hV]; congr 2; field_simp; ring
    have h1 : μ.prob BadF ≤ 144 * (k' : ℝ) ^ 2 * (2 * Real.exp (-((c0 ^ 2 / 32) * (k' : ℝ)))) := by
      rw [hEq]
      refine le_trans hu ?_
      calc ∑ p : Fin n × Fin n, μ.prob (fun σ => c0 * (k' : ℝ) ≤ |Fzw p.1 p.2 σ - μ.expect (Fzw p.1 p.2)|)
          ≤ ∑ _p : Fin n × Fin n, (2 * Real.exp (-((c0 ^ 2 / 32) * (k' : ℝ)))) :=
            Finset.sum_le_sum fun p _ => heach p
        _ = ((n : ℝ) ^ 2) * (2 * Real.exp (-((c0 ^ 2 / 32) * (k' : ℝ)))) := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
              nsmul_eq_mul, Nat.cast_mul]; ring
        _ ≤ 144 * (k' : ℝ) ^ 2 * (2 * Real.exp (-((c0 ^ 2 / 32) * (k' : ℝ)))) := by
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            have hn2 : (n : ℝ) ^ 2 ≤ (12 * (k' : ℝ)) ^ 2 :=
              pow_le_pow_left₀ (le_of_lt hn_pos) hn_le_12k 2
            linarith [show (12 * (k' : ℝ)) ^ 2 = 144 * (k' : ℝ) ^ 2 by ring]
    exact lt_of_le_of_lt h1 (exp_poly2_tail_lt (by norm_num) (by positivity) (by positivity) hk'_pos hk'_big2)
  have hprobR : μ.prob BadR < η_prob / 3 := by
    have hu := μ.prob_exists_le_sum (Finset.univ : Finset (Fin n))
      (fun z σ => (f_min / 16) * (k' : ℝ) ≤ |Rz z σ|)
    have hEq : BadR = (fun σ => ∃ z ∈ (Finset.univ : Finset (Fin n)),
        (f_min / 16) * (k' : ℝ) ≤ |Rz z σ|) := by ext σ; simp [BadR]
    have hV : ∑ _j : Fin k', ((2 : ℝ) ^ 2) = 4 * (k' : ℝ) := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    have heach : ∀ z : Fin n,
        μ.prob (fun σ => (f_min / 16) * (k' : ℝ) ≤ |Rz z σ|) ≤
          2 * Real.exp (-(((f_min / 16) ^ 2 / 8) * (k' : ℝ))) := by
      intro z
      have hm := bernoulliProd_mcdiarmid (fun _ : Fin k' => (1 : ℝ) / 2)
        (fun _ => by norm_num) (fun _ => by norm_num) (Rz z) (fun _ => 2)
        (fun _ => by norm_num) (fun σ j => hRz_diff z σ j)
        (by positivity : 0 < (f_min / 16) * (k' : ℝ)) (by rw [hV]; positivity)
      have hEz : (bernoulliProd (fun _ : Fin k' => (1 : ℝ) / 2)
          (fun _ => by norm_num) (fun _ => by norm_num)).expect (Rz z) = 0 := hERz z
      dsimp only at hm
      rw [hEz] at hm
      simp only [sub_zero] at hm
      refine le_trans hm (le_of_eq ?_)
      rw [hV]; congr 2; field_simp; ring
    have h1 : μ.prob BadR ≤ 12 * (k' : ℝ) ^ 2 * (2 * Real.exp (-(((f_min / 16) ^ 2 / 8) * (k' : ℝ)))) := by
      rw [hEq]
      refine le_trans hu ?_
      calc ∑ z : Fin n, μ.prob (fun σ => (f_min / 16) * (k' : ℝ) ≤ |Rz z σ|)
          ≤ ∑ _z : Fin n, (2 * Real.exp (-(((f_min / 16) ^ 2 / 8) * (k' : ℝ)))) :=
            Finset.sum_le_sum fun z _ => heach z
        _ = (n : ℝ) * (2 * Real.exp (-(((f_min / 16) ^ 2 / 8) * (k' : ℝ)))) := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ ≤ 12 * (k' : ℝ) ^ 2 * (2 * Real.exp (-(((f_min / 16) ^ 2 / 8) * (k' : ℝ)))) := by
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            have hk_le_sq : (k' : ℝ) ≤ (k' : ℝ) ^ 2 := by nlinarith
            linarith
    exact lt_of_le_of_lt h1 (exp_poly2_tail_lt (by norm_num) (by positivity) (by positivity) hk'_pos hk'_big3)
  -- Deterministic implication: `¬ BadF σ ∧ ¬ BadR σ` implies both `(Q1)` and `(Q2)`!
  have himp : ∀ σ : Fin k' → Bool, ¬ BadF σ → ¬ BadR σ →
      let A_vert := splitA pairs σ
      let B_mate := splitB pairs σ
      let B_set : Finset (Fin n) := U_W ∪ Finset.univ.image B_mate
      (∀ (X : Finset (Fin k')) (Y : Finset {c // c ∈ C'}),
        (1 + f) * (X.card : ℝ) * (Y.card : ℝ) - (f / 20) * (k' : ℝ) ^ 2 ≤
          ∑ a ∈ X, ∑ c ∈ Y,
            ((@Finset.filter (Fin n) (fun b => b ≠ B_mate a ∧ s(A_vert a, b) ∉ F_forb ∧
              (D.cycles c.1).Adj (A_vert a) b) (Classical.decPred _) B_set).card : ℝ)) ∧
      (∀ a : Fin k',
        (1 + 3 * f / 4) * (k' : ℝ) ≤
          ∑ c : {c // c ∈ C'},
            ((@Finset.filter (Fin n) (fun b => b ≠ B_mate a ∧ s(A_vert a, b) ∉ F_forb ∧
              (D.cycles c.1).Adj (A_vert a) b) (Classical.decPred _) B_set).card : ℝ)) := by
    intro σ hF hR A_vert B_mate B_set
    dsimp only [BadF, BadR] at hF hR
    push Not at hF hR
    have hpb := pairs_basic_props pairs U_W hp_ne hp_disj hp_not_U
    have hA_inj := (hpb.2.2 σ).1
    let V_pairs : Finset (Fin n) := Finset.univ.biUnion fun i : Fin k' => {(pairs i).1, (pairs i).2}
    let S_excl : Finset (Fin n) := Finset.univ \ (U_W ∪ V_pairs)
    -- Lower bound on `M a c` compared to `degInto (D.cycles c.1) (A_vert a) B_set`:
    have hM_loss : ∀ (a : Fin k') (c : {c // c ∈ C'}),
        degInto (D.cycles c.1) (A_vert a) B_set ≤
          (@Finset.filter (Fin n) (fun b => b ≠ B_mate a ∧ s(A_vert a, b) ∉ F_forb ∧
            (D.cycles c.1).Adj (A_vert a) b) (Classical.decPred _) B_set).card +
          (if (D.cycles c.1).Adj (A_vert a) (B_mate a) then 1 else 0) +
          (B_set.filter fun b => s(A_vert a, b) ∈ F_forb ∧ (D.cycles c.1).Adj (A_vert a) b).card := by
      intro a c
      unfold degInto
      let S_all := B_set.filter fun b => (D.cycles c.1).Adj (A_vert a) b
      let S_ok := B_set.filter fun b => b ≠ B_mate a ∧ s(A_vert a, b) ∉ F_forb ∧ (D.cycles c.1).Adj (A_vert a) b
      let S_mate := B_set.filter fun b => b = B_mate a ∧ (D.cycles c.1).Adj (A_vert a) b
      let S_fb := B_set.filter fun b => s(A_vert a, b) ∈ F_forb ∧ (D.cycles c.1).Adj (A_vert a) b
      have hsub : S_all ⊆ S_ok ∪ S_mate ∪ S_fb := by
        intro b hb
        rcases Finset.mem_filter.mp hb with ⟨hbB, hadj⟩
        by_cases hm : b = B_mate a
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hbB, hm, hadj⟩))
        · by_cases hf : s(A_vert a, b) ∈ F_forb
          · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hbB, hf, hadj⟩)
          · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hbB, hm, hf, hadj⟩))
      have hm_le : S_mate.card ≤ if (D.cycles c.1).Adj (A_vert a) (B_mate a) then 1 else 0 := by
        by_cases ha : (D.cycles c.1).Adj (A_vert a) (B_mate a)
        · simp only [ha, ↓reduceIte]
          exact Finset.card_le_one.mpr fun x hx y hy =>
            (Finset.mem_filter.mp hx).2.1.trans (Finset.mem_filter.mp hy).2.1.symm
        · simp only [ha, ↓reduceIte]
          refine Nat.le_zero.mpr ?_
          change (B_set.filter fun b => b = B_mate a ∧ (D.cycles c.1).Adj (A_vert a) b).card = 0
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro b _ ⟨heq, hadj⟩; subst heq; exact ha hadj
      have hu1 := Finset.card_union_le (S_ok ∪ S_mate) S_fb
      have hu2 := Finset.card_union_le S_ok S_mate
      have hle := Finset.card_le_card hsub
      have hconv1 : (@Finset.filter (Fin n) (fun b => (D.cycles c.1).Adj (A_vert a) b) (Classical.decPred _) B_set).card =
          S_all.card := by congr 1
      have hconv2 : (@Finset.filter (Fin n) (fun b => b ≠ B_mate a ∧ s(A_vert a, b) ∉ F_forb ∧
          (D.cycles c.1).Adj (A_vert a) b) (Classical.decPred _) B_set).card = S_ok.card := by congr 1; ext b; simp [S_ok]
      rw [hconv1, hconv2]
      change S_all.card ≤ S_ok.card + (if (D.cycles c.1).Adj (A_vert a) (B_mate a) then 1 else 0) + S_fb.card
      omega
    -- Total mate losses per `a` (`≤ 1`) and total `F_forb` losses per `a` (`≤ C_forb`) and overall (`≤ 2 * C_forb`):
    have hmate_sum : ∀ a : Fin k',
        (∑ c : {c // c ∈ C'}, if (D.cycles c.1).Adj (A_vert a) (B_mate a) then (1 : ℕ) else 0) ≤ 1 := by
      intro a
      rw [← Finset.card_filter]
      refine Finset.card_le_one.mpr fun c₁ h1 c₂ h2 => ?_
      by_contra hne
      have hbot : D.cycles c₁.1 ⊓ D.cycles c₂.1 ≤ ⊥ := (D.pairwiseDisjoint (fun h => hne (Subtype.ext h))).le_bot
      exact hbot (show (D.cycles c₁.1 ⊓ D.cycles c₂.1).Adj (A_vert a) (B_mate a) from
        ⟨(Finset.mem_filter.mp h1).2, (Finset.mem_filter.mp h2).2⟩)
    have hfb_sum_all :
        ∑ a : Fin k', ∑ c : {c // c ∈ C'},
          (B_set.filter fun b => s(A_vert a, b) ∈ F_forb ∧ (D.cycles c.1).Adj (A_vert a) b).card ≤ 2 * C_forb := by
      -- Map each `(a, c, b)` to `(s(A_vert a, b), A_vert a)`? Even simpler: to `(A_vert a, b)` which has `s(A_vert a, b) ∈ F_forb`!
      let T := (Finset.univ : Finset (Fin k' × {c // c ∈ C'})).biUnion fun p =>
        (B_set.filter fun b => s(A_vert p.1, b) ∈ F_forb ∧ (D.cycles p.2.1).Adj (A_vert p.1) b).image
          fun b => (p.1, p.2, b)
      have hT_eq : T.card = ∑ a : Fin k', ∑ c : {c // c ∈ C'},
          (B_set.filter fun b => s(A_vert a, b) ∈ F_forb ∧ (D.cycles c.1).Adj (A_vert a) b).card := by
        rw [Finset.card_biUnion]
        · rw [← Fintype.sum_prod_type']
          refine Finset.sum_congr rfl fun p _ => Finset.card_image_of_injective _ fun _ _ h => by cases h; rfl
        · intro p₁ _ p₂ _ hne; change Disjoint _ _; rw [Finset.disjoint_left]
          intro t h1 h2
          rcases Finset.mem_image.mp h1 with ⟨_, _, rfl⟩
          rcases Finset.mem_image.mp h2 with ⟨_, _, heq⟩
          exact hne (Prod.ext (congrArg Prod.fst heq).symm (congrArg (fun x => x.2.1) heq).symm)
      rw [← hT_eq]
      -- Each `e ∈ F_forb` has at most `2` triples `(a, c, b) ∈ T` with `s(A_vert a, b) = e`:
      have hpart : T ⊆ F_forb.biUnion fun e => T.filter fun t => s(A_vert t.1, t.2.2) = e := by
        intro t ht
        rcases Finset.mem_biUnion.mp ht with ⟨p, _, hti⟩
        rcases Finset.mem_image.mp hti with ⟨b, hb, rfl⟩
        exact Finset.mem_biUnion.mpr ⟨s(A_vert p.1, b), (Finset.mem_filter.mp hb).2.1,
          Finset.mem_filter.mpr ⟨ht, rfl⟩⟩
      have heach_e : ∀ e ∈ F_forb, (T.filter fun t => s(A_vert t.1, t.2.2) = e).card ≤ 2 := by
        intro e _
        induction e using Sym2.ind with
        | _ u v =>
          have hle : (T.filter fun t => s(A_vert t.1, t.2.2) = s(u, v)).card ≤ ({u, v} : Finset (Fin n)).card := by
            refine Finset.card_le_card_of_injOn (fun t => A_vert t.1) ?_ ?_
            · intro t ht
              have heq := (Finset.mem_filter.mp ht).2
              dsimp only
              rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, _⟩
              · rw [h1]; exact Finset.mem_insert_self u {v}
              · rw [h1]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self v)
            · rintro ⟨a₁, c₁, b₁⟩ h1 ⟨a₂, c₂, b₂⟩ h2 ha
              have ha' : a₁ = a₂ := hA_inj ha
              subst ha'
              have he1 := (Finset.mem_filter.mp h1).2
              have he2 := (Finset.mem_filter.mp h2).2
              have hs := he1.trans he2.symm
              have hb' : b₁ = b₂ := by
                rcases Sym2.eq_iff.mp hs with ⟨_, hb⟩ | ⟨h1', h2'⟩
                · exact hb
                · exact h2'.trans h1'
              subst hb'
              -- Unique color `c₁ = c₂` by `D.pairwiseDisjoint`:
              have hc' : c₁ = c₂ := by
                by_contra hne
                rcases Finset.mem_biUnion.mp (Finset.mem_filter.mp h1).1 with ⟨⟨pa1, pc1⟩, _, hti1⟩
                rcases Finset.mem_image.mp hti1 with ⟨pb1, hb1, heq1⟩
                rcases Finset.mem_biUnion.mp (Finset.mem_filter.mp h2).1 with ⟨⟨pa2, pc2⟩, _, hti2⟩
                rcases Finset.mem_image.mp hti2 with ⟨pb2, hb2, heq2⟩
                have hpa1 : pa1 = a₁ := (Prod.mk.inj heq1).1
                have hpc1 : pc1 = c₁ := (Prod.mk.inj (Prod.mk.inj heq1).2).1
                have hpb1 : pb1 = b₁ := (Prod.mk.inj (Prod.mk.inj heq1).2).2
                have hpa2 : pa2 = a₁ := (Prod.mk.inj heq2).1
                have hpc2 : pc2 = c₂ := (Prod.mk.inj (Prod.mk.inj heq2).2).1
                have hpb2 : pb2 = b₁ := (Prod.mk.inj (Prod.mk.inj heq2).2).2
                rw [hpa1, hpc1, hpb1] at hb1
                rw [hpa2, hpc2, hpb2] at hb2
                have hbot : D.cycles c₁.1 ⊓ D.cycles c₂.1 ≤ ⊥ :=
                  (D.pairwiseDisjoint (fun h => hne (Subtype.ext h))).le_bot
                exact hbot (show (D.cycles c₁.1 ⊓ D.cycles c₂.1).Adj (A_vert a₁) b₁ from
                  ⟨(Finset.mem_filter.mp hb1).2.2, (Finset.mem_filter.mp hb2).2.2⟩)
              subst hc'; rfl
          exact le_trans hle (le_trans (Finset.card_insert_le _ _) (by simp))
      calc T.card ≤ (F_forb.biUnion fun e => T.filter fun t => s(A_vert t.1, t.2.2) = e).card :=
            Finset.card_le_card hpart
        _ ≤ ∑ e ∈ F_forb, (T.filter fun t => s(A_vert t.1, t.2.2) = e).card := Finset.card_biUnion_le
        _ ≤ ∑ _e ∈ F_forb, 2 := Finset.sum_le_sum heach_e
        _ = 2 * F_forb.card := by simp [mul_comm]
        _ ≤ 2 * C_forb := Nat.mul_le_mul_left 2 hforb
    -- Helper: `|degInto (D.cycles c) z U_W - degInto (D.cycles c) z F|` summed over `S`:
    have hdeg_diff_F : ∀ (S : Finset (Fin n)) (c : Fin s),
        ((∑ z ∈ S, degInto (D.cycles c) z F : ℕ) : ℝ) ≤
          ((∑ z ∈ S, degInto (D.cycles c) z U_W : ℕ) : ℝ) + 8 := by
      intro S c
      have hnat : ∑ z ∈ S, degInto (D.cycles c) z F ≤ (∑ z ∈ S, degInto (D.cycles c) z U_W) + 8 := by
        have hpt : ∀ z ∈ S, degInto (D.cycles c) z F ≤
            degInto (D.cycles c) z U_W + degInto (D.cycles c) z (F \ U_W) := by
          intro z _; unfold degInto
          have hsub : (F.filter fun w => (D.cycles c).Adj z w) ⊆
              (U_W.filter fun w => (D.cycles c).Adj z w) ∪ ((F \ U_W).filter fun w => (D.cycles c).Adj z w) := by
            intro w hw; rcases Finset.mem_filter.mp hw with ⟨hwF, hadj⟩
            by_cases hu : w ∈ U_W
            · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hu, hadj⟩)
            · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hwF, hu⟩, hadj⟩)
          have := le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
          convert this
        have hdiff_le : ∑ z ∈ S, degInto (D.cycles c) z (F \ U_W) ≤ 8 := by
          have h1 : ∀ z, degInto (D.cycles c) z (F \ U_W) = ∑ u ∈ F \ U_W, if (D.cycles c).Adj z u then 1 else 0 := by
            intro z; unfold degInto; rw [Finset.card_filter]
          simp_rw [h1]
          rw [Finset.sum_comm]
          calc ∑ u ∈ F \ U_W, ∑ z ∈ S, (if (D.cycles c).Adj z u then 1 else 0)
              ≤ ∑ u ∈ F \ U_W, ∑ z : Fin n, (if (D.cycles c).Adj z u then 1 else 0) :=
                Finset.sum_le_sum fun u _ => Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
            _ = ∑ u ∈ F \ U_W, 2 := Finset.sum_congr rfl fun u _ => by
                rw [← Finset.card_filter]
                have h2 := hamiltonCycleGraph_deg_eq_two (D.isCycle c) u
                have hsym_f : (Finset.univ.filter fun z => (D.cycles c).Adj z u) =
                    (Finset.univ.filter fun z => (D.cycles c).Adj u z) := by ext z; simp [SimpleGraph.adj_comm]
                rw [hsym_f]; convert h2
            _ = 2 * (F \ U_W).card := by simp [mul_comm]
            _ ≤ 2 * symmDiffCard U_W F := Nat.mul_le_mul_left 2
                (Finset.card_le_card Finset.subset_union_right)
            _ ≤ 8 := by omega
        calc ∑ z ∈ S, degInto (D.cycles c) z F
            ≤ ∑ z ∈ S, (degInto (D.cycles c) z U_W + degInto (D.cycles c) z (F \ U_W)) := Finset.sum_le_sum hpt
          _ = (∑ z ∈ S, degInto (D.cycles c) z U_W) + ∑ z ∈ S, degInto (D.cycles c) z (F \ U_W) := Finset.sum_add_distrib
          _ ≤ (∑ z ∈ S, degInto (D.cycles c) z U_W) + 8 := Nat.add_le_add_left hdiff_le _
      exact_mod_cast hnat
    have hdeg_excl : ∀ (S : Finset (Fin n)) (c : Fin s),
        ((∑ z ∈ S, degInto (D.cycles c) z S_excl : ℕ) : ℝ) ≤ 20 := by
      intro S c
      have hnat : ∑ z ∈ S, degInto (D.cycles c) z S_excl ≤ 20 := by
        have h1 : ∀ z, degInto (D.cycles c) z S_excl = ∑ u ∈ S_excl, if (D.cycles c).Adj z u then 1 else 0 := by
          intro z; unfold degInto; rw [Finset.card_filter]
        simp_rw [h1]
        rw [Finset.sum_comm]
        calc ∑ u ∈ S_excl, ∑ z ∈ S, (if (D.cycles c).Adj z u then 1 else 0)
            ≤ ∑ u ∈ S_excl, ∑ z : Fin n, (if (D.cycles c).Adj z u then 1 else 0) :=
              Finset.sum_le_sum fun u _ => Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
          _ = ∑ _u ∈ S_excl, 2 := Finset.sum_congr rfl fun u _ => by
              rw [← Finset.card_filter]
              have h2 := hamiltonCycleGraph_deg_eq_two (D.isCycle c) u
              have hsym_f : (Finset.univ.filter fun z => (D.cycles c).Adj z u) =
                  (Finset.univ.filter fun z => (D.cycles c).Adj u z) := by ext z; simp [SimpleGraph.adj_comm]
              rw [hsym_f]; convert h2
          _ = 2 * S_excl.card := by simp [mul_comm]
          _ ≤ 20 := by have hSx : S_excl.card ≤ 10 := hexcl; omega
      exact_mod_cast hnat
    constructor
    · -- Verify `(Q1)` rectangle mixing for every `(X, Y)`:
      intro X Y
      let S_X : Finset (Fin n) := X.image A_vert
      let I_Y : Finset (Fin s) := Y.image Subtype.val
      have hSX_card : S_X.card = X.card := Finset.card_image_of_injective X hA_inj
      have hIY_card : I_Y.card = Y.card := Finset.card_image_of_injective Y Subtype.val_injective
      have hIY_sub : I_Y ⊆ C' := by
        intro c hc; rcases Finset.mem_image.mp hc with ⟨c', _, rfl⟩; exact c'.2
      have hSX_le : (S_X.card : ℝ) ≤ (k' : ℝ) := by
        rw [hSX_card]; have := Finset.card_le_univ X; rw [Fintype.card_fin] at this; exact_mod_cast this
      have hIY_le : (I_Y.card : ℝ) ≤ (k' : ℝ) := by
        rw [hIY_card]; have := Finset.card_le_univ Y; rw [Fintype.card_coe, hC'_card] at this; exact_mod_cast this
      -- Step A: Cauchy–Schwarz bound `|∑_{z ∈ S_X, c ∈ I_Y} Z z c σ| ≤ (f / 40) * (k')^2`:
      have hZ_rect : |∑ z ∈ S_X, ∑ c ∈ I_Y, Z z c σ| ≤ (f / 40) * (k' : ℝ) ^ 2 := by
        have hF_sum : ∑ z ∈ S_X, ∑ w ∈ S_X, Fzw z w σ ≤ 4 * (k' : ℝ) ^ 2 + c0 * (k' : ℝ) ^ 3 := by
          have h1 : ∀ z ∈ S_X, ∀ w ∈ S_X, Fzw z w σ ≤ |μ.expect (Fzw z w)| + c0 * (k' : ℝ) := by
            intro z _ w _
            have hfzw := hF (z, w)
            linarith [(abs_lt.mp hfzw).2, le_abs_self (μ.expect (Fzw z w))]
          calc ∑ z ∈ S_X, ∑ w ∈ S_X, Fzw z w σ
              ≤ ∑ z ∈ S_X, ∑ w ∈ S_X, (|μ.expect (Fzw z w)| + c0 * (k' : ℝ)) :=
                Finset.sum_le_sum fun z hz => Finset.sum_le_sum fun w hw => h1 z hz w hw
            _ = (∑ z ∈ S_X, ∑ w ∈ S_X, |μ.expect (Fzw z w)|) + (S_X.card : ℝ) ^ 2 * (c0 * (k' : ℝ)) := by
                simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]; ring
            _ ≤ (∑ z : Fin n, ∑ w : Fin n, |μ.expect (Fzw z w)|) + (k' : ℝ) ^ 2 * (c0 * (k' : ℝ)) := by
                apply add_le_add
                · calc ∑ z ∈ S_X, ∑ w ∈ S_X, |μ.expect (Fzw z w)|
                      ≤ ∑ z ∈ S_X, ∑ w : Fin n, |μ.expect (Fzw z w)| :=
                        Finset.sum_le_sum fun z _ => Finset.sum_le_univ_sum_of_nonneg fun _ => abs_nonneg _
                    _ ≤ ∑ z : Fin n, ∑ w : Fin n, |μ.expect (Fzw z w)| :=
                        Finset.sum_le_univ_sum_of_nonneg fun _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
                · apply mul_le_mul_of_nonneg_right _ (by positivity)
                  exact pow_le_pow_left₀ (Nat.cast_nonneg _) hSX_le 2
            _ ≤ 4 * (k' : ℝ) ^ 2 + c0 * (k' : ℝ) ^ 3 := by linarith
        have hhexp : ∑ c ∈ C', (∑ z ∈ S_X, Z z c σ) ^ 2 = ∑ z ∈ S_X, ∑ w ∈ S_X, Fzw z w σ := by
          calc ∑ c ∈ C', (∑ z ∈ S_X, Z z c σ) ^ 2
              = ∑ c ∈ C', ∑ z ∈ S_X, ∑ w ∈ S_X, Z z c σ * Z w c σ :=
                Finset.sum_congr rfl fun c _ => by
                  rw [sq, Finset.sum_mul]; exact Finset.sum_congr rfl fun z _ => Finset.mul_sum _ _ _
            _ = ∑ z ∈ S_X, ∑ w ∈ S_X, ∑ c ∈ C', Z z c σ * Z w c σ := by
                rw [Finset.sum_comm]
                exact Finset.sum_congr rfl fun z _ => Finset.sum_comm
        have hCS : (∑ z ∈ S_X, ∑ c ∈ I_Y, Z z c σ) ^ 2 ≤
            (I_Y.card : ℝ) * ∑ z ∈ S_X, ∑ w ∈ S_X, Fzw z w σ := by
          rw [Finset.sum_comm]
          have hsq := sq_sum_le_card_mul_sum_sq' I_Y (fun c => ∑ z ∈ S_X, Z z c σ)
          have hle_C' : ∑ c ∈ I_Y, (∑ z ∈ S_X, Z z c σ) ^ 2 ≤ ∑ c ∈ C', (∑ z ∈ S_X, Z z c σ) ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg hIY_sub fun _ _ _ => sq_nonneg _
          rw [hhexp] at hle_C'
          exact le_trans hsq (mul_le_mul_of_nonneg_left hle_C' (Nat.cast_nonneg _))
        have hsq_bound : (∑ z ∈ S_X, ∑ c ∈ I_Y, Z z c σ) ^ 2 ≤ ((f / 40) * (k' : ℝ) ^ 2) ^ 2 := by
          have h4k : 4 * (k' : ℝ) ^ 2 ≤ c0 * (k' : ℝ) ^ 3 := by
            have h1 : 4 / c0 ≤ (k' : ℝ) := by
              have h16 : 16000 / f_min ^ 2 ≤ (k' : ℝ) := by
                have : (0 : ℝ) < (1200 + 160 * (C_forb : ℝ)) / f_min := by positivity
                linarith
              have heq : 4 / c0 = 16000 / f_min ^ 2 := by dsimp only [c0]; field_simp; ring
              linarith
            have h2 := (div_le_iff₀ hc0_pos).mp h1
            have h3 := mul_le_mul_of_nonneg_right h2 (sq_nonneg (k' : ℝ))
            linarith [show c0 * (k' : ℝ) * (k' : ℝ) ^ 2 = c0 * (k' : ℝ) ^ 3 by ring]
          have hF2 : ∑ z ∈ S_X, ∑ w ∈ S_X, Fzw z w σ ≤ 2 * c0 * (k' : ℝ) ^ 3 := by linarith
          have hnn : 0 ≤ ∑ z ∈ S_X, ∑ w ∈ S_X, Fzw z w σ := by
            rw [← hhexp]; exact Finset.sum_nonneg fun _ _ => sq_nonneg _
          have hmul1 : (I_Y.card : ℝ) * ∑ z ∈ S_X, ∑ w ∈ S_X, Fzw z w σ ≤
              (k' : ℝ) * (2 * c0 * (k' : ℝ) ^ 3) :=
            mul_le_mul hIY_le hF2 hnn (le_of_lt hk'_pos)
          have h2c0 : 2 * c0 ≤ (f / 40) ^ 2 := by
            have hf2 : f_min ^ 2 ≤ f ^ 2 := pow_le_pow_left₀ (le_of_lt hf_min) hf_ge_fmin 2
            dsimp only [c0]; nlinarith
          have hmul2 : (k' : ℝ) * (2 * c0 * (k' : ℝ) ^ 3) ≤ ((f / 40) * (k' : ℝ) ^ 2) ^ 2 := by
            have := mul_le_mul_of_nonneg_right h2c0 (by positivity : 0 ≤ (k' : ℝ) ^ 4)
            linarith [show (k' : ℝ) * (2 * c0 * (k' : ℝ) ^ 3) = 2 * c0 * (k' : ℝ) ^ 4 by ring,
              show ((f / 40) * (k' : ℝ) ^ 2) ^ 2 = (f / 40) ^ 2 * (k' : ℝ) ^ 4 by ring]
          linarith
        have hpos_rhs : 0 < (f / 40) * (k' : ℝ) ^ 2 :=
          mul_pos (div_pos (lt_of_lt_of_le hf_min hf_ge_fmin) (by norm_num)) (sq_pos_of_pos hk'_pos)
        by_contra hgt
        push Not at hgt
        have hsq_gt : ((f / 40) * (k' : ℝ) ^ 2) ^ 2 < |∑ z ∈ S_X, ∑ c ∈ I_Y, Z z c σ| ^ 2 := by
          have := mul_lt_mul hgt (le_of_lt hgt) hpos_rhs (abs_nonneg _)
          linarith [sq ((f / 40) * (k' : ℝ) ^ 2), sq |∑ z ∈ S_X, ∑ c ∈ I_Y, Z z c σ|]
        rw [sq_abs] at hsq_gt
        linarith
      -- Step B: Combine `hM_loss`, `degInto_Bset_decomp`, `hdeg_diff_F`, `hdeg_excl`, `hrect_F`, `hZ_rect`:
      have hsum_deg : ∑ a ∈ X, ∑ c ∈ Y, (degInto (D.cycles c.1) (A_vert a) B_set : ℝ) =
          (X.card : ℝ) * (Y.card : ℝ) +
          (1 : ℝ) / 2 * (∑ z ∈ S_X, ∑ c ∈ I_Y, (degInto (D.cycles c) z U_W : ℝ)) -
          (1 : ℝ) / 2 * (∑ z ∈ S_X, ∑ c ∈ I_Y, (degInto (D.cycles c) z S_excl : ℝ)) +
          ∑ z ∈ S_X, ∑ c ∈ I_Y, Z z c σ := by
        have hpt : ∀ a ∈ X, ∑ c ∈ Y, (degInto (D.cycles c.1) (A_vert a) B_set : ℝ) =
            (Y.card : ℝ) +
            (1 : ℝ) / 2 * (∑ c ∈ I_Y, (degInto (D.cycles c) (A_vert a) U_W : ℝ)) -
            (1 : ℝ) / 2 * (∑ c ∈ I_Y, (degInto (D.cycles c) (A_vert a) S_excl : ℝ)) +
            ∑ c ∈ I_Y, Z (A_vert a) c σ := by
          intro a _
          have h1 : ∀ c ∈ Y, (degInto (D.cycles c.1) (A_vert a) B_set : ℝ) =
              1 + (1 : ℝ) / 2 * (degInto (D.cycles c.1) (A_vert a) U_W : ℝ) -
              (1 : ℝ) / 2 * (degInto (D.cycles c.1) (A_vert a) S_excl : ℝ) + Z (A_vert a) c.1 σ :=
            fun c _ => degInto_Bset_decomp H D pairs U_W hp_ne hp_disj hp_not_U σ c.1 (A_vert a)
          rw [Finset.sum_congr rfl h1]
          simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
            mul_one, ← Finset.mul_sum]
          have himg : ∀ g : Fin s → ℝ, ∑ c ∈ Y, g c.1 = ∑ c ∈ I_Y, g c := fun g =>
            (Finset.sum_image (f := g) (fun c₁ _ c₂ _ h => Subtype.ext h)).symm
          rw [himg (fun c => (degInto (D.cycles c) (A_vert a) U_W : ℝ)),
              himg (fun c => (degInto (D.cycles c) (A_vert a) S_excl : ℝ)),
              himg (fun c => Z (A_vert a) c σ)]
        rw [Finset.sum_congr rfl hpt]
        simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
          ← Finset.mul_sum]
        have himgX : ∀ g : Fin n → ℝ, ∑ a ∈ X, g (A_vert a) = ∑ z ∈ S_X, g z := fun g =>
          (Finset.sum_image (f := g) (fun a₁ _ a₂ _ h => hA_inj h)).symm
        rw [himgX (fun z => ∑ c ∈ I_Y, (degInto (D.cycles c) z U_W : ℝ)),
            himgX (fun z => ∑ c ∈ I_Y, (degInto (D.cycles c) z S_excl : ℝ)),
            himgX (fun z => ∑ c ∈ I_Y, Z z c σ)]
      have hinc_lb : 2 * f * (X.card : ℝ) * (Y.card : ℝ) - C_rect * ε * (n : ℝ) ^ 2 ≤
          ∑ z ∈ S_X, ∑ c ∈ I_Y, (degInto (D.cycles c) z F : ℝ) := by
        have h := (abs_le.mp (hrect_F S_X I_Y hIY_sub)).1
        have heq : (incidenceSum D.cycles I_Y S_X F : ℝ) = ∑ z ∈ S_X, ∑ c ∈ I_Y, (degInto (D.cycles c) z F : ℝ) := by
          unfold incidenceSum; push_cast; rfl
        rw [heq, hSX_card, hIY_card] at h
        linarith
      have hUW_lb : ∑ z ∈ S_X, ∑ c ∈ I_Y, (degInto (D.cycles c) z F : ℝ) ≤
          (∑ z ∈ S_X, ∑ c ∈ I_Y, (degInto (D.cycles c) z U_W : ℝ)) + 8 * (k' : ℝ) := by
        rw [Finset.sum_comm, Finset.sum_comm (s := S_X)]
        calc ∑ c ∈ I_Y, ∑ z ∈ S_X, (degInto (D.cycles c) z F : ℝ)
            ≤ ∑ c ∈ I_Y, ((∑ z ∈ S_X, (degInto (D.cycles c) z U_W : ℝ)) + 8) :=
              Finset.sum_le_sum fun c _ => by rw [← Nat.cast_sum, ← Nat.cast_sum]; exact hdeg_diff_F S_X c
          _ = (∑ c ∈ I_Y, ∑ z ∈ S_X, (degInto (D.cycles c) z U_W : ℝ)) + 8 * (I_Y.card : ℝ) := by
              rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]; ring
          _ ≤ (∑ c ∈ I_Y, ∑ z ∈ S_X, (degInto (D.cycles c) z U_W : ℝ)) + 8 * (k' : ℝ) := by linarith
      have hexcl_ub : ∑ z ∈ S_X, ∑ c ∈ I_Y, (degInto (D.cycles c) z S_excl : ℝ) ≤ 20 * (k' : ℝ) := by
        rw [Finset.sum_comm]
        calc ∑ c ∈ I_Y, ∑ z ∈ S_X, (degInto (D.cycles c) z S_excl : ℝ)
            ≤ ∑ _c ∈ I_Y, (20 : ℝ) :=
              Finset.sum_le_sum fun c _ => by rw [← Nat.cast_sum]; exact hdeg_excl S_X c
          _ = 20 * (I_Y.card : ℝ) := by simp [mul_comm]
          _ ≤ 20 * (k' : ℝ) := by linarith
      have hloss_tot : ∑ a ∈ X, ∑ c ∈ Y, (degInto (D.cycles c.1) (A_vert a) B_set : ℝ) ≤
          (∑ a ∈ X, ∑ c ∈ Y,
            ((@Finset.filter (Fin n) (fun b => b ≠ B_mate a ∧ s(A_vert a, b) ∉ F_forb ∧
              (D.cycles c.1).Adj (A_vert a) b) (Classical.decPred _) B_set).card : ℝ)) +
          (k' : ℝ) + 2 * (C_forb : ℝ) := by
        have hnat : ∑ a ∈ X, ∑ c ∈ Y, degInto (D.cycles c.1) (A_vert a) B_set ≤
            (∑ a ∈ X, ∑ c ∈ Y,
              (@Finset.filter (Fin n) (fun b => b ≠ B_mate a ∧ s(A_vert a, b) ∉ F_forb ∧
                (D.cycles c.1).Adj (A_vert a) b) (Classical.decPred _) B_set).card) + k' + 2 * C_forb := by
          have hm : ∑ a ∈ X, ∑ c ∈ Y, (if (D.cycles c.1).Adj (A_vert a) (B_mate a) then 1 else 0) ≤ k' := by
            calc ∑ a ∈ X, ∑ c ∈ Y, (if (D.cycles c.1).Adj (A_vert a) (B_mate a) then 1 else 0)
                ≤ ∑ a : Fin k', ∑ c : {c // c ∈ C'}, (if (D.cycles c.1).Adj (A_vert a) (B_mate a) then 1 else 0) :=
                  le_trans (Finset.sum_le_sum fun a _ => Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _)
                    (Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _)
              _ ≤ ∑ _a : Fin k', 1 := Finset.sum_le_sum fun a _ => hmate_sum a
              _ = k' := by simp
          have hfb : ∑ a ∈ X, ∑ c ∈ Y,
              (B_set.filter fun b => s(A_vert a, b) ∈ F_forb ∧ (D.cycles c.1).Adj (A_vert a) b).card ≤ 2 * C_forb :=
            le_trans (le_trans (Finset.sum_le_sum fun a _ => Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _)
              (Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _)) hfb_sum_all
          have hpt_sum : ∑ a ∈ X, ∑ c ∈ Y, degInto (D.cycles c.1) (A_vert a) B_set ≤
              (∑ a ∈ X, ∑ c ∈ Y,
                (@Finset.filter (Fin n) (fun b => b ≠ B_mate a ∧ s(A_vert a, b) ∉ F_forb ∧
                  (D.cycles c.1).Adj (A_vert a) b) (Classical.decPred _) B_set).card) +
              (∑ a ∈ X, ∑ c ∈ Y, if (D.cycles c.1).Adj (A_vert a) (B_mate a) then 1 else 0) +
              (∑ a ∈ X, ∑ c ∈ Y, (B_set.filter fun b => s(A_vert a, b) ∈ F_forb ∧ (D.cycles c.1).Adj (A_vert a) b).card) := by
            calc ∑ a ∈ X, ∑ c ∈ Y, degInto (D.cycles c.1) (A_vert a) B_set
                ≤ ∑ a ∈ X, ∑ c ∈ Y,
                    ((@Finset.filter (Fin n) (fun b => b ≠ B_mate a ∧ s(A_vert a, b) ∉ F_forb ∧
                      (D.cycles c.1).Adj (A_vert a) b) (Classical.decPred _) B_set).card +
                     (if (D.cycles c.1).Adj (A_vert a) (B_mate a) then 1 else 0) +
                     (B_set.filter fun b => s(A_vert a, b) ∈ F_forb ∧ (D.cycles c.1).Adj (A_vert a) b).card) :=
                  Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun c _ => hM_loss a c
              _ = _ := by simp only [Finset.sum_add_distrib]
          omega
        exact_mod_cast hnat
      -- Put all error terms together (`≤ (f/40 + f/80 + f/80) * (k')^2 = (f/20) * (k')^2`):
      have herr1 : (1 : ℝ) / 2 * C_rect * ε * (n : ℝ) ^ 2 ≤ (f / 80) * (k' : ℝ) ^ 2 := by
        have hn2 : (n : ℝ) ^ 2 ≤ 144 * (k' : ℝ) ^ 2 := by
          have := pow_le_pow_left₀ (le_of_lt hn_pos) hn_le_12k 2
          linarith [show (12 * (k' : ℝ)) ^ 2 = 144 * (k' : ℝ) ^ 2 by ring]
        have h1 : (1 : ℝ) / 2 * C_rect * ε * (n : ℝ) ^ 2 ≤ 72 * C_rect * ε * (k' : ℝ) ^ 2 := by
          have := mul_le_mul_of_nonneg_left hn2 (by positivity : 0 ≤ (1 : ℝ) / 2 * C_rect * ε)
          linarith
        have h2 := mul_le_mul_of_nonneg_right (le_trans hε_rect (by linarith : f_min / 80 ≤ f / 80)) (sq_nonneg (k' : ℝ))
        linarith
      have herr2 : 15 * (k' : ℝ) + 2 * (C_forb : ℝ) ≤ (f / 80) * (k' : ℝ) ^ 2 := by
        have h1 : (1200 + 160 * (C_forb : ℝ)) / f_min ≤ (k' : ℝ) := by
          have : (0 : ℝ) < 16000 / f_min ^ 2 := by positivity
          linarith
        have h2 : 1200 + 160 * (C_forb : ℝ) ≤ f_min * (k' : ℝ) := by
          have := (div_le_iff₀ hf_min).mp h1; linarith
        have h3 : 1200 * (k' : ℝ) + 160 * (C_forb : ℝ) * (k' : ℝ) ≤ f * (k' : ℝ) ^ 2 := by
          have hmul := mul_le_mul_of_nonneg_right h2 (le_of_lt hk'_pos)
          have hfk : f_min * (k' : ℝ) ^ 2 ≤ f * (k' : ℝ) ^ 2 :=
            mul_le_mul_of_nonneg_right hf_ge_fmin (sq_nonneg _)
          linarith [show f_min * (k' : ℝ) * (k' : ℝ) = f_min * (k' : ℝ) ^ 2 by ring]
        have h4 : 160 * (C_forb : ℝ) ≤ 160 * (C_forb : ℝ) * (k' : ℝ) := by
          have h1k : (1 : ℝ) ≤ (k' : ℝ) := by linarith
          have := mul_le_mul_of_nonneg_left h1k (by positivity : 0 ≤ 160 * (C_forb : ℝ))
          linarith
        linarith
      have hZ_lo : -((f / 40) * (k' : ℝ) ^ 2) ≤ ∑ z ∈ S_X, ∑ c ∈ I_Y, Z z c σ := (abs_le.mp hZ_rect).1
      linarith
    · -- Verify `(Q2)` row minima for every `a : Fin k'`:
      intro a
      let z := A_vert a
      have hsum_deg : ∑ c : {c // c ∈ C'}, (degInto (D.cycles c.1) z B_set : ℝ) =
          (k' : ℝ) + (1 : ℝ) / 2 * (colorUnionDeg D.cycles C' z U_W : ℝ) -
          (1 : ℝ) / 2 * (colorUnionDeg D.cycles C' z S_excl : ℝ) + Rz z σ := by
        have hpt : ∀ c : {c // c ∈ C'}, (degInto (D.cycles c.1) z B_set : ℝ) =
            1 + (1 : ℝ) / 2 * (degInto (D.cycles c.1) z U_W : ℝ) -
            (1 : ℝ) / 2 * (degInto (D.cycles c.1) z S_excl : ℝ) + Z z c.1 σ :=
          fun c => degInto_Bset_decomp H D pairs U_W hp_ne hp_disj hp_not_U σ c.1 z
        rw [Finset.sum_congr rfl fun c _ => hpt c]
        simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
          Fintype.card_coe, hC'_card, nsmul_eq_mul, mul_one, ← Finset.mul_sum]
        have himg : ∀ g : Fin s → ℝ, ∑ c : {c // c ∈ C'}, g c.1 = ∑ c ∈ C', g c := fun g =>
          Finset.sum_coe_sort C' g
        rw [himg (fun c => (degInto (D.cycles c) z U_W : ℝ)),
            himg (fun c => (degInto (D.cycles c) z S_excl : ℝ)),
            himg (fun c => Z z c σ)]
        unfold colorUnionDeg Rz
        push_cast; rfl
      -- In simple `H`, `colorUnionDeg D.cycles C' z S ≤ S.card`:
      have hcol_le_card : ∀ S : Finset (Fin n), colorUnionDeg D.cycles C' z S ≤ S.card := by
        intro S
        unfold colorUnionDeg degInto
        have h1 : ∀ c ∈ C', (@Finset.filter (Fin n) (fun w => (D.cycles c).Adj z w) (Classical.decPred _) S).card =
            ∑ u ∈ S, if (D.cycles c).Adj z u then 1 else 0 := fun c _ => by rw [Finset.card_filter]
        rw [Finset.sum_congr rfl h1, Finset.sum_comm]
        calc ∑ u ∈ S, ∑ c ∈ C', (if (D.cycles c).Adj z u then 1 else 0)
            ≤ ∑ _u ∈ S, 1 := Finset.sum_le_sum fun u _ => by
              have hle : (∑ c ∈ C', indAdj c z u) ≤ 1 := hcol_adj_le1 z u
              have hcast : ((∑ c ∈ C', if (D.cycles c).Adj z u then 1 else 0 : ℕ) : ℝ) =
                  ∑ c ∈ C', indAdj c z u := by
                push_cast; exact Finset.sum_congr rfl fun c _ => by simp [indAdj]
              exact_mod_cast (hcast.symm ▸ hle)
          _ = S.card := by simp
      have hUW_F : (colorUnionDeg D.cycles C' z F : ℝ) ≤ (colorUnionDeg D.cycles C' z U_W : ℝ) + 4 := by
        have hnat : colorUnionDeg D.cycles C' z F ≤ colorUnionDeg D.cycles C' z U_W + 4 := by
          have hpt : ∀ c ∈ C', degInto (D.cycles c) z F ≤
              degInto (D.cycles c) z U_W + degInto (D.cycles c) z (F \ U_W) := by
            intro c _; unfold degInto
            have hsub : (F.filter fun w => (D.cycles c).Adj z w) ⊆
                (U_W.filter fun w => (D.cycles c).Adj z w) ∪ ((F \ U_W).filter fun w => (D.cycles c).Adj z w) := by
              intro w hw; rcases Finset.mem_filter.mp hw with ⟨hwF, hadj⟩
              by_cases hu : w ∈ U_W
              · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hu, hadj⟩)
              · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hwF, hu⟩, hadj⟩)
            have := le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
            convert this
          have h1 : colorUnionDeg D.cycles C' z (F \ U_W) ≤ 4 :=
            le_trans (hcol_le_card (F \ U_W)) (le_trans (Finset.card_le_card Finset.subset_union_right) hsym)
          unfold colorUnionDeg at h1 ⊢
          calc ∑ c ∈ C', degInto (D.cycles c) z F
              ≤ ∑ c ∈ C', (degInto (D.cycles c) z U_W + degInto (D.cycles c) z (F \ U_W)) := Finset.sum_le_sum hpt
            _ = (∑ c ∈ C', degInto (D.cycles c) z U_W) + ∑ c ∈ C', degInto (D.cycles c) z (F \ U_W) := Finset.sum_add_distrib
            _ ≤ (∑ c ∈ C', degInto (D.cycles c) z U_W) + 4 := Nat.add_le_add_left h1 _
        exact_mod_cast hnat
      have hexcl_z : (colorUnionDeg D.cycles C' z S_excl : ℝ) ≤ 10 := by
        exact_mod_cast le_trans (hcol_le_card S_excl) hexcl
      have hloss_a : ∑ c : {c // c ∈ C'}, (degInto (D.cycles c.1) z B_set : ℝ) ≤
          (∑ c : {c // c ∈ C'},
            ((@Finset.filter (Fin n) (fun b => b ≠ B_mate a ∧ s(A_vert a, b) ∉ F_forb ∧
              (D.cycles c.1).Adj (A_vert a) b) (Classical.decPred _) B_set).card : ℝ)) +
          1 + 2 * (C_forb : ℝ) := by
        have hnat : ∑ c : {c // c ∈ C'}, degInto (D.cycles c.1) z B_set ≤
            (∑ c : {c // c ∈ C'},
              (@Finset.filter (Fin n) (fun b => b ≠ B_mate a ∧ s(A_vert a, b) ∉ F_forb ∧
                (D.cycles c.1).Adj (A_vert a) b) (Classical.decPred _) B_set).card) + 1 + 2 * C_forb := by
          have hfb_a : ∑ c : {c // c ∈ C'},
              (B_set.filter fun b => s(A_vert a, b) ∈ F_forb ∧ (D.cycles c.1).Adj (A_vert a) b).card ≤ 2 * C_forb :=
            le_trans (Finset.single_le_sum (f := fun a' => ∑ c : {c // c ∈ C'},
              (B_set.filter fun b => s(A_vert a', b) ∈ F_forb ∧ (D.cycles c.1).Adj (A_vert a') b).card)
              (fun _ _ => Nat.zero_le _) (Finset.mem_univ a)) hfb_sum_all
          have hpt_sum : ∑ c : {c // c ∈ C'}, degInto (D.cycles c.1) z B_set ≤
              (∑ c : {c // c ∈ C'},
                (@Finset.filter (Fin n) (fun b => b ≠ B_mate a ∧ s(A_vert a, b) ∉ F_forb ∧
                  (D.cycles c.1).Adj (A_vert a) b) (Classical.decPred _) B_set).card) +
              (∑ c : {c // c ∈ C'}, if (D.cycles c.1).Adj (A_vert a) (B_mate a) then 1 else 0) +
              (∑ c : {c // c ∈ C'}, (B_set.filter fun b => s(A_vert a, b) ∈ F_forb ∧ (D.cycles c.1).Adj (A_vert a) b).card) := by
            calc ∑ c : {c // c ∈ C'}, degInto (D.cycles c.1) z B_set
                ≤ ∑ c : {c // c ∈ C'},
                    ((@Finset.filter (Fin n) (fun b => b ≠ B_mate a ∧ s(A_vert a, b) ∉ F_forb ∧
                      (D.cycles c.1).Adj (A_vert a) b) (Classical.decPred _) B_set).card +
                     (if (D.cycles c.1).Adj (A_vert a) (B_mate a) then 1 else 0) +
                     (B_set.filter fun b => s(A_vert a, b) ∈ F_forb ∧ (D.cycles c.1).Adj (A_vert a) b).card) :=
                  Finset.sum_le_sum fun c _ => hM_loss a c
              _ = _ := by simp only [Finset.sum_add_distrib]
          have hm := hmate_sum a
          omega
        exact_mod_cast hnat
      have hdegF_lo : 2 * (k' : ℝ) * f - C_deg * ε * (n : ℝ) ≤ (colorUnionDeg D.cycles C' z F : ℝ) :=
        by linarith [(abs_le.mp (hdeg_F z)).1]
      have hRz_lo : -((f_min / 16) * (k' : ℝ)) < Rz z σ := (abs_lt.mp (hR z)).1
      have hCdeg_err : (1 : ℝ) / 2 * C_deg * ε * (n : ℝ) ≤ (f / 16) * (k' : ℝ) := by
        have h1 : (1 : ℝ) / 2 * C_deg * ε * (n : ℝ) ≤ 6 * C_deg * ε * (k' : ℝ) := by
          have := mul_le_mul_of_nonneg_left hn_le_12k (by positivity : 0 ≤ (1 : ℝ) / 2 * C_deg * ε)
          linarith
        have h2 := mul_le_mul_of_nonneg_right (le_trans hε_deg (by linarith : f_min / 16 ≤ f / 16)) (le_of_lt hk'_pos)
        linarith
      have hconst_err : (8 : ℝ) + 2 * (C_forb : ℝ) ≤ (f / 16) * (k' : ℝ) := by
        have h1 : (1200 + 160 * (C_forb : ℝ)) / f_min ≤ (k' : ℝ) := by
          have : (0 : ℝ) < 16000 / f_min ^ 2 := by positivity
          linarith
        have h2 : 1200 + 160 * (C_forb : ℝ) ≤ f_min * (k' : ℝ) := by
          have := (div_le_iff₀ hf_min).mp h1; linarith
        have hfk : f_min * (k' : ℝ) ≤ f * (k' : ℝ) := mul_le_mul_of_nonneg_right hf_ge_fmin (le_of_lt hk'_pos)
        linarith
      have hfmin_k : (f_min / 16) * (k' : ℝ) ≤ (f / 16) * (k' : ℝ) :=
        mul_le_mul_of_nonneg_right (by linarith) (le_of_lt hk'_pos)
      linarith
  have hmono : μ.prob (fun σ =>
      let A_vert := splitA pairs σ
      let B_mate := splitB pairs σ
      let B_set : Finset (Fin n) := U_W ∪ Finset.univ.image B_mate
      ¬ ((∀ (X : Finset (Fin k')) (Y : Finset {c // c ∈ C'}),
            (1 + f) * (X.card : ℝ) * (Y.card : ℝ) - (f / 20) * (k' : ℝ) ^ 2 ≤
              ∑ a ∈ X, ∑ c ∈ Y,
                ((@Finset.filter (Fin n) (fun b => b ≠ B_mate a ∧ s(A_vert a, b) ∉ F_forb ∧
                  (D.cycles c.1).Adj (A_vert a) b) (Classical.decPred _) B_set).card : ℝ)) ∧
         (∀ a : Fin k',
            (1 + 3 * f / 4) * (k' : ℝ) ≤
              ∑ c : {c // c ∈ C'},
                ((@Finset.filter (Fin n) (fun b => b ≠ B_mate a ∧ s(A_vert a, b) ∉ F_forb ∧
                  (D.cycles c.1).Adj (A_vert a) b) (Classical.decPred _) B_set).card : ℝ)))) ≤
      μ.prob (fun σ => BadF σ ∨ BadR σ) :=
    μ.prob_mono fun σ hbad => by
      by_cases h1 : BadF σ
      · exact Or.inl h1
      · by_cases h2 : BadR σ
        · exact Or.inr h2
        · exact absurd (himp σ h1 h2) hbad
  have hor := μ.prob_or_le BadF BadR
  linarith

/-- **Part 3 of Lemma 4.1 (`Q3` column minima):**
Bounds the failure probability of the column-minimum event `< η_prob / 3` via McDiarmid's
inequality on `K_c` (`c_j = 4`) and the per-color `inducedEdgeCount` hypothesis. -/
private lemma prob_col_good {n s k' : ℕ}
    (f_min C_edge ε η_prob : ℝ) (C_forb : ℕ)
    (hf_min : 0 < f_min) (hCe : 0 < C_edge)
    (hε_pos : 0 < ε) (hη_pos : 0 < η_prob)
    (H : SimpleGraph (Fin n)) (D : HamiltonDecomp H s)
    (pairs : Fin k' → Fin n × Fin n)
    (C' : Finset (Fin s)) (U_W F : Finset (Fin n))
    (F_forb : Finset (Sym2 (Fin n)))
    (hk' : k' = s - 1) (hC'_card : C'.card = k')
    (hn_lo : 2 * s + 1 ≤ n) (hn_hi : n ≤ 6 * s)
    (hf_lo : f_min * (n : ℝ) ≤ (F.card : ℝ))
    (hforb : F_forb.card ≤ C_forb)
    (hp_ne : ∀ i, (pairs i).1 ≠ (pairs i).2)
    (hp_disj : ∀ i j, i ≠ j →
      (pairs i).1 ≠ (pairs j).1 ∧ (pairs i).1 ≠ (pairs j).2 ∧
      (pairs i).2 ≠ (pairs j).1 ∧ (pairs i).2 ≠ (pairs j).2)
    (hp_not_U : ∀ i, (pairs i).1 ∉ U_W ∧ (pairs i).2 ∉ U_W)
    (hsym : symmDiffCard U_W F ≤ 4)
    (hexcl : (Finset.univ \ (U_W ∪ Finset.univ.biUnion fun i => {(pairs i).1, (pairs i).2})).card ≤ 10)
    (hpair_c : ∀ j ∈ C',
      letI := Classical.decPred fun i : Fin k' => (D.cycles j).Adj (pairs i).1 (pairs i).2
      (Finset.univ.filter fun i : Fin k' => (D.cycles j).Adj (pairs i).1 (pairs i).2).card ≤ 2)
    (hedge_F : ∀ j ∈ C',
      |(inducedEdgeCount (D.cycles j) F : ℝ) -
        (n : ℝ) * ((F.card : ℝ) / (n : ℝ)) ^ 2| ≤ C_edge * ε * (n : ℝ))
    (hε_edge : 6 * C_edge * ε ≤ f_min / 16)
    (hk'_big1 : (600 + 8 * (C_forb : ℝ)) / f_min + 100 ≤ (k' : ℝ))
    (hk'_big3 : 12 * 1 / ((η_prob / 3) * ((f_min / 16) ^ 2 / 32) ^ 3) < (k' : ℝ)) :
    let f : ℝ := (F.card : ℝ) / (n : ℝ)
    let μ := bernoulliProd (fun _ : Fin k' => (1 : ℝ) / 2)
      (fun _ => by norm_num) (fun _ => by norm_num)
    μ.prob (fun σ =>
      let A_vert := splitA pairs σ
      let B_mate := splitB pairs σ
      let B_set : Finset (Fin n) := U_W ∪ Finset.univ.image B_mate
      ¬ (∀ c : {c // c ∈ C'},
          (1 + 3 * f / 4) * (k' : ℝ) ≤
            ∑ a : Fin k',
              ((@Finset.filter (Fin n) (fun b => b ≠ B_mate a ∧ s(A_vert a, b) ∉ F_forb ∧
                (D.cycles c.1).Adj (A_vert a) b) (Classical.decPred _) B_set).card : ℝ))) <
      η_prob / 3 := by
  classical
  intro f μ
  have hk'_ge100 : (100 : ℝ) ≤ (k' : ℝ) := by
    have : (0 : ℝ) < (600 + 8 * (C_forb : ℝ)) / f_min := by positivity
    linarith
  have hk'_pos : (0 : ℝ) < (k' : ℝ) := by linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    have : 0 < n := by omega
    exact_mod_cast this
  have hk'_nat : 100 ≤ k' := by exact_mod_cast hk'_ge100
  have hn_le_12k : (n : ℝ) ≤ 12 * (k' : ℝ) := by
    have h1 : n ≤ 12 * k' := by omega
    exact_mod_cast h1
  have hf_ge_fmin : f_min ≤ f := (le_div_iff₀ hn_pos).mpr hf_lo
  have hf_le1 : f ≤ 1 := by
    have hF_le : (F.card : ℝ) ≤ (n : ℝ) := by
      have := Finset.card_le_univ F; rw [Fintype.card_fin] at this; exact_mod_cast this
    exact (div_le_one hn_pos).mpr hF_le
  have hpb := pairs_basic_props pairs U_W hp_ne hp_disj hp_not_U
  let V_pairs : Finset (Fin n) := Finset.univ.biUnion fun i : Fin k' => {(pairs i).1, (pairs i).2}
  let S_excl : Finset (Fin n) := Finset.univ \ (U_W ∪ V_pairs)
  -- Relate `(1 - f) * n` to `2 * k'`:
  have h1mf_n : 2 * (k' : ℝ) - 14 ≤ (1 - f) * (n : ℝ) := by
    have hcard_u : U_W.card + 2 * k' ≤ n ∧ n ≤ U_W.card + 2 * k' + 10 := by
      have h1 : (U_W ∪ V_pairs).card = U_W.card + 2 * k' := by
        rw [Finset.card_union_of_disjoint hpb.2.1, hpb.1]
      have h2 := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (U_W ∪ V_pairs))
      rw [Finset.card_univ, Fintype.card_fin, h1] at h2
      change S_excl.card + (U_W.card + 2 * k') = n at h2
      have hSx : S_excl.card ≤ 10 := hexcl
      omega
    have hUF : F.card ≤ U_W.card + 4 := by
      have hsub : F ⊆ U_W ∪ (F \ U_W) := fun v hv => by
        by_cases h : v ∈ U_W
        · exact Finset.mem_union_left _ h
        · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hv, h⟩)
      have h1 := le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
      have h2 : (F \ U_W).card ≤ symmDiffCard U_W F := Finset.card_le_card Finset.subset_union_right
      omega
    have hnat : 2 * k' ≤ (n - F.card) + 14 := by omega
    have hF_le_n : F.card ≤ n := by have := Finset.card_le_univ F; rwa [Fintype.card_fin] at this
    have hr : 2 * (k' : ℝ) ≤ ((n : ℝ) - (F.card : ℝ)) + 14 := by
      have : (2 * k' : ℝ) ≤ ((n - F.card : ℕ) : ℝ) + 14 := by exact_mod_cast hnat
      rwa [Nat.cast_sub hF_le_n] at this
    have hfn : f * (n : ℝ) = (F.card : ℝ) := div_mul_cancel₀ _ (ne_of_gt hn_pos)
    linarith
  -- For each color `c : {c // c ∈ C'}`, define `Kc c σ` and prove `Kc c` = sum over `edgeFinset` of `edgeHit`:
  let Kc (c : {c // c ∈ C'}) (σ : Fin k' → Bool) : ℝ :=
    let A_vert := splitA pairs σ
    let B_mate := splitB pairs σ
    let B_set : Finset (Fin n) := U_W ∪ Finset.univ.image B_mate
    ∑ a : Fin k',
      ((@Finset.filter (Fin n) (fun b => b ≠ B_mate a ∧ s(A_vert a, b) ∉ F_forb ∧
        (D.cycles c.1).Adj (A_vert a) b) (Classical.decPred _) B_set).card : ℝ)
  let edgeHit (e : Sym2 (Fin n)) (σ : Fin k' → Bool) : ℝ :=
    if e ∉ F_forb ∧ ∃ a : Fin k', ∃ b ∈ (U_W ∪ Finset.univ.image (splitB pairs σ)),
        b ≠ splitB pairs σ a ∧ e = s(splitA pairs σ a, b)
    then 1 else 0
  have hKc_eq_sum : ∀ (c : {c // c ∈ C'}) (σ : Fin k' → Bool),
      Kc c σ = ∑ e ∈ (D.cycles c.1).edgeFinset, edgeHit e σ := by
    intro c σ
    let A_vert := splitA pairs σ
    let B_mate := splitB pairs σ
    let B_set : Finset (Fin n) := U_W ∪ Finset.univ.image B_mate
    have hA_inj := (hpb.2.2 σ).1
    have hAB_disj := (hpb.2.2 σ).2.2.2.2
    have hAU_disj : Disjoint (Finset.univ.image A_vert) U_W := by
      rw [Finset.disjoint_left]; intro v hA hU
      have hVp_eq : Finset.univ.image A_vert ∪ Finset.univ.image B_mate = V_pairs := (hpb.2.2 σ).2.2.2.1
      have hvP : v ∈ V_pairs := by rw [← hVp_eq]; exact Finset.mem_union_left _ hA
      exact Finset.disjoint_left.mp hpb.2.1 hU hvP
    have hABset_disj : Disjoint (Finset.univ.image A_vert) B_set :=
      Finset.disjoint_union_right.mpr ⟨hAU_disj, hAB_disj⟩
    -- Bijection between pairs `(a, b)` counted by `Kc c σ` and edges `e ∈ (D.cycles c.1).edgeFinset` with `edgeHit e σ = 1`:
    let P_set := (Finset.univ : Finset (Fin k')).biUnion fun a =>
      (B_set.filter fun b => b ≠ B_mate a ∧ s(A_vert a, b) ∉ F_forb ∧ (D.cycles c.1).Adj (A_vert a) b).image
        fun b => (a, b)
    let E_hit := (D.cycles c.1).edgeFinset.filter fun e =>
      e ∉ F_forb ∧ ∃ a : Fin k', ∃ b ∈ B_set, b ≠ B_mate a ∧ e = s(A_vert a, b)
    have hP_card : (P_set.card : ℝ) = Kc c σ := by
      rw [Finset.card_biUnion]
      · dsimp only [Kc]; rw [Nat.cast_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.card_image_of_injective _ fun _ _ h => by cases h; rfl]
        congr 2; ext b; simp [B_set, A_vert, B_mate]
      · intro a₁ _ a₂ _ hne; change Disjoint _ _; rw [Finset.disjoint_left]
        intro p h1 h2
        rcases Finset.mem_image.mp h1 with ⟨_, _, rfl⟩
        rcases Finset.mem_image.mp h2 with ⟨_, _, heq⟩
        exact hne (congrArg Prod.fst heq).symm
    have hE_card : (E_hit.card : ℝ) = ∑ e ∈ (D.cycles c.1).edgeFinset, edgeHit e σ := by
      rw [Finset.card_filter, Nat.cast_sum]
      exact Finset.sum_congr rfl fun e _ => by simp [edgeHit, B_set, A_vert, B_mate]
    have hbij : P_set.card = E_hit.card := by
      refine Finset.card_bij (fun p _ => s(A_vert p.1, p.2)) ?_ ?_ ?_
      · rintro ⟨a, b⟩ hp
        rcases Finset.mem_biUnion.mp hp with ⟨a', _, hpi⟩
        rcases Finset.mem_image.mp hpi with ⟨b', hb', heq⟩
        cases heq
        rcases Finset.mem_filter.mp hb' with ⟨hbB, hne, hnf, hadj⟩
        exact Finset.mem_filter.mpr ⟨SimpleGraph.mem_edgeFinset.mpr hadj, hnf, a, b, hbB, hne, rfl⟩
      · rintro ⟨a₁, b₁⟩ h1 ⟨a₂, b₂⟩ h2 heq
        rcases Finset.mem_biUnion.mp h1 with ⟨_, _, h1i⟩
        rcases Finset.mem_image.mp h1i with ⟨_, hb1, heq1⟩; cases heq1
        rcases Finset.mem_biUnion.mp h2 with ⟨_, _, h2i⟩
        rcases Finset.mem_image.mp h2i with ⟨_, hb2, heq2⟩; cases heq2
        have hb1B := (Finset.mem_filter.mp hb1).1
        have hb2B := (Finset.mem_filter.mp hb2).1
        rcases Sym2.eq_iff.mp heq with ⟨ha, hb⟩ | ⟨h12, _⟩
        · exact Prod.ext (hA_inj ha) hb
        · exfalso
          exact Finset.disjoint_left.mp hABset_disj (Finset.mem_image.mpr ⟨a₁, Finset.mem_univ _, rfl⟩)
            (h12.symm ▸ hb2B)
      · intro e he
        rcases Finset.mem_filter.mp he with ⟨heG, hnf, a, b, hbB, hne, rfl⟩
        refine ⟨(a, b), Finset.mem_biUnion.mpr ⟨a, Finset.mem_univ _, Finset.mem_image.mpr ⟨b,
          Finset.mem_filter.mpr ⟨hbB, hne, hnf, SimpleGraph.mem_edgeFinset.mp heG⟩, rfl⟩⟩, rfl⟩
    rw [← hP_card, ← hE_card, hbij]
  -- Bounded differences `≤ 4` for `Kc c`:
  have hKc_diff : ∀ (c : {c // c ∈ C'}) (σ : Fin k' → Bool) (j : Fin k'),
      |Kc c (Function.update σ j true) - Kc c (Function.update σ j false)| ≤ 4 := by
    intro c σ j
    rw [hKc_eq_sum c _, hKc_eq_sum c _, ← Finset.sum_sub_distrib]
    let Inc := (D.cycles c.1).edgeFinset.filter fun e => (pairs j).1 ∈ e ∨ (pairs j).2 ∈ e
    have hzero : ∀ e ∈ (D.cycles c.1).edgeFinset, e ∉ Inc →
        edgeHit e (Function.update σ j true) - edgeHit e (Function.update σ j false) = 0 := by
      intro e he hni
      have hnotj : (pairs j).1 ∉ e ∧ (pairs j).2 ∉ e := by
        have := mt (fun h => Finset.mem_filter.mpr ⟨he, h⟩) hni
        push Not at this; exact this
      have hiff : (∃ a : Fin k', ∃ b ∈ (U_W ∪ Finset.univ.image (splitB pairs (Function.update σ j true))),
          b ≠ splitB pairs (Function.update σ j true) a ∧ e = s(splitA pairs (Function.update σ j true) a, b)) ↔
          (∃ a : Fin k', ∃ b ∈ (U_W ∪ Finset.univ.image (splitB pairs (Function.update σ j false))),
          b ≠ splitB pairs (Function.update σ j false) a ∧ e = s(splitA pairs (Function.update σ j false) a, b)) := by
        have hdir : ∀ (b1 b2 : Bool),
            (∃ a : Fin k', ∃ b ∈ (U_W ∪ Finset.univ.image (splitB pairs (Function.update σ j b1))),
              b ≠ splitB pairs (Function.update σ j b1) a ∧ e = s(splitA pairs (Function.update σ j b1) a, b)) →
            (∃ a : Fin k', ∃ b ∈ (U_W ∪ Finset.univ.image (splitB pairs (Function.update σ j b2))),
              b ≠ splitB pairs (Function.update σ j b2) a ∧ e = s(splitA pairs (Function.update σ j b2) a, b)) := by
          intro b1 b2 ⟨a, b, hbB, hne, heq⟩
          have haj : a ≠ j := by
            intro rfl
            have hmem : splitA pairs (Function.update σ a b1) a ∈ e := by rw [heq]; exact Sym2.mem_mk_left _ _
            unfold splitA at hmem; split_ifs at hmem
            · exact hnotj.1 hmem
            · exact hnotj.2 hmem
          have hAeq : splitA pairs (Function.update σ j b1) a = splitA pairs (Function.update σ j b2) a := by
            simp [splitA, Function.update, haj]
          have hBeq : splitB pairs (Function.update σ j b1) a = splitB pairs (Function.update σ j b2) a := by
            simp [splitB, Function.update, haj]
          have hbB2 : b ∈ U_W ∪ Finset.univ.image (splitB pairs (Function.update σ j b2)) := by
            rcases Finset.mem_union.mp hbB with hU | hB
            · exact Finset.mem_union_left _ hU
            · rcases Finset.mem_image.mp hB with ⟨r, _, rfl⟩
              have hrj : r ≠ j := by
                intro rfl
                have hmem : splitB pairs (Function.update σ r b1) r ∈ e := by rw [heq]; exact Sym2.mem_mk_right _ _
                unfold splitB at hmem; split_ifs at hmem
                · exact hnotj.2 hmem
                · exact hnotj.1 hmem
              exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨r, Finset.mem_univ _, by
                simp [splitB, Function.update, hrj]⟩)
          exact ⟨a, b, hbB2, by rwa [← hBeq], by rwa [← hAeq]⟩
        exact ⟨hdir true false, hdir false true⟩
      have heq_hit : edgeHit e (Function.update σ j true) = edgeHit e (Function.update σ j false) := by
        simp only [edgeHit, hiff]
      linarith
    have hInc_le4 : Inc.card ≤ 4 := by
      have hdeg_e : ∀ u : Fin n, ((D.cycles c.1).edgeFinset.filter fun e => u ∈ e).card ≤ 2 := by
        intro u
        have h := cycle_inc_edges_le2 (D.isCycle c.1) u
        have hconv : ((D.cycles c.1).edgeFinset.filter fun e => u ∈ e).card =
            ((@Finset.filter (Sym2 (Fin n)) (fun e => e ∈ (D.cycles c.1).edgeSet) (Classical.decPred _) Finset.univ).filter
              fun e => u ∈ e).card := by congr 1; ext e; simp [SimpleGraph.mem_edgeFinset]
        omega
      have hsub : Inc ⊆ ((D.cycles c.1).edgeFinset.filter fun e => (pairs j).1 ∈ e) ∪
          ((D.cycles c.1).edgeFinset.filter fun e => (pairs j).2 ∈ e) := by
        intro e he; rcases Finset.mem_filter.mp he with ⟨heG, h1 | h2⟩
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨heG, h1⟩)
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨heG, h2⟩)
      have := le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
      have := hdeg_e (pairs j).1; have := hdeg_e (pairs j).2; omega
    have hsum_red : ∑ e ∈ (D.cycles c.1).edgeFinset,
        (edgeHit e (Function.update σ j true) - edgeHit e (Function.update σ j false)) =
        ∑ e ∈ Inc, (edgeHit e (Function.update σ j true) - edgeHit e (Function.update σ j false)) := by
      symm; exact Finset.sum_subset (Finset.filter_subset _ _) hzero
    rw [hsum_red]
    calc |∑ e ∈ Inc, (edgeHit e (Function.update σ j true) - edgeHit e (Function.update σ j false))|
        ≤ ∑ e ∈ Inc, |edgeHit e (Function.update σ j true) - edgeHit e (Function.update σ j false)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _e ∈ Inc, (1 : ℝ) := Finset.sum_le_sum fun e _ => by
          dsimp only [edgeHit]; split_ifs <;> norm_num
      _ = (Inc.card : ℝ) := by simp
      _ ≤ 4 := by exact_mod_cast hInc_le4
  -- Lower bound on `μ.expect (Kc c)`:
  have hEKc_lb : ∀ c : {c // c ∈ C'},
      (1 + 7 * f / 8) * (k' : ℝ) ≤ μ.expect (Kc c) := by
    intro c
    have hrew : μ.expect (Kc c) = ∑ e ∈ (D.cycles c.1).edgeFinset, μ.expect (edgeHit e) := by
      rw [show Kc c = fun σ => ∑ e ∈ (D.cycles c.1).edgeFinset, edgeHit e σ from funext (hKc_eq_sum c)]
      exact μ.expect_sum _ _
    rw [hrew]
    let E_good := (D.cycles c.1).edgeFinset.filter fun e =>
      e ∉ F_forb ∧ (¬ ∀ v ∈ e, v ∈ U_W) ∧ (∀ i : Fin k', e ≠ s((pairs i).1, (pairs i).2)) ∧
      (∀ v ∈ e, v ∉ S_excl)
    have hEgood_exp : ∀ e ∈ E_good, μ.expect (edgeHit e) = (1 : ℝ) / 2 := by
      intro e he
      rcases Finset.mem_filter.mp he with ⟨heG, hnf, hnotU, hnotPair, hnotExcl⟩
      induction e using Sym2.ind with
      | _ u v =>
        have huv : u ≠ v := (D.cycles c.1).ne_of_adj (SimpleGraph.mem_edgeFinset.mp heG)
        have hu_mem : u ∈ U_W ∨ u ∈ V_pairs := by
          have := hnotExcl u (Sym2.mem_mk_left u v)
          simp only [S_excl, Finset.mem_sdiff, Finset.mem_univ, true_and, not_not, Finset.mem_union] at this
          exact this
        have hv_mem : v ∈ U_W ∨ v ∈ V_pairs := by
          have := hnotExcl v (Sym2.mem_mk_right u v)
          simp only [S_excl, Finset.mem_sdiff, Finset.mem_univ, true_and, not_not, Finset.mem_union] at this
          exact this
        have hnotBothU : ¬ (u ∈ U_W ∧ v ∈ U_W) := fun ⟨hu, hv⟩ => hnotU fun w hw => by
          rcases Sym2.mem_iff.mp hw with rfl | rfl <;> assumption
        -- Helper: characterize membership in `A_vert` / `B_mate` for a vertex of pair `i`:
        have hmem_pair : ∀ (x : Fin n) (i : Fin k'), x ∈ ({(pairs i).1, (pairs i).2} : Finset (Fin n)) →
            ∃ b_A : Bool,
              (∀ σ, (∃ a, splitA pairs σ a = x) ↔ σ i = b_A) ∧
              (∀ σ, (∃ a, splitB pairs σ a = x) ↔ σ i = !b_A) ∧
              (∀ σ a, splitA pairs σ a = x → a = i) ∧
              (∀ σ a, splitB pairs σ a = x → a = i) := by
          intro x i hx
          have hpair_uniq : ∀ (σ : Fin k' → Bool) (a : Fin k'),
              splitA pairs σ a = x → a = i := by
            intro σ a ha; by_contra hne
            have hd := hp_disj a i hne
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            unfold splitA at ha; split_ifs at ha <;> rcases hx with rfl | rfl
            · exact hd.1 ha
            · exact hd.2.1 ha
            · exact hd.2.2.1 ha
            · exact hd.2.2.2 ha
          have hpair_uniqB : ∀ (σ : Fin k' → Bool) (a : Fin k'),
              splitB pairs σ a = x → a = i := by
            intro σ a ha; by_contra hne
            have hd := hp_disj a i hne
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            unfold splitB at ha; split_ifs at ha <;> rcases hx with rfl | rfl
            · exact hd.2.2.1 ha
            · exact hd.2.2.2 ha
            · exact hd.1 ha
            · exact hd.2.1 ha
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl
          · refine ⟨true, fun σ => ⟨?_, ?_⟩, fun σ => ⟨?_, ?_⟩, hpair_uniq, hpair_uniqB⟩
            · rintro ⟨a, ha⟩; have := hpair_uniq σ a ha; subst this
              unfold splitA at ha; cases hσ : σ a <;> simp [hσ] at ha ⊢
              exact absurd ha.symm (hp_ne a)
            · intro hσ; exact ⟨i, by simp [splitA, hσ]⟩
            · rintro ⟨a, ha⟩; have := hpair_uniqB σ a ha; subst this
              unfold splitB at ha; cases hσ : σ a <;> simp [hσ] at ha ⊢
              exact absurd ha.symm (hp_ne a)
            · intro hσ; exact ⟨i, by simp [splitB, hσ]⟩
          · refine ⟨false, fun σ => ⟨?_, ?_⟩, fun σ => ⟨?_, ?_⟩, hpair_uniq, hpair_uniqB⟩
            · rintro ⟨a, ha⟩; have := hpair_uniq σ a ha; subst this
              unfold splitA at ha; cases hσ : σ a <;> simp [hσ] at ha ⊢
              exact absurd ha (hp_ne a)
            · intro hσ; exact ⟨i, by simp [splitA, hσ]⟩
            · rintro ⟨a, ha⟩; have := hpair_uniqB σ a ha; subst this
              unfold splitB at ha; cases hσ : σ a <;> simp [hσ] at ha ⊢
              exact absurd ha (hp_ne a)
            · intro hσ; exact ⟨i, by simp [splitB, hσ]⟩
        rcases hu_mem with huU | huP <;> rcases hv_mem with hvU | hvP
        · exact absurd ⟨huU, hvU⟩ hnotBothU
        · -- `u ∈ U_W`, `v ∈ V_pairs` (pair `j`):
          rcases Finset.mem_biUnion.mp hvP with ⟨j, _, hvj⟩
          obtain ⟨b_v, hAv, _, _, _⟩ := hmem_pair v j hvj
          have hpt : ∀ σ, edgeHit s(u, v) σ = if σ j = b_v then (1 : ℝ) else 0 := by
            intro σ
            dsimp only [edgeHit]
            have hiff : (s(u, v) ∉ F_forb ∧ ∃ a : Fin k', ∃ b ∈ (U_W ∪ Finset.univ.image (splitB pairs σ)),
                b ≠ splitB pairs σ a ∧ s(u, v) = s(splitA pairs σ a, b)) ↔ σ j = b_v := by
              constructor
              · rintro ⟨_, a, b, _, _, heq⟩
                rcases Sym2.eq_iff.mp heq with ⟨ha, _⟩ | ⟨_, ha⟩
                · exfalso
                  have hVp_eq : Finset.univ.image (splitA pairs σ) ∪ Finset.univ.image (splitB pairs σ) = V_pairs :=
                    (hpb.2.2 σ).2.2.2.1
                  have huP : u ∈ V_pairs := by
                    rw [← hVp_eq]
                    exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨a, Finset.mem_univ _, ha.symm⟩)
                  exact Finset.disjoint_left.mp hpb.2.1 huU huP
                · exact (hAv σ).mp ⟨a, ha.symm⟩
              · intro hσ
                rcases (hAv σ).mpr hσ with ⟨a, ha⟩
                refine ⟨hnf, a, u, Finset.mem_union_left _ huU, fun heq => ?_, by rw [ha, Sym2.eq_swap]⟩
                have hVp_eq : Finset.univ.image (splitA pairs σ) ∪ Finset.univ.image (splitB pairs σ) = V_pairs :=
                  (hpb.2.2 σ).2.2.2.1
                have huP : u ∈ V_pairs := by
                  rw [← hVp_eq]
                  exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨a, Finset.mem_univ _, heq.symm⟩)
                exact Finset.disjoint_left.mp hpb.2.1 huU huP
            simp only [hiff]
          rw [show edgeHit s(u, v) = fun σ => if σ j = b_v then (1 : ℝ) else 0 from funext hpt]
          exact fair_expect_single j b_v
        · -- `u ∈ V_pairs` (pair `i`), `v ∈ U_W`:
          rcases Finset.mem_biUnion.mp huP with ⟨i, _, hui⟩
          obtain ⟨b_u, hAu, _, _, _⟩ := hmem_pair u i hui
          have hpt : ∀ σ, edgeHit s(u, v) σ = if σ i = b_u then (1 : ℝ) else 0 := by
            intro σ
            dsimp only [edgeHit]
            have hiff : (s(u, v) ∉ F_forb ∧ ∃ a : Fin k', ∃ b ∈ (U_W ∪ Finset.univ.image (splitB pairs σ)),
                b ≠ splitB pairs σ a ∧ s(u, v) = s(splitA pairs σ a, b)) ↔ σ i = b_u := by
              constructor
              · rintro ⟨_, a, b, _, _, heq⟩
                rcases Sym2.eq_iff.mp heq with ⟨ha, _⟩ | ⟨_, ha⟩
                · exact (hAu σ).mp ⟨a, ha.symm⟩
                · exfalso
                  have hVp_eq : Finset.univ.image (splitA pairs σ) ∪ Finset.univ.image (splitB pairs σ) = V_pairs :=
                    (hpb.2.2 σ).2.2.2.1
                  have hvP : v ∈ V_pairs := by
                    rw [← hVp_eq]
                    exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨a, Finset.mem_univ _, ha.symm⟩)
                  exact Finset.disjoint_left.mp hpb.2.1 hvU hvP
              · intro hσ
                rcases (hAu σ).mpr hσ with ⟨a, ha⟩
                refine ⟨hnf, a, v, Finset.mem_union_left _ hvU, fun heq => ?_, by rw [ha]⟩
                have hVp_eq : Finset.univ.image (splitA pairs σ) ∪ Finset.univ.image (splitB pairs σ) = V_pairs :=
                  (hpb.2.2 σ).2.2.2.1
                have hvP : v ∈ V_pairs := by
                  rw [← hVp_eq]
                  exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨a, Finset.mem_univ _, heq.symm⟩)
                exact Finset.disjoint_left.mp hpb.2.1 hvU hvP
            simp only [hiff]
          rw [show edgeHit s(u, v) = fun σ => if σ i = b_u then (1 : ℝ) else 0 from funext hpt]
          exact fair_expect_single i b_u
        · -- `u ∈ pair i`, `v ∈ pair j` with `i ≠ j`:
          rcases Finset.mem_biUnion.mp huP with ⟨i, _, hui⟩
          rcases Finset.mem_biUnion.mp hvP with ⟨j, _, hvj⟩
          have hij : i ≠ j := by
            intro rfl
            simp only [Finset.mem_insert, Finset.mem_singleton] at hui hvj
            rcases hui with rfl | rfl <;> rcases hvj with rfl | rfl
            · exact huv rfl
            · exact hnotPair i rfl
            · exact hnotPair i Sym2.eq_swap
            · exact huv rfl
          obtain ⟨b_u, hAu, hBu, hAu_u, hBu_u⟩ := hmem_pair u i hui
          obtain ⟨b_v, hAv, hBv, hAv_u, hBv_u⟩ := hmem_pair v j hvj
          have hpt : ∀ σ, edgeHit s(u, v) σ =
              (if σ i = b_u ∧ σ j = !b_v then (1 : ℝ) else 0) +
              (if σ i = !b_u ∧ σ j = b_v then (1 : ℝ) else 0) := by
            intro σ
            dsimp only [edgeHit]
            have hiff : (s(u, v) ∉ F_forb ∧ ∃ a : Fin k', ∃ b ∈ (U_W ∪ Finset.univ.image (splitB pairs σ)),
                b ≠ splitB pairs σ a ∧ s(u, v) = s(splitA pairs σ a, b)) ↔
                ((σ i = b_u ∧ σ j = !b_v) ∨ (σ i = !b_u ∧ σ j = b_v)) := by
              constructor
              · rintro ⟨_, a, b, hbB, _, heq⟩
                rcases Sym2.eq_iff.mp heq with ⟨ha, rfl⟩ | ⟨rfl, ha⟩
                · left
                  refine ⟨(hAu σ).mp ⟨a, ha.symm⟩, (hBv σ).mp ?_⟩
                  rcases Finset.mem_union.mp hbB with hU | hB
                  · exact absurd hvP (Finset.disjoint_left.mp hpb.2.1 hU)
                  · rcases Finset.mem_image.mp hB with ⟨r, _, hr⟩; exact ⟨r, hr⟩
                · right
                  refine ⟨(hBu σ).mp ?_, (hAv σ).mp ⟨a, ha.symm⟩⟩
                  rcases Finset.mem_union.mp hbB with hU | hB
                  · exact absurd huP (Finset.disjoint_left.mp hpb.2.1 hU)
                  · rcases Finset.mem_image.mp hB with ⟨r, _, hr⟩; exact ⟨r, hr⟩
              · rintro (⟨hi, hj⟩ | ⟨hi, hj⟩)
                · rcases (hAu σ).mpr hi with ⟨a, ha⟩
                  rcases (hBv σ).mpr hj with ⟨r, hr⟩
                  have hai : a = i := hAu_u σ a ha
                  have hrj : r = j := hBv_u σ r hr
                  refine ⟨hnf, a, v, Finset.mem_union_right _ (Finset.mem_image.mpr ⟨r, Finset.mem_univ _, hr⟩),
                    fun h => hij (hai.symm.trans (((hpb.2.2 σ).2.1 (hr.trans h)).symm.trans hrj)), by rw [ha]⟩
                · rcases (hAv σ).mpr hj with ⟨a, ha⟩
                  rcases (hBu σ).mpr hi with ⟨r, hr⟩
                  have haj : a = j := hAv_u σ a ha
                  have hri : r = i := hBu_u σ r hr
                  refine ⟨hnf, a, u, Finset.mem_union_right _ (Finset.mem_image.mpr ⟨r, Finset.mem_univ _, hr⟩),
                    fun h => hij (hri.symm.trans (((hpb.2.2 σ).2.1 (hr.trans h)).trans haj)),
                    by rw [ha, Sym2.eq_swap]⟩
            simp only [hiff]
            by_cases h1 : σ i = b_u ∧ σ j = !b_v
            · have h2 : ¬ (σ i = !b_u ∧ σ j = b_v) := by
                rintro ⟨hc, _⟩; rw [h1.1] at hc; cases b_u <;> simp at hc
              simp [h1]
            · by_cases h2 : σ i = !b_u ∧ σ j = b_v
              · simp [h2]
              · simp [h1, h2]
          rw [show edgeHit s(u, v) = fun σ =>
              (if σ i = b_u ∧ σ j = !b_v then (1 : ℝ) else 0) +
              (if σ i = !b_u ∧ σ j = b_v then (1 : ℝ) else 0) from funext hpt]
          rw [μ.expect_add, fair_expect_pair hij b_u (!b_v), fair_expect_pair hij (!b_u) b_v]
          norm_num
    -- Count `E_good.card ≥ n - inducedEdgeCount (D.cycles c.1) F - C_forb - 30`:
    have hEgood_card : n ≤ E_good.card + inducedEdgeCount (D.cycles c.1) F + C_forb + 30 := by
      have htot : (D.cycles c.1).edgeFinset.card = n := by
        have h1 := hamiltonCycleGraph_edgeFinset_card (D.isCycle c.1)
        have h2 : (D.cycles c.1).edgeFinset.card =
            (@Finset.filter (Sym2 (Fin n)) (fun e => e ∈ (D.cycles c.1).edgeSet) (Classical.decPred _) Finset.univ).card := by
          congr 1; ext e; simp [SimpleGraph.mem_edgeFinset]
        omega
      let Bad1 := (D.cycles c.1).edgeFinset.filter fun e => e ∈ F_forb
      let Bad2 := (D.cycles c.1).edgeFinset.filter fun e => ∀ v ∈ e, v ∈ U_W
      let Bad3 := (D.cycles c.1).edgeFinset.filter fun e => ∃ i : Fin k', e = s((pairs i).1, (pairs i).2)
      let Bad4 := (D.cycles c.1).edgeFinset.filter fun e => ∃ v ∈ e, v ∈ S_excl
      have hsub : (D.cycles c.1).edgeFinset ⊆ E_good ∪ Bad1 ∪ Bad2 ∪ Bad3 ∪ Bad4 := by
        intro e he
        by_cases h1 : e ∈ F_forb
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨he, h1⟩))))
        · by_cases h2 : ∀ v ∈ e, v ∈ U_W
          · exact Finset.mem_union_left _ (Finset.mem_union_left _
              (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨he, h2⟩)))
          · by_cases h3 : ∃ i : Fin k', e = s((pairs i).1, (pairs i).2)
            · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨he, h3⟩))
            · by_cases h4 : ∃ v ∈ e, v ∈ S_excl
              · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨he, h4⟩)
              · push Not at h3 h4
                exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
                  (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨he, h1, h2, h3, h4⟩))))
      have hB1 : Bad1.card ≤ C_forb := le_trans (Finset.card_le_card (fun _ h => (Finset.mem_filter.mp h).2)) hforb
      have hB2 : Bad2.card ≤ inducedEdgeCount (D.cycles c.1) F + 8 := by
        let IndF := (D.cycles c.1).edgeFinset.filter fun e => ∀ v ∈ e, v ∈ F
        have hIndF_eq : IndF.card = inducedEdgeCount (D.cycles c.1) F := by
          unfold inducedEdgeCount; congr 1; ext e; simp [IndF, SimpleGraph.mem_edgeFinset]
        let DiffE := (D.cycles c.1).edgeFinset.filter fun e => ∃ v ∈ e, v ∈ U_W \ F
        have hsub2 : Bad2 ⊆ IndF ∪ DiffE := by
          intro e he; rcases Finset.mem_filter.mp he with ⟨heG, hU⟩
          by_cases hF : ∀ v ∈ e, v ∈ F
          · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨heG, hF⟩)
          · push Not at hF; rcases hF with ⟨v, hv, hnv⟩
            exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨heG, v, hv, Finset.mem_sdiff.mpr ⟨hU v hv, hnv⟩⟩)
        have hDiffE : DiffE.card ≤ 8 := by
          have hsubD : DiffE ⊆ (U_W \ F).biUnion fun u => (D.cycles c.1).edgeFinset.filter fun e => u ∈ e := by
            intro e he; rcases Finset.mem_filter.mp he with ⟨heG, u, hu, huD⟩
            exact Finset.mem_biUnion.mpr ⟨u, huD, Finset.mem_filter.mpr ⟨heG, hu⟩⟩
          have hdeg_e : ∀ u : Fin n, ((D.cycles c.1).edgeFinset.filter fun e => u ∈ e).card ≤ 2 := by
            intro u
            have h := cycle_inc_edges_le2 (D.isCycle c.1) u
            have hconv : ((D.cycles c.1).edgeFinset.filter fun e => u ∈ e).card =
                ((@Finset.filter (Sym2 (Fin n)) (fun e => e ∈ (D.cycles c.1).edgeSet) (Classical.decPred _) Finset.univ).filter
                  fun e => u ∈ e).card := by congr 1; ext e; simp [SimpleGraph.mem_edgeFinset]
            omega
          calc DiffE.card ≤ _ := Finset.card_le_card hsubD
            _ ≤ ∑ u ∈ U_W \ F, ((D.cycles c.1).edgeFinset.filter fun e => u ∈ e).card := Finset.card_biUnion_le
            _ ≤ ∑ _u ∈ U_W \ F, 2 := Finset.sum_le_sum fun u _ => hdeg_e u
            _ = 2 * (U_W \ F).card := by simp [mul_comm]
            _ ≤ 2 * symmDiffCard U_W F := Nat.mul_le_mul_left 2 (Finset.card_le_card Finset.subset_union_left)
            _ ≤ 8 := by omega
        have := le_trans (Finset.card_le_card hsub2) (Finset.card_union_le _ _); omega
      have hB3 : Bad3.card ≤ 2 := by
        have hsub3 : Bad3 ⊆ (Finset.univ.filter fun i : Fin k' => (D.cycles c.1).Adj (pairs i).1 (pairs i).2).image
            fun i => s((pairs i).1, (pairs i).2) := by
          intro e he; rcases Finset.mem_filter.mp he with ⟨heG, i, rfl⟩
          exact Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, SimpleGraph.mem_edgeFinset.mp heG⟩, rfl⟩
        have hpc := hpair_c c.1 c.2
        have hconv : (Finset.univ.filter fun i : Fin k' => (D.cycles c.1).Adj (pairs i).1 (pairs i).2).card ≤ 2 := by
          convert hpc
        exact le_trans (Finset.card_le_card hsub3) (le_trans Finset.card_image_le hconv)
      have hB4 : Bad4.card ≤ 20 := by
        have hsubD : Bad4 ⊆ S_excl.biUnion fun u => (D.cycles c.1).edgeFinset.filter fun e => u ∈ e := by
          intro e he; rcases Finset.mem_filter.mp he with ⟨heG, u, hu, huS⟩
          exact Finset.mem_biUnion.mpr ⟨u, huS, Finset.mem_filter.mpr ⟨heG, hu⟩⟩
        have hdeg_e : ∀ u : Fin n, ((D.cycles c.1).edgeFinset.filter fun e => u ∈ e).card ≤ 2 := by
          intro u
          have h := cycle_inc_edges_le2 (D.isCycle c.1) u
          have hconv : ((D.cycles c.1).edgeFinset.filter fun e => u ∈ e).card =
              ((@Finset.filter (Sym2 (Fin n)) (fun e => e ∈ (D.cycles c.1).edgeSet) (Classical.decPred _) Finset.univ).filter
                fun e => u ∈ e).card := by congr 1; ext e; simp [SimpleGraph.mem_edgeFinset]
          omega
        calc Bad4.card ≤ _ := Finset.card_le_card hsubD
          _ ≤ ∑ u ∈ S_excl, ((D.cycles c.1).edgeFinset.filter fun e => u ∈ e).card := Finset.card_biUnion_le
          _ ≤ ∑ _u ∈ S_excl, 2 := Finset.sum_le_sum fun u _ => hdeg_e u
          _ = 2 * S_excl.card := by simp [mul_comm]
          _ ≤ 20 := by have hSx : S_excl.card ≤ 10 := hexcl; omega
      have hu1 := Finset.card_union_le (E_good ∪ Bad1 ∪ Bad2 ∪ Bad3) Bad4
      have hu2 := Finset.card_union_le (E_good ∪ Bad1 ∪ Bad2) Bad3
      have hu3 := Finset.card_union_le (E_good ∪ Bad1) Bad2
      have hu4 := Finset.card_union_le E_good Bad1
      have hle := Finset.card_le_card hsub
      omega
    have hnn : ∀ e ∈ (D.cycles c.1).edgeFinset, 0 ≤ μ.expect (edgeHit e) := fun e _ => by
      unfold FinProb.expect
      exact Finset.sum_nonneg fun σ _ => mul_nonneg (μ.nonneg σ) (by dsimp only [edgeHit]; split_ifs <;> norm_num)
    have hsum_lb : (1 : ℝ) / 2 * (E_good.card : ℝ) ≤ ∑ e ∈ (D.cycles c.1).edgeFinset, μ.expect (edgeHit e) := by
      calc (1 : ℝ) / 2 * (E_good.card : ℝ) = ∑ _e ∈ E_good, ((1 : ℝ) / 2) := by simp [mul_comm]
        _ = ∑ e ∈ E_good, μ.expect (edgeHit e) := Finset.sum_congr rfl fun e he => (hEgood_exp e he).symm
        _ ≤ ∑ e ∈ (D.cycles c.1).edgeFinset, μ.expect (edgeHit e) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun e he _ => hnn e he
    have hEgood_r : (n : ℝ) ≤ (E_good.card : ℝ) + (inducedEdgeCount (D.cycles c.1) F : ℝ) + (C_forb : ℝ) + 30 := by
      exact_mod_cast hEgood_card
    have hedge_ub : (inducedEdgeCount (D.cycles c.1) F : ℝ) ≤ (n : ℝ) * f ^ 2 + C_edge * ε * (n : ℝ) := by
      linarith [(abs_le.mp (hedge_F c.1 c.2)).2]
    have h1mf2 : (1 + f) * (2 * (k' : ℝ) - 14) ≤ (n : ℝ) - (n : ℝ) * f ^ 2 := by
      have hmul := mul_le_mul_of_nonneg_left h1mf_n (by positivity : 0 ≤ 1 + f)
      linarith [show (1 + f) * ((1 - f) * (n : ℝ)) = (n : ℝ) - (n : ℝ) * f ^ 2 by ring]
    have hCedge_err : (1 : ℝ) / 2 * C_edge * ε * (n : ℝ) ≤ (f / 16) * (k' : ℝ) := by
      have h1 : (1 : ℝ) / 2 * C_edge * ε * (n : ℝ) ≤ 6 * C_edge * ε * (k' : ℝ) := by
        have := mul_le_mul_of_nonneg_left hn_le_12k (by positivity : 0 ≤ (1 : ℝ) / 2 * C_edge * ε)
        linarith
      have h2 := mul_le_mul_of_nonneg_right (le_trans hε_edge (by linarith : f_min / 16 ≤ f / 16)) (le_of_lt hk'_pos)
      linarith
    have hconst_err : (29 : ℝ) + (1 : ℝ) / 2 * (C_forb : ℝ) ≤ (f / 16) * (k' : ℝ) := by
      have h1 : (600 + 8 * (C_forb : ℝ)) / f_min ≤ (k' : ℝ) := by linarith
      have h2 : 600 + 8 * (C_forb : ℝ) ≤ f_min * (k' : ℝ) := by
        have := (div_le_iff₀ hf_min).mp h1; linarith
      have hfk : f_min * (k' : ℝ) ≤ f * (k' : ℝ) := mul_le_mul_of_nonneg_right hf_ge_fmin (le_of_lt hk'_pos)
      linarith
    linarith
  -- Apply McDiarmid's inequality + union bound over `c : {c // c ∈ C'}` (`card = k'`):
  let BadC (σ : Fin k' → Bool) : Prop :=
    ∃ c : {c // c ∈ C'}, (f_min / 16) * (k' : ℝ) ≤ |Kc c σ - μ.expect (Kc c)|
  have hprobC : μ.prob BadC < η_prob / 3 := by
    have hu := μ.prob_exists_le_sum (Finset.univ : Finset {c // c ∈ C'})
      (fun c σ => (f_min / 16) * (k' : ℝ) ≤ |Kc c σ - μ.expect (Kc c)|)
    have hEq : BadC = (fun σ => ∃ c ∈ (Finset.univ : Finset {c // c ∈ C'}),
        (f_min / 16) * (k' : ℝ) ≤ |Kc c σ - μ.expect (Kc c)|) := by ext σ; simp [BadC]
    have hV : ∑ _j : Fin k', ((4 : ℝ) ^ 2) = 16 * (k' : ℝ) := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    have heach : ∀ c : {c // c ∈ C'},
        μ.prob (fun σ => (f_min / 16) * (k' : ℝ) ≤ |Kc c σ - μ.expect (Kc c)|) ≤
          2 * Real.exp (-(((f_min / 16) ^ 2 / 32) * (k' : ℝ))) := by
      intro c
      have hm := bernoulliProd_mcdiarmid (fun _ : Fin k' => (1 : ℝ) / 2)
        (fun _ => by norm_num) (fun _ => by norm_num) (Kc c) (fun _ => 4)
        (fun _ => by norm_num) (fun σ j => hKc_diff c σ j)
        (by positivity : 0 < (f_min / 16) * (k' : ℝ)) (by rw [hV]; positivity)
      refine le_trans hm (le_of_eq ?_)
      rw [hV]; congr 2; field_simp; ring
    have h1 : μ.prob BadC ≤ 1 * (k' : ℝ) ^ 2 * (2 * Real.exp (-(((f_min / 16) ^ 2 / 32) * (k' : ℝ)))) := by
      rw [hEq]
      refine le_trans hu ?_
      calc ∑ c : {c // c ∈ C'}, μ.prob (fun σ => (f_min / 16) * (k' : ℝ) ≤ |Kc c σ - μ.expect (Kc c)|)
          ≤ ∑ _c : {c // c ∈ C'}, (2 * Real.exp (-(((f_min / 16) ^ 2 / 32) * (k' : ℝ)))) :=
            Finset.sum_le_sum fun c _ => heach c
        _ = (k' : ℝ) * (2 * Real.exp (-(((f_min / 16) ^ 2 / 32) * (k' : ℝ)))) := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_coe, hC'_card, nsmul_eq_mul]
        _ ≤ 1 * (k' : ℝ) ^ 2 * (2 * Real.exp (-(((f_min / 16) ^ 2 / 32) * (k' : ℝ)))) := by
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            nlinarith
    exact lt_of_le_of_lt h1 (exp_poly2_tail_lt (by norm_num) (by positivity) (by positivity) hk'_pos hk'_big3)
  refine lt_of_le_of_lt (μ.prob_mono ?_) hprobC
  intro σ hbad
  by_contra hok
  dsimp only [BadC] at hok; push Not at hok
  apply hbad
  intro c
  have h1 := hEKc_lb c
  have h2 := (abs_lt.mp (hok c)).1
  have h3 : (f_min / 16) * (k' : ℝ) ≤ (f / 16) * (k' : ℝ) :=
    mul_le_mul_of_nonneg_right (by linarith) (le_of_lt hk'_pos)
  have hfk_pos : 0 < f * (k' : ℝ) := mul_pos (lt_of_lt_of_le hf_min hf_ge_fmin) hk'_pos
  change (1 + 3 * f / 4) * (k' : ℝ) ≤ Kc c σ
  nlinarith

end PortFlowProbParts

/-- **Lemma 4.1 (`lem:port-flow`):** Quasirandom fair-coin port-split and exact
`D*`-regular integral flow with distinct-witness absorbing triples (`C_abs = 16`). -/
theorem lem_4_1_port_flow_proved (f_min : ℝ) (hf : 0 < f_min) (C_rect C_deg C_edge : ℝ)
    (hCr : 0 < C_rect) (hCd : 0 < C_deg) (hCe : 0 < C_edge) (C_forb : ℕ) :
    ∃ (ε₀ C_abs : ℝ), 0 < ε₀ ∧ 0 < C_abs ∧
      ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
        ∀ η_prob : ℝ, 0 < η_prob →
          ∃ s_pf : ℕ, ∀ (n s k' : ℕ)
            (H : SimpleGraph (Fin n)) (D : HamiltonDecomp H s)
            (pairs : Fin k' → Fin n × Fin n)
            (C' : Finset (Fin s)) (U_W : Finset (Fin n))
            (F : Finset (Fin n))
            (F_forb : Finset (Sym2 (Fin n))),
            s_pf ≤ s → k' = s - 1 → C'.card = k' →
            2 * s + 1 ≤ n → n ≤ 6 * s →
            f_min * (n : ℝ) ≤ (F.card : ℝ) →
            F_forb.card ≤ C_forb →
            (∀ i, (pairs i).1 ≠ (pairs i).2) →
            (∀ i j, i ≠ j →
              (pairs i).1 ≠ (pairs j).1 ∧ (pairs i).1 ≠ (pairs j).2 ∧
              (pairs i).2 ≠ (pairs j).1 ∧ (pairs i).2 ≠ (pairs j).2) →
            (∀ i, (pairs i).1 ∉ U_W ∧ (pairs i).2 ∉ U_W) →
            symmDiffCard U_W F ≤ 4 →
            (Finset.univ \ (U_W ∪ Finset.univ.biUnion fun i => {(pairs i).1, (pairs i).2})).card ≤ 10 →
            (∀ j ∈ C',
              letI := Classical.decPred fun i : Fin k' => (D.cycles j).Adj (pairs i).1 (pairs i).2
              (Finset.univ.filter fun i : Fin k' => (D.cycles j).Adj (pairs i).1 (pairs i).2).card ≤ 2) →
            (∀ z : Fin n,
              |(colorUnionDeg D.cycles C' z F : ℝ) -
                2 * (k' : ℝ) * ((F.card : ℝ) / (n : ℝ))| ≤ C_deg * ε * (n : ℝ)) →
            (∀ j ∈ C',
              |(inducedEdgeCount (D.cycles j) F : ℝ) -
                (n : ℝ) * ((F.card : ℝ) / (n : ℝ)) ^ 2| ≤ C_edge * ε * (n : ℝ)) →
            (∀ (S : Finset (Fin n)) (I : Finset (Fin s)), I ⊆ C' →
              |(incidenceSum D.cycles I S F : ℝ) -
                2 * ((F.card : ℝ) / (n : ℝ)) * (S.card : ℝ) * (I.card : ℝ)| ≤ C_rect * ε * (n : ℝ) ^ 2) →
            let f : ℝ := (F.card : ℝ) / (n : ℝ)
            let δ₁ : ℝ := f / 3
            let D_star : ℕ := Nat.floor ((1 + f / 2) * (k' : ℝ))
            let μ := bernoulliProd (fun _ : Fin k' => (1 : ℝ) / 2)
              (fun _ => by norm_num) (fun _ => by norm_num)
            (1 + δ₁) * (k' : ℝ) ≤ (D_star : ℝ) ∧
            1 - η_prob ≤ μ.prob (fun σ =>
              let A_vert := splitA pairs σ
              let B_mate := splitB pairs σ
              let B_set : Finset (Fin n) := U_W ∪ Finset.univ.image B_mate
              ∃ Hstar : Tripartite3Graph (Fin k') {c // c ∈ C'} (Fin n),
                (∀ t ∈ Hstar.edges,
                  t.2.2 ∈ B_set ∧ t.2.2 ≠ B_mate t.1 ∧
                  s(A_vert t.1, t.2.2) ∉ F_forb ∧
                  (D.cycles t.2.1.1).Adj (A_vert t.1) t.2.2) ∧
                (∀ a : Fin k', Hstar.degA a = D_star) ∧
                (∀ c : {c // c ∈ C'}, Hstar.degC c = D_star) ∧
                (∀ b : Fin n, Hstar.degB b ≤ k') ∧
                Hstar.CodegLe 2 ∧
                (∀ (a₀ : Fin k') (β : {c // c ∈ C'}),
                  let goodTriples := Hstar.edges.filter fun t =>
                    t.1 ≠ a₀ ∧ t.2.1 ≠ β ∧
                    ∃ y₁ y₂ : Fin n,
                      t.2.2 ≠ y₁ ∧ t.2.2 ≠ y₂ ∧ y₁ ≠ y₂ ∧
                      (a₀, t.2.1, y₁) ∈ Hstar.edges ∧
                      (t.1, β, y₂) ∈ Hstar.edges
                  δ₁ * (k' : ℝ) ^ 2 - C_abs * (k' : ℝ) ≤ (goodTriples.card : ℝ))) := by
  classical
  let ε₀ : ℝ := min (f_min / (80 * 72 * C_rect)) (min (f_min / (16 * 6 * C_deg)) (f_min / (16 * 6 * C_edge)))
  have hε₀_pos : 0 < ε₀ := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  refine ⟨ε₀, 16, hε₀_pos, by norm_num, ?_⟩
  intro ε hε_pos hε_le η_prob hη_pos
  have hε_rect : 72 * C_rect * ε ≤ f_min / 80 := by
    have h1 : ε ≤ f_min / (80 * 72 * C_rect) := le_trans hε_le (min_le_left _ _)
    have h2 := (le_div_iff₀ (by positivity : 0 < 80 * 72 * C_rect)).mp h1
    linarith
  have hε_deg : 6 * C_deg * ε ≤ f_min / 16 := by
    have h1 : ε ≤ f_min / (16 * 6 * C_deg) := le_trans hε_le (le_trans (min_le_right _ _) (min_le_left _ _))
    have h2 := (le_div_iff₀ (by positivity : 0 < 16 * 6 * C_deg)).mp h1
    linarith
  have hε_edge : 6 * C_edge * ε ≤ f_min / 16 := by
    have h1 : ε ≤ f_min / (16 * 6 * C_edge) := le_trans hε_le (le_trans (min_le_right _ _) (min_le_right _ _))
    have h2 := (le_div_iff₀ (by positivity : 0 < 16 * 6 * C_edge)).mp h1
    linarith
  let K1 : ℕ := Nat.ceil (16000 / f_min ^ 2 + (1200 + 160 * (C_forb : ℝ)) / f_min + 100)
  let K2 : ℕ := Nat.ceil (12 * 144 / ((η_prob / 3) * ((f_min ^ 2 / 4000) ^ 2 / 32) ^ 3)) + 1
  let K3 : ℕ := Nat.ceil (12 * 12 / ((η_prob / 3) * ((f_min / 16) ^ 2 / 8) ^ 3)) + 1
  let K4 : ℕ := Nat.ceil (12 * 1 / ((η_prob / 3) * ((f_min / 16) ^ 2 / 32) ^ 3)) + 1
  let s_pf : ℕ := max (max K1 K2) (max K3 K4) + 2
  refine ⟨s_pf, ?_⟩
  intro n s k' H D pairs C' U_W F F_forb hs_ge hk' hC'_card hn_lo hn_hi hf_lo hforb
    hp_ne hp_disj hp_not_U hsym hexcl hpair_c hdeg_F hedge_F hrect_F f δ₁ D_star μ
  have hk'_K1 : K1 ≤ k' := by dsimp only [s_pf] at hs_ge; omega
  have hk'_K2 : K2 ≤ k' := by dsimp only [s_pf] at hs_ge; omega
  have hk'_K3 : K3 ≤ k' := by dsimp only [s_pf] at hs_ge; omega
  have hk'_K4 : K4 ≤ k' := by dsimp only [s_pf] at hs_ge; omega
  have hk'_big1 : 16000 / f_min ^ 2 + (1200 + 160 * (C_forb : ℝ)) / f_min + 100 ≤ (k' : ℝ) := by
    have : (K1 : ℝ) ≤ (k' : ℝ) := by exact_mod_cast hk'_K1
    exact le_trans (Nat.le_ceil _) this
  have hk'_big1b : (600 + 8 * (C_forb : ℝ)) / f_min + 100 ≤ (k' : ℝ) := by
    have h1 : (0 : ℝ) < 16000 / f_min ^ 2 := by positivity
    have hCnn : (0 : ℝ) ≤ (C_forb : ℝ) := Nat.cast_nonneg C_forb
    have h2 : (600 + 8 * (C_forb : ℝ)) / f_min ≤ (1200 + 160 * (C_forb : ℝ)) / f_min :=
      div_le_div_of_nonneg_right (by linarith) (le_of_lt hf)
    linarith
  have hk'_big2 : 12 * 144 / ((η_prob / 3) * ((f_min ^ 2 / 4000) ^ 2 / 32) ^ 3) < (k' : ℝ) := by
    have : (K2 : ℝ) ≤ (k' : ℝ) := by exact_mod_cast hk'_K2
    dsimp only [K2] at this; rw [Nat.cast_add, Nat.cast_one] at this
    linarith [Nat.le_ceil (12 * 144 / ((η_prob / 3) * ((f_min ^ 2 / 4000) ^ 2 / 32) ^ 3))]
  have hk'_big3 : 12 * 12 / ((η_prob / 3) * ((f_min / 16) ^ 2 / 8) ^ 3) < (k' : ℝ) := by
    have : (K3 : ℝ) ≤ (k' : ℝ) := by exact_mod_cast hk'_K3
    dsimp only [K3] at this; rw [Nat.cast_add, Nat.cast_one] at this
    linarith [Nat.le_ceil (12 * 12 / ((η_prob / 3) * ((f_min / 16) ^ 2 / 8) ^ 3))]
  have hk'_big4 : 12 * 1 / ((η_prob / 3) * ((f_min / 16) ^ 2 / 32) ^ 3) < (k' : ℝ) := by
    have : (K4 : ℝ) ≤ (k' : ℝ) := by exact_mod_cast hk'_K4
    dsimp only [K4] at this; rw [Nat.cast_add, Nat.cast_one] at this
    linarith [Nat.le_ceil (12 * 1 / ((η_prob / 3) * ((f_min / 16) ^ 2 / 32) ^ 3))]
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    have : 0 < n := by omega
    exact_mod_cast this
  have hf_ge_fmin : f_min ≤ f := (le_div_iff₀ hn_pos).mpr hf_lo
  have hf_pos : 0 < f := lt_of_lt_of_le hf hf_ge_fmin
  have hD_star_ge : (1 + δ₁) * (k' : ℝ) ≤ (D_star : ℝ) := by
    have hlt := Nat.lt_floor_add_one ((1 + f / 2) * (k' : ℝ))
    have h6 : 6 / f_min ≤ (k' : ℝ) := by
      have h1 : (0 : ℝ) < 16000 / f_min ^ 2 := by positivity
      have hCnn : (0 : ℝ) ≤ (C_forb : ℝ) := Nat.cast_nonneg C_forb
      have h2 : 6 / f_min ≤ (1200 + 160 * (C_forb : ℝ)) / f_min :=
        div_le_div_of_nonneg_right (by linarith) (le_of_lt hf)
      linarith
    have h6' : 6 ≤ f_min * (k' : ℝ) := by have := (div_le_iff₀ hf).mp h6; linarith
    have hk_nn : (0 : ℝ) ≤ (k' : ℝ) := Nat.cast_nonneg _
    have hfk : f_min * (k' : ℝ) ≤ f * (k' : ℝ) := mul_le_mul_of_nonneg_right hf_ge_fmin hk_nn
    dsimp only [δ₁, D_star] at *
    linarith
  have hD_star_le : (D_star : ℝ) ≤ (1 + f / 2) * (k' : ℝ) := Nat.floor_le (by positivity)
  refine ⟨hD_star_ge, ?_⟩
  have hp12 := prob_rect_and_row_good f_min C_rect C_deg ε η_prob C_forb hf hCr hCd hε_pos hη_pos
    H D pairs C' U_W F F_forb hk' hC'_card hn_lo hn_hi hf_lo hforb hp_ne hp_disj hp_not_U
    hsym hexcl hdeg_F hrect_F hε_rect hε_deg hk'_big1 hk'_big2 hk'_big3
  have hp3 := prob_col_good f_min C_edge ε η_prob C_forb hf hCe hε_pos hη_pos
    H D pairs C' U_W F F_forb hk' hC'_card hn_lo hn_hi hf_lo hforb hp_ne hp_disj hp_not_U
    hsym hexcl hpair_c hedge_F hε_edge hk'_big1b hk'_big4
  have hpb := pairs_basic_props pairs U_W hp_ne hp_disj hp_not_U
  let GoodFinal (σ : Fin k' → Bool) : Prop :=
    let A_vert := splitA pairs σ
    let B_mate := splitB pairs σ
    let B_set : Finset (Fin n) := U_W ∪ Finset.univ.image B_mate
    ∃ Hstar : Tripartite3Graph (Fin k') {c // c ∈ C'} (Fin n),
      (∀ t ∈ Hstar.edges,
        t.2.2 ∈ B_set ∧ t.2.2 ≠ B_mate t.1 ∧
        s(A_vert t.1, t.2.2) ∉ F_forb ∧
        (D.cycles t.2.1.1).Adj (A_vert t.1) t.2.2) ∧
      (∀ a : Fin k', Hstar.degA a = D_star) ∧
      (∀ c : {c // c ∈ C'}, Hstar.degC c = D_star) ∧
      (∀ b : Fin n, Hstar.degB b ≤ k') ∧
      Hstar.CodegLe 2 ∧
      (∀ (a₀ : Fin k') (β : {c // c ∈ C'}),
        let goodTriples := Hstar.edges.filter fun t =>
          t.1 ≠ a₀ ∧ t.2.1 ≠ β ∧
          ∃ y₁ y₂ : Fin n,
            t.2.2 ≠ y₁ ∧ t.2.2 ≠ y₂ ∧ y₁ ≠ y₂ ∧
            (a₀, t.2.1, y₁) ∈ Hstar.edges ∧
            (t.1, β, y₂) ∈ Hstar.edges
        δ₁ * (k' : ℝ) ^ 2 - 16 * (k' : ℝ) ≤ (goodTriples.card : ℝ))
  -- Combine via union bound:
  have hbad_lt : μ.prob (fun σ => ¬ GoodFinal σ) < η_prob := by
    let Bad12 (σ : Fin k' → Bool) : Prop :=
      let A_vert := splitA pairs σ
      let B_mate := splitB pairs σ
      let B_set : Finset (Fin n) := U_W ∪ Finset.univ.image B_mate
      ¬ ((∀ (X : Finset (Fin k')) (Y : Finset {c // c ∈ C'}),
            (1 + f) * (X.card : ℝ) * (Y.card : ℝ) - (f / 20) * (k' : ℝ) ^ 2 ≤
              ∑ a ∈ X, ∑ c ∈ Y,
                ((@Finset.filter (Fin n) (fun b => b ≠ B_mate a ∧ s(A_vert a, b) ∉ F_forb ∧
                  (D.cycles c.1).Adj (A_vert a) b) (Classical.decPred _) B_set).card : ℝ)) ∧
          (∀ a : Fin k',
            (1 + 3 * f / 4) * (k' : ℝ) ≤
              ∑ c : {c // c ∈ C'},
                ((@Finset.filter (Fin n) (fun b => b ≠ B_mate a ∧ s(A_vert a, b) ∉ F_forb ∧
                  (D.cycles c.1).Adj (A_vert a) b) (Classical.decPred _) B_set).card : ℝ)))
    let Bad3 (σ : Fin k' → Bool) : Prop :=
      let A_vert := splitA pairs σ
      let B_mate := splitB pairs σ
      let B_set : Finset (Fin n) := U_W ∪ Finset.univ.image B_mate
      ¬ (∀ c : {c // c ∈ C'},
            (1 + 3 * f / 4) * (k' : ℝ) ≤
              ∑ a : Fin k',
                ((@Finset.filter (Fin n) (fun b => b ≠ B_mate a ∧ s(A_vert a, b) ∉ F_forb ∧
                  (D.cycles c.1).Adj (A_vert a) b) (Classical.decPred _) B_set).card : ℝ))
    have hsub : μ.prob (fun σ => ¬ GoodFinal σ) ≤ μ.prob (fun σ => Bad12 σ ∨ Bad3 σ) :=
      μ.prob_mono (by
        intro σ hneg
        by_contra hor
        dsimp only [Bad12, Bad3] at hor
        push Not at hor
        exact hneg (deterministic_Hstar_of_quasirandom H D C' hC'_card (splitA pairs σ) (splitB pairs σ)
          (U_W ∪ Finset.univ.image (splitB pairs σ)) F_forb (hpb.2.2 σ).1 f δ₁ D_star hf_pos rfl
          hD_star_ge hD_star_le hor.1.1 hor.1.2 hor.2))
    have hor := μ.prob_or_le Bad12 Bad3
    have hp12' : μ.prob Bad12 < 2 * η_prob / 3 := hp12
    have hp3' : μ.prob Bad3 < η_prob / 3 := hp3
    linarith
  have hnot := μ.prob_not GoodFinal
  change 1 - η_prob ≤ μ.prob GoodFinal
  linarith

end Bermond
