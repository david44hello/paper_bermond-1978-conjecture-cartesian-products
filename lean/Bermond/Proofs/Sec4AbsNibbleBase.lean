-- Copyright (C) Dave Goel 2026--now.
-- SPDX-License-Identifier: Apache-2.0
module

public import Bermond.Proofs.Sec4AbsStep12
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Section 4: Rödl Nibble State Machine, Exact Chain-Rule, and Vertex Coverage (Lemma 4.2 Step 3A)

Provides the clean iterated-product probability space (`FinProb.prod`) for the
`T`-round Rödl nibble on any `3`-uniform hypergraph `H : Uniform3Graph V`,
together with:
- Deterministic invariants (`nibbleState_inv`: `M_acc` is a matching in `H`,
  disjoint from `V_rem`, with `E_rem ⊆ H.edges` inside `V_rem`).
- **Exact Chain-Rule bound (`nibble_chain_rule`):** For every `F ⊆ H.edges`,
  `P(F ⊆ M_acc) ≤ (∑_{r < t} p_r) ^ F.card`.
- **Vertex coverage (`nibble_uncovered_prob`):**
  `P(v ∈ V_rem ∧ stopped = false) ≤ exp(-t * (1 - γ_max) * ε₀)`.
- **Wasted vertex bound (`nibble_wasted_prob`):**
  `P(v ∉ V_rem ∧ v ∉ V(M_acc) ∧ stopped = false) ≤ 4 * t * ε₀²`.
-/

@[expose] public section

namespace Bermond

/-! ## Product Distributions on `FinProb` -/

section FinProbProd

/-- Point mass distribution on `Unit`. -/
def FinProb.unit : FinProb Unit where
  weight := fun _ => 1
  nonneg := fun _ => zero_le_one
  sum_one := by simp

/-- Independent product of two finite probability distributions. -/
def FinProb.prod {α β : Type*} [Fintype α] [Fintype β]
    (μ : FinProb α) (ν : FinProb β) : FinProb (α × β) where
  weight := fun p => μ.weight p.1 * ν.weight p.2
  nonneg := fun p => mul_nonneg (μ.nonneg p.1) (ν.nonneg p.2)
  sum_one := by
    rw [Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum, ν.sum_one, mul_one]
    exact μ.sum_one

lemma FinProb.prob_eq_expect_ite {α : Type*} [Fintype α] (μ : FinProb α) (E : α → Prop)
    [DecidablePred E] :
    μ.prob E = μ.expect (fun x => if E x then (1 : ℝ) else 0) := by
  unfold FinProb.prob FinProb.expect
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun x _ => by by_cases h : E x <;> simp [h]

lemma FinProb.prod_expect {α β : Type*} [Fintype α] [Fintype β]
    (μ : FinProb α) (ν : FinProb β) (f : α × β → ℝ) :
    (μ.prod ν).expect f = μ.expect (fun x => ν.expect (fun y => f (x, y))) := by
  unfold FinProb.expect FinProb.prod
  dsimp only
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => by ring

lemma FinProb.prod_prob {α β : Type*} [Fintype α] [Fintype β]
    (μ : FinProb α) (ν : FinProb β) (E : α × β → Prop) :
    (μ.prod ν).prob E = μ.expect (fun x => ν.prob (fun y => E (x, y))) := by
  classical
  rw [FinProb.prob_eq_expect_ite, FinProb.prod_expect]
  refine Finset.sum_congr rfl fun x _ => ?_
  congr 1
  exact (FinProb.prob_eq_expect_ite ν (fun y => E (x, y))).symm

lemma FinProb.prod_prob_and_le {α β : Type*} [Fintype α] [Fintype β]
    (μ : FinProb α) (ν : FinProb β) (A : α → Prop) (B : α → β → Prop) (c : ℝ)
    (hc : ∀ x, A x → ν.prob (fun y => B x y) ≤ c) :
    (μ.prod ν).prob (fun p => A p.1 ∧ B p.1 p.2) ≤ c * μ.prob A := by
  classical
  rw [FinProb.prod_prob, FinProb.prob_eq_expect_ite μ A]
  calc μ.expect (fun x => ν.prob (fun y => A x ∧ B x y))
      ≤ μ.expect (fun x => c * (if A x then (1 : ℝ) else 0)) := by
        apply μ.expect_mono
        intro x
        by_cases hA : A x
        · simp only [hA, true_and, ↓reduceIte, mul_one]
          exact hc x hA
        · simp only [hA, false_and, ↓reduceIte, mul_zero]
          rw [FinProb.prob_eq_expect_ite]; unfold FinProb.expect; simp
    _ = c * μ.expect (fun x => if A x then (1 : ℝ) else 0) := μ.expect_mul_const _ _

/-- On `bernoulliProd`, the probability that all coordinates in `I` are `true` is `∏ i ∈ I, p i`. -/
lemma bernoulliProd_prob_all_true {m : ℕ}
    (p : Fin m → ℝ) (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∀ i, p i ≤ 1)
    (I : Finset (Fin m)) :
    (bernoulliProd p hp0 hp1).prob (fun ω => ∀ i ∈ I, ω i = true) = ∏ i ∈ I, p i := by
  classical
  let g : Fin m → Bool → ℝ := fun i b => if i ∈ I then (if b = true then 1 else 0) else 1
  have hpt : ∀ ω : Fin m → Bool,
      (if ∀ i ∈ I, ω i = true then (1 : ℝ) else 0) = ∏ i : Fin m, g i (ω i) := by
    intro ω
    rw [← Finset.prod_subset (Finset.subset_univ I) (fun i _ hi => by simp [g, hi])]
    by_cases hall : ∀ i ∈ I, ω i = true
    · rw [ite_eq_left_iff.mpr (fun h => absurd hall h)]
      symm
      exact Finset.prod_eq_one fun i hi => by simp only [g, hi, hall i hi, ↓reduceIte]
    · rw [ite_eq_right_iff.mpr (fun h => absurd h hall)]
      push Not at hall
      rcases hall with ⟨i₀, hi₀, hne⟩
      symm
      exact Finset.prod_eq_zero hi₀ (by simp only [g, hi₀, hne, ↓reduceIte, Bool.false_eq_true])
  rw [FinProb.prob_eq_expect_ite]
  simp_rw [hpt]
  rw [bernoulliProd_expect_prod]
  rw [← Finset.prod_subset (Finset.subset_univ I) (fun i _ hi => by simp [g, hi])]
  refine Finset.prod_congr rfl fun i hi => by simp only [g, hi, ↓reduceIte, Bool.false_eq_true, mul_one, mul_zero, add_zero]

/-- On `bernoulliProd`, the probability that all coordinates in `I` are `false` is `∏ i ∈ I, (1 - p i)`. -/
lemma bernoulliProd_prob_all_false {m : ℕ}
    (p : Fin m → ℝ) (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∀ i, p i ≤ 1)
    (I : Finset (Fin m)) :
    (bernoulliProd p hp0 hp1).prob (fun ω => ∀ i ∈ I, ω i = false) = ∏ i ∈ I, (1 - p i) := by
  classical
  let g : Fin m → Bool → ℝ := fun i b => if i ∈ I then (if b = false then 1 else 0) else 1
  have hpt : ∀ ω : Fin m → Bool,
      (if ∀ i ∈ I, ω i = false then (1 : ℝ) else 0) = ∏ i : Fin m, g i (ω i) := by
    intro ω
    rw [← Finset.prod_subset (Finset.subset_univ I) (fun i _ hi => by simp [g, hi])]
    by_cases hall : ∀ i ∈ I, ω i = false
    · rw [ite_eq_left_iff.mpr (fun h => absurd hall h)]
      symm
      exact Finset.prod_eq_one fun i hi => by simp only [g, hi, hall i hi, ↓reduceIte]
    · rw [ite_eq_right_iff.mpr (fun h => absurd h hall)]
      push Not at hall
      rcases hall with ⟨i₀, hi₀, hne⟩
      symm
      exact Finset.prod_eq_zero hi₀ (by simp only [g, hi₀, hne, ↓reduceIte, Bool.true_eq_false])
  rw [FinProb.prob_eq_expect_ite]
  simp_rw [hpt]
  rw [bernoulliProd_expect_prod]
  rw [← Finset.prod_subset (Finset.subset_univ I) (fun i _ hi => by simp [g, hi])]
  refine Finset.prod_congr rfl fun i hi => by simp only [g, hi, ↓reduceIte, Bool.true_eq_false, mul_one, mul_zero, zero_add]

end FinProbProd

/-! ## Rödl Nibble State Machine -/

section NibbleMachine

/-- State of the Rödl nibble after `t` rounds on vertex type `V`. -/
structure NibbleState (V : Type*) [DecidableEq V] where
  V_rem : Finset V
  E_rem : Finset (Finset V)
  M_acc : Finset (Finset V)
  stopped : Bool

namespace NibbleState

variable {V : Type*} [DecidableEq V]

def deg (st : NibbleState V) (v : V) : ℕ :=
  (st.E_rem.filter fun e => v ∈ e).card

def degGood (D_val γ_val : ℝ) (st : NibbleState V) : Prop :=
  ∀ v ∈ st.V_rem, |(st.deg v : ℝ) - D_val| ≤ γ_val * D_val

/-- The set of surviving edges sampled in a single nibble round. -/
noncomputable def sampledSet {m : ℕ} (edgeOf : Fin m → Finset V)
    (st : NibbleState V) (step : Fin m → Bool) : Finset (Finset V) := by
  classical
  exact (Finset.univ.filter fun i : Fin m => step i = true ∧ edgeOf i ∈ st.E_rem).image edgeOf

/-- The isolated edges of `sampledSet`, forming a matching added to `M_acc`. -/
noncomputable def isolatedSet {m : ℕ} (edgeOf : Fin m → Finset V)
    (st : NibbleState V) (step : Fin m → Bool) : Finset (Finset V) := by
  classical
  let S := st.sampledSet edgeOf step
  exact S.filter fun e => ∀ e' ∈ S, e' ≠ e → Disjoint e e'

lemma mem_isolatedSet {m : ℕ} (edgeOf : Fin m → Finset V)
    (st : NibbleState V) (step : Fin m → Bool) (e : Finset V) :
    e ∈ st.isolatedSet edgeOf step ↔
      e ∈ st.sampledSet edgeOf step ∧ ∀ e' ∈ st.sampledSet edgeOf step, e' ≠ e → Disjoint e e' := by
  classical
  unfold NibbleState.isolatedSet
  simp only [Finset.mem_filter]

/-- One deterministic round of the Rödl nibble. -/
noncomputable def stepRound {m : ℕ} (edgeOf : Fin m → Finset V)
    (D_val γ_val : ℝ) (st : NibbleState V) (step : Fin m → Bool) : NibbleState V := by
  classical
  exact
    if st.stopped = true ∨ ¬ st.degGood D_val γ_val then
      { st with stopped := true }
    else
      let S := st.sampledSet edgeOf step
      let M_new := st.isolatedSet edgeOf step
      let V' := st.V_rem \ S.biUnion id
      let E' := st.E_rem.filter fun e => ∀ v ∈ e, v ∈ V'
      ⟨V', E', st.M_acc ∪ M_new, false⟩

end NibbleState

/-- `t`-round sample space for edge-indicator vectors on `Fin m`. -/
def NibbleSpace (m : ℕ) : ℕ → Type
  | 0 => Unit
  | t + 1 => NibbleSpace m t × (Fin m → Bool)

instance nibbleSpaceFintype (m : ℕ) : ∀ t, Fintype (NibbleSpace m t)
  | 0 => inferInstanceAs (Fintype Unit)
  | t + 1 => @instFintypeProd _ _ (nibbleSpaceFintype m t) inferInstance

/-- Product distribution on `NibbleSpace m t` using round probabilities `p_seq 0, ..., p_seq (t-1)`. -/
def nibbleDist (m : ℕ) (p_seq : ℕ → ℝ) (hp0 : ∀ r, 0 ≤ p_seq r) (hp1 : ∀ r, p_seq r ≤ 1) :
    ∀ t : ℕ, FinProb (NibbleSpace m t)
  | 0 => FinProb.unit
  | t + 1 =>
      (nibbleDist m p_seq hp0 hp1 t).prod
        (bernoulliProd (fun _ : Fin m => p_seq t) (fun _ => hp0 t) (fun _ => hp1 t))

/-- State of the Rödl nibble after `t` rounds, starting from `H : Uniform3Graph V`. -/
noncomputable def nibbleState {V : Type*} [Fintype V] [DecidableEq V] {m : ℕ}
    (H : Uniform3Graph V) (edgeOf : Fin m → Finset V)
    (D_seq γ_seq : ℕ → ℝ) : ∀ t : ℕ, NibbleSpace m t → NibbleState V
  | 0, _ => ⟨Finset.univ, H.edges, ∅, false⟩
  | t + 1, (hist, step) =>
      (nibbleState H edgeOf D_seq γ_seq t hist).stepRound edgeOf (D_seq t) (γ_seq t) step

/-- Structural invariants preserved at every nibble round. -/
structure NibbleInv {V : Type*} [DecidableEq V] (H : Uniform3Graph V) (st : NibbleState V) : Prop where
  E_sub : st.E_rem ⊆ H.edges
  M_sub : st.M_acc ⊆ H.edges
  M_match : ∀ e₁ ∈ st.M_acc, ∀ e₂ ∈ st.M_acc, e₁ ≠ e₂ → Disjoint e₁ e₂
  M_disj_V : ∀ e ∈ st.M_acc, ∀ v ∈ e, v ∉ st.V_rem
  E_in_V : ∀ e ∈ st.E_rem, ∀ v ∈ e, v ∈ st.V_rem

lemma nibbleStep_preserves_inv {V : Type*} [DecidableEq V] {m : ℕ}
    (H : Uniform3Graph V) (edgeOf : Fin m → Finset V)
    (D_val γ_val : ℝ) (st : NibbleState V) (step : Fin m → Bool)
    (hinv : NibbleInv H st) :
    NibbleInv H (st.stepRound edgeOf D_val γ_val step) := by
  classical
  unfold NibbleState.stepRound
  split_ifs with hstop
  · exact ⟨hinv.E_sub, hinv.M_sub, hinv.M_match, hinv.M_disj_V, hinv.E_in_V⟩
  · set S := st.sampledSet edgeOf step
    set M_new := st.isolatedSet edgeOf step
    have hS_sub : S ⊆ st.E_rem := by
      intro e he
      rcases Finset.mem_image.mp he with ⟨i, hi, rfl⟩
      exact (Finset.mem_filter.mp hi).2.2
    have hMnew_sub_S : M_new ⊆ S := Finset.filter_subset _ _
    have hMnew_sub_E : M_new ⊆ st.E_rem := Finset.Subset.trans hMnew_sub_S hS_sub
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · exact Finset.Subset.trans (Finset.filter_subset _ _) hinv.E_sub
    · exact Finset.union_subset hinv.M_sub (Finset.Subset.trans hMnew_sub_E hinv.E_sub)
    · intro e₁ h1 e₂ h2 hne
      rcases Finset.mem_union.mp h1 with h1o | h1n <;> rcases Finset.mem_union.mp h2 with h2o | h2n
      · exact hinv.M_match e₁ h1o e₂ h2o hne
      · rw [Finset.disjoint_left]; intro v hv1 hv2
        exact hinv.M_disj_V e₁ h1o v hv1 (hinv.E_in_V e₂ (hMnew_sub_E h2n) v hv2)
      · rw [Finset.disjoint_left]; intro v hv1 hv2
        exact hinv.M_disj_V e₂ h2o v hv2 (hinv.E_in_V e₁ (hMnew_sub_E h1n) v hv1)
      · exact (Finset.mem_filter.mp h1n).2 e₂ (hMnew_sub_S h2n) hne.symm
    · intro e he v hv hv'
      rcases Finset.mem_sdiff.mp hv' with ⟨hvV, hnvS⟩
      rcases Finset.mem_union.mp he with heo | hen
      · exact hinv.M_disj_V e heo v hv hvV
      · exact hnvS (Finset.mem_biUnion.mpr ⟨e, hMnew_sub_S hen, hv⟩)
    · intro e he v hv
      exact (Finset.mem_filter.mp he).2 v hv

lemma nibbleState_inv {V : Type*} [Fintype V] [DecidableEq V] {m : ℕ}
    (H : Uniform3Graph V) (edgeOf : Fin m → Finset V)
    (D_seq γ_seq : ℕ → ℝ) : ∀ (t : ℕ) (ω : NibbleSpace m t),
    NibbleInv H (nibbleState H edgeOf D_seq γ_seq t ω)
  | 0, _ =>
      ⟨Finset.Subset.refl _, Finset.empty_subset _, fun _ h => absurd h (Finset.notMem_empty _),
       fun _ h => absurd h (Finset.notMem_empty _), fun _ _ _ _ => Finset.mem_univ _⟩
  | t + 1, (hist, step) =>
      nibbleStep_preserves_inv H edgeOf (D_seq t) (γ_seq t) _ step
        (nibbleState_inv H edgeOf D_seq γ_seq t hist)

/-! ## Exact Chain-Rule Bound -/

/-- **Exact Chain-Rule bound (`nibble_chain_rule`):**
For any finite set `F ⊆ H.edges`, the probability that all edges of `F` are added
to `M_acc` within `t` rounds is at most `(∑ r ∈ range t, p_seq r) ^ F.card`. -/
theorem nibble_chain_rule {V : Type*} [Fintype V] [DecidableEq V] {m : ℕ}
    (H : Uniform3Graph V) (edgeOf : Fin m → Finset V) (hedge_inj : Function.Injective edgeOf)
    (hedge_surj : ∀ e ∈ H.edges, ∃ i : Fin m, edgeOf i = e)
    (D_seq γ_seq p_seq : ℕ → ℝ) (hp0 : ∀ r, 0 ≤ p_seq r) (hp1 : ∀ r, p_seq r ≤ 1) :
    ∀ (t : ℕ) (F : Finset (Finset V)), F ⊆ H.edges →
      (nibbleDist m p_seq hp0 hp1 t).prob (fun ω => F ⊆ (nibbleState H edgeOf D_seq γ_seq t ω).M_acc) ≤
        (∑ r ∈ Finset.range t, p_seq r) ^ F.card := by
  classical
  intro t
  induction t with
  | zero =>
    intro F _
    simp only [Finset.range_zero, Finset.sum_empty]
    by_cases hF : F = ∅
    · subst hF
      simp only [Finset.card_empty, pow_zero]
      exact (nibbleDist m p_seq hp0 hp1 0).prob_le_one _
    · have hzero : (nibbleDist m p_seq hp0 hp1 0).prob
          (fun ω => F ⊆ (nibbleState H edgeOf D_seq γ_seq 0 ω).M_acc) = 0 := by
        rw [FinProb.prob_eq_expect_ite]; unfold FinProb.expect
        refine Finset.sum_eq_zero fun ω _ => ?_
        have hns : ¬ (F ⊆ (∅ : Finset (Finset V))) := fun h => hF (Finset.subset_empty.mp h)
        change _ * (if F ⊆ (∅ : Finset (Finset V)) then 1 else 0) = 0
        simp [hns]
      rw [hzero]
      positivity
  | succ t ih =>
    intro F hFH
    let μt := nibbleDist m p_seq hp0 hp1 t
    let νt := bernoulliProd (fun _ : Fin m => p_seq t) (fun _ => hp0 t) (fun _ => hp1 t)
    -- If `F ⊆ M_{t+1}`, then for `F₁ := F ∩ M_t ∈ F.powerset`, `F₁ ⊆ M_t` and `F \ F₁ ⊆ S_t`:
    have hcov : ∀ p : NibbleSpace m t × (Fin m → Bool),
        F ⊆ (nibbleState H edgeOf D_seq γ_seq (t + 1) p).M_acc →
        ∃ F₁ ∈ F.powerset,
          F₁ ⊆ (nibbleState H edgeOf D_seq γ_seq t p.1).M_acc ∧
          (∀ e ∈ F \ F₁, ∃ i : Fin m, edgeOf i = e ∧ p.2 i = true) := by
      rintro ⟨hist, step⟩ hsub
      let st := nibbleState H edgeOf D_seq γ_seq t hist
      refine ⟨F ∩ st.M_acc, Finset.mem_powerset.mpr Finset.inter_subset_left,
        Finset.inter_subset_right, ?_⟩
      intro e he
      rcases Finset.mem_sdiff.mp he with ⟨heF, hneI⟩
      have hneM : e ∉ st.M_acc := fun h => hneI (Finset.mem_inter.mpr ⟨heF, h⟩)
      have heM1 : e ∈ (st.stepRound edgeOf (D_seq t) (γ_seq t) step).M_acc := hsub heF
      unfold NibbleState.stepRound at heM1
      split_ifs at heM1 with hstop
      · exact absurd heM1 hneM
      · rcases Finset.mem_union.mp heM1 with hOld | hNew
        · exact absurd hOld hneM
        · have hS : e ∈ st.sampledSet edgeOf step := (NibbleState.mem_isolatedSet edgeOf st step e).mp hNew |>.1
          rcases Finset.mem_image.mp hS with ⟨i, hi, hEq⟩
          exact ⟨i, hEq, (Finset.mem_filter.mp hi).2.1⟩
    -- Union bound over `F₁ ∈ F.powerset`:
    have hmono : (μt.prod νt).prob (fun p => F ⊆ (nibbleState H edgeOf D_seq γ_seq (t + 1) p).M_acc) ≤
        (μt.prod νt).prob (fun p => ∃ F₁ ∈ F.powerset,
          F₁ ⊆ (nibbleState H edgeOf D_seq γ_seq t p.1).M_acc ∧
          (∀ e ∈ F \ F₁, ∃ i : Fin m, edgeOf i = e ∧ p.2 i = true)) :=
      (μt.prod νt).prob_mono hcov
    have hu := (μt.prod νt).prob_exists_le_sum F.powerset
      (fun F₁ p => F₁ ⊆ (nibbleState H edgeOf D_seq γ_seq t p.1).M_acc ∧
        (∀ e ∈ F \ F₁, ∃ i : Fin m, edgeOf i = e ∧ p.2 i = true))
    -- For each `F₁ ∈ F.powerset`, bound the second factor by `p_seq t ^ (F \ F₁).card`:
    have hterm : ∀ F₁ ∈ F.powerset,
        (μt.prod νt).prob (fun p =>
          F₁ ⊆ (nibbleState H edgeOf D_seq γ_seq t p.1).M_acc ∧
          (∀ e ∈ F \ F₁, ∃ i : Fin m, edgeOf i = e ∧ p.2 i = true)) ≤
        (∑ r ∈ Finset.range t, p_seq r) ^ F₁.card * (p_seq t) ^ (F \ F₁).card := by
      intro F₁ hF₁
      have hF₁F : F₁ ⊆ F := Finset.mem_powerset.mp hF₁
      let idxOf : (e : Finset V) → e ∈ H.edges → Fin m := fun e he => Classical.choose (hedge_surj e he)
      have hidx_spec : ∀ e (he : e ∈ H.edges), edgeOf (idxOf e he) = e := fun e he =>
        Classical.choose_spec (hedge_surj e he)
      let I : Finset (Fin m) := (F \ F₁).attach.image fun e =>
        idxOf e.1 (hFH (Finset.mem_sdiff.mp e.2).1)
      have hI_card : I.card = (F \ F₁).card := by
        rw [Finset.card_image_of_injective]
        · exact Finset.card_attach
        · intro a b hab
          have hEq : a.1 = b.1 := by
            have := congrArg edgeOf hab
            simp only [hidx_spec] at this
            exact this
          exact Subtype.ext hEq
      have hstep_le : ∀ _hist : NibbleSpace m t,
          νt.prob (fun step => ∀ e ∈ F \ F₁, ∃ i : Fin m, edgeOf i = e ∧ step i = true) ≤
            (p_seq t) ^ (F \ F₁).card := by
        intro _
        have hsub_ev : νt.prob (fun step => ∀ e ∈ F \ F₁, ∃ i : Fin m, edgeOf i = e ∧ step i = true) ≤
            νt.prob (fun step => ∀ i ∈ I, step i = true) := by
          refine νt.prob_mono fun step h => ?_
          intro i hi
          rcases Finset.mem_image.mp hi with ⟨⟨e, he⟩, _, rfl⟩
          rcases h e he with ⟨j, hje, hstep⟩
          have hij : j = idxOf e (hFH (Finset.mem_sdiff.mp he).1) :=
            hedge_inj (hje.trans (hidx_spec e (hFH (Finset.mem_sdiff.mp he).1)).symm)
          rwa [← hij]
        refine le_trans hsub_ev ?_
        rw [bernoulliProd_prob_all_true, Finset.prod_const, hI_card]
      have hprod := FinProb.prod_prob_and_le μt νt
        (fun hist => F₁ ⊆ (nibbleState H edgeOf D_seq γ_seq t hist).M_acc)
        (fun _ step => ∀ e ∈ F \ F₁, ∃ i : Fin m, edgeOf i = e ∧ step i = true)
        ((p_seq t) ^ (F \ F₁).card) (fun hist _ => hstep_le hist)
      have hih := ih F₁ (Finset.Subset.trans hF₁F hFH)
      have hpow_nn : 0 ≤ (p_seq t) ^ (F \ F₁).card := pow_nonneg (hp0 t) _
      calc (μt.prod νt).prob _ ≤ (p_seq t) ^ (F \ F₁).card * μt.prob _ := hprod
        _ ≤ (p_seq t) ^ (F \ F₁).card * (∑ r ∈ Finset.range t, p_seq r) ^ F₁.card :=
            mul_le_mul_of_nonneg_left hih hpow_nn
        _ = (∑ r ∈ Finset.range t, p_seq r) ^ F₁.card * (p_seq t) ^ (F \ F₁).card := mul_comm _ _
    -- Binomial identity over `F.powerset`:
    have hbinom : ∀ (S : Finset (Finset V)) (a b : ℝ),
        ∑ F₁ ∈ S.powerset, a ^ F₁.card * b ^ (S \ F₁).card = (a + b) ^ S.card := by
      intro S a b
      induction S using Finset.induction_on with
      | empty => simp
      | @insert x S hnx ihS =>
        rw [Finset.powerset_insert, Finset.sum_union]
        · rw [Finset.sum_image]
          · have h1 : ∑ F₁ ∈ S.powerset, a ^ F₁.card * b ^ (insert x S \ F₁).card =
                b * ∑ F₁ ∈ S.powerset, a ^ F₁.card * b ^ (S \ F₁).card := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun F₁ hF₁ => ?_
              have hnx1 : x ∉ F₁ := fun h => hnx (Finset.mem_powerset.mp hF₁ h)
              have hsdiff : insert x S \ F₁ = insert x (S \ F₁) := by
                ext y; simp only [Finset.mem_sdiff, Finset.mem_insert]
                constructor
                · rintro ⟨rfl | hyS, hny⟩
                  · exact Or.inl rfl
                  · exact Or.inr ⟨hyS, hny⟩
                · rintro (rfl | ⟨hyS, hny⟩)
                  · exact ⟨Or.inl rfl, hnx1⟩
                  · exact ⟨Or.inr hyS, hny⟩
              rw [hsdiff, Finset.card_insert_of_notMem (by simp [hnx]), pow_succ]; ring
            have h2 : ∑ F₁ ∈ S.powerset, a ^ (insert x F₁).card * b ^ (insert x S \ insert x F₁).card =
                a * ∑ F₁ ∈ S.powerset, a ^ F₁.card * b ^ (S \ F₁).card := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun F₁ hF₁ => ?_
              have hnx1 : x ∉ F₁ := fun h => hnx (Finset.mem_powerset.mp hF₁ h)
              have hsdiff : insert x S \ insert x F₁ = S \ F₁ := by
                ext y; simp only [Finset.mem_sdiff, Finset.mem_insert]
                constructor
                · rintro ⟨rfl | hyS, hnot⟩
                  · exact absurd (Or.inl rfl) hnot
                  · exact ⟨hyS, fun h => hnot (Or.inr h)⟩
                · rintro ⟨hyS, hny⟩
                  exact ⟨Or.inr hyS, fun h => h.elim (fun hyx => hnx (hyx ▸ hyS)) hny⟩
              rw [Finset.card_insert_of_notMem hnx1, hsdiff, pow_succ]; ring
            rw [h1, h2, ihS, Finset.card_insert_of_notMem hnx, pow_succ]; ring
          · intro A hA B hB hEq
            have hnxA : x ∉ A := fun h => hnx (Finset.mem_powerset.mp hA h)
            have hnxB : x ∉ B := fun h => hnx (Finset.mem_powerset.mp hB h)
            ext y; constructor <;> intro hy
            · have hy' : y ∈ insert x B := hEq ▸ Finset.mem_insert_of_mem hy
              rcases Finset.mem_insert.mp hy' with rfl | h
              · exact absurd hy hnxA
              · exact h
            · have hy' : y ∈ insert x A := hEq.symm ▸ Finset.mem_insert_of_mem hy
              rcases Finset.mem_insert.mp hy' with rfl | h
              · exact absurd hy hnxB
              · exact h
        · rw [Finset.disjoint_left]
          intro A hA hImg
          rcases Finset.mem_image.mp hImg with ⟨B, _, rfl⟩
          exact hnx (Finset.mem_powerset.mp hA (Finset.mem_insert_self x B))
    calc (nibbleDist m p_seq hp0 hp1 (t + 1)).prob _
        ≤ ∑ F₁ ∈ F.powerset, (μt.prod νt).prob _ := le_trans hmono hu
      _ ≤ ∑ F₁ ∈ F.powerset, (∑ r ∈ Finset.range t, p_seq r) ^ F₁.card * (p_seq t) ^ (F \ F₁).card :=
          Finset.sum_le_sum hterm
      _ = ((∑ r ∈ Finset.range t, p_seq r) + p_seq t) ^ F.card := hbinom F _ _
      _ = (∑ r ∈ Finset.range (t + 1), p_seq r) ^ F.card := by rw [Finset.sum_range_succ]

/-! ## Vertex Coverage & Wasted Vertex Bounds -/

/-- **Vertex survival bound (`nibble_uncovered_prob`):**
At round `t`, the probability that vertex `v` remains uncovered while `stopped = false`
is at most `exp(-t * (1 - γ_max) * ε₀)`. -/
theorem nibble_uncovered_prob {V : Type*} [Fintype V] [DecidableEq V] {m : ℕ}
    (H : Uniform3Graph V) (edgeOf : Fin m → Finset V) (hedge_inj : Function.Injective edgeOf)
    (hedge_surj : ∀ e ∈ H.edges, ∃ i : Fin m, edgeOf i = e)
    (D_seq γ_seq p_seq : ℕ → ℝ) (hp0 : ∀ r, 0 ≤ p_seq r) (hp1 : ∀ r, p_seq r ≤ 1)
    (T : ℕ) (ε₀ γ_max : ℝ) (hε₀ : 0 < ε₀) (hγ_max_lt : γ_max < 1)
    (hD_pos : ∀ r < T, 0 < D_seq r)
    (hp_def : ∀ r < T, p_seq r = ε₀ / D_seq r)
    (hγ_le : ∀ r < T, γ_seq r ≤ γ_max)
    (v : V) :
    ∀ t ≤ T,
      (nibbleDist m p_seq hp0 hp1 t).prob
          (fun ω => v ∈ (nibbleState H edgeOf D_seq γ_seq t ω).V_rem ∧
                    (nibbleState H edgeOf D_seq γ_seq t ω).stopped = false) ≤
        Real.exp (-((t : ℝ) * (1 - γ_max) * ε₀)) := by
  classical
  intro t
  induction t with
  | zero =>
    intro _
    simp only [Nat.cast_zero, zero_mul, neg_zero, Real.exp_zero]
    exact (nibbleDist m p_seq hp0 hp1 0).prob_le_one _
  | succ t ih =>
    intro htT
    have ht_lt : t < T := by omega
    let μt := nibbleDist m p_seq hp0 hp1 t
    let νt := bernoulliProd (fun _ : Fin m => p_seq t) (fun _ => hp0 t) (fun _ => hp1 t)
    let A (hist : NibbleSpace m t) : Prop :=
      let st := nibbleState H edgeOf D_seq γ_seq t hist
      v ∈ st.V_rem ∧ st.stopped = false ∧ st.degGood (D_seq t) (γ_seq t)
    let B (hist : NibbleSpace m t) (step : Fin m → Bool) : Prop :=
      let st := nibbleState H edgeOf D_seq γ_seq t hist
      ∀ i : Fin m, edgeOf i ∈ st.E_rem → v ∈ edgeOf i → step i = false
    have hsub : (μt.prod νt).prob
          (fun p => v ∈ (nibbleState H edgeOf D_seq γ_seq (t + 1) p).V_rem ∧
                    (nibbleState H edgeOf D_seq γ_seq (t + 1) p).stopped = false) ≤
        (μt.prod νt).prob (fun p => A p.1 ∧ B p.1 p.2) := by
      refine (μt.prod νt).prob_mono ?_
      rintro ⟨hist, step⟩ ⟨hv1, hns1⟩
      set st := nibbleState H edgeOf D_seq γ_seq t hist
      by_cases hstop : st.stopped = true ∨ ¬ st.degGood (D_seq t) (γ_seq t)
      · change (st.stepRound edgeOf (D_seq t) (γ_seq t) step).stopped = false at hns1
        unfold NibbleState.stepRound at hns1
        simp [hstop] at hns1
      · change v ∈ (st.stepRound edgeOf (D_seq t) (γ_seq t) step).V_rem at hv1
        unfold NibbleState.stepRound at hv1
        simp only [hstop, ↓reduceIte] at hv1
        push Not at hstop
        rcases hstop with ⟨hns, hdg⟩
        rcases Finset.mem_sdiff.mp hv1 with ⟨hv0, hnvS⟩
        refine ⟨⟨hv0, Bool.eq_false_iff.mpr hns, hdg⟩, ?_⟩
        intro i hi hvi
        by_contra hne
        have htrue : step i = true := by cases h : step i <;> simp_all
        apply hnvS
        exact Finset.mem_biUnion.mpr ⟨edgeOf i,
          Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, htrue, hi⟩, rfl⟩, hvi⟩
    have hstep_le : ∀ hist, A hist → νt.prob (fun step => B hist step) ≤ Real.exp (-((1 - γ_max) * ε₀)) := by
      intro hist ⟨hv0, _, hdg⟩
      set st := nibbleState H edgeOf D_seq γ_seq t hist
      let Iv : Finset (Fin m) := Finset.univ.filter fun i : Fin m => edgeOf i ∈ st.E_rem ∧ v ∈ edgeOf i
      have hIv_card : Iv.card = st.deg v := by
        unfold NibbleState.deg
        have hEq : st.E_rem.filter (fun e => v ∈ e) = Iv.image edgeOf := by
          ext e; simp only [Finset.mem_filter, Finset.mem_image, Iv, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨heE, hve⟩
            have heH : e ∈ H.edges := (nibbleState_inv H edgeOf D_seq γ_seq t hist).E_sub heE
            rcases hedge_surj e heH with ⟨i, rfl⟩
            exact ⟨i, ⟨heE, hve⟩, rfl⟩
          · rintro ⟨i, ⟨hiE, hvi⟩, rfl⟩; exact ⟨hiE, hvi⟩
        rw [hEq, Finset.card_image_of_injective _ hedge_inj]
      have hprob_eq : νt.prob (fun step => B hist step) = (1 - p_seq t) ^ Iv.card := by
        have heq : (fun step => B hist step) = (fun step => ∀ i ∈ Iv, step i = false) := by
          ext step; simp [B, Iv, st, and_imp]
        rw [heq, bernoulliProd_prob_all_false, Finset.prod_const]
      rw [hprob_eq, hIv_card]
      -- Bound `(1 - p_seq t) ^ st.deg v ≤ exp(-p_seq t * st.deg v) ≤ exp(-(1 - γ_max) * ε₀)`:
      have h1mp : 1 - p_seq t ≤ Real.exp (-p_seq t) := by
        linarith [Real.add_one_le_exp (-p_seq t)]
      have hpow : (1 - p_seq t) ^ st.deg v ≤ Real.exp (-((st.deg v : ℝ) * p_seq t)) := by
        calc (1 - p_seq t) ^ st.deg v
            ≤ (Real.exp (-p_seq t)) ^ st.deg v := pow_le_pow_left₀ (by linarith [hp1 t]) h1mp _
          _ = Real.exp ((st.deg v : ℝ) * (-p_seq t)) := (Real.exp_nat_mul _ _).symm
          _ = Real.exp (-((st.deg v : ℝ) * p_seq t)) := by congr 1; ring
      refine le_trans hpow (Real.exp_le_exp.mpr ?_)
      have hdeg_lo : (1 - γ_max) * D_seq t ≤ (st.deg v : ℝ) := by
        have hd := (abs_le.mp (hdg v hv0)).1
        have hγ := hγ_le t ht_lt
        have hD := hD_pos t ht_lt
        nlinarith
      have hmul : (1 - γ_max) * ε₀ ≤ (st.deg v : ℝ) * p_seq t := by
        rw [hp_def t ht_lt]
        have h1 := mul_le_mul_of_nonneg_right hdeg_lo (div_nonneg (le_of_lt hε₀) (le_of_lt (hD_pos t ht_lt)))
        have hring : (1 - γ_max) * D_seq t * (ε₀ / D_seq t) = (1 - γ_max) * ε₀ := by
          field_simp [ne_of_gt (hD_pos t ht_lt)]
        linarith
      linarith
    have hprod := FinProb.prod_prob_and_le μt νt A B (Real.exp (-((1 - γ_max) * ε₀))) hstep_le
    have hA_le : μt.prob A ≤ Real.exp (-((t : ℝ) * (1 - γ_max) * ε₀)) :=
      le_trans (μt.prob_mono fun _ h => ⟨h.1, h.2.1⟩) (ih (by omega))
    calc (nibbleDist m p_seq hp0 hp1 (t + 1)).prob _
        ≤ Real.exp (-((1 - γ_max) * ε₀)) * μt.prob A := le_trans hsub hprod
      _ ≤ Real.exp (-((1 - γ_max) * ε₀)) * Real.exp (-((t : ℝ) * (1 - γ_max) * ε₀)) :=
          mul_le_mul_of_nonneg_left hA_le (le_of_lt (Real.exp_pos _))
      _ = Real.exp (-(((t + 1 : ℕ) : ℝ) * (1 - γ_max) * ε₀)) := by
          rw [← Real.exp_add]; congr 1; push_cast; ring

/-- **Wasted vertex bound (`nibble_wasted_prob`):**
Assuming `0 ≤ γ_seq r ≤ 1/10`, the probability that vertex `v` is deleted from `V_rem`
without being covered by `M_acc` (while `stopped = false`) is at most `4 * t * ε₀²`. -/
theorem nibble_wasted_prob {V : Type*} [Fintype V] [DecidableEq V] {m : ℕ}
    (H : Uniform3Graph V) (edgeOf : Fin m → Finset V) (hedge_inj : Function.Injective edgeOf)
    (D_seq γ_seq p_seq : ℕ → ℝ) (hp0 : ∀ r, 0 ≤ p_seq r) (hp1 : ∀ r, p_seq r ≤ 1)
    (T : ℕ) (ε₀ : ℝ) (_hε₀ : 0 ≤ ε₀)
    (hD_pos : ∀ r < T, 0 < D_seq r)
    (hp_def : ∀ r < T, p_seq r = ε₀ / D_seq r)
    (hγ_le : ∀ r < T, γ_seq r ≤ (1 : ℝ) / 10)
    (v : V) :
    ∀ t ≤ T,
      (nibbleDist m p_seq hp0 hp1 t).prob
          (fun ω => v ∉ (nibbleState H edgeOf D_seq γ_seq t ω).V_rem ∧
                    (∀ e ∈ (nibbleState H edgeOf D_seq γ_seq t ω).M_acc, v ∉ e) ∧
                    (nibbleState H edgeOf D_seq γ_seq t ω).stopped = false) ≤
        4 * (t : ℝ) * ε₀ ^ 2 := by
  classical
  intro t
  induction t with
  | zero =>
    intro _
    have hz : (nibbleDist m p_seq hp0 hp1 0).prob
        (fun ω => v ∉ (nibbleState H edgeOf D_seq γ_seq 0 ω).V_rem ∧
                  (∀ e ∈ (nibbleState H edgeOf D_seq γ_seq 0 ω).M_acc, v ∉ e) ∧
                  (nibbleState H edgeOf D_seq γ_seq 0 ω).stopped = false) = 0 := by
      unfold FinProb.prob; rw [Finset.sum_filter]
      refine Finset.sum_eq_zero fun ω _ => ?_
      split_ifs with h
      · exfalso; exact h.1 (Finset.mem_univ v)
      · rfl
    rw [hz]; simp
  | succ t ih =>
    intro htT
    have ht_lt : t < T := by omega
    let μt := nibbleDist m p_seq hp0 hp1 t
    let νt := bernoulliProd (fun _ : Fin m => p_seq t) (fun _ => hp0 t) (fun _ => hp1 t)
    let Wasted (k : ℕ) (ω : NibbleSpace m k) : Prop :=
      v ∉ (nibbleState H edgeOf D_seq γ_seq k ω).V_rem ∧
      (∀ e ∈ (nibbleState H edgeOf D_seq γ_seq k ω).M_acc, v ∉ e) ∧
      (nibbleState H edgeOf D_seq γ_seq k ω).stopped = false
    let FreshWaste (p : NibbleSpace m t × (Fin m → Bool)) : Prop :=
      let st := nibbleState H edgeOf D_seq γ_seq t p.1
      (v ∈ st.V_rem ∧ st.stopped = false ∧ st.degGood (D_seq t) (γ_seq t)) ∧
      (∃ i₁ : Fin m, ∃ i₂ : Fin m,
        i₁ ≠ i₂ ∧ edgeOf i₁ ∈ st.E_rem ∧ edgeOf i₂ ∈ st.E_rem ∧
        v ∈ edgeOf i₁ ∧ ¬ Disjoint (edgeOf i₁) (edgeOf i₂) ∧
        p.2 i₁ = true ∧ p.2 i₂ = true)
    have hsplit : (μt.prod νt).prob (Wasted (t + 1)) ≤
        (μt.prod νt).prob (fun p => Wasted t p.1 ∨ FreshWaste p) := by
      refine (μt.prod νt).prob_mono ?_
      rintro ⟨hist, step⟩ ⟨hnv1, hnM1, hns1⟩
      set st := nibbleState H edgeOf D_seq γ_seq t hist
      by_cases hstop : st.stopped = true ∨ ¬ st.degGood (D_seq t) (γ_seq t)
      · change (st.stepRound edgeOf (D_seq t) (γ_seq t) step).stopped = false at hns1
        unfold NibbleState.stepRound at hns1
        simp [hstop] at hns1
      · change v ∉ (st.stepRound edgeOf (D_seq t) (γ_seq t) step).V_rem at hnv1
        change ∀ e ∈ (st.stepRound edgeOf (D_seq t) (γ_seq t) step).M_acc, v ∉ e at hnM1
        unfold NibbleState.stepRound at hnv1 hnM1
        simp only [hstop, ↓reduceIte] at hnv1 hnM1
        push Not at hstop
        rcases hstop with ⟨hns, hdg⟩
        by_cases hv0 : v ∈ st.V_rem
        · right
          refine ⟨⟨hv0, Bool.eq_false_iff.mpr hns, hdg⟩, ?_⟩
          -- Since `v ∈ st.V_rem` and `v ∉ st.V_rem \ S.biUnion id`, `v ∈ S.biUnion id`:
          have hvS : v ∈ (st.sampledSet edgeOf step).biUnion id := by
            by_contra hnot; exact hnv1 (Finset.mem_sdiff.mpr ⟨hv0, hnot⟩)
          rcases Finset.mem_biUnion.mp hvS with ⟨e₁, he₁S, hve₁⟩
          -- And `e₁ ∉ M_new` (otherwise `v ∈ e₁ ∈ M_acc ∪ M_new`, contradicting `hnM1`):
          have he₁_not_iso : e₁ ∉ st.isolatedSet edgeOf step := fun h =>
            hnM1 e₁ (Finset.mem_union_right _ h) hve₁
          have hex2 : ∃ e₂ ∈ st.sampledSet edgeOf step, e₂ ≠ e₁ ∧ ¬ Disjoint e₁ e₂ := by
            by_contra hall
            push Not at hall
            exact he₁_not_iso ((NibbleState.mem_isolatedSet edgeOf st step e₁).mpr ⟨he₁S, hall⟩)
          rcases hex2 with ⟨e₂, he₂S, hne21, hndisj⟩
          rcases Finset.mem_image.mp he₁S with ⟨i₁, hi₁, rfl⟩
          rcases Finset.mem_image.mp he₂S with ⟨i₂, hi₂, rfl⟩
          refine ⟨i₁, i₂, fun h => hne21 (congrArg edgeOf h.symm),
            (Finset.mem_filter.mp hi₁).2.2, (Finset.mem_filter.mp hi₂).2.2,
            hve₁, hndisj, (Finset.mem_filter.mp hi₁).2.1, (Finset.mem_filter.mp hi₂).2.1⟩
        · left
          exact ⟨hv0, fun e he => hnM1 e (Finset.mem_union_left _ he), Bool.eq_false_iff.mpr hns⟩
    -- Bound the first term `(μt.prod νt).prob (fun p => Wasted t p.1) = μt.prob (Wasted t)`:
    have hfirst : (μt.prod νt).prob (fun p => Wasted t p.1) = μt.prob (Wasted t) := by
      rw [FinProb.prod_prob, FinProb.prob_eq_expect_ite μt (Wasted t)]
      unfold FinProb.expect
      refine Finset.sum_congr rfl fun hist _ => ?_
      congr 1
      dsimp only
      rw [FinProb.prob_eq_expect_ite]
      by_cases h : Wasted t hist
      · simp only [h, ↓reduceIte]; simpa [FinProb.expect] using νt.sum_one
      · simp only [h, ↓reduceIte]; simp [FinProb.expect]
    -- Bound the second term `FreshWaste`:
    have hfresh : (μt.prod νt).prob FreshWaste ≤ 4 * ε₀ ^ 2 := by
      have hstep : ∀ hist,
          (v ∈ (nibbleState H edgeOf D_seq γ_seq t hist).V_rem ∧
           (nibbleState H edgeOf D_seq γ_seq t hist).stopped = false ∧
           (nibbleState H edgeOf D_seq γ_seq t hist).degGood (D_seq t) (γ_seq t)) →
          νt.prob (fun step =>
            ∃ i₁ : Fin m, ∃ i₂ : Fin m,
              i₁ ≠ i₂ ∧ edgeOf i₁ ∈ (nibbleState H edgeOf D_seq γ_seq t hist).E_rem ∧
              edgeOf i₂ ∈ (nibbleState H edgeOf D_seq γ_seq t hist).E_rem ∧
              v ∈ edgeOf i₁ ∧ ¬ Disjoint (edgeOf i₁) (edgeOf i₂) ∧
              step i₁ = true ∧ step i₂ = true) ≤ 4 * ε₀ ^ 2 := by
        intro hist ⟨hv0, _, hdg⟩
        set st := nibbleState H edgeOf D_seq γ_seq t hist
        have hinv := nibbleState_inv H edgeOf D_seq γ_seq t hist
        let Pairs : Finset (Fin m × Fin m) :=
          Finset.univ.filter fun q =>
            q.1 ≠ q.2 ∧ edgeOf q.1 ∈ st.E_rem ∧ edgeOf q.2 ∈ st.E_rem ∧
            v ∈ edgeOf q.1 ∧ ¬ Disjoint (edgeOf q.1) (edgeOf q.2)
        have hEq : (fun step : Fin m → Bool =>
            ∃ i₁ : Fin m, ∃ i₂ : Fin m,
              i₁ ≠ i₂ ∧ edgeOf i₁ ∈ st.E_rem ∧ edgeOf i₂ ∈ st.E_rem ∧
              v ∈ edgeOf i₁ ∧ ¬ Disjoint (edgeOf i₁) (edgeOf i₂) ∧
              step i₁ = true ∧ step i₂ = true) =
            (fun step => ∃ q ∈ Pairs, step q.1 = true ∧ step q.2 = true) := by
          ext step; simp [Pairs]; tauto
        rw [hEq]
        have hu := νt.prob_exists_le_sum Pairs (fun q step => step q.1 = true ∧ step q.2 = true)
        have heach : ∀ q ∈ Pairs, νt.prob (fun step => step q.1 = true ∧ step q.2 = true) = (p_seq t) ^ 2 := by
          intro q hq
          have hne : q.1 ≠ q.2 := (Finset.mem_filter.mp hq).2.1
          have heq2 : (fun step : Fin m → Bool => step q.1 = true ∧ step q.2 = true) =
              (fun step => ∀ i ∈ ({q.1, q.2} : Finset (Fin m)), step i = true) := by
            ext step; simp
          rw [heq2, bernoulliProd_prob_all_true, Finset.prod_pair hne]; ring
        -- Count `Pairs.card ≤ st.deg v * (3 * max_{u ∈ V_rem} st.deg u)`:
        have hcard_le : (Pairs.card : ℝ) ≤ 3 * ((1 + γ_seq t) * D_seq t) ^ 2 := by
          let I1 : Finset (Fin m) := Finset.univ.filter fun i => edgeOf i ∈ st.E_rem ∧ v ∈ edgeOf i
          have hI1_card : I1.card ≤ st.deg v := by
            unfold NibbleState.deg
            refine Finset.card_le_card_of_injOn edgeOf
              (fun i hi => Finset.mem_filter.mpr (Finset.mem_filter.mp hi).2)
              (fun _ _ _ _ h => hedge_inj h)
          have hdeg_ub : ∀ u ∈ st.V_rem, (st.deg u : ℝ) ≤ (1 + γ_seq t) * D_seq t := fun u hu => by
            linarith [(abs_le.mp (hdg u hu)).2]
          have hpair_sub : Pairs ⊆ I1.biUnion fun i₁ =>
              (Finset.univ.filter fun i₂ => edgeOf i₂ ∈ st.E_rem ∧ ¬ Disjoint (edgeOf i₁) (edgeOf i₂)).image
                fun i₂ => (i₁, i₂) := by
            intro q hq
            rcases Finset.mem_filter.mp hq with ⟨_, _, h1E, h2E, hv1, hnd⟩
            exact Finset.mem_biUnion.mpr ⟨q.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1E, hv1⟩,
              Finset.mem_image.mpr ⟨q.2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2E, hnd⟩, rfl⟩⟩
          have hnbr_le : ∀ i₁ ∈ I1,
              ((Finset.univ.filter fun i₂ => edgeOf i₂ ∈ st.E_rem ∧ ¬ Disjoint (edgeOf i₁) (edgeOf i₂)).card : ℝ) ≤
                3 * ((1 + γ_seq t) * D_seq t) := by
            intro i₁ hi₁
            have h1E : edgeOf i₁ ∈ st.E_rem := (Finset.mem_filter.mp hi₁).2.1
            have h1H : edgeOf i₁ ∈ H.edges := hinv.E_sub h1E
            have hsub2 : (Finset.univ.filter fun i₂ => edgeOf i₂ ∈ st.E_rem ∧ ¬ Disjoint (edgeOf i₁) (edgeOf i₂)) ⊆
                (edgeOf i₁).biUnion fun u => Finset.univ.filter fun i₂ => edgeOf i₂ ∈ st.E_rem ∧ u ∈ edgeOf i₂ := by
              intro i₂ hi₂
              rcases Finset.mem_filter.mp hi₂ with ⟨_, h2E, hnd⟩
              rcases Finset.not_disjoint_iff.mp hnd with ⟨u, hu1, hu2⟩
              exact Finset.mem_biUnion.mpr ⟨u, hu1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2E, hu2⟩⟩
            have hnat : (Finset.univ.filter fun i₂ => edgeOf i₂ ∈ st.E_rem ∧ ¬ Disjoint (edgeOf i₁) (edgeOf i₂)).card ≤
                ∑ u ∈ edgeOf i₁, st.deg u := by
              refine le_trans (Finset.card_le_card hsub2) (le_trans Finset.card_biUnion_le ?_)
              refine Finset.sum_le_sum fun u _ => ?_
              unfold NibbleState.deg
              exact Finset.card_le_card_of_injOn edgeOf
                (fun i hi => Finset.mem_filter.mpr (Finset.mem_filter.mp hi).2)
                (fun _ _ _ _ h => hedge_inj h)
            calc ((Finset.univ.filter _).card : ℝ)
                ≤ ∑ u ∈ edgeOf i₁, (st.deg u : ℝ) := by exact_mod_cast hnat
              _ ≤ ∑ _u ∈ edgeOf i₁, ((1 + γ_seq t) * D_seq t) :=
                  Finset.sum_le_sum fun u hu => hdeg_ub u (hinv.E_in_V _ h1E u hu)
              _ = ((edgeOf i₁).card : ℝ) * ((1 + γ_seq t) * D_seq t) := by
                  rw [Finset.sum_const, nsmul_eq_mul]
              _ = 3 * ((1 + γ_seq t) * D_seq t) := by rw [H.card_three _ h1H]; norm_num
          have hP_le : (Pairs.card : ℝ) ≤
              ∑ i₁ ∈ I1, ((Finset.univ.filter fun i₂ => edgeOf i₂ ∈ st.E_rem ∧ ¬ Disjoint (edgeOf i₁) (edgeOf i₂)).card : ℝ) := by
            have hnat : Pairs.card ≤ ∑ i₁ ∈ I1,
                (Finset.univ.filter fun i₂ => edgeOf i₂ ∈ st.E_rem ∧ ¬ Disjoint (edgeOf i₁) (edgeOf i₂)).card := by
              refine le_trans (Finset.card_le_card hpair_sub) (le_trans Finset.card_biUnion_le ?_)
              exact Finset.sum_le_sum fun i₁ _ => Finset.card_image_le
            exact_mod_cast hnat
          calc (Pairs.card : ℝ)
              ≤ ∑ _i₁ ∈ I1, (3 * ((1 + γ_seq t) * D_seq t)) := le_trans hP_le (Finset.sum_le_sum hnbr_le)
            _ = (I1.card : ℝ) * (3 * ((1 + γ_seq t) * D_seq t)) := by rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ ((1 + γ_seq t) * D_seq t) * (3 * ((1 + γ_seq t) * D_seq t)) := by
                have hI1r : (I1.card : ℝ) ≤ (1 + γ_seq t) * D_seq t :=
                  le_trans (by exact_mod_cast hI1_card) (hdeg_ub v hv0)
                have hnn : 0 ≤ 3 * ((1 + γ_seq t) * D_seq t) := by
                  have := hdeg_ub v hv0; linarith [Nat.cast_nonneg (α := ℝ) (st.deg v)]
                exact mul_le_mul_of_nonneg_right hI1r hnn
            _ = 3 * ((1 + γ_seq t) * D_seq t) ^ 2 := by ring
        calc νt.prob (fun step => ∃ q ∈ Pairs, step q.1 = true ∧ step q.2 = true)
            ≤ ∑ q ∈ Pairs, νt.prob (fun step => step q.1 = true ∧ step q.2 = true) := hu
          _ = (Pairs.card : ℝ) * (p_seq t) ^ 2 := by
              rw [Finset.sum_congr rfl heach, Finset.sum_const, nsmul_eq_mul]
          _ ≤ (3 * ((1 + γ_seq t) * D_seq t) ^ 2) * (p_seq t) ^ 2 :=
              mul_le_mul_of_nonneg_right hcard_le (sq_nonneg _)
          _ = 3 * (1 + γ_seq t) ^ 2 * ε₀ ^ 2 := by
              rw [hp_def t ht_lt]; field_simp [ne_of_gt (hD_pos t ht_lt)]
          _ ≤ 4 * ε₀ ^ 2 := by
              have hγ1 : 1 + γ_seq t ≤ 11 / 10 := by linarith [hγ_le t ht_lt]
              have hγ0 : 0 ≤ 1 + γ_seq t := by
                have hD := hD_pos t ht_lt
                have := (abs_le.mp (hdg v hv0)).2
                have hnn : (0 : ℝ) ≤ (st.deg v : ℝ) := Nat.cast_nonneg _
                nlinarith
              have hsq : (1 + γ_seq t) ^ 2 ≤ (11 / 10 : ℝ) ^ 2 := pow_le_pow_left₀ hγ0 hγ1 2
              nlinarith [sq_nonneg ε₀]
      let PreW (hist : NibbleSpace m t) : Prop :=
        v ∈ (nibbleState H edgeOf D_seq γ_seq t hist).V_rem ∧
        (nibbleState H edgeOf D_seq γ_seq t hist).stopped = false ∧
        (nibbleState H edgeOf D_seq γ_seq t hist).degGood (D_seq t) (γ_seq t)
      have hprod := FinProb.prod_prob_and_le μt νt PreW
        (fun hist step => ∃ i₁ : Fin m, ∃ i₂ : Fin m,
          i₁ ≠ i₂ ∧ edgeOf i₁ ∈ (nibbleState H edgeOf D_seq γ_seq t hist).E_rem ∧
          edgeOf i₂ ∈ (nibbleState H edgeOf D_seq γ_seq t hist).E_rem ∧
          v ∈ edgeOf i₁ ∧ ¬ Disjoint (edgeOf i₁) (edgeOf i₂) ∧
          step i₁ = true ∧ step i₂ = true)
        (4 * ε₀ ^ 2) hstep
      have hle1 : μt.prob PreW ≤ 1 := μt.prob_le_one PreW
      have h4nn : 0 ≤ 4 * ε₀ ^ 2 := by positivity
      calc (μt.prod νt).prob FreshWaste ≤ 4 * ε₀ ^ 2 * μt.prob PreW := hprod
        _ ≤ 4 * ε₀ ^ 2 * 1 := mul_le_mul_of_nonneg_left hle1 h4nn
        _ = 4 * ε₀ ^ 2 := mul_one _
    have hor := (μt.prod νt).prob_or_le (fun p => Wasted t p.1) FreshWaste
    have hih := ih (by omega)
    calc (nibbleDist m p_seq hp0 hp1 (t + 1)).prob (Wasted (t + 1))
        ≤ (μt.prod νt).prob (fun p => Wasted t p.1) + (μt.prod νt).prob FreshWaste := le_trans hsplit hor
      _ ≤ 4 * (t : ℝ) * ε₀ ^ 2 + 4 * ε₀ ^ 2 := by rw [hfirst]; linarith
      _ = 4 * ((t + 1 : ℕ) : ℝ) * ε₀ ^ 2 := by push_cast; ring

end NibbleMachine

end Bermond
