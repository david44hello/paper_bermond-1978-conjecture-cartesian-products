-- Copyright (C) Dave Goel 2026--now.
-- SPDX-License-Identifier: Apache-2.0
module

public import Bermond.Defs.NearComplete
public import Bermond.Proofs.ProbTools
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Section 6: Regular Typical Orientation (Lemma 6.4)

Self-contained proof of Lemma 6.4 (`lem:orientation`):
every sufficiently large almost-complete `2h`-regular simple graph `U` admits an
exactly `h`-regular `(ε, t)`-typical orientation `D`.

## Proof Outline
1. Transfer to `Fin n` via `Fintype.equivFin W`.
2. Orient each undirected edge of `U` independently and uniformly at random on the
   product Bernoulli space `Fin n × Fin n → Bool` (`orientOf U ω`).
3. Apply `bernoulliProd_block_hoeffding` simultaneously to all disjoint pairs
   `(S⁻, S⁺)` with `1 ≤ |S⁻ ∪ S⁺| ≤ t' := max t 2` at linear deviation `δ_deg * n`,
   combining with the `j = 1` case `S⁻ = {v}, S⁺ = ∅` for vertex out-degrees.
   The union bound over at most `(2n + 1)^{t'}` pairs beats `exp(-(δ_deg² / 2) * n)`
   for `n ≥ n₁`, yielding an initial orientation `D₀`.
4. Run a deterministic capped directed `2`-path reversal loop (`x → z → y` reversed
   to `y → z → x`, capping middle-vertex uses at `M = ⌈cap * n⌉`) by induction on
   the total out-degree excess `Φ(D) = ∑_v (d⁺_D(v) - h)_+`. Upon termination at
   `Φ(D) = 0`, `D` is `h`-regular and every common signed neighborhood has drifted
   by less than `(margin / 2) * n`, establishing `(ε, t)`-typicality.
-/

@[expose] public section

namespace Bermond

section OrientationHelpers

/-! ## Random Orientation on `Fin n` -/

/-- Canonical coordinate `(min u v, max u v)` for an unordered pair `{u, v}` in `Fin n`. -/
private def edgeCoord {n : ℕ} (u v : Fin n) : Fin n × Fin n :=
  if u < v then (u, v) else (v, u)

/-- Given `v` and an edge coordinate `p = edgeCoord u v`, recover `u`. -/
private def otherEnd {n : ℕ} (v : Fin n) (p : Fin n × Fin n) : Fin n :=
  if p.1 = v then p.2 else p.1

private lemma edgeCoord_symm {n : ℕ} (u v : Fin n) : edgeCoord u v = edgeCoord v u := by
  unfold edgeCoord
  rcases lt_trichotomy u v with h | rfl | h
  · have h' : ¬ v < u := not_lt.mpr (le_of_lt h)
    simp only [h, h', ↓reduceIte]
  · simp
  · have h' : ¬ u < v := not_lt.mpr (le_of_lt h)
    simp only [h, h', ↓reduceIte]

private lemma otherEnd_edgeCoord {n : ℕ} {u v : Fin n} (hne : u ≠ v) :
    otherEnd v (edgeCoord u v) = u := by
  unfold otherEnd edgeCoord
  rcases lt_trichotomy u v with h | rfl | h
  · have huv : u ≠ v := ne_of_lt h
    simp only [h, ↓reduceIte, huv]
  · exact absurd rfl hne
  · simp only [not_lt.mpr (le_of_lt h), ↓reduceIte]

private lemma edgeCoord_mem_pair {n : ℕ} (u v : Fin n) :
    (edgeCoord u v).1 = u ∨ (edgeCoord u v).1 = v := by
  unfold edgeCoord; split_ifs <;> simp

private lemma edgeCoord_snd_mem_pair {n : ℕ} (u v : Fin n) :
    (edgeCoord u v).2 = u ∨ (edgeCoord u v).2 = v := by
  unfold edgeCoord; split_ifs <;> simp

private lemma edgeCoord_eq_imp_mem {n : ℕ} {u₁ v₁ u₂ v₂ : Fin n}
    (h : edgeCoord u₁ v₁ = edgeCoord u₂ v₂) :
    v₁ = u₂ ∨ v₁ = v₂ := by
  unfold edgeCoord at h
  split_ifs at h with h1 h2 h2
  · exact Or.inr (congrArg Prod.snd h)
  · exact Or.inl (congrArg Prod.snd h)
  · exact Or.inl (congrArg Prod.fst h)
  · exact Or.inr (congrArg Prod.fst h)

/-- Orientation of a simple graph `U` on `Fin n` induced by `ω : Fin n × Fin n → Bool`. -/
private def orientOf {n : ℕ} (U : SimpleGraph (Fin n)) (ω : Fin n × Fin n → Bool) :
    Digraph (Fin n) where
  Adj u v := U.Adj u v ∧ (if u < v then ω (u, v) = true else ω (v, u) = false)
  loopless v h := U.loopless.irrefl v h.1

private lemma orientOf_isOrientationOf {n : ℕ} (U : SimpleGraph (Fin n))
    (ω : Fin n × Fin n → Bool) :
    (orientOf U ω).IsOrientationOf U := by
  refine ⟨?_, ?_⟩
  · intro u v huv hvu
    rcases lt_trichotomy u v with hlt | rfl | hgt
    · have h1 : ω (u, v) = true := by simpa [orientOf, hlt] using huv.2
      have h2 : ω (u, v) = false := by simpa [orientOf, not_lt.mpr (le_of_lt hlt)] using hvu.2
      rw [h1] at h2; cases h2
    · exact U.loopless.irrefl u huv.1
    · have h1 : ω (v, u) = false := by simpa [orientOf, not_lt.mpr (le_of_lt hgt)] using huv.2
      have h2 : ω (v, u) = true := by simpa [orientOf, hgt] using hvu.2
      rw [h1] at h2; cases h2
  · ext u v
    constructor
    · intro h; rcases h with h | h
      · exact h.1
      · exact h.1.symm
    · intro huv
      rcases lt_trichotomy u v with hlt | rfl | hgt
      · cases hω : ω (u, v)
        · right; exact ⟨huv.symm, by simp [not_lt.mpr (le_of_lt hlt), hω]⟩
        · left; exact ⟨huv, by simp [hlt, hω]⟩
      · exact absurd huv (U.loopless.irrefl u)
      · cases hω : ω (v, u)
        · left; exact ⟨huv, by simp [not_lt.mpr (le_of_lt hgt), hω]⟩
        · right; exact ⟨huv.symm, by simp [hgt, hω]⟩

private lemma orientOf_adj_iff_bit {n : ℕ} (U : SimpleGraph (Fin n))
    (ω : Fin n × Fin n → Bool) {u v : Fin n} (huv : U.Adj u v) :
    (orientOf U ω).Adj u v ↔ ω (edgeCoord u v) = decide (u < v) := by
  unfold orientOf edgeCoord
  rcases lt_trichotomy u v with hlt | rfl | hgt
  · simp [huv, hlt]
  · exact absurd huv (U.loopless.irrefl u)
  · simp [huv, not_lt.mpr (le_of_lt hgt)]

/-! ## Elementary Real & Combinatorial Bounds -/

private lemma pow_div_factorial_le_exp {x : ℝ} (hx : 0 ≤ x) (k : ℕ) :
    x ^ k / (k.factorial : ℝ) ≤ Real.exp x := by
  have hsum := Real.sum_le_exp_of_nonneg hx (k + 1)
  have hmem : k ∈ Finset.range (k + 1) := Finset.mem_range.mpr (Nat.lt_succ_self k)
  have hle : x ^ k / (k.factorial : ℝ) ≤ ∑ i ∈ Finset.range (k + 1), x ^ i / (i.factorial : ℝ) :=
    Finset.single_le_sum (fun i _ => div_nonneg (pow_nonneg hx i) (Nat.cast_nonneg _)) hmem
  exact le_trans hle hsum

private lemma pow_sub_pow_ge_mul_pow {a b : ℝ} (hb : 0 ≤ b) (hba : b ≤ a) :
    ∀ j : ℕ, 1 ≤ j → (a - b) * a ^ (j - 1) ≤ a ^ j - b ^ j := by
  intro j hj
  induction j with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => simp
    | succ m =>
      have hm : 1 ≤ m + 1 := by omega
      have ih' := ih hm
      have ha : 0 ≤ a := le_trans hb hba
      have hbk : b ^ (m + 1) ≤ a ^ (m + 1) := pow_le_pow_left₀ hb hba (m + 1)
      calc (a - b) * a ^ (m + 1)
          = a * ((a - b) * a ^ m) := by ring
        _ ≤ a * (a ^ (m + 1) - b ^ (m + 1)) :=
            mul_le_mul_of_nonneg_left (by simpa using ih') ha
        _ = a ^ (m + 2) - a * b ^ (m + 1) := by ring
        _ ≤ a ^ (m + 2) - b * b ^ (m + 1) := by
            have : b * b ^ (m + 1) ≤ a * b ^ (m + 1) :=
              mul_le_mul_of_nonneg_right hba (pow_nonneg hb (m + 1))
            linarith
        _ = a ^ (m + 2) - b ^ (m + 2) := by ring

/-- Common undirected neighborhood of `S` in `U`. -/
private noncomputable def commonUndirNbrs {n : ℕ} (U : SimpleGraph (Fin n))
    (S : Finset (Fin n)) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter fun v => ∀ u ∈ S, U.Adj u v

private lemma commonUndirNbrs_card_ge {n h : ℕ} (U : SimpleGraph (Fin n))
    (h2h_le : 2 * h ≤ n)
    (hreg : ∀ v : Fin n, (U.neighborSet v).ncard = 2 * h)
    (S : Finset (Fin n)) :
    (n : ℝ) - (S.card : ℝ) * ((n : ℝ) - 2 * (h : ℝ)) ≤
      ((commonUndirNbrs U S).card : ℝ) := by
  classical
  have hcomp : Finset.univ \ commonUndirNbrs U S ⊆
      S.biUnion (fun u => Finset.univ.filter fun v => ¬ U.Adj u v) := by
    intro v hv
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, commonUndirNbrs,
      Finset.mem_filter] at hv
    push Not at hv
    rcases hv with ⟨u, hu, hna⟩
    exact Finset.mem_biUnion.mpr ⟨u, hu, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hna⟩⟩
  have hnonadj : ∀ u : Fin n, (Finset.univ.filter fun v => ¬ U.Adj u v).card = n - 2 * h := by
    intro u
    have hadj_card : (Finset.univ.filter fun v => U.Adj u v).card = 2 * h := by
      have hset : ((Finset.univ.filter fun v => U.Adj u v : Finset (Fin n)) : Set (Fin n)) =
          U.neighborSet u := by
        ext v; simp [SimpleGraph.mem_neighborSet]
      have hnc := hreg u
      rw [← hset, Set.ncard_coe_finset] at hnc
      exact hnc
    have htot := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
      (p := fun v => U.Adj u v)
    simp only [Finset.card_univ, Fintype.card_fin] at htot
    omega
  have hdiff_le : (Finset.univ \ commonUndirNbrs U S).card ≤ S.card * (n - 2 * h) := by
    calc (Finset.univ \ commonUndirNbrs U S).card
        ≤ (S.biUnion (fun u => Finset.univ.filter fun v => ¬ U.Adj u v)).card :=
          Finset.card_le_card hcomp
      _ ≤ ∑ u ∈ S, (Finset.univ.filter fun v => ¬ U.Adj u v).card := Finset.card_biUnion_le
      _ = ∑ _u ∈ S, (n - 2 * h) := Finset.sum_congr rfl fun u _ => hnonadj u
      _ = S.card * (n - 2 * h) := by simp
  have hsdiff : (Finset.univ \ commonUndirNbrs U S).card = n - (commonUndirNbrs U S).card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _)]
    simp
  have hle_n : (commonUndirNbrs U S).card ≤ n := by
    simpa using Finset.card_le_univ (commonUndirNbrs U S)
  have hnat : n ≤ (commonUndirNbrs U S).card + S.card * (n - 2 * h) := by omega
  have hreal : (n : ℝ) ≤ ((commonUndirNbrs U S).card : ℝ) +
      (S.card : ℝ) * ((n - 2 * h : ℕ) : ℝ) := by exact_mod_cast hnat
  rw [Nat.cast_sub h2h_le] at hreal
  push_cast at hreal
  linarith

/-- Disjoint pairs `(S⁻, S⁺)` with `1 ≤ |S⁻ ∪ S⁺| ≤ t'`. -/
private def validPairs (n t' : ℕ) : Finset (Finset (Fin n) × Finset (Fin n)) :=
  (Finset.univ ×ˢ Finset.univ).filter fun p =>
    Disjoint p.1 p.2 ∧ 1 ≤ (p.1 ∪ p.2).card ∧ (p.1 ∪ p.2).card ≤ t'

private lemma validPairs_card_le (n t' : ℕ) :
    (validPairs n t').card ≤ (2 * n + 1) ^ t' := by
  classical
  let decode : (Fin t' → Option (Fin n × Bool)) → Finset (Fin n) × Finset (Fin n) := fun f =>
    (Finset.univ.filter fun v => ∃ i : Fin t', f i = some (v, true),
     Finset.univ.filter fun v => ∃ i : Fin t', f i = some (v, false))
  have hsub : validPairs n t' ⊆ Finset.univ.image decode := by
    intro p hp
    rcases (Finset.mem_filter.mp hp).2 with ⟨hdisj, _, hle⟩
    let S := p.1 ∪ p.2
    let e : Fin S.card ≃ {v // v ∈ S} := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
    let f : Fin t' → Option (Fin n × Bool) := fun i =>
      if hi : i.1 < S.card then
        let v := (e ⟨i.1, hi⟩).1
        some (v, decide (v ∈ p.1))
      else none
    refine Finset.mem_image.mpr ⟨f, Finset.mem_univ _, ?_⟩
    apply Prod.ext
    · ext v
      simp only [decode, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨i, hi⟩
        dsimp only [f] at hi
        split_ifs at hi with hlt
        · simp only [Option.some.injEq, Prod.mk.injEq] at hi
          rcases hi with ⟨rfl, hdec⟩
          exact of_decide_eq_true hdec
      · intro hv
        have hvS : v ∈ S := Finset.mem_union_left p.2 hv
        let idx := e.symm ⟨v, hvS⟩
        refine ⟨⟨idx.1, lt_of_lt_of_le idx.2 hle⟩, ?_⟩
        dsimp only [f]
        have hlt : idx.1 < S.card := idx.2
        simp only [hlt, ↓reduceDIte]
        have heq : (e ⟨idx.1, hlt⟩).1 = v := by
          have : e idx = ⟨v, hvS⟩ := e.apply_symm_apply ⟨v, hvS⟩
          exact congrArg Subtype.val this
        simp [heq, hv]
    · ext v
      simp only [decode, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨i, hi⟩
        dsimp only [f] at hi
        split_ifs at hi with hlt
        · simp only [Option.some.injEq, Prod.mk.injEq] at hi
          rcases hi with ⟨rfl, hdec⟩
          have hvS : (e ⟨i.1, hlt⟩).1 ∈ S := (e ⟨i.1, hlt⟩).2
          have hnot1 : (e ⟨i.1, hlt⟩).1 ∉ p.1 := of_decide_eq_false hdec
          rcases Finset.mem_union.mp hvS with h1 | h2
          · exact absurd h1 hnot1
          · exact h2
      · intro hv
        have hvS : v ∈ S := Finset.mem_union_right p.1 hv
        have hnot1 : v ∉ p.1 := Finset.disjoint_right.mp hdisj hv
        let idx := e.symm ⟨v, hvS⟩
        refine ⟨⟨idx.1, lt_of_lt_of_le idx.2 hle⟩, ?_⟩
        dsimp only [f]
        have hlt : idx.1 < S.card := idx.2
        simp only [hlt, ↓reduceDIte]
        have heq : (e ⟨idx.1, hlt⟩).1 = v := by
          have : e idx = ⟨v, hvS⟩ := e.apply_symm_apply ⟨v, hvS⟩
          exact congrArg Subtype.val this
        simp [heq, hnot1]
  calc (validPairs n t').card
      ≤ (Finset.univ.image decode).card := Finset.card_le_card hsub
    _ ≤ (Finset.univ : Finset (Fin t' → Option (Fin n × Bool))).card := Finset.card_image_le
    _ = Fintype.card (Fin t' → Option (Fin n × Bool)) := Finset.card_univ
    _ = (2 * n + 1) ^ t' := by
        simp only [Fintype.card_pi, Fintype.card_option, Fintype.card_prod,
          Fintype.card_fin, Fintype.card_bool, Finset.prod_const, Finset.card_univ]
        ring

/-! ## Concentration of Random Orientation `orientOf U ω` -/

private lemma random_orientation_pair_hoeffding {n : ℕ} (U : SimpleGraph (Fin n))
    (S_minus S_plus : Finset (Fin n)) (hdisj : Disjoint S_minus S_plus)
    (hTpos : 0 < (commonUndirNbrs U (S_minus ∪ S_plus)).card)
    {δ : ℝ} (hδ : 0 < δ) :
    let μ := bernoulliProd (fun _ : Fin n × Fin n => (1 : ℝ) / 2)
      (fun _ => by norm_num) (fun _ => by norm_num)
    let T := commonUndirNbrs U (S_minus ∪ S_plus)
    let j := (S_minus ∪ S_plus).card
    μ.prob (fun ω =>
      δ ≤ |((orientOf U ω).commonSignedCount S_minus S_plus : ℝ) -
        (T.card : ℝ) * ((1 : ℝ) / 2) ^ j|) ≤
      2 * Real.exp (-(δ ^ 2) / (2 * (n : ℝ))) := by
  classical
  intro μ T j
  let S := S_minus ∪ S_plus
  let B : Fin n → Finset (Fin n × Fin n) := fun v => S.image (fun u => edgeCoord u v)
  let tgt : Fin n → (Fin n × Fin n) → Bool := fun v p =>
    if otherEnd v p ∈ S_minus then decide (otherEnd v p < v) else decide (v < otherEnd v p)
  have hv_not_mem : ∀ v ∈ T, v ∉ S := by
    intro v hv hmem
    have h := (Finset.mem_filter.mp hv).2 v hmem
    exact U.loopless.irrefl v h
  have hB_disj : (T : Set (Fin n)).PairwiseDisjoint B := by
    intro v₁ hv₁ v₂ hv₂ hne
    change Disjoint (B v₁) (B v₂)
    rw [Finset.disjoint_left]
    intro p hp₁ hp₂
    rcases Finset.mem_image.mp hp₁ with ⟨u₁, hu₁, rfl⟩
    rcases Finset.mem_image.mp hp₂ with ⟨u₂, hu₂, heq⟩
    rcases edgeCoord_eq_imp_mem heq.symm with h1 | h2
    · exact hv_not_mem v₁ hv₁ (h1 ▸ hu₂)
    · exact hne h2
  have hB_card : ∀ v ∈ T, (B v).card = j := by
    intro v hv
    apply Finset.card_image_of_injOn
    intro u₁ hu₁ u₂ hu₂ heq
    have h1 : u₁ ≠ v := fun h => hv_not_mem v hv (h ▸ hu₁)
    have h2 : u₂ ≠ v := fun h => hv_not_mem v hv (h ▸ hu₂)
    have := congrArg (otherEnd v) heq
    rw [otherEnd_edgeCoord h1, otherEnd_edgeCoord h2] at this
    exact this
  have hq_eq : ∀ v ∈ T,
      (∏ _p ∈ B v, (if tgt v _p then ((1 : ℝ) / 2) else 1 - (1 : ℝ) / 2)) = ((1 : ℝ) / 2) ^ j := by
    intro v hv
    have hterm : ∀ p ∈ B v, (if tgt v p then ((1 : ℝ) / 2) else 1 - (1 : ℝ) / 2) = (1 : ℝ) / 2 := by
      intro p _; split_ifs <;> norm_num
    rw [Finset.prod_congr rfl hterm, Finset.prod_const, hB_card v hv]
  have hind_iff : ∀ (ω : Fin n × Fin n → Bool) (v : Fin n), v ∈ T →
      ((∀ p ∈ B v, ω p = tgt v p) ↔
        ((∀ u ∈ S_minus, (orientOf U ω).Adj u v) ∧ (∀ w ∈ S_plus, (orientOf U ω).Adj v w))) := by
    intro ω v hv
    have hadj_all : ∀ u ∈ S, U.Adj u v := (Finset.mem_filter.mp hv).2
    constructor
    · intro hall
      refine ⟨fun u hu => ?_, fun w hw => ?_⟩
      · have huS : u ∈ S := Finset.mem_union_left S_plus hu
        have huv : U.Adj u v := hadj_all u huS
        have hne : u ≠ v := huv.ne
        have hp := hall (edgeCoord u v) (Finset.mem_image_of_mem _ huS)
        rw [orientOf_adj_iff_bit U ω huv]
        simpa [tgt, otherEnd_edgeCoord hne, hu] using hp
      · have hwS : w ∈ S := Finset.mem_union_right S_minus hw
        have hwv : U.Adj w v := hadj_all w hwS
        have hvw : U.Adj v w := hwv.symm
        have hne : w ≠ v := hwv.ne
        have hnot : w ∉ S_minus := Finset.disjoint_right.mp hdisj hw
        have hp := hall (edgeCoord w v) (Finset.mem_image_of_mem _ hwS)
        rw [orientOf_adj_iff_bit U ω hvw, edgeCoord_symm]
        simpa [tgt, otherEnd_edgeCoord hne, hnot] using hp
    · rintro ⟨hm, hp⟩ p hpB
      rcases Finset.mem_image.mp hpB with ⟨u, huS, rfl⟩
      have huv : U.Adj u v := hadj_all u huS
      have hne : u ≠ v := huv.ne
      simp only [tgt, otherEnd_edgeCoord hne]
      by_cases hu1 : u ∈ S_minus
      · simp only [hu1, ↓reduceIte]
        exact (orientOf_adj_iff_bit U ω huv).mp (hm u hu1)
      · simp only [hu1, ↓reduceIte]
        have hu2 : u ∈ S_plus := by
          rcases Finset.mem_union.mp huS with h1 | h2
          · exact absurd h1 hu1
          · exact h2
        rw [edgeCoord_symm]
        exact (orientOf_adj_iff_bit U ω huv.symm).mp (hp u hu2)
  have hcount_eq : ∀ ω,
      ((orientOf U ω).commonSignedCount S_minus S_plus : ℝ) - (T.card : ℝ) * ((1 : ℝ) / 2) ^ j =
      ∑ v ∈ T, ((if ∀ p ∈ B v, ω p = tgt v p then (1 : ℝ) else 0) -
        ∏ p ∈ B v, if tgt v p then (1 : ℝ) / 2 else 1 - (1 : ℝ) / 2) := by
    intro ω
    have hfilt : Finset.univ.filter (fun v : Fin n =>
          (∀ u ∈ S_minus, (orientOf U ω).Adj u v) ∧ (∀ w ∈ S_plus, (orientOf U ω).Adj v w)) =
        T.filter (fun v => ∀ p ∈ B v, ω p = tgt v p) := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hm, hp⟩
        have hvT : v ∈ T := by
          simp only [T, commonUndirNbrs, Finset.mem_filter, Finset.mem_univ, true_and]
          intro u huS
          rcases Finset.mem_union.mp huS with h1 | h2
          · exact (hm u h1).1
          · exact (hp u h2).1.symm
        exact ⟨hvT, (hind_iff ω v hvT).mpr ⟨hm, hp⟩⟩
      · rintro ⟨hvT, hall⟩
        exact (hind_iff ω v hvT).mp hall
    have hsum1 : ∑ v ∈ T, (if ∀ p ∈ B v, ω p = tgt v p then (1 : ℝ) else 0) =
        ((orientOf U ω).commonSignedCount S_minus S_plus : ℝ) := by
      have hcard_eq : (T.filter fun v => ∀ p ∈ B v, ω p = tgt v p).card =
          (orientOf U ω).commonSignedCount S_minus S_plus := by
        unfold Digraph.commonSignedCount
        rw [← hfilt]; congr 1; ext v; simp
      rw [← hcard_eq, Finset.sum_boole]
    have hsum2 : ∑ v ∈ T, (∏ p ∈ B v, if tgt v p then (1 : ℝ) / 2 else 1 - (1 : ℝ) / 2) =
        (T.card : ℝ) * ((1 : ℝ) / 2) ^ j := by
      rw [Finset.sum_congr rfl hq_eq, Finset.sum_const, nsmul_eq_mul]
    rw [Finset.sum_sub_distrib, hsum1, hsum2]
  have hbh := bernoulliProd_block_hoeffding (fun _ : Fin n × Fin n => (1 : ℝ) / 2)
    (fun _ => by norm_num) (fun _ => by norm_num) T hTpos B hB_disj tgt hδ
  have hT_le_n : (T.card : ℝ) ≤ (n : ℝ) := by
    have : T.card ≤ n := by simpa using Finset.card_le_univ T
    exact_mod_cast this
  have hTpos_r : (0 : ℝ) < (T.card : ℝ) := by exact_mod_cast hTpos
  have hexp_mono : Real.exp (-(δ ^ 2) / (2 * (T.card : ℝ))) ≤
      Real.exp (-(δ ^ 2) / (2 * (n : ℝ))) := by
    apply Real.exp_le_exp.mpr
    have hdiv : δ ^ 2 / (2 * (n : ℝ)) ≤ δ ^ 2 / (2 * (T.card : ℝ)) := by
      apply div_le_div_of_nonneg_left (sq_nonneg δ) (by positivity)
      linarith
    rw [neg_div, neg_div]
    linarith
  have hpeq : μ.prob (fun ω =>
      δ ≤ |((orientOf U ω).commonSignedCount S_minus S_plus : ℝ) -
        (T.card : ℝ) * ((1 : ℝ) / 2) ^ j|) =
      μ.prob (fun ω => δ ≤ |∑ v ∈ T, ((if ∀ p ∈ B v, ω p = tgt v p then (1 : ℝ) else 0) -
        ∏ p ∈ B v, if tgt v p then (1 : ℝ) / 2 else 1 - (1 : ℝ) / 2)|) := by
    congr 1; funext ω; rw [hcount_eq ω]
  rw [hpeq]
  exact le_trans hbh (by linarith)

/-! ## Deterministic Capped `2`-Path Reversal Loop -/

/-- Reverse the directed `2`-path `x → z → y` to `y → z → x` in `D` (requires `x ≠ z`, `z ≠ y`). -/
private def reverseTwoPath {n : ℕ} (D : Digraph (Fin n)) (x z y : Fin n) : Digraph (Fin n) where
  Adj u v :=
    u ≠ v ∧ ((D.Adj u v ∧ ¬ ((u = x ∧ v = z) ∨ (u = z ∧ v = y))) ∨
      ((u = z ∧ v = x) ∨ (u = y ∧ v = z)))
  loopless _ h := h.1 rfl

/-- Total out-degree excess `Φ(D) = ∑_v (d⁺_D(v) - h)_+`. -/
private noncomputable def outExcess {n : ℕ} (D : Digraph (Fin n)) (h : ℕ) : ℕ :=
  ∑ v : Fin n, (D.outDeg v - h)

/-- Set of neighbors of `v` whose arc orientation differs between `D₀` and `D`. -/
private noncomputable def changedNbrs {n : ℕ} (D₀ D : Digraph (Fin n)) (v : Fin n) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter fun w => (D.Adj v w ↔ ¬ D₀.Adj v w) ∨ (D.Adj w v ↔ ¬ D₀.Adj w v)

private lemma reverseTwoPath_isOrientationOf {n : ℕ} {U : SimpleGraph (Fin n)}
    {D : Digraph (Fin n)} (hD : D.IsOrientationOf U)
    {x z y : Fin n} (hxz : D.Adj x z) (hzy : D.Adj z y) (hxy : x ≠ y) :
    (reverseTwoPath D x z y).IsOrientationOf U := by
  have hne_xz : x ≠ z := fun h => D.loopless x (h ▸ hxz)
  have hne_zy : z ≠ y := fun h => D.loopless z (h ▸ hzy)
  have huxz : U.Adj x z := by rw [← hD.2]; exact Or.inl hxz
  have huzy : U.Adj z y := by rw [← hD.2]; exact Or.inl hzy
  refine ⟨?_, ?_⟩
  · intro u v huv hvu
    rcases huv.2 with ⟨hDuv, hnot1⟩ | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rcases hvu.2 with ⟨hDvu, _⟩ | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact hD.1 u v hDuv hDvu
      · exact hnot1 (Or.inl ⟨rfl, rfl⟩)
      · exact hnot1 (Or.inr ⟨rfl, rfl⟩)
    · rcases hvu.2 with ⟨_, hnot2⟩ | (⟨h1, _⟩ | ⟨h1, _⟩)
      · exact hnot2 (Or.inl ⟨rfl, rfl⟩)
      · exact hne_xz h1
      · exact hxy h1
    · rcases hvu.2 with ⟨_, hnot2⟩ | (⟨_, h2⟩ | ⟨h1, _⟩)
      · exact hnot2 (Or.inr ⟨rfl, rfl⟩)
      · exact hxy h2.symm
      · exact hne_zy h1
  · ext u v
    constructor
    · intro h; rcases h with h | h
      · rcases h.2 with ⟨hDuv, _⟩ | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · rw [← hD.2]; exact Or.inl hDuv
        · exact huxz.symm
        · exact huzy.symm
      · rcases h.2 with ⟨hDvu, _⟩ | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · rw [← hD.2]; exact Or.inr hDvu
        · exact huxz
        · exact huzy
    · intro huv
      have hne : u ≠ v := huv.ne
      by_cases h1 : (u = z ∧ v = x) ∨ (u = y ∧ v = z)
      · exact Or.inl ⟨hne, Or.inr h1⟩
      · by_cases h2 : (v = z ∧ u = x) ∨ (v = y ∧ u = z)
        · exact Or.inr ⟨hne.symm, Or.inr h2⟩
        · rw [← hD.2] at huv
          rcases huv with hDuv | hDvu
          · exact Or.inl ⟨hne, Or.inl ⟨hDuv, by tauto⟩⟩
          · exact Or.inr ⟨hne.symm, Or.inl ⟨hDvu, by tauto⟩⟩

private lemma reverseTwoPath_outDeg {n : ℕ} {D : Digraph (Fin n)} (hOri : D.IsOriented)
    {x z y : Fin n} (hxz : D.Adj x z) (hzy : D.Adj z y) (hxy : x ≠ y) :
    (reverseTwoPath D x z y).outDeg x = D.outDeg x - 1 ∧
    (reverseTwoPath D x z y).outDeg y = D.outDeg y + 1 ∧
    (reverseTwoPath D x z y).outDeg z = D.outDeg z ∧
    (∀ v : Fin n, v ≠ x → v ≠ y → v ≠ z → (reverseTwoPath D x z y).outDeg v = D.outDeg v) := by
  classical
  have hne_xz : x ≠ z := fun h => D.loopless x (h ▸ hxz)
  have hne_zy : z ≠ y := fun h => D.loopless z (h ▸ hzy)
  have hnot_yz : ¬ D.Adj y z := hOri z y hzy
  have hnot_zx : ¬ D.Adj z x := hOri x z hxz
  have hD'x : Finset.univ.filter (fun w => (reverseTwoPath D x z y).Adj x w) =
      (Finset.univ.filter fun w => D.Adj x w).erase z := by
    ext w
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
    dsimp only [reverseTwoPath]
    constructor
    · rintro ⟨_, ⟨hD, hnot⟩ | (⟨h1, _⟩ | ⟨h1, _⟩)⟩
      · exact ⟨fun h => hnot (Or.inl ⟨rfl, h⟩), hD⟩
      · exact absurd h1 hne_xz
      · exact absurd h1 hxy
    · rintro ⟨hwz, hD⟩
      exact ⟨fun h => D.loopless x (h ▸ hD), Or.inl ⟨hD, fun h => h.elim (fun h => hwz h.2) (fun h => hne_xz h.1)⟩⟩
  have hD'y : Finset.univ.filter (fun w => (reverseTwoPath D x z y).Adj y w) =
      insert z (Finset.univ.filter fun w => D.Adj y w) := by
    ext w
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    dsimp only [reverseTwoPath]
    constructor
    · rintro ⟨_, ⟨hD, _⟩ | (⟨h1, _⟩ | ⟨_, rfl⟩)⟩
      · exact Or.inr hD
      · exact absurd h1 hne_zy.symm
      · exact Or.inl rfl
    · rintro (rfl | hD)
      · exact ⟨hne_zy.symm, Or.inr (Or.inr ⟨rfl, rfl⟩)⟩
      · exact ⟨fun h => D.loopless y (h ▸ hD), Or.inl ⟨hD, fun h => h.elim (fun h => hxy h.1.symm) (fun h => hne_zy h.1.symm)⟩⟩
  have hD'z : Finset.univ.filter (fun w => (reverseTwoPath D x z y).Adj z w) =
      insert x ((Finset.univ.filter fun w => D.Adj z w).erase y) := by
    ext w
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_erase]
    dsimp only [reverseTwoPath]
    constructor
    · rintro ⟨_, ⟨hD, hnot⟩ | (⟨_, rfl⟩ | ⟨h1, _⟩)⟩
      · exact Or.inr ⟨fun h => hnot (Or.inr ⟨rfl, h⟩), hD⟩
      · exact Or.inl rfl
      · exact absurd h1 hne_zy
    · rintro (rfl | ⟨hwy, hD⟩)
      · exact ⟨hne_xz.symm, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
      · exact ⟨fun h => D.loopless z (h ▸ hD), Or.inl ⟨hD, fun h => h.elim (fun h => hne_xz h.1.symm) (fun h => hwy h.2)⟩⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold Digraph.outDeg
    have hz_mem : z ∈ Finset.univ.filter (fun w => D.Adj x w) := by simp [hxz]
    calc (@Finset.filter (Fin n) (fun w => (reverseTwoPath D x z y).Adj x w)
            (Classical.decPred _) Finset.univ).card
        = (Finset.univ.filter (fun w => (reverseTwoPath D x z y).Adj x w)).card := by congr 1
      _ = ((Finset.univ.filter fun w => D.Adj x w).erase z).card := by rw [hD'x]
      _ = (Finset.univ.filter fun w => D.Adj x w).card - 1 := Finset.card_erase_of_mem hz_mem
      _ = (@Finset.filter (Fin n) (fun w => D.Adj x w) (Classical.decPred _) Finset.univ).card - 1 := by
          congr 2
  · unfold Digraph.outDeg
    have hz_not : z ∉ Finset.univ.filter (fun w => D.Adj y w) := by simp [hnot_yz]
    calc (@Finset.filter (Fin n) (fun w => (reverseTwoPath D x z y).Adj y w)
            (Classical.decPred _) Finset.univ).card
        = (Finset.univ.filter (fun w => (reverseTwoPath D x z y).Adj y w)).card := by congr 1
      _ = (insert z (Finset.univ.filter fun w => D.Adj y w)).card := by rw [hD'y]
      _ = (Finset.univ.filter fun w => D.Adj y w).card + 1 := Finset.card_insert_of_notMem hz_not
      _ = (@Finset.filter (Fin n) (fun w => D.Adj y w) (Classical.decPred _) Finset.univ).card + 1 := by
          congr 2
  · unfold Digraph.outDeg
    have hy_mem : y ∈ Finset.univ.filter (fun w => D.Adj z w) := by simp [hzy]
    have hx_not : x ∉ (Finset.univ.filter fun w => D.Adj z w).erase y := by
      simp [hnot_zx]
    have hpos : 1 ≤ (Finset.univ.filter fun w => D.Adj z w).card :=
      Finset.card_pos.mpr ⟨y, hy_mem⟩
    calc (@Finset.filter (Fin n) (fun w => (reverseTwoPath D x z y).Adj z w)
            (Classical.decPred _) Finset.univ).card
        = (Finset.univ.filter (fun w => (reverseTwoPath D x z y).Adj z w)).card := by congr 1
      _ = (insert x ((Finset.univ.filter fun w => D.Adj z w).erase y)).card := by rw [hD'z]
      _ = ((Finset.univ.filter fun w => D.Adj z w).erase y).card + 1 := Finset.card_insert_of_notMem hx_not
      _ = (Finset.univ.filter fun w => D.Adj z w).card - 1 + 1 := by rw [Finset.card_erase_of_mem hy_mem]
      _ = (Finset.univ.filter fun w => D.Adj z w).card := by omega
      _ = (@Finset.filter (Fin n) (fun w => D.Adj z w) (Classical.decPred _) Finset.univ).card := by
          congr 1
  · intro v hvx hvy hvz
    unfold Digraph.outDeg
    have hfilt : (@Finset.filter (Fin n) (fun w => (reverseTwoPath D x z y).Adj v w)
          (Classical.decPred _) Finset.univ) =
        (@Finset.filter (Fin n) (fun w => D.Adj v w) (Classical.decPred _) Finset.univ) := by
      ext w
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      dsimp only [reverseTwoPath]
      constructor
      · rintro ⟨_, ⟨hD, _⟩ | (⟨h1, _⟩ | ⟨h1, _⟩)⟩
        · exact hD
        · exact absurd h1 hvz
        · exact absurd h1 hvy
      · intro hD
        exact ⟨fun h => D.loopless v (h ▸ hD), Or.inl ⟨hD, by tauto⟩⟩
    rw [hfilt]

private lemma reverseTwoPath_changedNbrs {n : ℕ} (D₀ D : Digraph (Fin n))
    {x z y : Fin n} (hxy : x ≠ y) (hxz : x ≠ z) (hzy : z ≠ y) :
    (changedNbrs D₀ (reverseTwoPath D x z y) x ⊆ insert z (changedNbrs D₀ D x)) ∧
    (changedNbrs D₀ (reverseTwoPath D x z y) y ⊆ insert z (changedNbrs D₀ D y)) ∧
    (changedNbrs D₀ (reverseTwoPath D x z y) z ⊆ insert x (insert y (changedNbrs D₀ D z))) ∧
    (∀ v : Fin n, v ≠ x → v ≠ y → v ≠ z →
      changedNbrs D₀ (reverseTwoPath D x z y) v = changedNbrs D₀ D v) := by
  classical
  have hsame : ∀ u v : Fin n,
      ¬ (u = x ∧ v = z) → ¬ (u = z ∧ v = y) → ¬ (u = z ∧ v = x) → ¬ (u = y ∧ v = z) →
      ((reverseTwoPath D x z y).Adj u v ↔ D.Adj u v) := by
    intro u v h1 h2 h3 h4
    dsimp only [reverseTwoPath]
    constructor
    · rintro ⟨_, ⟨hD, _⟩ | (h | h)⟩
      · exact hD
      · exact absurd h h3
      · exact absurd h h4
    · intro hD
      exact ⟨fun h => D.loopless u (h ▸ hD), Or.inl ⟨hD, by tauto⟩⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro w hw
    by_cases hwz : w = z
    · exact Finset.mem_insert.mpr (Or.inl hwz)
    · refine Finset.mem_insert.mpr (Or.inr ?_)
      simp only [changedNbrs, Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
      rwa [hsame x w (by tauto) (by tauto) (by tauto) (by tauto),
           hsame w x (by tauto) (by tauto) (by tauto) (by tauto)] at hw
  · intro w hw
    by_cases hwz : w = z
    · exact Finset.mem_insert.mpr (Or.inl hwz)
    · refine Finset.mem_insert.mpr (Or.inr ?_)
      simp only [changedNbrs, Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
      rwa [hsame y w (by tauto) (by tauto) (by tauto) (by tauto),
           hsame w y (by tauto) (by tauto) (by tauto) (by tauto)] at hw
  · intro w hw
    by_cases hwx : w = x
    · exact Finset.mem_insert.mpr (Or.inl hwx)
    · by_cases hwy : w = y
      · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_insert.mpr (Or.inl hwy)))
      · refine Finset.mem_insert.mpr (Or.inr (Finset.mem_insert.mpr (Or.inr ?_)))
        simp only [changedNbrs, Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
        rwa [hsame z w (by tauto) (by tauto) (by tauto) (by tauto),
             hsame w z (by tauto) (by tauto) (by tauto) (by tauto)] at hw
  · intro v hvx hvy hvz
    ext w
    simp only [changedNbrs, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [hsame v w (by tauto) (by tauto) (by tauto) (by tauto),
        hsame w v (by tauto) (by tauto) (by tauto) (by tauto)]

private lemma orientation_sum_outDeg_eq {n h : ℕ} {U : SimpleGraph (Fin n)}
    (hreg : ∀ v : Fin n, (U.neighborSet v).ncard = 2 * h)
    {D : Digraph (Fin n)} (hD : D.IsOrientationOf U) :
    ∑ v : Fin n, D.outDeg v = n * h := by
  classical
  have hsum_deg : ∀ v : Fin n, D.outDeg v + D.inDeg v = 2 * h := by
    intro v
    have hdisj : Disjoint (Finset.univ.filter fun w => D.Adj v w)
        (Finset.univ.filter fun w => D.Adj w v) := by
      rw [Finset.disjoint_left]
      intro w hw1 hw2
      exact hD.1 v w (Finset.mem_filter.mp hw1).2 (Finset.mem_filter.mp hw2).2
    have hunion : ((Finset.univ.filter fun w => D.Adj v w) ∪
        (Finset.univ.filter fun w => D.Adj w v) : Finset (Fin n)) =
        Finset.univ.filter fun w => U.Adj v w := by
      ext w
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [← hD.2]; rfl
    have hcard_u : (Finset.univ.filter fun w => U.Adj v w).card = 2 * h := by
      have hset : ((Finset.univ.filter fun w => U.Adj v w : Finset (Fin n)) : Set (Fin n)) =
          U.neighborSet v := by
        ext w; simp [SimpleGraph.mem_neighborSet]
      have hnc := hreg v
      rw [← hset, Set.ncard_coe_finset] at hnc
      exact hnc
    have hadd := Finset.card_union_of_disjoint hdisj
    rw [hunion, hcard_u] at hadd
    unfold Digraph.outDeg Digraph.inDeg
    have h1 : (@Finset.filter (Fin n) (fun w => D.Adj v w) (Classical.decPred _) Finset.univ).card =
        (Finset.univ.filter fun w => D.Adj v w).card := by congr 1
    have h2 : (@Finset.filter (Fin n) (fun w => D.Adj w v) (Classical.decPred _) Finset.univ).card =
        (Finset.univ.filter fun w => D.Adj w v).card := by congr 1
    omega
  have hsum_eq : ∑ v : Fin n, D.outDeg v = ∑ v : Fin n, D.inDeg v := by
    unfold Digraph.outDeg Digraph.inDeg
    have h1 : ∀ v : Fin n,
        (@Finset.filter (Fin n) (fun w => D.Adj v w) (Classical.decPred _) Finset.univ).card =
          ∑ w : Fin n, if D.Adj v w then 1 else 0 := fun v => by rw [Finset.card_filter]
    have h2 : ∀ v : Fin n,
        (@Finset.filter (Fin n) (fun u => D.Adj u v) (Classical.decPred _) Finset.univ).card =
          ∑ u : Fin n, if D.Adj u v then 1 else 0 := fun v => by rw [Finset.card_filter]
    simp_rw [h1, h2]
    exact Finset.sum_comm
  have htot : (∑ v : Fin n, D.outDeg v) + (∑ v : Fin n, D.inDeg v) = n * (2 * h) := by
    rw [← Finset.sum_add_distrib]
    simp_rw [hsum_deg]
    simp
  have hmul : n * (2 * h) = 2 * (n * h) := by ring
  omega

private lemma orientation_isRegular_of_outExcess_zero {n h : ℕ} {U : SimpleGraph (Fin n)}
    (hreg : ∀ v : Fin n, (U.neighborSet v).ncard = 2 * h)
    {D : Digraph (Fin n)} (hD : D.IsOrientationOf U) (hΦ : outExcess D h = 0) :
    D.IsRegular h := by
  classical
  have hle : ∀ v : Fin n, D.outDeg v ≤ h := by
    intro v
    have h0 : D.outDeg v - h = 0 :=
      (Finset.sum_eq_zero_iff.mp hΦ) v (Finset.mem_univ v)
    omega
  have hsum := orientation_sum_outDeg_eq hreg hD
  have hout : ∀ v : Fin n, D.outDeg v = h := by
    intro v
    by_contra hne
    have hlt : D.outDeg v < h := lt_of_le_of_ne (hle v) hne
    have hlt_sum : ∑ w : Fin n, D.outDeg w < ∑ _w : Fin n, h :=
      Finset.sum_lt_sum (fun w _ => hle w) ⟨v, Finset.mem_univ v, hlt⟩
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hlt_sum
    omega
  intro v
  have hdisj : Disjoint (Finset.univ.filter fun w => D.Adj v w)
      (Finset.univ.filter fun w => D.Adj w v) := by
    rw [Finset.disjoint_left]
    intro w hw1 hw2
    exact hD.1 v w (Finset.mem_filter.mp hw1).2 (Finset.mem_filter.mp hw2).2
  have hunion : ((Finset.univ.filter fun w => D.Adj v w) ∪
      (Finset.univ.filter fun w => D.Adj w v) : Finset (Fin n)) =
      Finset.univ.filter fun w => U.Adj v w := by
    ext w
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [← hD.2]; rfl
  have hcard_u : (Finset.univ.filter fun w => U.Adj v w).card = 2 * h := by
    have hset : ((Finset.univ.filter fun w => U.Adj v w : Finset (Fin n)) : Set (Fin n)) =
        U.neighborSet v := by
      ext w; simp [SimpleGraph.mem_neighborSet]
    have hnc := hreg v
    rw [← hset, Set.ncard_coe_finset] at hnc
    exact hnc
  have hadd := Finset.card_union_of_disjoint hdisj
  rw [hunion, hcard_u] at hadd
  have hv := hout v
  unfold Digraph.outDeg at hv
  unfold Digraph.outDeg Digraph.inDeg
  have h1 : (@Finset.filter (Fin n) (fun w => D.Adj v w) (Classical.decPred _) Finset.univ).card =
      (Finset.univ.filter fun w => D.Adj v w).card := by congr 1
  have h2 : (@Finset.filter (Fin n) (fun w => D.Adj w v) (Classical.decPred _) Finset.univ).card =
      (Finset.univ.filter fun w => D.Adj w v).card := by congr 1
  exact ⟨hv, by omega⟩

private lemma exists_lt_of_outExcess_pos {n h : ℕ} {U : SimpleGraph (Fin n)}
    (hreg : ∀ v : Fin n, (U.neighborSet v).ncard = 2 * h)
    {D : Digraph (Fin n)} (hD : D.IsOrientationOf U) (hΦ : 0 < outExcess D h) :
    ∃ x y : Fin n, h < D.outDeg x ∧ D.outDeg y < h := by
  have hx : ∃ x : Fin n, h < D.outDeg x := by
    by_contra hall
    push Not at hall
    have h0 : outExcess D h = 0 := Finset.sum_eq_zero fun v _ => Nat.sub_eq_zero_of_le (hall v)
    omega
  rcases hx with ⟨x, hx⟩
  have hy : ∃ y : Fin n, D.outDeg y < h := by
    by_contra hall
    push Not at hall
    have hsum := orientation_sum_outDeg_eq hreg hD
    have hgt : ∑ _v : Fin n, h < ∑ v : Fin n, D.outDeg v :=
      Finset.sum_lt_sum (fun v _ => hall v) ⟨x, Finset.mem_univ x, hx⟩
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hgt
    omega
  rcases hy with ⟨y, hy⟩
  exact ⟨x, y, hx, hy⟩

/-- Deterministic capped `2`-path reversal loop: starting from `D₀` with bounded
degree discrepancy `K_deg`, cap `M`, and initial directed `2`-path count strictly
exceeding `2 * (K_deg + 2 * M) + Φ(D₀) / M`, produces an `h`-regular orientation `D`
with `|(changedNbrs D₀ D v)| ≤ K_deg + 2 * M` for every `v`. -/
private lemma repair_orientation_regular {n h K_deg M : ℕ} {U : SimpleGraph (Fin n)}
    (hreg : ∀ v : Fin n, (U.neighborSet v).ncard = 2 * h)
    (D₀ : Digraph (Fin n)) (hD₀ : D₀.IsOrientationOf U)
    (hM_pos : 0 < M)
    (hdeg₀ : ∀ v : Fin n, D₀.outDeg v ≤ h + K_deg ∧ h ≤ D₀.outDeg v + K_deg)
    (h2paths : ∀ x y : Fin n, x ≠ y →
      2 * (K_deg + 2 * M) + outExcess D₀ h / M < D₀.commonSignedCount {x} {y}) :
    ∃ D : Digraph (Fin n),
      D.IsOrientationOf U ∧
      D.IsRegular h ∧
      ∀ v : Fin n, (changedNbrs D₀ D v).card ≤ K_deg + 2 * M := by
  classical
  -- Induction on remaining excess `Φ`:
  have hstep : ∀ (rem : ℕ) (D : Digraph (Fin n)) (midUses : Fin n → ℕ),
      outExcess D h = rem →
      D.IsOrientationOf U →
      (∀ v, midUses v ≤ M) →
      (∑ v, midUses v) + outExcess D h = outExcess D₀ h →
      (∀ v, (D₀.outDeg v ≥ h → h ≤ D.outDeg v ∧ D.outDeg v ≤ D₀.outDeg v) ∧
            (D₀.outDeg v ≤ h → D₀.outDeg v ≤ D.outDeg v ∧ D.outDeg v ≤ h)) →
      (∀ v, (changedNbrs D₀ D v).card ≤
        (if D₀.outDeg v ≥ h then D₀.outDeg v - D.outDeg v else D.outDeg v - D₀.outDeg v) +
        2 * midUses v) →
      ∃ D_fin : Digraph (Fin n),
        D_fin.IsOrientationOf U ∧
        D_fin.IsRegular h ∧
        ∀ v : Fin n, (changedNbrs D₀ D_fin v).card ≤ K_deg + 2 * M := by
    intro rem
    induction rem with
    | zero =>
      intro D midUses hΦ hD hmid _ hmono hchg
      refine ⟨D, hD, orientation_isRegular_of_outExcess_zero hreg hD hΦ, fun v => ?_⟩
      have h1 := hchg v
      have h2 := hmid v
      have h3 := hdeg₀ v
      have h4 := hmono v
      by_cases hge : D₀.outDeg v ≥ h
      · simp only [hge, ↓reduceIte] at h1
        have := h4.1 hge; omega
      · simp only [hge, ↓reduceIte] at h1
        have := h4.2 (by omega); omega
    | succ r ih =>
      intro D midUses hΦ hD hmid hsum hmono hchg
      have hΦpos : 0 < outExcess D h := by omega
      obtain ⟨x, y, hx, hy⟩ := exists_lt_of_outExcess_pos hreg hD hΦpos
      have hxy : x ≠ y := fun h => by subst h; omega
      -- Bound changed neighbors at `x`, `y` and saturated middle vertices:
      have hchg_le : ∀ v : Fin n, (changedNbrs D₀ D v).card ≤ K_deg + 2 * M := by
        intro v
        have h1 := hchg v; have h2 := hmid v; have h3 := hdeg₀ v; have h4 := hmono v
        by_cases hge : D₀.outDeg v ≥ h
        · simp only [hge, ↓reduceIte] at h1; have := h4.1 hge; omega
        · simp only [hge, ↓reduceIte] at h1; have := h4.2 (by omega); omega
      let sat := Finset.univ.filter fun z : Fin n => midUses z = M
      have hsat_card : sat.card ≤ outExcess D₀ h / M := by
        have hmul : sat.card * M ≤ ∑ z : Fin n, midUses z := by
          calc sat.card * M = ∑ _z ∈ sat, M := by simp
            _ = ∑ z ∈ sat, midUses z :=
                Finset.sum_congr rfl fun z hz => (Finset.mem_filter.mp hz).2.symm
            _ ≤ ∑ z : Fin n, midUses z :=
                Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
        have hle : sat.card * M ≤ outExcess D₀ h := by omega
        exact (Nat.le_div_iff_mul_le hM_pos).mpr hle
      let init2 := Finset.univ.filter fun z : Fin n =>
        (∀ u ∈ ({x} : Finset (Fin n)), D₀.Adj u z) ∧ (∀ w ∈ ({y} : Finset (Fin n)), D₀.Adj z w)
      have hinit2_card : init2.card = D₀.commonSignedCount {x} {y} := by
        unfold Digraph.commonSignedCount; congr 1; ext v; simp [init2]
      let bad := changedNbrs D₀ D x ∪ changedNbrs D₀ D y ∪ sat
      have hbad_lt : bad.card < init2.card := by
        have h1 : bad.card ≤ (changedNbrs D₀ D x).card + (changedNbrs D₀ D y).card + sat.card :=
          le_trans (Finset.card_union_le _ _)
            (Nat.add_le_add_right (Finset.card_union_le _ _) _)
        have h2 := h2paths x y hxy
        have hx' := hchg_le x
        have hy' := hchg_le y
        omega
      obtain ⟨z, hz_init, hz_not_bad⟩ := Finset.exists_mem_notMem_of_card_lt_card hbad_lt
      have hz_init' := (Finset.mem_filter.mp hz_init).2
      have hD0_xz : D₀.Adj x z := hz_init'.1 x (Finset.mem_singleton_self x)
      have hD0_zy : D₀.Adj z y := hz_init'.2 y (Finset.mem_singleton_self y)
      have hz_nx : z ∉ changedNbrs D₀ D x := fun h =>
        hz_not_bad (Finset.mem_union_left _ (Finset.mem_union_left _ h))
      have hz_ny : z ∉ changedNbrs D₀ D y := fun h =>
        hz_not_bad (Finset.mem_union_left _ (Finset.mem_union_right _ h))
      have hz_nsat : z ∉ sat := fun h =>
        hz_not_bad (Finset.mem_union_right _ h)
      have hD_xz : D.Adj x z := by
        simp only [changedNbrs, Finset.mem_filter, Finset.mem_univ, true_and] at hz_nx
        push Not at hz_nx
        exact hz_nx.1.elim (fun h => h.1) (fun h => absurd hD0_xz h.2)
      have hD_zy : D.Adj z y := by
        simp only [changedNbrs, Finset.mem_filter, Finset.mem_univ, true_and] at hz_ny
        push Not at hz_ny
        exact hz_ny.2.elim (fun h => h.1) (fun h => absurd hD0_zy h.2)
      have hz_ltM : midUses z < M := by
        have hle := hmid z
        have hne : midUses z ≠ M := by simpa [sat] using hz_nsat
        omega
      have hne_xz : x ≠ z := fun h => D.loopless x (h ▸ hD_xz)
      have hne_zy : z ≠ y := fun h => D.loopless z (h ▸ hD_zy)
      -- Step to `D' = reverseTwoPath D x z y` and `midUses'`:
      let D' := reverseTwoPath D x z y
      let midUses' : Fin n → ℕ := fun v => if v = z then midUses z + 1 else midUses v
      have hD' : D'.IsOrientationOf U := reverseTwoPath_isOrientationOf hD hD_xz hD_zy hxy
      obtain ⟨hout_x, hout_y, hout_z, hout_other⟩ :=
        reverseTwoPath_outDeg hD.1 hD_xz hD_zy hxy
      have hΦ' : outExcess D' h = r := by
        have hdiff : outExcess D' h + 1 = outExcess D h := by
          unfold outExcess
          have hx_mem : x ∈ (Finset.univ : Finset (Fin n)) := Finset.mem_univ x
          rw [← Finset.add_sum_erase _ _ hx_mem, ← Finset.add_sum_erase _ _ hx_mem]
          have hrest : ∑ v ∈ Finset.univ.erase x, (D'.outDeg v - h) =
              ∑ v ∈ Finset.univ.erase x, (D.outDeg v - h) := by
            refine Finset.sum_congr rfl fun v hv => ?_
            have hvx : v ≠ x := (Finset.mem_erase.mp hv).1
            by_cases hvy : v = y
            · subst hvy; rw [hout_y]; omega
            · by_cases hvz : v = z
              · subst hvz; rw [hout_z]
              · rw [hout_other v hvx hvy hvz]
          rw [hrest, hout_x]; omega
        omega
      have hmid' : ∀ v, midUses' v ≤ M := by
        intro v; dsimp only [midUses']; split_ifs with hv
        · subst hv; omega
        · exact hmid v
      have hsum' : (∑ v, midUses' v) + outExcess D' h = outExcess D₀ h := by
        have hmsum : ∑ v : Fin n, midUses' v = (∑ v : Fin n, midUses v) + 1 := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ z),
              ← Finset.add_sum_erase _ _ (Finset.mem_univ z)]
          have hrest : ∑ v ∈ Finset.univ.erase z, midUses' v =
              ∑ v ∈ Finset.univ.erase z, midUses v := by
            refine Finset.sum_congr rfl fun v hv => ?_
            have hvz : v ≠ z := (Finset.mem_erase.mp hv).1
            simp [midUses', hvz]
          rw [hrest]; simp [midUses']; omega
        omega
      have hmono' : ∀ v, (D₀.outDeg v ≥ h → h ≤ D'.outDeg v ∧ D'.outDeg v ≤ D₀.outDeg v) ∧
            (D₀.outDeg v ≤ h → D₀.outDeg v ≤ D'.outDeg v ∧ D'.outDeg v ≤ h) := by
        intro v
        have hv0 := hmono v
        by_cases hvx : v = x
        · subst hvx; rw [hout_x]
          constructor
          · intro hge; have := hv0.1 hge; omega
          · intro hle; have := hv0.2 hle; omega
        · by_cases hvy : v = y
          · subst hvy; rw [hout_y]
            constructor
            · intro hge; have := hv0.1 hge; omega
            · intro hle; have := hv0.2 hle; omega
          · by_cases hvz : v = z
            · subst hvz; rw [hout_z]; exact hv0
            · rw [hout_other v hvx hvy hvz]; exact hv0
      obtain ⟨hcx, hcy, hcz, hcother⟩ := reverseTwoPath_changedNbrs D₀ D hxy hne_xz hne_zy
      have hchg' : ∀ v, (changedNbrs D₀ D' v).card ≤
          (if D₀.outDeg v ≥ h then D₀.outDeg v - D'.outDeg v else D'.outDeg v - D₀.outDeg v) +
          2 * midUses' v := by
        intro v
        have hcv := hchg v
        have hv0 := hmono v
        by_cases hvx : v = x
        · subst v
          have hge : D₀.outDeg x ≥ h := by
            by_contra hlt; have := hv0.2 (by omega); omega
          have hmid_eq : midUses' x = midUses x := by simp [midUses', hne_xz]
          have hcard : (changedNbrs D₀ D' x).card ≤ (changedNbrs D₀ D x).card + 1 :=
            le_trans (Finset.card_le_card hcx) (Finset.card_insert_le _ _)
          simp only [hge, ↓reduceIte] at hcv ⊢
          rw [hout_x, hmid_eq]
          have := hv0.1 hge; omega
        · by_cases hvy : v = y
          · subst v
            have hnotge : ¬ (D₀.outDeg y ≥ h) := by
              intro hge; have := hv0.1 hge; omega
            have hmid_eq : midUses' y = midUses y := by simp [midUses', hne_zy.symm]
            have hcard : (changedNbrs D₀ D' y).card ≤ (changedNbrs D₀ D y).card + 1 :=
              le_trans (Finset.card_le_card hcy) (Finset.card_insert_le _ _)
            simp only [hnotge, ↓reduceIte] at hcv ⊢
            rw [hout_y, hmid_eq]
            have := hv0.2 (by omega); omega
          · by_cases hvz : v = z
            · subst v
              have hmid_eq : midUses' z = midUses z + 1 := by simp [midUses']
              have hcard : (changedNbrs D₀ D' z).card ≤ (changedNbrs D₀ D z).card + 2 :=
                le_trans (Finset.card_le_card hcz)
                  (le_trans (Finset.card_insert_le _ _) (Nat.add_le_add_right (Finset.card_insert_le _ _) 1))
              rw [hout_z, hmid_eq]; omega
            · rw [hcother v hvx hvy hvz, hout_other v hvx hvy hvz]
              have hmid_eq : midUses' v = midUses v := by simp [midUses', hvz]
              rw [hmid_eq]; exact hcv
      exact ih D' midUses' hΦ' hD' hmid' hsum' hmono' hchg'
  -- Apply `hstep` to `(D₀, fun _ => 0)`:
  have hchg0 : ∀ v : Fin n, (changedNbrs D₀ D₀ v).card = 0 := by
    intro v
    have hemp : changedNbrs D₀ D₀ v = ∅ := by
      ext w; simp [changedNbrs]
    rw [hemp]; rfl
  exact hstep (outExcess D₀ h) D₀ (fun _ => 0) rfl hD₀ (fun _ => Nat.zero_le _)
    (by simp)
    (fun v => ⟨fun hge => ⟨hge, le_refl _⟩, fun hle => ⟨le_refl _, hle⟩⟩)
    (fun v => by rw [hchg0 v]; exact Nat.zero_le _)

private lemma commonSignedCount_diff_le {n : ℕ} (D₀ D : Digraph (Fin n))
    (S_minus S_plus : Finset (Fin n)) :
    |(D.commonSignedCount S_minus S_plus : ℝ) - (D₀.commonSignedCount S_minus S_plus : ℝ)| ≤
      ((∑ u ∈ S_minus ∪ S_plus, (changedNbrs D₀ D u).card : ℕ) : ℝ) := by
  classical
  let A := Finset.univ.filter fun v : Fin n =>
    (∀ u ∈ S_minus, D.Adj u v) ∧ (∀ w ∈ S_plus, D.Adj v w)
  let B := Finset.univ.filter fun v : Fin n =>
    (∀ u ∈ S_minus, D₀.Adj u v) ∧ (∀ w ∈ S_plus, D₀.Adj v w)
  let C := (S_minus ∪ S_plus).biUnion (changedNbrs D₀ D)
  have hAB : A \ B ⊆ C := by
    intro v hv
    simp only [A, B, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and] at hv
    rcases hv with ⟨⟨hm, hp⟩, hnot⟩
    push Not at hnot
    by_cases h1 : ∀ u ∈ S_minus, D₀.Adj u v
    · rcases hnot h1 with ⟨w, hw, hna⟩
      refine Finset.mem_biUnion.mpr ⟨w, Finset.mem_union_right _ hw, ?_⟩
      simp only [changedNbrs, Finset.mem_filter, Finset.mem_univ, true_and]
      exact Or.inr ⟨fun _ => hna, fun _ => hp w hw⟩
    · push Not at h1
      rcases h1 with ⟨u, hu, hna⟩
      refine Finset.mem_biUnion.mpr ⟨u, Finset.mem_union_left _ hu, ?_⟩
      simp only [changedNbrs, Finset.mem_filter, Finset.mem_univ, true_and]
      exact Or.inl ⟨fun _ => hna, fun _ => hm u hu⟩
  have hBA : B \ A ⊆ C := by
    intro v hv
    simp only [A, B, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and] at hv
    rcases hv with ⟨⟨hm, hp⟩, hnot⟩
    push Not at hnot
    by_cases h1 : ∀ u ∈ S_minus, D.Adj u v
    · rcases hnot h1 with ⟨w, hw, hna⟩
      refine Finset.mem_biUnion.mpr ⟨w, Finset.mem_union_right _ hw, ?_⟩
      simp only [changedNbrs, Finset.mem_filter, Finset.mem_univ, true_and]
      exact Or.inr ⟨fun h => absurd h hna, fun h => absurd (hp w hw) h⟩
    · push Not at h1
      rcases h1 with ⟨u, hu, hna⟩
      refine Finset.mem_biUnion.mpr ⟨u, Finset.mem_union_left _ hu, ?_⟩
      simp only [changedNbrs, Finset.mem_filter, Finset.mem_univ, true_and]
      exact Or.inl ⟨fun h => absurd h hna, fun h => absurd (hm u hu) h⟩
  have hC_le : C.card ≤ ∑ u ∈ S_minus ∪ S_plus, (changedNbrs D₀ D u).card :=
    Finset.card_biUnion_le
  have h1 : A.card ≤ B.card + C.card := by
    have hsub : A ⊆ B ∪ (A \ B) := fun v hv => by
      by_cases hvB : v ∈ B
      · exact Finset.mem_union_left _ hvB
      · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hv, hvB⟩)
    calc A.card ≤ (B ∪ (A \ B)).card := Finset.card_le_card hsub
      _ ≤ B.card + (A \ B).card := Finset.card_union_le _ _
      _ ≤ B.card + C.card := Nat.add_le_add_left (Finset.card_le_card hAB) _
  have h2 : B.card ≤ A.card + C.card := by
    have hsub : B ⊆ A ∪ (B \ A) := fun v hv => by
      by_cases hvA : v ∈ A
      · exact Finset.mem_union_left _ hvA
      · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hv, hvA⟩)
    calc B.card ≤ (A ∪ (B \ A)).card := Finset.card_le_card hsub
      _ ≤ A.card + (B \ A).card := Finset.card_union_le _ _
      _ ≤ A.card + C.card := Nat.add_le_add_left (Finset.card_le_card hBA) _
  have hAeq : (D.commonSignedCount S_minus S_plus : ℝ) = (A.card : ℝ) := by
    unfold Digraph.commonSignedCount; congr 2; ext v; simp [A]
  have hBeq : (D₀.commonSignedCount S_minus S_plus : ℝ) = (B.card : ℝ) := by
    unfold Digraph.commonSignedCount; congr 2; ext v; simp [B]
  rw [hAeq, hBeq, abs_le]
  have h1r : (A.card : ℝ) ≤ (B.card : ℝ) + (C.card : ℝ) := by exact_mod_cast h1
  have h2r : (B.card : ℝ) ≤ (A.card : ℝ) + (C.card : ℝ) := by exact_mod_cast h2
  have hCr : (C.card : ℝ) ≤ ((∑ u ∈ S_minus ∪ S_plus, (changedNbrs D₀ D u).card : ℕ) : ℝ) := by
    exact_mod_cast hC_le
  constructor <;> linarith

/-! ## Transport Across `W ≃ Fin n` -/

private def transportDigraph {W V : Type*} (e : W ≃ V) (D : Digraph V) : Digraph W where
  Adj u v := D.Adj (e u) (e v)
  loopless v h := D.loopless (e v) h

private lemma transportDigraph_isOrientationOf {W V : Type*} (e : W ≃ V)
    (U : SimpleGraph W) (D : Digraph V)
    (hD : D.IsOrientationOf (U.map e.toEmbedding)) :
    (transportDigraph e D).IsOrientationOf U := by
  refine ⟨fun u v h1 h2 => hD.1 (e u) (e v) h1 h2, ?_⟩
  ext u v
  have h := congrArg (fun G : SimpleGraph V => G.Adj (e u) (e v)) hD.2
  simp only [Digraph.underlying, Equiv.coe_toEmbedding] at h
  simp only [transportDigraph, Digraph.underlying]
  rw [h]
  constructor
  · rintro ⟨_, a, b, hab, ha, hb⟩
    rw [← e.injective ha, ← e.injective hb]; exact hab
  · intro hab; exact ⟨e.injective.ne hab.ne, u, v, hab, rfl, rfl⟩

private lemma transportDigraph_commonSignedCount {W V : Type*} [Fintype W] [Fintype V]
    [DecidableEq W] [DecidableEq V] (e : W ≃ V) (D : Digraph V)
    (S_minus S_plus : Finset W) :
    (transportDigraph e D).commonSignedCount S_minus S_plus =
      D.commonSignedCount (S_minus.map e.toEmbedding) (S_plus.map e.toEmbedding) := by
  classical
  unfold Digraph.commonSignedCount
  refine Finset.card_bij (fun v _ => e v) ?_ ?_ ?_
  · intro v hv
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
      Equiv.coe_toEmbedding] at hv ⊢
    refine ⟨?_, ?_⟩
    · rintro _ ⟨u, hu, rfl⟩; exact hv.1 u hu
    · rintro _ ⟨w, hw, rfl⟩; exact hv.2 w hw
  · intro v₁ _ v₂ _ heq; exact e.injective heq
  · intro y hy
    refine ⟨e.symm y, ?_, e.apply_symm_apply y⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
      Equiv.coe_toEmbedding] at hy ⊢
    refine ⟨fun u hu => ?_, fun w hw => ?_⟩
    · have := hy.1 (e u) ⟨u, hu, rfl⟩; simpa [transportDigraph] using this
    · have := hy.2 (e w) ⟨w, hw, rfl⟩; simpa [transportDigraph] using this

private lemma transportDigraph_isTypicalOrientation {W V : Type*} [Fintype W] [Fintype V]
    [DecidableEq W] [DecidableEq V] (e : W ≃ V) (D : Digraph V)
    (h : ℕ) (ε : ℝ) (t : ℕ) (hTyp : D.IsTypicalOrientation h ε t) :
    (transportDigraph e D).IsTypicalOrientation h ε t := by
  classical
  have hcard : Fintype.card W = Fintype.card V := Fintype.card_congr e
  refine ⟨fun u v h1 h2 => hTyp.1 (e u) (e v) h1 h2, ?_, ?_⟩
  · intro v
    have hreg := hTyp.2.1 (e v)
    have hout : (transportDigraph e D).outDeg v = D.outDeg (e v) := by
      have h1 : (transportDigraph e D).outDeg v =
          (transportDigraph e D).commonSignedCount {v} ∅ := by
        unfold Digraph.outDeg Digraph.commonSignedCount; congr 1; ext w; simp
      have h2 : D.outDeg (e v) = D.commonSignedCount {e v} ∅ := by
        unfold Digraph.outDeg Digraph.commonSignedCount; congr 1; ext w; simp
      rw [h1, h2, transportDigraph_commonSignedCount e D {v} ∅]
      simp
    have hin : (transportDigraph e D).inDeg v = D.inDeg (e v) := by
      have h1 : (transportDigraph e D).inDeg v =
          (transportDigraph e D).commonSignedCount ∅ {v} := by
        unfold Digraph.inDeg Digraph.commonSignedCount; congr 1; ext w; simp
      have h2 : D.inDeg (e v) = D.commonSignedCount ∅ {e v} := by
        unfold Digraph.inDeg Digraph.commonSignedCount; congr 1; ext w; simp
      rw [h1, h2, transportDigraph_commonSignedCount e D ∅ {v}]
      simp
    rw [hout, hin]; exact hreg
  · intro S_minus S_plus hdisj hle
    have hdisj' : Disjoint (S_minus.map e.toEmbedding) (S_plus.map e.toEmbedding) := by
      rw [Finset.disjoint_left]
      intro y hy1 hy2
      rcases Finset.mem_map.mp hy1 with ⟨x1, hx1, rfl⟩
      rcases Finset.mem_map.mp hy2 with ⟨x2, hx2, heq⟩
      have := e.injective heq
      subst this
      exact Finset.disjoint_left.mp hdisj hx1 hx2
    have hunion : (S_minus.map e.toEmbedding ∪ S_plus.map e.toEmbedding).card =
        (S_minus ∪ S_plus).card := by
      rw [← Finset.map_union, Finset.card_map]
    have hspec := hTyp.2.2 (S_minus.map e.toEmbedding) (S_plus.map e.toEmbedding) hdisj'
      (by omega)
    rw [transportDigraph_commonSignedCount e D S_minus S_plus]
    simpa only [hcard, hunion] using hspec

private lemma pow_margin_bounds {ε α margin : ℝ} {j t' : ℕ}
    (hε_pos : 0 < ε) (hε_le : ε ≤ 1) (hα_ge : (1 : ℝ) / 3 ≤ α)
    (hj_ge1 : 1 ≤ j) (hj_le_t' : j ≤ t')
    (hmargin_def : margin = (3 * ε / 4) * ((1 : ℝ) / 4) ^ t') :
    ((1 - ε) * α) ^ j + margin ≤ ((1 - ε / 4) * α) ^ j ∧
    ((1 + ε / 4) * α) ^ j + margin ≤ ((1 + ε) * α) ^ j := by
  have hpow_split : ((1 : ℝ) / 4) ^ t' = ((1 : ℝ) / 4) * ((1 : ℝ) / 4) ^ (t' - 1) := by
    conv_lhs => rw [show t' = (t' - 1) + 1 by omega, pow_succ]
    ring
  have h1' : (3 * ε / 4) * ((1 : ℝ) / 4) ≤ (3 * ε / 4) * α := by nlinarith [hε_pos, hα_ge]
  constructor
  · have h1 := pow_sub_pow_ge_mul_pow (a := (1 - ε / 4) * α) (b := (1 - ε) * α)
      (mul_nonneg (by linarith) (by linarith)) (by nlinarith [hε_pos, hα_ge]) j hj_ge1
    have hbase : ((1 : ℝ) / 4) ≤ (1 - ε / 4) * α := by nlinarith [hε_le, hα_ge]
    have hpow_ge : ((1 : ℝ) / 4) ^ (t' - 1) ≤ ((1 - ε / 4) * α) ^ (j - 1) :=
      le_trans (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega))
        (pow_le_pow_left₀ (by norm_num) hbase (j - 1))
    have hmargin_le : margin ≤ ((1 - ε / 4) * α - (1 - ε) * α) * ((1 - ε / 4) * α) ^ (j - 1) := by
      have hdiff : (1 - ε / 4) * α - (1 - ε) * α = (3 * ε / 4) * α := by ring
      rw [hdiff, hmargin_def, hpow_split]
      calc (3 * ε / 4) * ((1 : ℝ) / 4 * ((1 : ℝ) / 4) ^ (t' - 1))
          = ((3 * ε / 4) * ((1 : ℝ) / 4)) * ((1 : ℝ) / 4) ^ (t' - 1) := by ring
        _ ≤ ((3 * ε / 4) * α) * ((1 - ε / 4) * α) ^ (j - 1) :=
            mul_le_mul h1' hpow_ge (by positivity) (by positivity)
    linarith
  · have h1 := pow_sub_pow_ge_mul_pow (a := (1 + ε) * α) (b := (1 + ε / 4) * α)
      (by positivity) (by nlinarith [hε_pos, hα_ge]) j hj_ge1
    have hbase : ((1 : ℝ) / 4) ≤ (1 + ε) * α := by nlinarith [hε_pos, hα_ge]
    have hpow_ge : ((1 : ℝ) / 4) ^ (t' - 1) ≤ ((1 + ε) * α) ^ (j - 1) :=
      le_trans (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega))
        (pow_le_pow_left₀ (by norm_num) hbase (j - 1))
    have hmargin_le : margin ≤ ((1 + ε) * α - (1 + ε / 4) * α) * ((1 + ε) * α) ^ (j - 1) := by
      have hdiff : (1 + ε) * α - (1 + ε / 4) * α = (3 * ε / 4) * α := by ring
      rw [hdiff, hmargin_def, hpow_split]
      calc (3 * ε / 4) * ((1 : ℝ) / 4 * ((1 : ℝ) / 4) ^ (t' - 1))
          = ((3 * ε / 4) * ((1 : ℝ) / 4)) * ((1 : ℝ) / 4) ^ (t' - 1) := by ring
        _ ≤ ((3 * ε / 4) * α) * ((1 + ε) * α) ^ (j - 1) :=
            mul_le_mul h1' hpow_ge (by positivity) (by positivity)
    linarith

private lemma typicality_of_repaired_orientation {n h t t' K_deg M : ℕ}
    {ε ζ margin cap δ_deg : ℝ}
    (hε_pos : 0 < ε) (hε_le : ε ≤ 1)
    (ht'_ge2 : 2 ≤ t') (ht_le_t' : t ≤ t')
    (hζ_def : ζ = ε / (16 * (t' : ℝ))) (hζ_pos : 0 < ζ) (hζ_le : ζ ≤ ε / 32)
    (hmargin_def : margin = (3 * ε / 4) * ((1 : ℝ) / 4) ^ t') (hmargin_pos : 0 < margin)
    (hcap_def : cap = margin / (8 * (t' : ℝ)))
    (hδ_def : δ_deg = cap / 100)
    (hn_pos : (0 : ℝ) < (n : ℝ)) (hn_alg : 16 * (t' : ℝ) / margin ≤ (n : ℝ))
    (h2h_ge : (1 - ζ) * (n : ℝ) ≤ 2 * (h : ℝ)) (h2h_lt_n : 2 * h < n)
    (hK_le : (K_deg : ℝ) ≤ δ_deg * (n : ℝ)) (hM_le : (M : ℝ) ≤ cap * (n : ℝ) + 1)
    (U' : SimpleGraph (Fin n)) (D₀ D : Digraph (Fin n))
    (hD_ori : D.IsOrientationOf U') (hD_reg : D.IsRegular h)
    (hD_chg : ∀ v : Fin n, (changedNbrs D₀ D v).card ≤ K_deg + 2 * M)
    (hT_ge : ∀ p ∈ validPairs n t',
      (1 - ((p.1 ∪ p.2).card : ℝ) * ζ) * (n : ℝ) ≤
        ((commonUndirNbrs U' (p.1 ∪ p.2)).card : ℝ))
    (hD₀_conc : ∀ p ∈ validPairs n t',
      |(D₀.commonSignedCount p.1 p.2 : ℝ) -
        ((commonUndirNbrs U' (p.1 ∪ p.2)).card : ℝ) * ((1 : ℝ) / 2) ^ (p.1 ∪ p.2).card| <
        δ_deg * (n : ℝ)) :
    D.IsTypicalOrientation h ε t := by
  classical
  have ht'_pos : (0 : ℝ) < (t' : ℝ) := by exact_mod_cast (by omega : 0 < t')
  set α : ℝ := (h : ℝ) / (n : ℝ)
  have hα_le : α ≤ (1 : ℝ) / 2 := by
    dsimp only [α]; rw [div_le_iff₀ hn_pos]
    have : 2 * (h : ℝ) ≤ (n : ℝ) := by exact_mod_cast (le_of_lt h2h_lt_n)
    linarith
  have hα_ge : (1 : ℝ) / 3 ≤ α := by
    dsimp only [α]; rw [le_div_iff₀ hn_pos]
    have : ζ ≤ (1 : ℝ) / 32 := le_trans hζ_le (by linarith)
    nlinarith
  refine ⟨hD_ori.1, hD_reg, ?_⟩
  intro S_minus S_plus hdisj hle_t
  set j := (S_minus ∪ S_plus).card
  by_cases hj0 : j = 0
  · have hemp : S_minus ∪ S_plus = ∅ := Finset.card_eq_zero.mp hj0
    have h1 : S_minus = ∅ := Finset.subset_empty.mp (hemp ▸ Finset.subset_union_left)
    have h2 : S_plus = ∅ := Finset.subset_empty.mp (hemp ▸ Finset.subset_union_right)
    subst h1; subst h2
    have hcnt : D.commonSignedCount ∅ ∅ = n := by
      unfold Digraph.commonSignedCount
      simp only [Finset.notMem_empty, false_implies, implies_true, and_self,
        Finset.filter_true, Finset.card_univ, Fintype.card_fin]
    simp only [j, Finset.union_empty, Finset.card_empty, pow_zero, one_mul, hcnt, Fintype.card_fin]
    exact ⟨le_refl _, le_refl _⟩
  · have hj_ge1 : 1 ≤ j := Nat.pos_of_ne_zero hj0
    have hj_le_t' : j ≤ t' := le_trans hle_t ht_le_t'
    have hmem : (S_minus, S_plus) ∈ validPairs n t' := by
      simp only [validPairs, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and]
      exact ⟨hdisj, hj_ge1, hj_le_t'⟩
    have hconc := hD₀_conc (S_minus, S_plus) hmem
    have hdrift := commonSignedCount_diff_le D₀ D S_minus S_plus
    have hsum_chg : ((∑ u ∈ S_minus ∪ S_plus, (changedNbrs D₀ D u).card : ℕ) : ℝ) ≤
        (t' : ℝ) * ((δ_deg + 2 * cap) * (n : ℝ) + 2) := by
      have hnat : ∑ u ∈ S_minus ∪ S_plus, (changedNbrs D₀ D u).card ≤ j * (K_deg + 2 * M) := by
        calc ∑ u ∈ S_minus ∪ S_plus, (changedNbrs D₀ D u).card
            ≤ ∑ _u ∈ S_minus ∪ S_plus, (K_deg + 2 * M) := Finset.sum_le_sum fun u _ => hD_chg u
          _ = j * (K_deg + 2 * M) := by simp only [Finset.sum_const, smul_eq_mul, j]
      have hr : ((∑ u ∈ S_minus ∪ S_plus, (changedNbrs D₀ D u).card : ℕ) : ℝ) ≤
          (j : ℝ) * ((K_deg : ℝ) + 2 * (M : ℝ)) := by exact_mod_cast hnat
      have hjr : (j : ℝ) ≤ (t' : ℝ) := by exact_mod_cast hj_le_t'
      have hKM : (K_deg : ℝ) + 2 * (M : ℝ) ≤ (δ_deg + 2 * cap) * (n : ℝ) + 2 := by linarith
      calc ((∑ u ∈ S_minus ∪ S_plus, (changedNbrs D₀ D u).card : ℕ) : ℝ)
          ≤ (j : ℝ) * ((K_deg : ℝ) + 2 * (M : ℝ)) := hr
        _ ≤ (t' : ℝ) * ((δ_deg + 2 * cap) * (n : ℝ) + 2) :=
            mul_le_mul hjr hKM (by positivity) (le_of_lt ht'_pos)
    have htotal_dev :
        |(D.commonSignedCount S_minus S_plus : ℝ) -
          ((commonUndirNbrs U' (S_minus ∪ S_plus)).card : ℝ) * ((1 : ℝ) / 2) ^ j| ≤
          margin * (n : ℝ) := by
      have htri : |(D.commonSignedCount S_minus S_plus : ℝ) -
            ((commonUndirNbrs U' (S_minus ∪ S_plus)).card : ℝ) * ((1 : ℝ) / 2) ^ j| ≤
          |(D.commonSignedCount S_minus S_plus : ℝ) - (D₀.commonSignedCount S_minus S_plus : ℝ)| +
          |(D₀.commonSignedCount S_minus S_plus : ℝ) -
            ((commonUndirNbrs U' (S_minus ∪ S_plus)).card : ℝ) * ((1 : ℝ) / 2) ^ j| :=
        abs_sub_le _ _ _
      have h2t : 2 * (t' : ℝ) ≤ margin / 8 * (n : ℝ) := by
        have := (div_le_iff₀ hmargin_pos).mp hn_alg
        linarith
      have ht_cap : (t' : ℝ) * cap = margin / 8 := by rw [hcap_def]; field_simp
      have ht_δ : (t' : ℝ) * δ_deg = margin / 800 := by rw [hδ_def, hcap_def]; field_simp; ring
      have hδ_le : δ_deg ≤ margin / 800 := by
        have ht1 : (1 : ℝ) ≤ (t' : ℝ) := by exact_mod_cast (by omega : 1 ≤ t')
        have hδ_pos : 0 ≤ δ_deg := by rw [hδ_def, hcap_def]; positivity
        nlinarith [ht1, hδ_pos, ht_δ]
      have hexpand : (t' : ℝ) * ((δ_deg + 2 * cap) * (n : ℝ) + 2) + δ_deg * (n : ℝ) ≤
          margin * (n : ℝ) := by
        have h1 : (t' : ℝ) * ((δ_deg + 2 * cap) * (n : ℝ) + 2) =
            ((t' : ℝ) * δ_deg + 2 * ((t' : ℝ) * cap)) * (n : ℝ) + 2 * (t' : ℝ) := by ring
        rw [h1, ht_δ, ht_cap]
        nlinarith [h2t, hδ_le, hn_pos, hmargin_pos]
      linarith
    have ⟨hj_pow_lower, hj_pow_upper⟩ :=
      pow_margin_bounds hε_pos hε_le hα_ge hj_ge1 hj_le_t' hmargin_def
    have hmean_lower :
        ((1 - ε / 4) * α) ^ j * (n : ℝ) ≤
          ((commonUndirNbrs U' (S_minus ∪ S_plus)).card : ℝ) * ((1 : ℝ) / 2) ^ j := by
      have hjζ : (j : ℝ) * ζ ≤ ε / 16 := by
        have hjr : (j : ℝ) ≤ (t' : ℝ) := by exact_mod_cast hj_le_t'
        calc (j : ℝ) * ζ ≤ (t' : ℝ) * ζ := mul_le_mul_of_nonneg_right hjr (le_of_lt hζ_pos)
          _ = ε / 16 := by rw [hζ_def]; field_simp
      have hT := hT_ge (S_minus, S_plus) hmem
      have h1 : (1 - ε / 4) ^ j ≤ 1 - ε / 4 := by
        simpa using pow_le_pow_of_le_one (by linarith : 0 ≤ 1 - ε / 4) (by linarith) hj_ge1
      have h2 : ((1 - ε / 4) * α) ^ j ≤ (1 - ε / 4) ^ j * ((1 : ℝ) / 2) ^ j := by
        rw [mul_pow]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) hα_le j)
          (pow_nonneg (by linarith) j)
      have h3 : (1 - ε / 4) * (n : ℝ) ≤ ((commonUndirNbrs U' (S_minus ∪ S_plus)).card : ℝ) := by
        nlinarith [hT, hjζ, hn_pos, hε_pos]
      calc ((1 - ε / 4) * α) ^ j * (n : ℝ)
          ≤ ((1 - ε / 4) ^ j * ((1 : ℝ) / 2) ^ j) * (n : ℝ) :=
            mul_le_mul_of_nonneg_right h2 (le_of_lt hn_pos)
        _ ≤ ((1 - ε / 4) * ((1 : ℝ) / 2) ^ j) * (n : ℝ) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 (by positivity))
              (le_of_lt hn_pos)
        _ = ((1 - ε / 4) * (n : ℝ)) * ((1 : ℝ) / 2) ^ j := by ring
        _ ≤ ((commonUndirNbrs U' (S_minus ∪ S_plus)).card : ℝ) * ((1 : ℝ) / 2) ^ j :=
            mul_le_mul_of_nonneg_right h3 (by positivity)
    have hmean_upper :
        ((commonUndirNbrs U' (S_minus ∪ S_plus)).card : ℝ) * ((1 : ℝ) / 2) ^ j ≤
          ((1 + ε / 4) * α) ^ j * (n : ℝ) := by
      have hbase : (1 : ℝ) / 2 ≤ (1 + ε / 4) * α := by
        have h2α : 1 - ζ ≤ 2 * α := by
          dsimp only [α]
          rw [mul_div_assoc', le_div_iff₀ hn_pos]; linarith
        nlinarith [h2α, hζ_le, hε_pos, hε_le]
      have hT_le : ((commonUndirNbrs U' (S_minus ∪ S_plus)).card : ℝ) ≤ (n : ℝ) := by
        have : (commonUndirNbrs U' (S_minus ∪ S_plus)).card ≤ n := by
          simpa only [Fintype.card_fin] using Finset.card_le_univ (commonUndirNbrs U' (S_minus ∪ S_plus))
        exact_mod_cast this
      calc ((commonUndirNbrs U' (S_minus ∪ S_plus)).card : ℝ) * ((1 : ℝ) / 2) ^ j
          ≤ (n : ℝ) * ((1 : ℝ) / 2) ^ j := mul_le_mul_of_nonneg_right hT_le (by positivity)
        _ ≤ (n : ℝ) * ((1 + ε / 4) * α) ^ j :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) hbase j) (le_of_lt hn_pos)
        _ = ((1 + ε / 4) * α) ^ j * (n : ℝ) := mul_comm _ _
    have habs := abs_le.mp htotal_dev
    simp only [Fintype.card_fin]
    constructor
    · have h1 := mul_le_mul_of_nonneg_right hj_pow_lower (le_of_lt hn_pos)
      dsimp only [α] at h1 hmean_lower
      linarith
    · have h2 := mul_le_mul_of_nonneg_right hj_pow_upper (le_of_lt hn_pos)
      dsimp only [α] at h2 hmean_upper
      linarith

private lemma exists_concentrated_orientation {n t' : ℕ} {δ_deg c_exp : ℝ}
    (hδ_pos : 0 < δ_deg) (hc_def : c_exp = δ_deg ^ 2 / 2) (hc_pos : 0 < c_exp)
    (hn_ge100 : 100 ≤ n) (hn_pos : (0 : ℝ) < (n : ℝ))
    (hprob_gt : 2 * (3 : ℝ) ^ t' * (((t' + 1).factorial : ℕ) : ℝ) / c_exp ^ (t' + 1) < (n : ℝ))
    (U' : SimpleGraph (Fin n))
    (hT_pos : ∀ p ∈ validPairs n t', 0 < (commonUndirNbrs U' (p.1 ∪ p.2)).card) :
    ∃ D₀ : Digraph (Fin n), D₀.IsOrientationOf U' ∧
      ∀ p ∈ validPairs n t',
        |(D₀.commonSignedCount p.1 p.2 : ℝ) -
          ((commonUndirNbrs U' (p.1 ∪ p.2)).card : ℝ) * ((1 : ℝ) / 2) ^ (p.1 ∪ p.2).card| <
          δ_deg * (n : ℝ) := by
  classical
  let μ := bernoulliProd (fun _ : Fin n × Fin n => (1 : ℝ) / 2)
    (fun _ => by norm_num) (fun _ => by norm_num)
  let BadPair (p : Finset (Fin n) × Finset (Fin n)) (ω : Fin n × Fin n → Bool) : Prop :=
    δ_deg * (n : ℝ) ≤
      |((orientOf U' ω).commonSignedCount p.1 p.2 : ℝ) -
        ((commonUndirNbrs U' (p.1 ∪ p.2)).card : ℝ) * ((1 : ℝ) / 2) ^ (p.1 ∪ p.2).card|
  have hbad_lt_one : μ.prob (fun ω => ∃ p ∈ validPairs n t', BadPair p ω) < 1 := by
    have hunion := μ.prob_exists_le_sum (validPairs n t') BadPair
    have heach : ∀ p ∈ validPairs n t',
        μ.prob (BadPair p) ≤ 2 * Real.exp (-((δ_deg * (n : ℝ)) ^ 2) / (2 * (n : ℝ))) := by
      intro p hp
      have hdisj := (Finset.mem_filter.mp hp).2.1
      have h := random_orientation_pair_hoeffding U' p.1 p.2 hdisj (hT_pos p hp)
        (mul_pos hδ_pos hn_pos)
      simpa [BadPair, μ] using h
    have hexp_simp : -((δ_deg * (n : ℝ)) ^ 2) / (2 * (n : ℝ)) = -(c_exp * (n : ℝ)) := by
      rw [hc_def]; field_simp
    have hsum_le : ∑ p ∈ validPairs n t', μ.prob (BadPair p) ≤
        ((validPairs n t').card : ℝ) * (2 * Real.exp (-(c_exp * (n : ℝ)))) := by
      calc ∑ p ∈ validPairs n t', μ.prob (BadPair p)
          ≤ ∑ _p ∈ validPairs n t', (2 * Real.exp (-(c_exp * (n : ℝ)))) :=
            Finset.sum_le_sum fun p hp => by rw [← hexp_simp]; exact heach p hp
        _ = ((validPairs n t').card : ℝ) * (2 * Real.exp (-(c_exp * (n : ℝ)))) := by
            simp [nsmul_eq_mul]
    have hcard_le : ((validPairs n t').card : ℝ) ≤ (3 * (n : ℝ)) ^ t' := by
      have h1 : ((validPairs n t').card : ℝ) ≤ (2 * (n : ℝ) + 1) ^ t' := by
        exact_mod_cast validPairs_card_le n t'
      have hn100 : (100 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_ge100
      exact le_trans h1 (pow_le_pow_left₀ (by positivity) (by linarith) t')
    have hexp_lb : (c_exp * (n : ℝ)) ^ (t' + 1) / (((t' + 1).factorial : ℕ) : ℝ) ≤
        Real.exp (c_exp * (n : ℝ)) :=
      pow_div_factorial_le_exp (by positivity) (t' + 1)
    have hfact_pos : (0 : ℝ) < (((t' + 1).factorial : ℕ) : ℝ) := by
      exact_mod_cast Nat.factorial_pos (t' + 1)
    have hmul_lt : 2 * (3 * (n : ℝ)) ^ t' < Real.exp (c_exp * (n : ℝ)) := by
      have hc_pow : 0 < c_exp ^ (t' + 1) := pow_pos hc_pos _
      have h1 : 2 * (3 : ℝ) ^ t' * (((t' + 1).factorial : ℕ) : ℝ) <
          (n : ℝ) * c_exp ^ (t' + 1) := by
        rwa [div_lt_iff₀ hc_pow] at hprob_gt
      have h2 : 2 * (3 * (n : ℝ)) ^ t' * (((t' + 1).factorial : ℕ) : ℝ) <
          (c_exp * (n : ℝ)) ^ (t' + 1) := by
        have hpow_l : (3 * (n : ℝ)) ^ t' = (3 : ℝ) ^ t' * (n : ℝ) ^ t' := mul_pow _ _ _
        have hpow_r : (c_exp * (n : ℝ)) ^ (t' + 1) = c_exp ^ (t' + 1) * ((n : ℝ) ^ t' * (n : ℝ)) := by
          rw [mul_pow, pow_succ (n : ℝ) t']
        rw [hpow_l, hpow_r]
        have hn_pow : 0 < (n : ℝ) ^ t' := pow_pos hn_pos t'
        have := mul_lt_mul_of_pos_left h1 hn_pow
        linarith
      exact lt_of_lt_of_le ((lt_div_iff₀ hfact_pos).mpr h2) hexp_lb
    calc μ.prob (fun ω => ∃ p ∈ validPairs n t', BadPair p ω)
        ≤ ∑ p ∈ validPairs n t', μ.prob (BadPair p) := hunion
      _ ≤ ((validPairs n t').card : ℝ) * (2 * Real.exp (-(c_exp * (n : ℝ)))) := hsum_le
      _ ≤ (3 * (n : ℝ)) ^ t' * (2 * Real.exp (-(c_exp * (n : ℝ)))) :=
          mul_le_mul_of_nonneg_right hcard_le (by positivity)
      _ = (2 * (3 * (n : ℝ)) ^ t') / Real.exp (c_exp * (n : ℝ)) := by
          rw [Real.exp_neg, div_eq_mul_inv]; ring
      _ < 1 := (div_lt_one (Real.exp_pos _)).mpr hmul_lt
  have hex_good : ∃ ω : Fin n × Fin n → Bool, ∀ p ∈ validPairs n t', ¬ BadPair p ω := by
    have hnot : μ.prob (fun ω => ¬ (∀ p ∈ validPairs n t', ¬ BadPair p ω)) < 1 := by
      have heq : (fun ω => ¬ (∀ p ∈ validPairs n t', ¬ BadPair p ω)) =
          (fun ω => ∃ p ∈ validPairs n t', BadPair p ω) := by
        funext ω; exact propext (by push Not; rfl)
      rw [heq]; exact hbad_lt_one
    exact μ.exists_of_not_prob_lt_one hnot
  rcases hex_good with ⟨ω, hω⟩
  exact ⟨orientOf U' ω, orientOf_isOrientationOf U' ω, fun p hp => lt_of_not_ge (hω p hp)⟩

end OrientationHelpers

/-! ## Proof of Lemma 6.4 (`lem:orientation`) -/

/-- **Lemma 6.4 (`lem:orientation`):** Regular typical orientation of every
sufficiently large almost-complete `2h`-regular graph. -/
theorem lem_6_4_regular_typical_orientation_proved
    (t : ℕ) (ht : 1 ≤ t) (ε : ℝ) (hε_pos : 0 < ε) (hε_le : ε ≤ 1) :
    let ζ : ℝ := ε / (16 * (max t 2 : ℕ))
    ∃ n₁ : ℕ, ∀ (h : ℕ) {W : Type} [Fintype W] [DecidableEq W] (U : SimpleGraph W),
      n₁ ≤ Fintype.card W →
      (1 - ζ) * (Fintype.card W : ℝ) ≤ 2 * (h : ℝ) →
      (∀ v : W, (U.neighborSet v).ncard = 2 * h) →
      ∃ D : Digraph W, D.IsOrientationOf U ∧ D.IsTypicalOrientation h ε t := by
  classical
  intro ζ
  set t' : ℕ := max t 2
  have ht'_ge2 : 2 ≤ t' := le_max_right t 2
  have ht_le_t' : t ≤ t' := le_max_left t 2
  have ht'_pos : (0 : ℝ) < (t' : ℝ) := by exact_mod_cast (by omega : 0 < t')
  -- Strictly positive linear-deviation constants depending only on `ε, t'`:
  set margin : ℝ := (3 * ε / 4) * ((1 : ℝ) / 4) ^ t'
  have hmargin_pos : 0 < margin := by positivity
  have hmargin_lt : margin < (1 : ℝ) / 20 := by
    have hpow : ((1 : ℝ) / 4) ^ t' ≤ ((1 : ℝ) / 4) ^ 2 :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) ht'_ge2
    dsimp only [margin]
    nlinarith
  set cap : ℝ := margin / (8 * (t' : ℝ))
  have hcap_pos : 0 < cap := by positivity
  set δ_deg : ℝ := cap / 100
  have hδ_pos : 0 < δ_deg := by positivity
  set c_exp : ℝ := δ_deg ^ 2 / 2
  have hc_pos : 0 < c_exp := by positivity
  -- Threshold `n₁`:
  let N_prob : ℕ := Nat.ceil (2 * (3 : ℝ) ^ t' * (((t' + 1).factorial : ℕ) : ℝ) / c_exp ^ (t' + 1)) + 1
  let N_alg : ℕ := Nat.ceil (16 * (t' : ℝ) / margin) + 100
  refine ⟨max N_prob N_alg, ?_⟩
  intro h W _ _ U hn_ge h2h_ge hreg
  -- Transfer to `Fin n`:
  set n : ℕ := Fintype.card W
  let e : W ≃ Fin n := Fintype.equivFin W
  let U' : SimpleGraph (Fin n) := U.map e.toEmbedding
  suffices hfin : ∃ D : Digraph (Fin n), D.IsOrientationOf U' ∧ D.IsTypicalOrientation h ε t by
    rcases hfin with ⟨D, hDO, hDT⟩
    exact ⟨transportDigraph e D, transportDigraph_isOrientationOf e U D hDO,
      transportDigraph_isTypicalOrientation e D h ε t hDT⟩
  have hreg' : ∀ v : Fin n, (U'.neighborSet v).ncard = 2 * h := by
    intro v
    have hset : U'.neighborSet v = e '' (U.neighborSet (e.symm v)) := by
      ext y
      simp only [U', SimpleGraph.mem_neighborSet, Equiv.coe_toEmbedding, Set.mem_image]
      constructor
      · rintro ⟨_, a, b, hab, ha, hb⟩
        have ha' : a = e.symm v := by rw [← ha, e.symm_apply_apply]
        subst ha'; exact ⟨b, hab, hb⟩
      · rintro ⟨b, hb, rfl⟩
        exact ⟨by intro heq; exact hb.ne (by rw [← e.symm_apply_apply b, ← heq]),
          e.symm v, b, hb, e.apply_symm_apply v, rfl⟩
    rw [hset, Set.ncard_image_of_injective _ e.injective]
    exact hreg (e.symm v)
  have hn_prob : N_prob ≤ n := le_trans (le_max_left _ _) hn_ge
  have hn_alg : N_alg ≤ n := le_trans (le_max_right _ _) hn_ge
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    have : 100 ≤ n := le_trans (Nat.le_add_left 100 _) hn_alg
    exact_mod_cast (by omega : 0 < n)
  have hn_ge100 : 100 ≤ n := le_trans (Nat.le_add_left 100 _) hn_alg
  -- Basic bounds on `ζ` and `α = h / n`:
  have hζ_pos : 0 < ζ := by dsimp only [ζ]; positivity
  have hζ_le : ζ ≤ ε / 32 := by
    dsimp only [ζ]
    have h1 : (32 : ℝ) ≤ 16 * (t' : ℝ) := by
      have : (2 : ℝ) ≤ (t' : ℝ) := by exact_mod_cast ht'_ge2
      linarith
    exact div_le_div_of_nonneg_left (le_of_lt hε_pos) (by norm_num) h1
  have h2h_lt_n : 2 * h < n := by
    have hcard := hreg' ⟨0, by omega⟩
    have hsub : (Finset.univ.filter fun w => U'.Adj ⟨0, by omega⟩ w) ⊆
        Finset.univ.erase ⟨0, by omega⟩ := by
      intro w hw
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
      exact Finset.mem_erase.mpr ⟨(U'.ne_of_adj hw).symm, Finset.mem_univ _⟩
    have hle : (Finset.univ.filter fun w => U'.Adj ⟨0, by omega⟩ w).card ≤ n - 1 := by
      have := Finset.card_le_card hsub
      simpa using this
    have heq : (Finset.univ.filter fun w => U'.Adj ⟨0, by omega⟩ w).card = 2 * h := by
      have hset : ((Finset.univ.filter fun w => U'.Adj ⟨0, by omega⟩ w : Finset (Fin n)) :
          Set (Fin n)) = U'.neighborSet ⟨0, by omega⟩ := by
        ext w; simp [SimpleGraph.mem_neighborSet]
      rw [← hset, Set.ncard_coe_finset] at hcard; exact hcard
    omega
  set α : ℝ := (h : ℝ) / (n : ℝ)
  have hα_le : α ≤ (1 : ℝ) / 2 := by
    dsimp only [α]; rw [div_le_iff₀ hn_pos]
    have : 2 * (h : ℝ) ≤ (n : ℝ) := by exact_mod_cast (le_of_lt h2h_lt_n)
    linarith
  have hα_ge : (1 : ℝ) / 3 ≤ α := by
    dsimp only [α]; rw [le_div_iff₀ hn_pos]
    have : ζ ≤ (1 : ℝ) / 32 := le_trans hζ_le (by linarith)
    nlinarith
  -- Step 1: Every valid pair `(S⁻, S⁺)` has `|N_U'(S)| ≥ (15/16) n > 0`:
  have hT_ge : ∀ p ∈ validPairs n t',
      (1 - ((p.1 ∪ p.2).card : ℝ) * ζ) * (n : ℝ) ≤
        ((commonUndirNbrs U' (p.1 ∪ p.2)).card : ℝ) := by
    intro p _
    have h1 := commonUndirNbrs_card_ge U' (le_of_lt h2h_lt_n) hreg' (p.1 ∪ p.2)
    have h2 : (n : ℝ) - 2 * (h : ℝ) ≤ ζ * (n : ℝ) := by linarith
    have h3 : ((p.1 ∪ p.2).card : ℝ) * ((n : ℝ) - 2 * (h : ℝ)) ≤
        ((p.1 ∪ p.2).card : ℝ) * (ζ * (n : ℝ)) :=
      mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _)
    linarith
  have hT_pos : ∀ p ∈ validPairs n t', 0 < (commonUndirNbrs U' (p.1 ∪ p.2)).card := by
    intro p hp
    have hle : ((p.1 ∪ p.2).card : ℝ) ≤ (t' : ℝ) := by
      exact_mod_cast (Finset.mem_filter.mp hp).2.2.2
    have hjζ : ((p.1 ∪ p.2).card : ℝ) * ζ ≤ ε / 16 := by
      calc ((p.1 ∪ p.2).card : ℝ) * ζ ≤ (t' : ℝ) * ζ :=
            mul_le_mul_of_nonneg_right hle (le_of_lt hζ_pos)
        _ = ε / 16 := by dsimp only [ζ, t']; field_simp
    have hcard := hT_ge p hp
    have hpos_r : (0 : ℝ) < ((commonUndirNbrs U' (p.1 ∪ p.2)).card : ℝ) := by nlinarith
    exact_mod_cast hpos_r
  -- Step 2: Existence of a well-concentrated initial orientation `D₀`:
  have hprob_gt : 2 * (3 : ℝ) ^ t' * (((t' + 1).factorial : ℕ) : ℝ) / c_exp ^ (t' + 1) < (n : ℝ) := by
    have h1 : (N_prob : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_prob
    dsimp only [N_prob] at h1
    rw [Nat.cast_add, Nat.cast_one] at h1
    linarith [Nat.le_ceil (2 * (3 : ℝ) ^ t' * (((t' + 1).factorial : ℕ) : ℝ) / c_exp ^ (t' + 1))]
  obtain ⟨D₀, hD₀, hD₀_conc⟩ :=
    exists_concentrated_orientation hδ_pos rfl hc_pos hn_ge100 hn_pos hprob_gt U' hT_pos
  -- Step 3: Repair `D₀` to an `h`-regular orientation `D` via capped `2`-path reversals:
  let K_deg : ℕ := Nat.floor (δ_deg * (n : ℝ))
  let M : ℕ := Nat.ceil (cap * (n : ℝ))
  have hM_pos : 0 < M := Nat.ceil_pos.mpr (mul_pos hcap_pos hn_pos)
  have hM_ge : cap * (n : ℝ) ≤ (M : ℝ) := Nat.le_ceil _
  have hM_le : (M : ℝ) ≤ cap * (n : ℝ) + 1 := le_of_lt (Nat.ceil_lt_add_one (by positivity))
  have hK_le : (K_deg : ℝ) ≤ δ_deg * (n : ℝ) := Nat.floor_le (by positivity)
  have hdeg₀ : ∀ v : Fin n, D₀.outDeg v ≤ h + K_deg ∧ h ≤ D₀.outDeg v + K_deg := by
    intro v
    have hmem : ({v}, ∅) ∈ validPairs n t' := by
      simp only [validPairs, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and]
      refine ⟨Finset.disjoint_empty_right _, ?_, ?_⟩
      · simp
      · simp; omega
    have hc := hD₀_conc ({v}, ∅) hmem
    have hcnt : D₀.commonSignedCount {v} ∅ = D₀.outDeg v := by
      unfold Digraph.commonSignedCount Digraph.outDeg; congr 1; ext w; simp
    have hnbr : (commonUndirNbrs U' ({v} ∪ ∅)).card = 2 * h := by
      have hset : ((commonUndirNbrs U' ({v} ∪ ∅) : Finset (Fin n)) : Set (Fin n)) =
          U'.neighborSet v := by
        ext w; simp [commonUndirNbrs, SimpleGraph.mem_neighborSet]
      have hnc := hreg' v
      rw [← hset, Set.ncard_coe_finset] at hnc; exact hnc
    rw [hcnt, hnbr] at hc
    simp only [Finset.union_empty, Finset.card_singleton, pow_one, Nat.cast_mul, Nat.cast_ofNat] at hc
    have hc' : |(D₀.outDeg v : ℝ) - (h : ℝ)| < δ_deg * (n : ℝ) := by
      have : (2 : ℝ) * (h : ℝ) * ((1 : ℝ) / 2) = (h : ℝ) := by ring
      rwa [this] at hc
    rw [abs_lt] at hc'
    constructor
    · have h1 : (D₀.outDeg v : ℝ) - (h : ℝ) < (K_deg : ℝ) + 1 :=
        lt_trans hc'.2 (Nat.lt_floor_add_one _)
      have h2 : (D₀.outDeg v : ℝ) < ((h + K_deg + 1 : ℕ) : ℝ) := by push_cast; linarith
      have h3 : D₀.outDeg v < h + K_deg + 1 := by exact_mod_cast h2
      omega
    · have h1 : (h : ℝ) - (D₀.outDeg v : ℝ) < (K_deg : ℝ) + 1 :=
        lt_trans (by linarith [hc'.1]) (Nat.lt_floor_add_one _)
      have h2 : (h : ℝ) < ((D₀.outDeg v + K_deg + 1 : ℕ) : ℝ) := by push_cast; linarith
      have h3 : h < D₀.outDeg v + K_deg + 1 := by exact_mod_cast h2
      omega
  have hΦ₀_le : (outExcess D₀ h : ℝ) ≤ δ_deg * (n : ℝ) ^ 2 := by
    have hnat : outExcess D₀ h ≤ n * K_deg := by
      unfold outExcess
      calc ∑ v : Fin n, (D₀.outDeg v - h)
          ≤ ∑ _v : Fin n, K_deg := Finset.sum_le_sum fun v _ => by have := (hdeg₀ v).1; omega
        _ = n * K_deg := by simp
    have hr : (outExcess D₀ h : ℝ) ≤ (n : ℝ) * (K_deg : ℝ) := by exact_mod_cast hnat
    nlinarith
  have h2paths : ∀ x y : Fin n, x ≠ y →
      2 * (K_deg + 2 * M) + outExcess D₀ h / M < D₀.commonSignedCount {x} {y} := by
    intro x y hxy
    have hmem : ({x}, {y}) ∈ validPairs n t' := by
      simp only [validPairs, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and]
      refine ⟨Finset.disjoint_singleton.mpr hxy, ?_, ?_⟩
      · rw [Finset.card_union_of_disjoint (Finset.disjoint_singleton.mpr hxy)]; simp
      · rw [Finset.card_union_of_disjoint (Finset.disjoint_singleton.mpr hxy)]; simp; omega
    have hcard_u : ({x} ∪ {y} : Finset (Fin n)).card = 2 := by
      rw [Finset.card_union_of_disjoint (Finset.disjoint_singleton.mpr hxy)]; simp
    have hc := hD₀_conc ({x}, {y}) hmem
    have hT := hT_ge ({x}, {y}) hmem
    rw [hcard_u] at hc hT
    have hζ_sm : ζ ≤ (1 : ℝ) / 32 := le_trans hζ_le (by linarith)
    have hT_lb : (15 : ℝ) / 16 * (n : ℝ) ≤ ((commonUndirNbrs U' ({x} ∪ {y})).card : ℝ) := by
      push_cast at hT; nlinarith
    have hdiv_le : ((outExcess D₀ h / M : ℕ) : ℝ) ≤ (1 : ℝ) / 100 * (n : ℝ) := by
      have h1 : ((outExcess D₀ h / M : ℕ) : ℝ) ≤ (outExcess D₀ h : ℝ) / (M : ℝ) := by
        rw [le_div_iff₀ (by exact_mod_cast hM_pos)]
        exact_mod_cast Nat.div_mul_le_self (outExcess D₀ h) M
      have h2 : (outExcess D₀ h : ℝ) / (M : ℝ) ≤ (δ_deg * (n : ℝ) ^ 2) / (cap * (n : ℝ)) := by
        calc (outExcess D₀ h : ℝ) / (M : ℝ)
            ≤ (δ_deg * (n : ℝ) ^ 2) / (M : ℝ) :=
              div_le_div_of_nonneg_right hΦ₀_le (by exact_mod_cast (le_of_lt hM_pos))
          _ ≤ (δ_deg * (n : ℝ) ^ 2) / (cap * (n : ℝ)) :=
              div_le_div_of_nonneg_left (by positivity) (mul_pos hcap_pos hn_pos) hM_ge
      have h3 : (δ_deg * (n : ℝ) ^ 2) / (cap * (n : ℝ)) = (1 : ℝ) / 100 * (n : ℝ) := by
        dsimp only [δ_deg]; field_simp
      linarith
    have hcap_sm : cap < (1 : ℝ) / 300 := by
      have ht2 : (2 : ℝ) ≤ (t' : ℝ) := by exact_mod_cast ht'_ge2
      dsimp only [cap]
      rw [div_lt_iff₀ (by linarith)]
      nlinarith [hmargin_lt, ht2]
    have hδ_sm : δ_deg < (1 : ℝ) / 30000 := by dsimp only [δ_deg]; linarith
    have hbound_r : ((2 * (K_deg + 2 * M) + outExcess D₀ h / M : ℕ) : ℝ) <
        (D₀.commonSignedCount {x} {y} : ℝ) := by
      push_cast
      have habs := (abs_lt.mp hc).1
      have hpow2 : ((1 : ℝ) / 2) ^ (2 : ℕ) = (1 : ℝ) / 4 := by norm_num
      rw [hpow2] at habs
      have hn100 : (100 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_ge100
      have h1 : 2 * ((K_deg : ℝ) + 2 * (M : ℝ)) ≤ (2 * δ_deg + 4 * cap) * (n : ℝ) + 4 := by linarith
      have h2 : (2 * δ_deg + 4 * cap) * (n : ℝ) ≤ (1 : ℝ) / 50 * (n : ℝ) :=
        mul_le_mul_of_nonneg_right (by linarith) (le_of_lt hn_pos)
      have h3 : δ_deg * (n : ℝ) ≤ (1 : ℝ) / 50 * (n : ℝ) :=
        mul_le_mul_of_nonneg_right (by linarith) (le_of_lt hn_pos)
      linarith
    exact_mod_cast hbound_r
  obtain ⟨D, hD_ori, hD_reg, hD_chg⟩ :=
    repair_orientation_regular hreg' D₀ hD₀ hM_pos hdeg₀ h2paths
  -- Step 4: Verify `(ε, t)`-typicality of `D`:
  have halg : 16 * (t' : ℝ) / margin ≤ (n : ℝ) := by
    have h1 : (N_alg : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_alg
    dsimp only [N_alg] at h1
    rw [Nat.cast_add] at h1
    norm_num at h1
    linarith [Nat.le_ceil (16 * (t' : ℝ) / margin)]
  exact ⟨D, hD_ori, typicality_of_repaired_orientation hε_pos hε_le ht'_ge2 ht_le_t'
    rfl hζ_pos hζ_le rfl hmargin_pos rfl rfl hn_pos halg h2h_ge h2h_lt_n
    hK_le hM_le U' D₀ D hD_ori hD_reg hD_chg hT_ge hD₀_conc⟩

end Bermond
