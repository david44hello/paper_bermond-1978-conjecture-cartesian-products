-- Copyright (C) Dave Goel 2026--now.
-- SPDX-License-Identifier: Apache-2.0
module

public import Bermond.Defs.External
public import Bermond.Proofs.Sec1Prelims
public import Bermond.Proofs.Sec6ThreeRow
public import Bermond.Proofs.Sec6PFL
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Top-Level Assembly Helpers: All-Rank Reduction, Corollary 1.3, and Theorem 1.1

Proves all top-level reductions that sit above the fixed-slack cycle-factor
theorem (`r = 1`, odd `m ≥ 3`, `(2 + η) s ≤ n ≤ 6 s - 4`):
1. **`isHamiltonDecomposable_of_iso`**, **`boxProd_iso`**, **`isHamiltonDecomposable_sup`**:
   Graph-isomorphism transport and disjoint-union combination of `HamiltonDecomp`.
2. **`stong_of_fintype`**: Lifts `Stong1991Hypothesis` from `Fin m`, `Fin n` to
   arbitrary `[Fintype V] [Fintype W]`.
3. **`all_rank_of_cycle_factor`**: Reduces any `(r ≥ 1, m ≥ 3, s ≥ s₁(η))` with
   `n ≥ (2 + η) s` to the odd-cycle-factor case `r = 1, Odd m, 3 ≤ m`.
4. **`cor_1_3_of_fixed_slack`**: Derives Corollary 1.3 (`cor:C`) from Theorem 1.2
   at `η = 2` via `claim_1_bipartite_order_bound_proved`.
5. **`thm_1_1_of_fixed_slack`**: Derives Theorem 1.1 (`thm:A`) from Theorem 1.2,
   Lemma 6.2 (`lem_6_2_three_row_exchange_proved`), and Theorem 6.3
   (`thm_6_3_prescribed_linear_forest_proved`).
-/

@[expose] public section

namespace Bermond

section GraphTransport

/-- Transport `IsHamiltonCycleGraph` along a graph isomorphism. -/
lemma isHamiltonCycleGraph_of_iso {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (hG : IsHamiltonCycleGraph G) : IsHamiltonCycleGraph H := by
  have hcard : Fintype.card V = Fintype.card W := Fintype.card_congr e.toEquiv
  have h3 := hG.1
  refine ⟨by omega, ?_⟩
  rcases hG.2 with ⟨iso⟩
  refine ⟨?_⟩
  have h1 : SimpleGraph.cycleGraph (Fintype.card W) ≃g SimpleGraph.cycleGraph (Fintype.card V) := by
    rw [hcard]
  exact h1.trans (iso.trans e)

/-- Transport `IsHamiltonDecomposable` along a graph isomorphism. -/
lemma isHamiltonDecomposable_of_iso {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) {r : ℕ}
    (hG : IsHamiltonDecomposable G r) : IsHamiltonDecomposable H r := by
  rcases hG with ⟨D⟩
  refine ⟨⟨fun i => (D.cycles i).comap e.symm, ?_, ?_, ?_⟩⟩
  · intro i
    have hmap_iso : D.cycles i ≃g (D.cycles i).comap e.symm :=
      { toEquiv := e.toEquiv
        map_rel_iff' := fun {a b} => by simp [SimpleGraph.comap_adj] }
    exact isHamiltonCycleGraph_of_iso hmap_iso (D.isCycle i)
  · intro i j hij
    rw [disjoint_iff]
    ext u v
    simp only [SimpleGraph.inf_adj, SimpleGraph.comap_adj, SimpleGraph.bot_adj, iff_false, not_and]
    intro h1 h2
    exact (D.pairwiseDisjoint hij).le_bot
      (show (D.cycles i ⊓ D.cycles j).Adj (e.symm u) (e.symm v) from ⟨h1, h2⟩)
  · ext u v
    simp only [SimpleGraph.iSup_adj, SimpleGraph.comap_adj]
    constructor
    · rintro ⟨i, hi⟩
      have hG' : G.Adj (e.symm u) (e.symm v) :=
        (le_of_eq D.iSup_eq) (SimpleGraph.iSup_adj.mpr ⟨i, hi⟩)
      have := e.map_rel_iff.mpr hG'
      simpa using this
    · intro huv
      have hG' : G.Adj (e.symm u) (e.symm v) := by
        rw [← e.map_rel_iff]; simpa using huv
      have hsup : (⨆ i, D.cycles i).Adj (e.symm u) (e.symm v) :=
        (le_of_eq D.iSup_eq.symm) hG'
      exact SimpleGraph.iSup_adj.mp hsup

/-- Functorial isomorphism of Cartesian products `G₁ □ H₁ ≃g G₂ □ H₂`. -/
def boxProdIso {V₁ V₂ W₁ W₂ : Type*}
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂}
    (eG : G₁ ≃g G₂) (eH : H₁ ≃g H₂) : (G₁ □ H₁) ≃g (G₂ □ H₂) where
  toEquiv := Equiv.prodCongr eG.toEquiv eH.toEquiv
  map_rel_iff' := by
    rintro ⟨u₁, v₁⟩ ⟨u₂, v₂⟩
    simp only [SimpleGraph.boxProd_adj, Equiv.prodCongr_apply, Prod.map_apply,
      RelIso.coe_fn_toEquiv, eG.map_rel_iff, eH.map_rel_iff,
      EmbeddingLike.apply_eq_iff_eq]

/-- Disjoint union of two Hamilton-decomposable graphs on the same vertex set is Hamilton-decomposable. -/
lemma isHamiltonDecomposable_sup {V : Type*} [Fintype V]
    {G₁ G₂ : SimpleGraph V} {r₁ r₂ : ℕ}
    (hdisj : Disjoint G₁ G₂)
    (h1 : IsHamiltonDecomposable G₁ r₁) (h2 : IsHamiltonDecomposable G₂ r₂) :
    IsHamiltonDecomposable (G₁ ⊔ G₂) (r₁ + r₂) := by
  rcases h1 with ⟨D₁⟩
  rcases h2 with ⟨D₂⟩
  let e : Fin (r₁ + r₂) ≃ Fin r₁ ⊕ Fin r₂ := finSumFinEquiv.symm
  refine ⟨⟨fun i => Sum.elim D₁.cycles D₂.cycles (e i), ?_, ?_, ?_⟩⟩
  · intro i
    cases h : e i with
    | inl j => exact D₁.isCycle j
    | inr j => exact D₂.isCycle j
  · intro i₁ i₂ hne
    have hne' : e i₁ ≠ e i₂ := fun h => hne (e.injective h)
    cases h1' : e i₁ with
    | inl j₁ =>
      cases h2' : e i₂ with
      | inl j₂ =>
        exact D₁.pairwiseDisjoint fun h => hne' (by rw [h1', h2', h])
      | inr j₂ =>
        have hle1 : D₁.cycles j₁ ≤ G₁ := le_trans (le_iSup D₁.cycles j₁) (le_of_eq D₁.iSup_eq)
        have hle2 : D₂.cycles j₂ ≤ G₂ := le_trans (le_iSup D₂.cycles j₂) (le_of_eq D₂.iSup_eq)
        exact Disjoint.mono hle1 hle2 hdisj
    | inr j₁ =>
      cases h2' : e i₂ with
      | inl j₂ =>
        have hle1 : D₂.cycles j₁ ≤ G₂ := le_trans (le_iSup D₂.cycles j₁) (le_of_eq D₂.iSup_eq)
        have hle2 : D₁.cycles j₂ ≤ G₁ := le_trans (le_iSup D₁.cycles j₂) (le_of_eq D₁.iSup_eq)
        exact Disjoint.mono hle1 hle2 hdisj.symm
      | inr j₂ =>
        exact D₂.pairwiseDisjoint fun h => hne' (by rw [h1', h2', h])
  · ext u v
    simp only [SimpleGraph.iSup_adj, SimpleGraph.sup_adj]
    constructor
    · rintro ⟨i, hi⟩
      cases h : e i with
      | inl j =>
        rw [h] at hi; left; rw [← D₁.iSup_eq]; exact SimpleGraph.iSup_adj.mpr ⟨j, hi⟩
      | inr j =>
        rw [h] at hi; right; rw [← D₂.iSup_eq]; exact SimpleGraph.iSup_adj.mpr ⟨j, hi⟩
    · rintro (h1' | h2')
      · rw [← D₁.iSup_eq, SimpleGraph.iSup_adj] at h1'
        rcases h1' with ⟨j, hj⟩
        exact ⟨e.symm (Sum.inl j), by simpa [e] using hj⟩
      · rw [← D₂.iSup_eq, SimpleGraph.iSup_adj] at h2'
        rcases h2' with ⟨j, hj⟩
        exact ⟨e.symm (Sum.inr j), by simpa [e] using hj⟩

/-- Lift `Stong1991Hypothesis` from `Fin m`, `Fin n` to arbitrary finite types `V, W`. -/
lemma stong_of_fintype (hStong : Stong1991Hypothesis)
    {V W : Type} [Fintype V] [Fintype W] (G : SimpleGraph V) (H : SimpleGraph W)
    {r s : ℕ} (hr : 1 ≤ r) (hrs : r ≤ s)
    (hG : IsHamiltonDecomposable G r) (hH : IsHamiltonDecomposable H s)
    (hcond : s ≤ 3 * r ∨ 3 ≤ r ∨ Even (Fintype.card V) ∨ 6 * ceilDiv s r - 3 ≤ Fintype.card W) :
    IsHamiltonDecomposable (G □ H) (r + s) := by
  let eV : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let eW : W ≃ Fin (Fintype.card W) := Fintype.equivFin W
  let G' : SimpleGraph (Fin (Fintype.card V)) := G.map eV.toEmbedding
  let H' : SimpleGraph (Fin (Fintype.card W)) := H.map eW.toEmbedding
  have isoG : G ≃g G' :=
    { toEquiv := eV
      map_rel_iff' := fun {a b} => by
        rw [SimpleGraph.map_adj]
        constructor
        · rintro ⟨a', b', hab, ha, hb⟩; rwa [← eV.injective ha, ← eV.injective hb]
        · intro hab; exact ⟨a, b, hab, rfl, rfl⟩ }
  have isoH : H ≃g H' :=
    { toEquiv := eW
      map_rel_iff' := fun {a b} => by
        rw [SimpleGraph.map_adj]
        constructor
        · rintro ⟨a', b', hab, ha, hb⟩; rwa [← eW.injective ha, ← eW.injective hb]
        · intro hab; exact ⟨a, b, hab, rfl, rfl⟩ }
  have hprod := hStong (Fintype.card V) (Fintype.card W) r s G' H' hr hrs
    (isHamiltonDecomposable_of_iso isoG hG) (isHamiltonDecomposable_of_iso isoH hH) hcond
  exact isHamiltonDecomposable_of_iso (boxProdIso isoG.symm isoH.symm) hprod

/-- A rank-`1` Hamilton-decomposable graph `G` on `V` is isomorphic to `cycleGraph (Fintype.card V)`. -/
lemma iso_cycleGraph_of_rank_one {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : IsHamiltonDecomposable G 1) :
    Nonempty (SimpleGraph.cycleGraph (Fintype.card V) ≃g G) := by
  rcases hG with ⟨D⟩
  have hEq : D.cycles ⟨0, by omega⟩ = G := by
    trans (⨆ i, D.cycles i)
    · ext u v
      simp only [SimpleGraph.iSup_adj]
      constructor
      · intro h; exact ⟨⟨0, by omega⟩, h⟩
      · rintro ⟨⟨i, hi⟩, h⟩
        have hi0 : i = 0 := by omega
        subst hi0; exact h
    · exact D.iSup_eq
  rcases (D.isCycle ⟨0, by omega⟩).2 with ⟨iso⟩
  exact ⟨hEq ▸ iso⟩

end GraphTransport

section TopAssembly

/-- **All-rank fixed-slack reduction (`all_rank_of_cycle_factor`):**
Given a cycle-factor fixed-slack solver (for `r = 1`, `Odd m`, `3 ≤ m`, `(2 + η) s ≤ n`),
extends it uniformly to all ranks `r ≥ 1` and all orders `m ≥ 3` via Stong (1991),
factor-swap (`r > s`), and the `r = 2` cycle split at `η = 1`. -/
theorem all_rank_of_cycle_factor
    (hStong : Stong1991Hypothesis)
    (hCycle : ∀ η : ℝ, 0 < η →
      ∃ t_η : ℕ, ∀ (s m : ℕ) {W : Type} [Fintype W] (H : SimpleGraph W),
        t_η ≤ s → Odd m → 3 ≤ m →
        (2 + η) * (s : ℝ) ≤ (Fintype.card W : ℝ) →
        IsHamiltonDecomposable H s →
        IsHamiltonDecomposable (SimpleGraph.cycleGraph m □ H) (s + 1)) :
    ∀ η : ℝ, 0 < η →
      ∃ s₁ : ℕ, ∀ (s r : ℕ) {V W : Type} [Fintype V] [Fintype W]
        (G : SimpleGraph V) (H : SimpleGraph W),
        s₁ ≤ s → 1 ≤ r → 3 ≤ Fintype.card V →
        (2 + η) * (s : ℝ) ≤ (Fintype.card W : ℝ) →
        IsHamiltonDecomposable G r →
        IsHamiltonDecomposable H s →
        IsHamiltonDecomposable (G □ H) (r + s) := by
  intro η hη
  obtain ⟨t_η, ht_η⟩ := hCycle η hη
  obtain ⟨t_1, ht_1⟩ := hCycle 1 zero_lt_one
  refine ⟨max (max t_η (2 * t_1 + 2)) 3, ?_⟩
  intro s r V W _ _ G H hs hr hm3 hn_slack hG hH
  have hs3 : 3 ≤ s := le_trans (le_max_right _ _) hs
  have hs_tη : t_η ≤ s := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hs
  have hs_t1 : 2 * t_1 + 2 ≤ s := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hs
  -- Case 1: `r > s` → swap `G ↔ H` and apply Stong (since `3 ≤ s`!):
  by_cases hrs : r ≤ s
  swap
  · have hsr : s ≤ r := by omega
    have hswap := stong_of_fintype hStong H G (by omega) hsr hH hG (Or.inr (Or.inl hs3))
    exact (claim_1_r_gt_s_swap_proved G H r s).mpr hswap
  -- Case 2: `3 ≤ r` or `Even (Fintype.card V)` → Stong directly!
  by_cases hr3 : 3 ≤ r
  · exact stong_of_fintype hStong G H hr hrs hG hH (Or.inr (Or.inl hr3))
  by_cases hm_even : Even (Fintype.card V)
  · exact stong_of_fintype hStong G H hr hrs hG hH (Or.inr (Or.inr (Or.inl hm_even)))
  have hm_odd : Odd (Fintype.card V) := Nat.not_even_iff_odd.mp hm_even
  -- Remaining cases: `r = 1` or `r = 2`, `Odd (Fintype.card V)`:
  have hr12 : r = 1 ∨ r = 2 := by omega
  rcases hr12 with rfl | rfl
  · -- `r = 1`: `G ≃g cycleGraph |V|`, apply `ht_η`:
    rcases iso_cycleGraph_of_rank_one hG with ⟨isoG⟩
    have hprod := ht_η s (Fintype.card V) H hs_tη hm_odd hm3 hn_slack hH
    have h1s : 1 + s = s + 1 := by omega
    rw [h1s]
    exact isHamiltonDecomposable_of_iso (boxProdIso isoG (SimpleGraph.Iso.refl)) hprod
  · -- `r = 2`: split `G = G₁ ⊕ G₂` and `H = H₁ ⊕ H₂` into `⌊s/2⌋, ⌈s/2⌉ ≥ t_1`, each with `n > 3 * q_j`!
    have hn_2s1 : 2 * s + 1 ≤ Fintype.card W := by
      -- Since `s ≥ 3` and `(2 + η) * s ≤ n`, wait: if `η` is tiny, `(2 + η) * s` could be `< 2s + 1`,
      -- EXCEPT `H` is simple `2s`-regular, so `2s + 1 ≤ Fintype.card W` ALWAYS holds from `hH`!
      rcases hH with ⟨D⟩
      have hW_ne : Nonempty W := by
        by_contra hne
        have h0 : Fintype.card W = 0 := Fintype.card_eq_zero_iff.mpr (not_nonempty_iff.mp hne)
        have hpos : (0 : ℝ) < (2 + η) * (s : ℝ) := by positivity
        rw [h0] at hn_slack; simp at hn_slack; linarith
      rcases hW_ne with ⟨w₀⟩
      have hdeg := hamiltonDecomp_neighborSet_ncard D w₀
      have hle : (H.neighborSet w₀).ncard + 1 ≤ Fintype.card W := by
        classical
        have hsub : insert w₀ (Finset.univ.filter fun w => H.Adj w₀ w) ⊆ Finset.univ := Finset.subset_univ _
        have hnw : w₀ ∉ Finset.univ.filter fun w => H.Adj w₀ w := by simp
        have hcard := Finset.card_le_card hsub
        rw [Finset.card_insert_of_notMem hnw, Finset.card_univ] at hcard
        have hnc : (H.neighborSet w₀).ncard = (Finset.univ.filter fun w => H.Adj w₀ w).card := by
          rw [← Set.ncard_coe_finset]; congr 1; ext w; simp [SimpleGraph.mem_neighborSet]
        omega
      omega
    obtain ⟨hq1_lt, hq2_lt, G₁, G₂, H₁, H₂, hG1, hG2, hH1, hH2, hdisj, hsup⟩ :=
      claim_1_r2_cycle_split_proved G H s (by omega) hn_2s1 hG hH
    rcases iso_cycleGraph_of_rank_one hG1 with ⟨iso1⟩
    rcases iso_cycleGraph_of_rank_one hG2 with ⟨iso2⟩
    have hprod1 : IsHamiltonDecomposable (G₁ □ H₁) (s / 2 + 1) :=
      isHamiltonDecomposable_of_iso (boxProdIso iso1 (SimpleGraph.Iso.refl))
        (ht_1 (s / 2) (Fintype.card V) H₁ (by omega) hm_odd hm3 (by linarith) hH1)
    have hprod2 : IsHamiltonDecomposable (G₂ □ H₂) ((s + 1) / 2 + 1) :=
      isHamiltonDecomposable_of_iso (boxProdIso iso2 (SimpleGraph.Iso.refl))
        (ht_1 ((s + 1) / 2) (Fintype.card V) H₂ (by omega) hm_odd hm3 (by linarith) hH2)
    have hcomb := isHamiltonDecomposable_sup hdisj hprod1 hprod2
    rw [hsup] at hcomb
    have hrank : s / 2 + 1 + ((s + 1) / 2 + 1) = 2 + s := by omega
    rwa [hrank] at hcomb

/-- **Corollary 1.3 (`cor:C`):** Derived immediately from Theorem 1.2 at `η = 2`. -/
theorem cor_1_3_of_fixed_slack
    (hThm12 : ∀ η : ℝ, 0 < η →
      ∃ s₁ : ℕ, ∀ (s r : ℕ) {V W : Type} [Fintype V] [Fintype W]
        (G : SimpleGraph V) (H : SimpleGraph W),
        s₁ ≤ s → 1 ≤ r → 3 ≤ Fintype.card V →
        (2 + η) * (s : ℝ) ≤ (Fintype.card W : ℝ) →
        IsHamiltonDecomposable G r →
        IsHamiltonDecomposable H s →
        IsHamiltonDecomposable (G □ H) (r + s)) :
    ∃ s₂ : ℕ, ∀ (s r : ℕ) {V W : Type} [Fintype V] [Fintype W]
      (G : SimpleGraph V) (H : SimpleGraph W),
      s₂ ≤ s → 1 ≤ r → 3 ≤ Fintype.card V →
      IsHamiltonDecomposable G r →
      IsHamiltonDecomposable H s →
      H.IsBipartite →
      IsHamiltonDecomposable (G □ H) (r + s) := by
  obtain ⟨s₂, hs₂⟩ := hThm12 2 (by norm_num)
  refine ⟨s₂, fun s r V W _ _ G H hs hr hm3 hG hH hbip => ?_⟩
  have h4s : 4 * s ≤ Fintype.card W := claim_1_bipartite_order_bound_proved H s hH hbip
  have hslack : (2 + (2 : ℝ)) * (s : ℝ) ≤ (Fintype.card W : ℝ) := by
    have : ((4 * s : ℕ) : ℝ) ≤ (Fintype.card W : ℝ) := by exact_mod_cast h4s
    push_cast at this; linarith
  exact hs₂ s r G H hs hr hm3 hslack hG hH

/-- **Theorem 1.1 (`thm:A`):** Uniform asymptotic resolution of Bermond's conjecture,
combining Theorem 1.2 (fixed slack) with Section 6 (`lem_6_2`, `thm_6_3`) in the
near-complete regime `1 ≤ n - 2s < ξ n`. -/
theorem thm_1_1_of_fixed_slack
    (hStong : Stong1991Hypothesis)
    (hKOT : KOT2010Thm16Hypothesis)
    (hKS : KS2022Hypothesis)
    (hThm12 : ∀ η : ℝ, 0 < η →
      ∃ s₁ : ℕ, ∀ (s r : ℕ) {V W : Type} [Fintype V] [Fintype W]
        (G : SimpleGraph V) (H : SimpleGraph W),
        s₁ ≤ s → 1 ≤ r → 3 ≤ Fintype.card V →
        (2 + η) * (s : ℝ) ≤ (Fintype.card W : ℝ) →
        IsHamiltonDecomposable G r →
        IsHamiltonDecomposable H s →
        IsHamiltonDecomposable (G □ H) (r + s)) :
    ∃ s₀ : ℕ, ∀ (s r : ℕ) {V W : Type} [Fintype V] [Fintype W]
      (G : SimpleGraph V) (H : SimpleGraph W),
      s₀ ≤ s → 1 ≤ r → 3 ≤ Fintype.card V → 2 * s + 1 ≤ Fintype.card W →
      IsHamiltonDecomposable G r →
      IsHamiltonDecomposable H s →
      IsHamiltonDecomposable (G □ H) (r + s) := by
  classical
  obtain ⟨ξ, n₀, hξ_pos, hξ_le, hPFL⟩ := thm_6_3_prescribed_linear_forest_proved hKOT hKS
  let η₀ : ℝ := 2 * ξ / (1 - ξ)
  have hη₀_pos : 0 < η₀ := div_pos (by positivity) (by linarith)
  obtain ⟨s₁_η0, hs₁_η0⟩ := hThm12 η₀ hη₀_pos
  obtain ⟨s₁_1, hs₁_1⟩ := hThm12 1 zero_lt_one
  let s₀ : ℕ := max (max s₁_η0 (2 * s₁_1 + 2)) (max n₀ 3)
  refine ⟨s₀, ?_⟩
  intro s r V W _ _ G H hs hr hm3 hn_2s1 hG hH
  have hs3 : 3 ≤ s := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hs
  have hs_n0 : n₀ ≤ s := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hs
  have hs_η0 : s₁_η0 ≤ s := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hs
  have hs_1 : 2 * s₁_1 + 2 ≤ s := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hs
  -- Case 1: `r > s` → swap and apply Stong (`3 ≤ s`):
  by_cases hrs : r ≤ s
  swap
  · have hswap := stong_of_fintype hStong H G (by omega) (by omega) hH hG (Or.inr (Or.inl hs3))
    exact (claim_1_r_gt_s_swap_proved G H r s).mpr hswap
  -- Case 2: `3 ≤ r` or `Even |V|` → Stong:
  by_cases hr3 : 3 ≤ r
  · exact stong_of_fintype hStong G H hr hrs hG hH (Or.inr (Or.inl hr3))
  by_cases hm_even : Even (Fintype.card V)
  · exact stong_of_fintype hStong G H hr hrs hG hH (Or.inr (Or.inr (Or.inl hm_even)))
  have hm_odd : Odd (Fintype.card V) := Nat.not_even_iff_odd.mp hm_even
  -- Case 3: `r = 2` → cycle split + Theorem 1.2 at `η = 1`:
  have hr12 : r = 1 ∨ r = 2 := by omega
  rcases hr12 with rfl | rfl
  · -- `r = 1`, `Odd |V|`: partition `|W| ≥ 2s + 1` via `claim_1_regime_partition_proved`!
    have hpart := (claim_1_regime_partition_proved ξ hξ_pos hξ_le (Fintype.card W) s hn_2s1).2
    rcases hpart with hslack | ⟨hd_pos, hd_lt_ξn, _⟩
    · -- Fixed-slack regime `|W| ≥ (2 + η₀) s`:
      exact hs₁_η0 s 1 G H hs_η0 le_rfl hm3 hslack hG hH
    · -- Near-complete regime `1 ≤ d := |W| - 2s < ξ |W|`:
      let d : ℕ := Fintype.card W - 2 * s
      have hn_eq : Fintype.card W = 2 * s + d := by dsimp only [d]; omega
      have hd_small25 : 25 * d < Fintype.card W := by
        have h1 : (d : ℝ) < ξ * (Fintype.card W : ℝ) := hd_lt_ξn
        have h2 : ξ * (Fintype.card W : ℝ) ≤ (1 : ℝ) / 25 * (Fintype.card W : ℝ) :=
          mul_le_mul_of_nonneg_right hξ_le (Nat.cast_nonneg _)
        have h3 : 25 * (d : ℝ) < (Fintype.card W : ℝ) := by linarith
        exact_mod_cast h3
      have hreg_H : H.IsRegularOfDegree (2 * s) := by
        rcases hH with ⟨D⟩
        intro v
        have hnc := hamiltonDecomp_neighborSet_ncard D v
        rw [SimpleGraph.degree, ← Set.ncard_coe_finset]
        convert hnc using 2; ext w; simp [SimpleGraph.mem_neighborSet]
      obtain ⟨D₀, D₁, X, H', hD0_le, hD1_le, hX_le, hH'_reg, _,
          hD0_lf, hD0_card, hD1_lf, hD1_card, hX_lf, hX_card, hglue⟩ :=
        lem_6_2_three_row_exchange_proved s d H hn_eq hd_pos hd_small25 hreg_H
      have hn_ge_n0 : n₀ ≤ Fintype.card W := by omega
      have h2s_ge : (1 - ξ) * (Fintype.card W : ℝ) ≤ 2 * (s : ℝ) := by
        have hcast : (Fintype.card W : ℝ) = 2 * (s : ℝ) + (d : ℝ) := by exact_mod_cast hn_eq
        linarith
      have hH_ncard : ∀ v : W, (H.neighborSet v).ncard = 2 * s := by
        rcases hH with ⟨D⟩; exact hamiltonDecomp_neighborSet_ncard D
      have hdec0 := hPFL s H D₀ hn_ge_n0 h2s_ge hH_ncard hD0_le hD0_lf hD0_card
      have hdec1 := hPFL s H D₁ hn_ge_n0 h2s_ge hH_ncard hD1_le hD1_lf hD1_card
      have hdec2 := hPFL s H' X hn_ge_n0 h2s_ge hH'_reg hX_le hX_lf hX_card
      have hprod := hglue hdec0 hdec1 hdec2 (Fintype.card V) hm_odd hm3
      rcases iso_cycleGraph_of_rank_one hG with ⟨isoG⟩
      have h1s : 1 + s = s + 1 := by omega
      rw [h1s]
      exact isHamiltonDecomposable_of_iso (boxProdIso isoG (SimpleGraph.Iso.refl)) hprod
  · -- `r = 2`: cycle split + Theorem 1.2 at `η = 1`:
    obtain ⟨hq1_lt, hq2_lt, G₁, G₂, H₁, H₂, hG1, hG2, hH1, hH2, hdisj, hsup⟩ :=
      claim_1_r2_cycle_split_proved G H s (by omega) hn_2s1 hG hH
    have hprod1 : IsHamiltonDecomposable (G₁ □ H₁) (1 + s / 2) :=
      hs₁_1 (s / 2) 1 G₁ H₁ (by omega) le_rfl hm3 (by linarith) hG1 hH1
    have hprod2 : IsHamiltonDecomposable (G₂ □ H₂) (1 + (s + 1) / 2) :=
      hs₁_1 ((s + 1) / 2) 1 G₂ H₂ (by omega) le_rfl hm3 (by linarith) hG2 hH2
    have hcomb := isHamiltonDecomposable_sup hdisj hprod1 hprod2
    rw [hsup] at hcomb
    have hrank : 1 + s / 2 + (1 + (s + 1) / 2) = 2 + s := by omega
    rwa [hrank] at hcomb

end TopAssembly

end Bermond
