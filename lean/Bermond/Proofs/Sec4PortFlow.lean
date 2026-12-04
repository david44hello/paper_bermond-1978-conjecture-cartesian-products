-- Copyright (C) Dave Goel 2026--now.
-- SPDX-License-Identifier: Apache-2.0
module

public import Bermond.Defs.Stage1
public import Bermond.Proofs.GraphTools
public import Bermond.Proofs.Sec4Prob
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Section 4: Quasirandom Port-Split and Exact `D*`-Regular Integral Flow (Lemma 4.1)

Proves Lemma 4.1 (`lem:port-flow`):
1. Deterministic `D*`-regular integral flow + tripartite hypergraph `Hstar` +
   distinct-witness absorbing-triple count (`C_abs = 16`) from quasirandom
   rectangle, row, and column bounds (`deterministic_Hstar_of_quasirandom`).
2. High-probability certification of the rectangle mixing, row minima, and
   column minima under fair independent port-split coins `μ` via McDiarmid's
   inequality (`bernoulliProd_mcdiarmid` from `Sec4Prob.lean`) and Cauchy–Schwarz.
-/

@[expose] public section

namespace Bermond

section PortFlowHelpers

/-- Every vertex of a Hamilton cycle graph on `Fin n` has degree exactly `2`. -/
lemma hamiltonCycleGraph_deg_eq_two {n : ℕ} {C : SimpleGraph (Fin n)}
    (hC : IsHamiltonCycleGraph C) (v : Fin n) :
    letI := Classical.decPred fun w : Fin n => C.Adj v w
    (Finset.univ.filter fun w : Fin n => C.Adj v w).card = 2 := by
  classical
  rcases hC with ⟨hn3, ⟨iso⟩⟩
  have hn3' : 3 ≤ n := by simpa using hn3
  have : NeZero n := ⟨by omega⟩
  rw [Fintype.card_fin] at iso
  let i : Fin n := iso.symm v
  have hcyc_iff : ∀ a b : Fin n, (SimpleGraph.cycleGraph n).Adj a b ↔ b = a + 1 ∨ a = b + 1 := by
    obtain ⟨k, hk⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
    have hsub : ∀ {m : ℕ} [NeZero m] (_ : m = k + 2) (x y : Fin m),
        (SimpleGraph.cycleGraph m).Adj x y ↔ y = x + 1 ∨ x = y + 1 := by
      intro m _ hm; subst hm; intro x y
      rw [SimpleGraph.cycleGraph_adj]
      constructor
      · rintro (h | h)
        · right; have := congrArg (fun z => z + y) h; simpa [sub_add_cancel, add_comm] using this
        · left; have := congrArg (fun z => z + x) h; simpa [sub_add_cancel, add_comm] using this
      · rintro (rfl | rfl)
        · right; simp
        · left; simp
    exact hsub hk
  have hset : (Finset.univ.filter fun w : Fin n => C.Adj v w) = {iso (i + 1), iso (i - 1)} := by
    ext w
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
    have hvw : C.Adj v w ↔ (SimpleGraph.cycleGraph n).Adj i (iso.symm w) := by
      have := iso.symm.map_rel_iff (a := v) (b := w)
      exact this.symm
    rw [hvw, hcyc_iff]
    constructor
    · rintro (h | h)
      · left; exact iso.symm.injective (by simpa using h)
      · right
        have h' : iso.symm w = i - 1 := eq_sub_of_add_eq h.symm
        exact iso.symm.injective (by simpa using h')
    · rintro (rfl | rfl)
      · left; simp
      · right; simp
  have hne : iso (i + 1) ≠ iso (i - 1) := by
    intro h
    have h1 : i + 1 = i - 1 := iso.injective h
    have h2 : (1 : Fin n) + 1 = 0 := by
      have := congrArg (fun z => z - i + 1) h1
      simpa [add_sub_cancel_left, sub_add_cancel] using this
    have hval : ((1 : Fin n) + 1).1 = 0 := congrArg Fin.val h2
    have h1mod : (1 : Fin n).1 = 1 := by change 1 % n = 1; exact Nat.mod_eq_of_lt (by omega)
    rw [Fin.val_add, h1mod, Nat.mod_eq_of_lt (by omega)] at hval
    omega
  have hconv : (@Finset.filter (Fin n) (fun w => C.Adj v w) (Classical.decPred _) Finset.univ).card =
      (Finset.univ.filter fun w : Fin n => C.Adj v w).card := by congr 1
  rw [hconv, hset, Finset.card_pair hne]

/-- Every Hamilton cycle on `Fin n` has exactly `n` edges. -/
lemma hamiltonCycleGraph_edgeFinset_card {n : ℕ} {C : SimpleGraph (Fin n)}
    (hC : IsHamiltonCycleGraph C) :
    letI := Classical.decPred fun e : Sym2 (Fin n) => e ∈ C.edgeSet
    (Finset.univ.filter fun e : Sym2 (Fin n) => e ∈ C.edgeSet).card = n := by
  classical
  have hsum : ∑ v : Fin n, (Finset.univ.filter fun w : Fin n => C.Adj v w).card = 2 * n := by
    calc ∑ v : Fin n, (Finset.univ.filter fun w : Fin n => C.Adj v w).card
        = ∑ _v : Fin n, 2 := Finset.sum_congr rfl fun v _ => hamiltonCycleGraph_deg_eq_two hC v
      _ = 2 * n := by simp [mul_comm]
  have hhs : ∑ v : Fin n, C.degree v = 2 * C.edgeFinset.card := C.sum_degrees_eq_twice_card_edges
  have hdeg_eq : ∀ v : Fin n, C.degree v = (Finset.univ.filter fun w : Fin n => C.Adj v w).card := by
    intro v
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    congr 1; ext w; simp [SimpleGraph.mem_neighborFinset]
  have h2e : 2 * C.edgeFinset.card = 2 * n := by
    rw [← hhs, ← hsum]
    exact Finset.sum_congr rfl fun v _ => hdeg_eq v
  have hfe : (Finset.univ.filter fun e : Sym2 (Fin n) => e ∈ C.edgeSet).card = C.edgeFinset.card := by
    congr 1; ext e; simp [SimpleGraph.mem_edgeFinset]
  have hconv : (@Finset.filter (Sym2 (Fin n)) (fun e => e ∈ C.edgeSet) (Classical.decPred _) Finset.univ).card =
      (Finset.univ.filter fun e : Sym2 (Fin n) => e ∈ C.edgeSet).card := by congr 1; ext e; simp
  rw [hconv, hfe]; omega

/-- **Deterministic core of Lemma 4.1:** Given a fixed port split `(A_vert, B_mate, B_set)`
satisfying the quasirandom rectangle, row-minimum, and column-minimum inequalities,
extract a `D_star`-regular subhypergraph `Hstar` with `degB ≤ k'`, `CodegLe 2`, and at least
`δ₁ * (k')^2 - 16 * k'` distinct-witness absorbing triples for every `(a₀, β)`. -/
theorem deterministic_Hstar_of_quasirandom {n s k' : ℕ}
    (H : SimpleGraph (Fin n)) (D : HamiltonDecomp H s)
    (C' : Finset (Fin s)) (hC'_card : C'.card = k')
    (A_vert B_mate : Fin k' → Fin n) (B_set : Finset (Fin n))
    (F_forb : Finset (Sym2 (Fin n)))
    (hA_inj : Function.Injective A_vert)
    (f δ₁ : ℝ) (D_star : ℕ)
    (hf_pos : 0 < f) (hδ₁ : δ₁ = f / 3)
    (hD_star_ge : (1 + δ₁) * (k' : ℝ) ≤ (D_star : ℝ))
    (hD_star_le : (D_star : ℝ) ≤ (1 + f / 2) * (k' : ℝ))
    (hrect : ∀ (X : Finset (Fin k')) (Y : Finset {c // c ∈ C'}),
      (1 + f) * (X.card : ℝ) * (Y.card : ℝ) - (f / 20) * (k' : ℝ) ^ 2 ≤
        ∑ a ∈ X, ∑ c ∈ Y,
          ((@Finset.filter (Fin n) (fun b => b ≠ B_mate a ∧ s(A_vert a, b) ∉ F_forb ∧
            (D.cycles c.1).Adj (A_vert a) b) (Classical.decPred _) B_set).card : ℝ))
    (hrow : ∀ a : Fin k',
      (1 + 3 * f / 4) * (k' : ℝ) ≤
        ∑ c : {c // c ∈ C'},
          ((@Finset.filter (Fin n) (fun b => b ≠ B_mate a ∧ s(A_vert a, b) ∉ F_forb ∧
            (D.cycles c.1).Adj (A_vert a) b) (Classical.decPred _) B_set).card : ℝ))
    (hcol : ∀ c : {c // c ∈ C'},
      (1 + 3 * f / 4) * (k' : ℝ) ≤
        ∑ a : Fin k',
          ((@Finset.filter (Fin n) (fun b => b ≠ B_mate a ∧ s(A_vert a, b) ∉ F_forb ∧
            (D.cycles c.1).Adj (A_vert a) b) (Classical.decPred _) B_set).card : ℝ)) :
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
        δ₁ * (k' : ℝ) ^ 2 - 16 * (k' : ℝ) ≤ (goodTriples.card : ℝ)) := by
  classical
  let avail (a : Fin k') (c : {c // c ∈ C'}) : Finset (Fin n) :=
    B_set.filter fun b => b ≠ B_mate a ∧ s(A_vert a, b) ∉ F_forb ∧ (D.cycles c.1).Adj (A_vert a) b
  let cap (a : Fin k') (c : {c // c ∈ C'}) : ℕ := (avail a c).card
  have hcap_le2 : ∀ a c, cap a c ≤ 2 := by
    intro a c
    have hsub : avail a c ⊆ Finset.univ.filter fun b => (D.cycles c.1).Adj (A_vert a) b := by
      intro b hb; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hb).2.2.2⟩
    have h2 := hamiltonCycleGraph_deg_eq_two (D.isCycle c.1) (A_vert a)
    have hconv : (Finset.univ.filter fun b => (D.cycles c.1).Adj (A_vert a) b).card = 2 := by
      convert h2
    exact le_trans (Finset.card_le_card hsub) (le_of_eq hconv)
  have hcard_eq : Fintype.card (Fin k') = Fintype.card {c // c ∈ C'} := by
    rw [Fintype.card_fin, Fintype.card_coe, hC'_card]
  -- Verify the cut condition for `bipartite_integral_regular_flow`:
  have hcut : ∀ (S : Finset (Fin k')) (T : Finset {c // c ∈ C'}),
      D_star * S.card ≤ D_star * T.card + ∑ a ∈ S, ∑ c ∈ Finset.univ \ T, cap a c := by
    intro S T
    let Y : Finset {c // c ∈ C'} := Finset.univ \ T
    have hYT : Y.card + T.card = k' := by
      have hsub : T ⊆ Finset.univ := Finset.subset_univ T
      have h1 := Finset.card_sdiff_add_card_eq_card hsub
      rw [Finset.card_univ, Fintype.card_coe, hC'_card] at h1
      exact h1
    by_cases hsmall : S.card ≤ T.card
    · exact le_trans (Nat.mul_le_mul_left D_star hsmall) (Nat.le_add_right _ _)
    · -- Need `D_star * (S.card - T.card) ≤ ∑ a ∈ S, ∑ c ∈ Y, cap a c`:
      have hreal : (D_star : ℝ) * (S.card : ℝ) ≤
          (D_star : ℝ) * (T.card : ℝ) + ∑ a ∈ S, ∑ c ∈ Y, (cap a c : ℝ) := by
        have hYTr : (Y.card : ℝ) + (T.card : ℝ) = (k' : ℝ) := by exact_mod_cast hYT
        have hS_le_k : (S.card : ℝ) ≤ (k' : ℝ) := by
          have := Finset.card_le_univ S; rw [Fintype.card_fin] at this
          exact_mod_cast this
        have hY_le_k : (Y.card : ℝ) ≤ (k' : ℝ) := by
          have : (0 : ℝ) ≤ (T.card : ℝ) := Nat.cast_nonneg T.card
          linarith
        have hST_pos : (0 : ℝ) ≤ (S.card : ℝ) - (T.card : ℝ) := by
          have : T.card ≤ S.card := by omega
          have : (T.card : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast this
          linarith
        have hD_rhs : (D_star : ℝ) * ((S.card : ℝ) - (T.card : ℝ)) ≤
            (1 + f / 2) * (k' : ℝ) * ((S.card : ℝ) - (T.card : ℝ)) :=
          mul_le_mul_of_nonneg_right hD_star_le hST_pos
        by_cases hS_half : 2 * (S.card : ℝ) ≤ (k' : ℝ)
        · -- Case 1: `|S| ≤ k'/2`, use row minima + `cap ≤ 2` on `T`:
          have hsum_row : ∀ a ∈ S,
              (1 + 3 * f / 4) * (k' : ℝ) - 2 * (T.card : ℝ) ≤ ∑ c ∈ Y, (cap a c : ℝ) := by
            intro a _
            have htot : (1 + 3 * f / 4) * (k' : ℝ) ≤ ∑ c : {c // c ∈ C'}, (cap a c : ℝ) := by
              convert hrow a
            have hsplit : ∑ c : {c // c ∈ C'}, (cap a c : ℝ) =
                (∑ c ∈ Y, (cap a c : ℝ)) + (∑ c ∈ T, (cap a c : ℝ)) := by
              have hu : Y ∪ T = Finset.univ := by ext c; simp [Y]
              have hd : Disjoint Y T := Finset.sdiff_disjoint
              rw [← Finset.sum_union hd, hu]
            have hT_le : ∑ c ∈ T, (cap a c : ℝ) ≤ 2 * (T.card : ℝ) := by
              calc ∑ c ∈ T, (cap a c : ℝ) ≤ ∑ _c ∈ T, (2 : ℝ) :=
                    Finset.sum_le_sum fun c _ => by exact_mod_cast hcap_le2 a c
                _ = 2 * (T.card : ℝ) := by simp [mul_comm]
            linarith
          have hsumS : (S.card : ℝ) * ((1 + 3 * f / 4) * (k' : ℝ) - 2 * (T.card : ℝ)) ≤
              ∑ a ∈ S, ∑ c ∈ Y, (cap a c : ℝ) := by
            calc (S.card : ℝ) * ((1 + 3 * f / 4) * (k' : ℝ) - 2 * (T.card : ℝ))
                = ∑ _a ∈ S, ((1 + 3 * f / 4) * (k' : ℝ) - 2 * (T.card : ℝ)) := by
                    rw [Finset.sum_const, nsmul_eq_mul]
              _ ≤ ∑ a ∈ S, ∑ c ∈ Y, (cap a c : ℝ) := Finset.sum_le_sum hsum_row
          have hT_nn : (0 : ℝ) ≤ (T.card : ℝ) := Nat.cast_nonneg _
          have hS_nn : (0 : ℝ) ≤ (S.card : ℝ) := Nat.cast_nonneg _
          have hk_nn : (0 : ℝ) ≤ (k' : ℝ) := Nat.cast_nonneg _
          have h1 : 0 ≤ (f / 4) * (S.card : ℝ) * (k' : ℝ) := by positivity
          have h2 : 0 ≤ ((1 + f / 2) * (k' : ℝ) - 2 * (S.card : ℝ)) * (T.card : ℝ) := by
            apply mul_nonneg _ hT_nn
            have : 0 ≤ (f / 2) * (k' : ℝ) := by positivity
            linarith
          linarith
        · by_cases hY_half : 2 * (Y.card : ℝ) ≤ (k' : ℝ)
          · -- Case 2: `|Y| ≤ k'/2`, use column minima + `cap ≤ 2` on `univ \ S`:
            let Sc : Finset (Fin k') := Finset.univ \ S
            have hSc : Sc.card + S.card = k' := by
              have h1 := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ S)
              rw [Finset.card_univ, Fintype.card_fin] at h1; exact h1
            have hScr : (Sc.card : ℝ) + (S.card : ℝ) = (k' : ℝ) := by exact_mod_cast hSc
            have hsum_col : ∀ c ∈ Y,
                (1 + 3 * f / 4) * (k' : ℝ) - 2 * (Sc.card : ℝ) ≤ ∑ a ∈ S, (cap a c : ℝ) := by
              intro c _
              have htot : (1 + 3 * f / 4) * (k' : ℝ) ≤ ∑ a : Fin k', (cap a c : ℝ) := by
                convert hcol c
              have hsplit : ∑ a : Fin k', (cap a c : ℝ) =
                  (∑ a ∈ S, (cap a c : ℝ)) + (∑ a ∈ Sc, (cap a c : ℝ)) := by
                have hu : S ∪ Sc = Finset.univ := by ext a; simp [Sc]
                have hd : Disjoint S Sc := Finset.disjoint_sdiff
                rw [← Finset.sum_union hd, hu]
              have hSc_le : ∑ a ∈ Sc, (cap a c : ℝ) ≤ 2 * (Sc.card : ℝ) := by
                calc ∑ a ∈ Sc, (cap a c : ℝ) ≤ ∑ _a ∈ Sc, (2 : ℝ) :=
                      Finset.sum_le_sum fun a _ => by exact_mod_cast hcap_le2 a c
                  _ = 2 * (Sc.card : ℝ) := by simp [mul_comm]
              linarith
            have hsumY : (Y.card : ℝ) * ((1 + 3 * f / 4) * (k' : ℝ) - 2 * (Sc.card : ℝ)) ≤
                ∑ a ∈ S, ∑ c ∈ Y, (cap a c : ℝ) := by
              rw [Finset.sum_comm]
              calc (Y.card : ℝ) * ((1 + 3 * f / 4) * (k' : ℝ) - 2 * (Sc.card : ℝ))
                  = ∑ _c ∈ Y, ((1 + 3 * f / 4) * (k' : ℝ) - 2 * (Sc.card : ℝ)) := by
                      rw [Finset.sum_const, nsmul_eq_mul]
                _ ≤ ∑ c ∈ Y, ∑ a ∈ S, (cap a c : ℝ) := Finset.sum_le_sum hsum_col
            have hSc_nn : (0 : ℝ) ≤ (Sc.card : ℝ) := Nat.cast_nonneg _
            have hY_nn : (0 : ℝ) ≤ (Y.card : ℝ) := Nat.cast_nonneg _
            have hk_nn : (0 : ℝ) ≤ (k' : ℝ) := Nat.cast_nonneg _
            have h1 : 0 ≤ (f / 4) * (Y.card : ℝ) * (k' : ℝ) := by positivity
            have h2 : 0 ≤ ((1 + f / 2) * (k' : ℝ) - 2 * (Y.card : ℝ)) * (Sc.card : ℝ) := by
              apply mul_nonneg _ hSc_nn
              have : 0 ≤ (f / 2) * (k' : ℝ) := by positivity
              linarith
            have hdiff_eq : (Y.card : ℝ) - (Sc.card : ℝ) = (S.card : ℝ) - (T.card : ℝ) := by linarith
            have hmul_diff : (1 + f / 2) * (k' : ℝ) * ((Y.card : ℝ) - (Sc.card : ℝ)) =
                (1 + f / 2) * (k' : ℝ) * ((S.card : ℝ) - (T.card : ℝ)) := by rw [hdiff_eq]
            linarith
          · -- Case 3: `|S| > k'/2` and `|Y| > k'/2`, use rectangle mixing `hrect`:
            push Not at hS_half hY_half
            have hR : (1 + f) * (S.card : ℝ) * (Y.card : ℝ) - (f / 20) * (k' : ℝ) ^ 2 ≤
                ∑ a ∈ S, ∑ c ∈ Y, (cap a c : ℝ) := by convert hrect S Y
            have hprod_ge : (k' : ℝ) ^ 2 / 4 ≤ (S.card : ℝ) * (Y.card : ℝ) := by
              have h1 : (k' : ℝ) / 2 ≤ (S.card : ℝ) := by linarith
              have h2 : (k' : ℝ) / 2 ≤ (Y.card : ℝ) := by linarith
              have hk_nn : (0 : ℝ) ≤ (k' : ℝ) / 2 := by positivity
              have hmul := mul_le_mul h1 h2 hk_nn (by linarith)
              linarith [show ((k' : ℝ) / 2) * ((k' : ℝ) / 2) = (k' : ℝ) ^ 2 / 4 by ring]
            have hident : (S.card : ℝ) * (Y.card : ℝ) - (k' : ℝ) * ((S.card : ℝ) - (T.card : ℝ)) =
                ((k' : ℝ) - (S.card : ℝ)) * ((k' : ℝ) - (Y.card : ℝ)) := by
              have : (T.card : ℝ) = (k' : ℝ) - (Y.card : ℝ) := by linarith
              rw [this]; ring
            have hprod_ge_cut : (k' : ℝ) * ((S.card : ℝ) - (T.card : ℝ)) ≤ (S.card : ℝ) * (Y.card : ℝ) := by
              have hnn : 0 ≤ ((k' : ℝ) - (S.card : ℝ)) * ((k' : ℝ) - (Y.card : ℝ)) :=
                mul_nonneg (by linarith) (by linarith)
              linarith
            have hmain1 : (1 + f / 2) * (k' : ℝ) * ((S.card : ℝ) - (T.card : ℝ)) ≤
                (1 + f / 2) * ((S.card : ℝ) * (Y.card : ℝ)) := by
              have hmul := mul_le_mul_of_nonneg_left hprod_ge_cut (by positivity : 0 ≤ 1 + f / 2)
              linarith
            have hmain2 : (f / 20) * (k' : ℝ) ^ 2 ≤ (f / 2) * ((S.card : ℝ) * (Y.card : ℝ)) := by
              have hmul := mul_le_mul_of_nonneg_left hprod_ge (by positivity : 0 ≤ f / 2)
              have hk2_nn : 0 ≤ (k' : ℝ) ^ 2 := sq_nonneg _
              have : (f / 20) * (k' : ℝ) ^ 2 ≤ (f / 8) * (k' : ℝ) ^ 2 := by
                have := mul_le_mul_of_nonneg_right (by linarith : f / 20 ≤ f / 8) hk2_nn
                linarith
              linarith
            linarith
      exact_mod_cast hreal
  -- Apply `bipartite_integral_regular_flow`:
  obtain ⟨flow, hflow_le, hflow_row, hflow_col⟩ :=
    bipartite_integral_regular_flow hcard_eq cap D_star hcut
  -- For each `(a, c)`, choose a subset `chosen a c ⊆ avail a c` of cardinality `flow a c`:
  have hex_sub : ∀ (a : Fin k') (c : {c // c ∈ C'}),
      ∃ s : Finset (Fin n), s ⊆ avail a c ∧ s.card = flow a c := fun a c =>
    Finset.exists_subset_card_eq (hflow_le a c)
  let chosen (a : Fin k') (c : {c // c ∈ C'}) : Finset (Fin n) := Classical.choose (hex_sub a c)
  have hchosen_sub : ∀ a c, chosen a c ⊆ avail a c := fun a c => (Classical.choose_spec (hex_sub a c)).1
  have hchosen_card : ∀ a c, (chosen a c).card = flow a c := fun a c => (Classical.choose_spec (hex_sub a c)).2
  let edges : Finset (Fin k' × {c // c ∈ C'} × Fin n) :=
    (Finset.univ : Finset (Fin k' × {c // c ∈ C'})).biUnion fun p =>
      (chosen p.1 p.2).image fun b => (p.1, p.2, b)
  let Hstar : Tripartite3Graph (Fin k') {c // c ∈ C'} (Fin n) := ⟨edges⟩
  have hmem_Hstar : ∀ a c b, (a, c, b) ∈ Hstar.edges ↔ b ∈ chosen a c := by
    intro a c b
    simp only [Hstar, edges, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image,
      Prod.mk.injEq]
    constructor
    · rintro ⟨⟨a', c'⟩, b', hb', rfl, rfl, rfl⟩; exact hb'
    · intro hb; exact ⟨(a, c), b, hb, rfl, rfl, rfl⟩
  have hH_spec : ∀ t ∈ Hstar.edges,
      t.2.2 ∈ B_set ∧ t.2.2 ≠ B_mate t.1 ∧ s(A_vert t.1, t.2.2) ∉ F_forb ∧
      (D.cycles t.2.1.1).Adj (A_vert t.1) t.2.2 := by
    rintro ⟨a, c, b⟩ ht
    have hb := hchosen_sub a c ((hmem_Hstar a c b).mp ht)
    have hf := Finset.mem_filter.mp hb
    exact ⟨hf.1, hf.2.1, hf.2.2.1, hf.2.2.2⟩
  -- Pairwise edge-disjointness of `D.cycles` implies `(a, b)` uniquely determines `c`:
  have hab_uniq : ∀ a c₁ c₂ b, (a, c₁, b) ∈ Hstar.edges → (a, c₂, b) ∈ Hstar.edges → c₁ = c₂ := by
    intro a c₁ c₂ b h1 h2
    by_contra hne
    have hval_ne : c₁.1 ≠ c₂.1 := fun h => hne (Subtype.ext h)
    have hbot : D.cycles c₁.1 ⊓ D.cycles c₂.1 ≤ ⊥ := (D.pairwiseDisjoint hval_ne).le_bot
    exact hbot (show (D.cycles c₁.1 ⊓ D.cycles c₂.1).Adj (A_vert a) b from
      ⟨(hH_spec _ h1).2.2.2, (hH_spec _ h2).2.2.2⟩)
  -- Degrees and codegrees:
  have hdegA : ∀ a : Fin k', Hstar.degA a = D_star := by
    intro a
    unfold Tripartite3Graph.degA
    have hpart : (Hstar.edges.filter fun t => t.1 = a) =
        Finset.univ.biUnion fun c : {c // c ∈ C'} => (chosen a c).image fun b => (a, c, b) := by
      ext ⟨a', c', b'⟩
      simp only [Finset.mem_filter, hmem_Hstar, Finset.mem_biUnion, Finset.mem_univ, true_and,
        Finset.mem_image, Prod.mk.injEq]
      constructor
      · rintro ⟨hb, rfl⟩; exact ⟨c', b', hb, rfl, rfl, rfl⟩
      · rintro ⟨c'', b'', hb, rfl, rfl, rfl⟩; exact ⟨hb, rfl⟩
    rw [hpart, Finset.card_biUnion]
    · calc ∑ c : {c // c ∈ C'}, ((chosen a c).image fun b => (a, c, b)).card
          = ∑ c : {c // c ∈ C'}, (chosen a c).card :=
            Finset.sum_congr rfl fun c _ => Finset.card_image_of_injective _ fun _ _ h => by cases h; rfl
        _ = ∑ c : {c // c ∈ C'}, flow a c := Finset.sum_congr rfl fun c _ => hchosen_card a c
        _ = D_star := hflow_row a
    · intro c₁ _ c₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]; intro t h1 h2
      rcases Finset.mem_image.mp h1 with ⟨_, _, rfl⟩
      rcases Finset.mem_image.mp h2 with ⟨_, _, heq⟩
      exact hne (congrArg (fun x => x.2.1) heq).symm
  have hdegC : ∀ c : {c // c ∈ C'}, Hstar.degC c = D_star := by
    intro c
    unfold Tripartite3Graph.degC
    have hpart : (Hstar.edges.filter fun t => t.2.1 = c) =
        Finset.univ.biUnion fun a : Fin k' => (chosen a c).image fun b => (a, c, b) := by
      ext ⟨a', c', b'⟩
      simp only [Finset.mem_filter, hmem_Hstar, Finset.mem_biUnion, Finset.mem_univ, true_and,
        Finset.mem_image, Prod.mk.injEq]
      constructor
      · rintro ⟨hb, rfl⟩; exact ⟨a', b', hb, rfl, rfl, rfl⟩
      · rintro ⟨a'', b'', hb, rfl, rfl, rfl⟩; exact ⟨hb, rfl⟩
    rw [hpart, Finset.card_biUnion]
    · calc ∑ a : Fin k', ((chosen a c).image fun b => (a, c, b)).card
          = ∑ a : Fin k', (chosen a c).card :=
            Finset.sum_congr rfl fun a _ => Finset.card_image_of_injective _ fun _ _ h => by cases h; rfl
        _ = ∑ a : Fin k', flow a c := Finset.sum_congr rfl fun a _ => hchosen_card a c
        _ = D_star := hflow_col c
    · intro a₁ _ a₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]; intro t h1 h2
      rcases Finset.mem_image.mp h1 with ⟨_, _, rfl⟩
      rcases Finset.mem_image.mp h2 with ⟨_, _, heq⟩
      exact hne (congrArg Prod.fst heq).symm
  have hdegB : ∀ b : Fin n, Hstar.degB b ≤ k' := by
    intro b
    unfold Tripartite3Graph.degB
    have hle : (Hstar.edges.filter fun t => t.2.2 = b).card ≤ (Finset.univ : Finset (Fin k')).card := by
      refine Finset.card_le_card_of_injOn (fun t => t.1) (fun _ _ => Finset.mem_univ _) ?_
      rintro ⟨a₁, c₁, b₁⟩ h1 ⟨a₂, c₂, b₂⟩ h2 ha
      dsimp only at ha; subst ha
      rcases Finset.mem_filter.mp h1 with ⟨he1, hb1⟩
      rcases Finset.mem_filter.mp h2 with ⟨he2, hb2⟩
      dsimp only at hb1 hb2
      rw [hab_uniq a₁ c₁ c₂ b₁ he1 (by rw [hb1, ← hb2]; exact he2)]
      rw [hb1, hb2]
    simpa using hle
  have hcodeg_ac : ∀ a c, (Hstar.edges.filter fun t => t.1 = a ∧ t.2.1 = c).card ≤ 2 := by
    intro a c
    have hle : (Hstar.edges.filter fun t => t.1 = a ∧ t.2.1 = c).card ≤ (chosen a c).card := by
      refine Finset.card_le_card_of_injOn (fun t => t.2.2) ?_ ?_
      · rintro ⟨a', c', b'⟩ ht
        rcases Finset.mem_filter.mp ht with ⟨he, rfl, rfl⟩
        exact (hmem_Hstar a' c' b').mp he
      · rintro ⟨a₁, c₁, b₁⟩ h1 ⟨a₂, c₂, b₂⟩ h2 hb
        rcases Finset.mem_filter.mp h1 with ⟨_, rfl, rfl⟩
        rcases Finset.mem_filter.mp h2 with ⟨_, rfl, rfl⟩
        dsimp only at hb; subst hb; rfl
    rw [hchosen_card a c] at hle
    exact le_trans hle (le_trans (hflow_le a c) (hcap_le2 a c))
  have hcodeg_ab : ∀ a b, (Hstar.edges.filter fun t => t.1 = a ∧ t.2.2 = b).card ≤ 1 := by
    intro a b
    refine Finset.card_le_one.mpr ?_
    rintro ⟨a₁, c₁, b₁⟩ h1 ⟨a₂, c₂, b₂⟩ h2
    rcases Finset.mem_filter.mp h1 with ⟨he1, ha1, hb1⟩
    rcases Finset.mem_filter.mp h2 with ⟨he2, ha2, hb2⟩
    dsimp only at ha1 hb1 ha2 hb2
    subst ha1; subst hb1; rw [ha2, hb2] at he2
    rw [hab_uniq a₁ c₁ c₂ b₁ he1 he2, ha2, hb2]
  have hcodeg_cb : ∀ c b, (Hstar.edges.filter fun t => t.2.1 = c ∧ t.2.2 = b).card ≤ 2 := by
    intro c b
    have hle : (Hstar.edges.filter fun t => t.2.1 = c ∧ t.2.2 = b).card ≤
        (Finset.univ.filter fun v : Fin n => (D.cycles c.1).Adj b v).card := by
      refine Finset.card_le_card_of_injOn (fun t => A_vert t.1) ?_ ?_
      · rintro ⟨a', c', b'⟩ ht
        rcases Finset.mem_filter.mp ht with ⟨he, rfl, rfl⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hH_spec _ he).2.2.2.symm⟩
      · rintro ⟨a₁, c₁, b₁⟩ h1 ⟨a₂, c₂, b₂⟩ h2 ha
        rcases Finset.mem_filter.mp h1 with ⟨_, rfl, rfl⟩
        rcases Finset.mem_filter.mp h2 with ⟨_, rfl, rfl⟩
        have ha' : a₁ = a₂ := hA_inj ha
        exact Prod.ext ha' rfl
    have h2 := hamiltonCycleGraph_deg_eq_two (D.isCycle c.1) b
    have hconv : (Finset.univ.filter fun v : Fin n => (D.cycles c.1).Adj b v).card = 2 := by convert h2
    omega
  have hcodeg : Hstar.CodegLe 2 :=
    ⟨hcodeg_ac, fun a b => le_trans (hcodeg_ab a b) (by omega), hcodeg_cb⟩
  -- Deterministic distinct-witness absorbing triple count (`C_abs = 16`):
  have habs : ∀ (a₀ : Fin k') (β : {c // c ∈ C'}),
      let goodTriples := Hstar.edges.filter fun t =>
        t.1 ≠ a₀ ∧ t.2.1 ≠ β ∧
        ∃ y₁ y₂ : Fin n,
          t.2.2 ≠ y₁ ∧ t.2.2 ≠ y₂ ∧ y₁ ≠ y₂ ∧
          (a₀, t.2.1, y₁) ∈ Hstar.edges ∧
          (t.1, β, y₂) ∈ Hstar.edges
      δ₁ * (k' : ℝ) ^ 2 - 16 * (k' : ℝ) ≤ (goodTriples.card : ℝ) := by
    intro a₀ β
    dsimp only
    let NC : Finset {c // c ∈ C'} := Finset.univ.filter fun c => ∃ y, (a₀, c, y) ∈ Hstar.edges
    let NA : Finset (Fin k') := Finset.univ.filter fun a => ∃ y, (a, β, y) ∈ Hstar.edges
    have hNC_lb : D_star ≤ 2 * NC.card := by
      have h1 : D_star = ∑ c : {c // c ∈ C'}, (Hstar.edges.filter fun t => t.1 = a₀ ∧ t.2.1 = c).card := by
        rw [← hdegA a₀]; unfold Tripartite3Graph.degA
        have hpart : (Hstar.edges.filter fun t => t.1 = a₀) =
            Finset.univ.biUnion fun c : {c // c ∈ C'} => Hstar.edges.filter fun t => t.1 = a₀ ∧ t.2.1 = c := by
          ext ⟨a', c', b'⟩; simp
        rw [hpart, Finset.card_biUnion]
        intro c₁ _ c₂ _ hne; change Disjoint _ _; rw [Finset.disjoint_left]
        intro t h1 h2; exact hne ((Finset.mem_filter.mp h1).2.2.symm.trans (Finset.mem_filter.mp h2).2.2)
      rw [h1]
      calc ∑ c : {c // c ∈ C'}, (Hstar.edges.filter fun t => t.1 = a₀ ∧ t.2.1 = c).card
          = ∑ c ∈ NC, (Hstar.edges.filter fun t => t.1 = a₀ ∧ t.2.1 = c).card := by
            symm; refine Finset.sum_subset (Finset.subset_univ NC) fun c _ hc => ?_
            rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
            rintro ⟨a', c', b'⟩ he ⟨rfl, rfl⟩
            exact hc (Finset.mem_filter.mpr ⟨Finset.mem_univ _, b', he⟩)
        _ ≤ ∑ _c ∈ NC, 2 := Finset.sum_le_sum fun c _ => hcodeg_ac a₀ c
        _ = 2 * NC.card := by simp [mul_comm]
    have hNA_lb : D_star ≤ 2 * NA.card := by
      have h1 : D_star = ∑ a : Fin k', (Hstar.edges.filter fun t => t.1 = a ∧ t.2.1 = β).card := by
        rw [← hdegC β]; unfold Tripartite3Graph.degC
        have hpart : (Hstar.edges.filter fun t => t.2.1 = β) =
            Finset.univ.biUnion fun a : Fin k' => Hstar.edges.filter fun t => t.1 = a ∧ t.2.1 = β := by
          ext ⟨a', c', b'⟩; simp
        rw [hpart, Finset.card_biUnion]
        intro a₁ _ a₂ _ hne; change Disjoint _ _; rw [Finset.disjoint_left]
        intro t h1 h2; exact hne ((Finset.mem_filter.mp h1).2.1.symm.trans (Finset.mem_filter.mp h2).2.1)
      rw [h1]
      calc ∑ a : Fin k', (Hstar.edges.filter fun t => t.1 = a ∧ t.2.1 = β).card
          = ∑ a ∈ NA, (Hstar.edges.filter fun t => t.1 = a ∧ t.2.1 = β).card := by
            symm; refine Finset.sum_subset (Finset.subset_univ NA) fun a _ ha => ?_
            rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
            rintro ⟨a', c', b'⟩ he ⟨rfl, rfl⟩
            exact ha (Finset.mem_filter.mpr ⟨Finset.mem_univ _, b', he⟩)
        _ ≤ ∑ _a ∈ NA, 2 := Finset.sum_le_sum fun a _ => hcodeg_ac a β
        _ = 2 * NA.card := by simp [mul_comm]
    -- Fix witnesses `y1 c` for `c ∈ NC` and `y2 a` for `a ∈ NA`:
    let y1 (c : {c // c ∈ C'}) : Fin n :=
      if hc : c ∈ NC then Classical.choose (Finset.mem_filter.mp hc).2 else A_vert a₀
    let y2 (a : Fin k') : Fin n :=
      if ha : a ∈ NA then Classical.choose (Finset.mem_filter.mp ha).2 else A_vert a₀
    have hy1_spec : ∀ c ∈ NC, (a₀, c, y1 c) ∈ Hstar.edges := fun c hc => by
      simp only [y1, hc, ↓reduceDIte]
      exact Classical.choose_spec (Finset.mem_filter.mp hc).2
    have hy2_spec : ∀ a ∈ NA, (a, β, y2 a) ∈ Hstar.edges := fun a ha => by
      simp only [y2, ha, ↓reduceDIte]
      exact Classical.choose_spec (Finset.mem_filter.mp ha).2
    -- Candidate triples `Cand := {t ∈ Hstar.edges | t.1 ∈ NA ∧ t.2.1 ∈ NC}`:
    let Cand := Hstar.edges.filter fun t => t.1 ∈ NA ∧ t.2.1 ∈ NC
    have hCand_lb : δ₁ * (k' : ℝ) ^ 2 ≤ (Cand.card : ℝ) := by
      have hpart : Cand = NC.biUnion fun c => Hstar.edges.filter fun t => t.1 ∈ NA ∧ t.2.1 = c := by
        ext t; simp only [Cand, Finset.mem_filter, Finset.mem_biUnion]; constructor
        · rintro ⟨he, ha, hc⟩; exact ⟨t.2.1, hc, he, ha, rfl⟩
        · rintro ⟨c, hc, he, ha, rfl⟩; exact ⟨he, ha, hc⟩
      have hcard_c : ∀ c ∈ NC,
          2 * δ₁ * (k' : ℝ) ≤ ((Hstar.edges.filter fun t => t.1 ∈ NA ∧ t.2.1 = c).card : ℝ) := by
        intro c _
        have htot : (Hstar.edges.filter fun t => t.2.1 = c).card =
            (Hstar.edges.filter fun t => t.1 ∈ NA ∧ t.2.1 = c).card +
            (Hstar.edges.filter fun t => t.1 ∉ NA ∧ t.2.1 = c).card := by
          have hu : (Hstar.edges.filter fun t => t.2.1 = c) =
              (Hstar.edges.filter fun t => t.1 ∈ NA ∧ t.2.1 = c) ∪
              (Hstar.edges.filter fun t => t.1 ∉ NA ∧ t.2.1 = c) := by
            ext t; simp only [Finset.mem_filter, Finset.mem_union]; tauto
          rw [hu, Finset.card_union_of_disjoint]
          rw [Finset.disjoint_left]; intro t h1 h2
          exact (Finset.mem_filter.mp h2).2.1 (Finset.mem_filter.mp h1).2.1
        have hout_le : (Hstar.edges.filter fun t => t.1 ∉ NA ∧ t.2.1 = c).card ≤ 2 * (k' - NA.card) := by
          have hsub : (Hstar.edges.filter fun t => t.1 ∉ NA ∧ t.2.1 = c) =
              (Finset.univ \ NA).biUnion fun a => Hstar.edges.filter fun t => t.1 = a ∧ t.2.1 = c := by
            ext t; simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_sdiff, Finset.mem_univ, true_and]
            constructor
            · rintro ⟨he, hna, rfl⟩; exact ⟨t.1, hna, he, rfl, rfl⟩
            · rintro ⟨a, hna, he, rfl, rfl⟩; exact ⟨he, hna, rfl⟩
          rw [hsub]
          calc ((Finset.univ \ NA).biUnion fun a => Hstar.edges.filter fun t => t.1 = a ∧ t.2.1 = c).card
              ≤ ∑ a ∈ Finset.univ \ NA, (Hstar.edges.filter fun t => t.1 = a ∧ t.2.1 = c).card :=
                Finset.card_biUnion_le
            _ ≤ ∑ _a ∈ Finset.univ \ NA, 2 := Finset.sum_le_sum fun a _ => hcodeg_ac a c
            _ = 2 * (Finset.univ \ NA).card := by simp [mul_comm]
            _ = 2 * (k' - NA.card) := by
                rw [Finset.card_sdiff_of_subset (Finset.subset_univ NA), Finset.card_univ, Fintype.card_fin]
        have hNA_le_k : NA.card ≤ k' := by simpa using Finset.card_le_univ NA
        have hdegc : (Hstar.edges.filter fun t => t.2.1 = c).card = D_star := hdegC c
        have hnat : D_star ≤ (Hstar.edges.filter fun t => t.1 ∈ NA ∧ t.2.1 = c).card + 2 * (k' - NA.card) := by omega
        have hr : (D_star : ℝ) ≤ ((Hstar.edges.filter fun t => t.1 ∈ NA ∧ t.2.1 = c).card : ℝ) +
            2 * ((k' : ℝ) - (NA.card : ℝ)) := by
          have : (D_star : ℝ) ≤ ((Hstar.edges.filter fun t => t.1 ∈ NA ∧ t.2.1 = c).card : ℝ) +
              2 * ((k' - NA.card : ℕ) : ℝ) := by exact_mod_cast hnat
          rwa [Nat.cast_sub hNA_le_k] at this
        have hNA_r : (D_star : ℝ) ≤ 2 * (NA.card : ℝ) := by exact_mod_cast hNA_lb
        linarith
      have hdisj_c : ∀ c₁ ∈ NC, ∀ c₂ ∈ NC, c₁ ≠ c₂ →
          Disjoint (Hstar.edges.filter fun t => t.1 ∈ NA ∧ t.2.1 = c₁)
            (Hstar.edges.filter fun t => t.1 ∈ NA ∧ t.2.1 = c₂) := by
        intro c₁ _ c₂ _ hne; rw [Finset.disjoint_left]
        intro t h1 h2; exact hne ((Finset.mem_filter.mp h1).2.2.symm.trans (Finset.mem_filter.mp h2).2.2)
      have hCand_eq : (Cand.card : ℝ) = ∑ c ∈ NC, ((Hstar.edges.filter fun t => t.1 ∈ NA ∧ t.2.1 = c).card : ℝ) := by
        rw [hpart, Finset.card_biUnion hdisj_c, Nat.cast_sum]
      have hNC_r : (k' : ℝ) / 2 ≤ (NC.card : ℝ) := by
        have h1 : (D_star : ℝ) ≤ 2 * (NC.card : ℝ) := by exact_mod_cast hNC_lb
        have hδ_pos : 0 < δ₁ := by rw [hδ₁]; positivity
        have hk_nn : (0 : ℝ) ≤ (k' : ℝ) := Nat.cast_nonneg _
        have : (k' : ℝ) ≤ (D_star : ℝ) := by nlinarith
        linarith
      calc δ₁ * (k' : ℝ) ^ 2 = ((k' : ℝ) / 2) * (2 * δ₁ * (k' : ℝ)) := by ring
        _ ≤ (NC.card : ℝ) * (2 * δ₁ * (k' : ℝ)) :=
            mul_le_mul_of_nonneg_right hNC_r (by rw [hδ₁]; positivity)
        _ = ∑ _c ∈ NC, (2 * δ₁ * (k' : ℝ)) := by simp
        _ ≤ ∑ c ∈ NC, ((Hstar.edges.filter fun t => t.1 ∈ NA ∧ t.2.1 = c).card : ℝ) :=
            Finset.sum_le_sum hcard_c
        _ = (Cand.card : ℝ) := hCand_eq.symm
    -- Bound the 5 bad subsets of `Cand`:
    let B1 := Cand.filter fun t => t.1 = a₀
    let B2 := Cand.filter fun t => t.2.1 = β
    let B3 := Cand.filter fun t => t.2.2 = y1 t.2.1
    let B4 := Cand.filter fun t => t.2.2 = y2 t.1
    let B5 := Cand.filter fun t => y1 t.2.1 = y2 t.1
    have hD_le_2k : D_star ≤ 2 * k' := by
      have h1 := hdegA a₀
      have h2 : Hstar.degA a₀ ≤ 2 * k' := by
        unfold Tripartite3Graph.degA
        have hpart : (Hstar.edges.filter fun t => t.1 = a₀) =
            Finset.univ.biUnion fun c : {c // c ∈ C'} => Hstar.edges.filter fun t => t.1 = a₀ ∧ t.2.1 = c := by
          ext t; simp
        rw [hpart]
        calc (Finset.univ.biUnion fun c : {c // c ∈ C'} => Hstar.edges.filter fun t => t.1 = a₀ ∧ t.2.1 = c).card
            ≤ ∑ c : {c // c ∈ C'}, (Hstar.edges.filter fun t => t.1 = a₀ ∧ t.2.1 = c).card := Finset.card_biUnion_le
          _ ≤ ∑ _c : {c // c ∈ C'}, 2 := Finset.sum_le_sum fun c _ => hcodeg_ac a₀ c
          _ = 2 * k' := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, hC'_card]; simp [mul_comm]
      omega
    have hB1 : B1.card ≤ 2 * k' := by
      have hsub : B1 ⊆ Hstar.edges.filter fun t => t.1 = a₀ := fun t ht =>
        Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp ht).1).1, (Finset.mem_filter.mp ht).2⟩
      exact le_trans (Finset.card_le_card hsub) (by change Hstar.degA a₀ ≤ 2 * k'; rw [hdegA a₀]; exact hD_le_2k)
    have hB2 : B2.card ≤ 2 * k' := by
      have hsub : B2 ⊆ Hstar.edges.filter fun t => t.2.1 = β := fun t ht =>
        Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp ht).1).1, (Finset.mem_filter.mp ht).2⟩
      exact le_trans (Finset.card_le_card hsub) (by change Hstar.degC β ≤ 2 * k'; rw [hdegC β]; exact hD_le_2k)
    have hB3 : B3.card ≤ 2 * k' := by
      have hsub : B3 ⊆ Finset.univ.biUnion fun c : {c // c ∈ C'} =>
          Hstar.edges.filter fun t => t.2.1 = c ∧ t.2.2 = y1 c := by
        intro t ht
        rcases Finset.mem_filter.mp ht with ⟨htC, hy⟩
        exact Finset.mem_biUnion.mpr ⟨t.2.1, Finset.mem_univ _,
          Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp htC).1, rfl, hy⟩⟩
      calc B3.card ≤ _ := Finset.card_le_card hsub
        _ ≤ ∑ c : {c // c ∈ C'}, (Hstar.edges.filter fun t => t.2.1 = c ∧ t.2.2 = y1 c).card :=
            Finset.card_biUnion_le
        _ ≤ ∑ _c : {c // c ∈ C'}, 2 := Finset.sum_le_sum fun c _ => hcodeg_cb c (y1 c)
        _ = 2 * k' := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, hC'_card]; simp [mul_comm]
    have hB4 : B4.card ≤ k' := by
      have hsub : B4 ⊆ Finset.univ.biUnion fun a : Fin k' =>
          Hstar.edges.filter fun t => t.1 = a ∧ t.2.2 = y2 a := by
        intro t ht
        rcases Finset.mem_filter.mp ht with ⟨htC, hy⟩
        exact Finset.mem_biUnion.mpr ⟨t.1, Finset.mem_univ _,
          Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp htC).1, rfl, hy⟩⟩
      calc B4.card ≤ _ := Finset.card_le_card hsub
        _ ≤ ∑ a : Fin k', (Hstar.edges.filter fun t => t.1 = a ∧ t.2.2 = y2 a).card :=
            Finset.card_biUnion_le
        _ ≤ ∑ _a : Fin k', 1 := Finset.sum_le_sum fun a _ => hcodeg_ab a (y2 a)
        _ = k' := by simp
    have hB5 : B5.card ≤ 4 * k' := by
      -- For each `c ∈ NC`, `y1 c` is distinct across `c`, and each `b` has `≤ 2` values `a ∈ NA` with `y2 a = b`:
      have hsub : B5 ⊆ NC.biUnion fun c =>
          (NA.filter fun a => y2 a = y1 c).biUnion fun a =>
            Hstar.edges.filter fun t => t.1 = a ∧ t.2.1 = c := by
        intro t ht
        rcases Finset.mem_filter.mp ht with ⟨htC, hy⟩
        rcases Finset.mem_filter.mp htC with ⟨he, ha, hc⟩
        exact Finset.mem_biUnion.mpr ⟨t.2.1, hc, Finset.mem_biUnion.mpr ⟨t.1,
          Finset.mem_filter.mpr ⟨ha, hy.symm⟩, Finset.mem_filter.mpr ⟨he, rfl, rfl⟩⟩⟩
      have hcol_le2 : ∀ c ∈ NC, (NA.filter fun a => y2 a = y1 c).card ≤ 2 := by
        intro c _
        have hle : (NA.filter fun a => y2 a = y1 c).card ≤
            (Hstar.edges.filter fun t => t.2.1 = β ∧ t.2.2 = y1 c).card := by
          refine Finset.card_le_card_of_injOn (fun a => (a, β, y1 c)) ?_ (fun _ _ _ _ h => by cases h; rfl)
          intro a ha
          rcases Finset.mem_filter.mp ha with ⟨haNA, hyeq⟩
          exact Finset.mem_filter.mpr ⟨hyeq ▸ hy2_spec a haNA, rfl, rfl⟩
        exact le_trans hle (hcodeg_cb β (y1 c))
      calc B5.card ≤ _ := Finset.card_le_card hsub
        _ ≤ ∑ c ∈ NC, ((NA.filter fun a => y2 a = y1 c).biUnion fun a =>
              Hstar.edges.filter fun t => t.1 = a ∧ t.2.1 = c).card := Finset.card_biUnion_le
        _ ≤ ∑ c ∈ NC, ∑ a ∈ NA.filter fun a => y2 a = y1 c,
              (Hstar.edges.filter fun t => t.1 = a ∧ t.2.1 = c).card :=
            Finset.sum_le_sum fun c _ => Finset.card_biUnion_le
        _ ≤ ∑ c ∈ NC, ∑ _a ∈ NA.filter fun a => y2 a = y1 c, 2 :=
            Finset.sum_le_sum fun c _ => Finset.sum_le_sum fun a _ => hcodeg_ac a c
        _ = ∑ c ∈ NC, (NA.filter fun a => y2 a = y1 c).card * 2 := by simp
        _ ≤ ∑ _c ∈ NC, 2 * 2 := Finset.sum_le_sum fun c hc => Nat.mul_le_mul_right 2 (hcol_le2 c hc)
        _ = 4 * NC.card := by simp [mul_comm]
        _ ≤ 4 * k' := Nat.mul_le_mul_left 4 (by
            have := Finset.card_le_univ NC; rw [Fintype.card_coe, hC'_card] at this; exact this)
    -- Every triple in `Cand \ (B1 ∪ B2 ∪ B3 ∪ B4 ∪ B5)` is a `goodTriple`!
    let goodTriples := Hstar.edges.filter fun t =>
      t.1 ≠ a₀ ∧ t.2.1 ≠ β ∧
      ∃ y₁ y₂ : Fin n,
        t.2.2 ≠ y₁ ∧ t.2.2 ≠ y₂ ∧ y₁ ≠ y₂ ∧
        (a₀, t.2.1, y₁) ∈ Hstar.edges ∧
        (t.1, β, y₂) ∈ Hstar.edges
    have hgood_sub : Cand \ (B1 ∪ B2 ∪ B3 ∪ B4 ∪ B5) ⊆ goodTriples := by
      intro t ht
      rcases Finset.mem_sdiff.mp ht with ⟨htC, hnb⟩
      rcases Finset.mem_filter.mp htC with ⟨he, ha, hc⟩
      have hnb1 : t.1 ≠ a₀ := fun h => hnb (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨htC, h⟩)))))
      have hnb2 : t.2.1 ≠ β := fun h => hnb (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨htC, h⟩)))))
      have hnb3 : t.2.2 ≠ y1 t.2.1 := fun h => hnb (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨htC, h⟩))))
      have hnb4 : t.2.2 ≠ y2 t.1 := fun h => hnb (Finset.mem_union_left _
        (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨htC, h⟩)))
      have hnb5 : y1 t.2.1 ≠ y2 t.1 := fun h => hnb
        (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨htC, h⟩))
      simp only [goodTriples, Finset.mem_filter]
      exact ⟨he, hnb1, hnb2, y1 t.2.1, y2 t.1, hnb3, hnb4, hnb5,
        hy1_spec t.2.1 hc, hy2_spec t.1 ha⟩
    have hbad_le : (B1 ∪ B2 ∪ B3 ∪ B4 ∪ B5).card ≤ 11 * k' := by
      have u1 := Finset.card_union_le (B1 ∪ B2 ∪ B3 ∪ B4) B5
      have u2 := Finset.card_union_le (B1 ∪ B2 ∪ B3) B4
      have u3 := Finset.card_union_le (B1 ∪ B2) B3
      have u4 := Finset.card_union_le B1 B2
      omega
    have hcard_diff : Cand.card ≤ goodTriples.card + 11 * k' := by
      have h1 := Finset.le_card_sdiff (B1 ∪ B2 ∪ B3 ∪ B4 ∪ B5) Cand
      have h2 := Finset.card_le_card hgood_sub
      omega
    have hcard_r : (Cand.card : ℝ) ≤ (goodTriples.card : ℝ) + 11 * (k' : ℝ) := by exact_mod_cast hcard_diff
    have hfinal : δ₁ * (k' : ℝ) ^ 2 - 16 * (k' : ℝ) ≤ (goodTriples.card : ℝ) := by
      have : (0 : ℝ) ≤ (k' : ℝ) := Nat.cast_nonneg k'
      linarith
    exact hfinal
  exact ⟨Hstar, hH_spec, hdegA, hdegC, hdegB, hcodeg, habs⟩

end PortFlowHelpers

end Bermond
