-- Copyright (C) Dave Goel 2026--now.
-- SPDX-License-Identifier: Apache-2.0
module

public import Bermond.Defs.Core
public import Bermond.Defs.SignedSwitch
public import Bermond.Defs.NearComplete
public import Bermond.Defs.Stage1
public import Bermond.Defs.FiniteProb
public import Bermond.Defs.External
public import Bermond.Proofs.AssemblyFixedSlack
public import Bermond.Proofs.Sec1Prelims
public import Bermond.Proofs.Sec2BaseWiring
public import Bermond.Proofs.Sec2Nullity
public import Bermond.Proofs.Sec2SlabLift
public import Bermond.Proofs.Sec3Jacobi
public import Bermond.Proofs.Sec3LocalOne
public import Bermond.Proofs.Sec3LocalTwo
public import Bermond.Proofs.Sec3LockSeeds
public import Bermond.Proofs.Sec3RandomGreedy
public import Bermond.Proofs.Sec3StageOne
public import Bermond.Proofs.Sec3Visibility
public import Bermond.Proofs.Sec4Absorber
public import Bermond.Proofs.Sec4Contraction
public import Bermond.Proofs.Sec4PortFlowProb
public import Bermond.Proofs.Sec5FixedOdd
public import Bermond.Proofs.Sec6Harvest
public import Bermond.Proofs.Sec6Orientation
public import Bermond.Proofs.Sec6PFL
public import Bermond.Proofs.Sec6RevLift
public import Bermond.Proofs.Sec6ThreeRow
public import Bermond.Proofs.Talagrand
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Statements of All Claims in the Focused Article

Master statement file containing all `17` numbered results
(with Lemma 3.4 split into its three numbered parts) and `9` running-text
mathematical claims (`28` theorem rows total) of the focused article
*Bermond's (1978) Conjecture on Cartesian Products Holds at Large Rank*.

- `23` of `28` theorem rows are unconditional (zero external hypotheses),
  including Lemma 4.2 via the self-contained Lean proof `Bermond.talagrand_1995`
  of Talagrand's (1995) concentration inequality.
- `5` theorem rows carry explicit, named, source-faithful hypotheses for refereed
  published theorems (`Stong1991Hypothesis`, `KOT2010Thm16Hypothesis`, and
  `KS2022Hypothesis`).
-/

@[expose] public section

namespace Bermond

/-! ## Section 1: Main Results and Reduction Claims -/

/-- **Theorem 1.1 (`thm:A`):** Uniform asymptotic resolution of Bermond's (1978) conjecture. -/
theorem thm_1_1_bermond_large_rank
    (hStong : Stong1991Hypothesis)
    (hKOT : KOT2010Thm16Hypothesis)
    (hKS : KS2022Hypothesis) :
    ∃ s₀ : ℕ, ∀ (s r : ℕ) {V W : Type} [Fintype V] [Fintype W]
      (G : SimpleGraph V) (H : SimpleGraph W),
      s₀ ≤ s → 1 ≤ r → 3 ≤ Fintype.card V → 2 * s + 1 ≤ Fintype.card W →
      IsHamiltonDecomposable G r →
      IsHamiltonDecomposable H s →
      IsHamiltonDecomposable (G □ H) (r + s) :=
  thm_1_1_bermond_large_rank_proved hStong hKOT hKS talagrand_1995

/-- **Theorem 1.2 (`thm:B`):** Fixed-slack resolution directly from supplied decompositions. -/
theorem thm_1_2_fixed_slack
    (hStong : Stong1991Hypothesis) :
    ∀ η : ℝ, 0 < η →
      ∃ s₁ : ℕ, ∀ (s r : ℕ) {V W : Type} [Fintype V] [Fintype W]
        (G : SimpleGraph V) (H : SimpleGraph W),
        s₁ ≤ s → 1 ≤ r → 3 ≤ Fintype.card V →
        (2 + η) * (s : ℝ) ≤ (Fintype.card W : ℝ) →
        IsHamiltonDecomposable G r →
        IsHamiltonDecomposable H s →
        IsHamiltonDecomposable (G □ H) (r + s) :=
  thm_1_2_fixed_slack_proved hStong talagrand_1995

/-- **Corollary 1.3 (`cor:C`):** All simple bipartite graphs at large rank. -/
theorem cor_1_3_bipartite_large_rank
    (hStong : Stong1991Hypothesis) :
    ∃ s₂ : ℕ, ∀ (s r : ℕ) {V W : Type} [Fintype V] [Fintype W]
      (G : SimpleGraph V) (H : SimpleGraph W),
      s₂ ≤ s → 1 ≤ r → 3 ≤ Fintype.card V →
      IsHamiltonDecomposable G r →
      IsHamiltonDecomposable H s →
      H.IsBipartite →
      IsHamiltonDecomposable (G □ H) (r + s) :=
  cor_1_3_bipartite_large_rank_proved hStong talagrand_1995

/-- **Theorem 1.4 (`thm:D`):** Every fixed odd cycle factor `C_m` down to `n = 2s + 1`. -/
theorem thm_1_4_fixed_odd_cycle
    (hStong : Stong1991Hypothesis) :
    ∀ m : ℕ, Odd m → 3 ≤ m →
      ∃ s₃ : ℕ, ∀ (s : ℕ) {W : Type} [Fintype W] (H : SimpleGraph W),
        s₃ ≤ s → 2 * s + 1 ≤ Fintype.card W →
        IsHamiltonDecomposable H s →
        IsHamiltonDecomposable (SimpleGraph.cycleGraph m □ H) (s + 1) :=
  thm_1_4_fixed_odd_cycle_proved hStong

/-- **In-text claim (Section 1 / Section 7):** Characterization of the remaining
open window for Bermond's conjecture with `1 ≤ r ≤ s` outside Stong's four
conditions and outside `s ≥ s₀`. -/
theorem claim_1_open_frontier (s₀ r s m n : ℕ)
    (hr : 1 ≤ r) (hrs : r ≤ s) (hm : 3 ≤ m) (hn : 2 * s + 1 ≤ n)
    (hnot_large : ¬ s₀ ≤ s)
    (hnot_stong : ¬ (s ≤ 3 * r ∨ 3 ≤ r ∨ Even m ∨ 6 * ceilDiv s r - 3 ≤ n)) :
    4 ≤ s ∧ s < s₀ ∧ Odd m ∧ (r = 1 ∨ r = 2) ∧ 3 * r < s ∧
      2 * s + 1 ≤ n ∧ n ≤ 6 * ceilDiv s r - 4 :=
  claim_1_open_frontier_proved s₀ r s m n hr hrs hm hn hnot_large hnot_stong

/-- **In-text claim (Section 1):** Every simple bipartite Hamilton-decomposable
graph of rank `s` has order `n ≥ 4s`. -/
theorem claim_1_bipartite_order_bound {W : Type} [Fintype W]
    (H : SimpleGraph W) (s : ℕ)
    (hH : IsHamiltonDecomposable H s) (hbip : H.IsBipartite) :
    4 * s ≤ Fintype.card W :=
  claim_1_bipartite_order_bound_proved H s hH hbip

/-- **In-text claim (Section 1.2):** Constant coupling `η₀ = 2ξ / (1 - ξ)` partitions
`n ≥ 2s + 1` into `n ≥ (2 + η₀)s` and `1 ≤ n - 2s < ξ n`, and `ξ ≤ 1/25` implies
`s > 0.48 n` in the near-complete regime. -/
theorem claim_1_regime_partition (ξ : ℝ) (hξ_pos : 0 < ξ) (hξ_le : ξ ≤ (1 : ℝ) / 25)
    (n s : ℕ) (hn : 2 * s + 1 ≤ n) :
    let η₀ : ℝ := 2 * ξ / (1 - ξ)
    0 < η₀ ∧
    ((2 + η₀) * (s : ℝ) ≤ (n : ℝ) ∨
      (1 ≤ n - 2 * s ∧ ((n - 2 * s : ℕ) : ℝ) < ξ * (n : ℝ) ∧
        (48 : ℝ) / 100 * (n : ℝ) < (s : ℝ))) :=
  claim_1_regime_partition_proved ξ hξ_pos hξ_le n s hn

/-- **In-text claim (Section 1.2):** For `r = 2`, `s ≥ 2`, and `n ≥ 2s + 1`,
splitting `G = G₁ ⊕ G₂` and `H = H⁽¹⁾ ⊕ H⁽²⁾` into `q₁ = ⌊s/2⌋` and `q₂ = ⌈s/2⌉`
cycles yields `n / q_j > 3 = 2 + 1` and decomposes `G □ H` into two cycle-factor
products on the same vertex set. -/
theorem claim_1_r2_cycle_split {V W : Type} [Fintype V] [Fintype W]
    (G : SimpleGraph V) (H : SimpleGraph W) (s : ℕ)
    (hs : 2 ≤ s) (hn : 2 * s + 1 ≤ Fintype.card W)
    (hG : IsHamiltonDecomposable G 2) (hH : IsHamiltonDecomposable H s) :
    let q₁ := s / 2
    let q₂ := (s + 1) / 2
    (3 : ℝ) * (q₁ : ℝ) < (Fintype.card W : ℝ) ∧
    (3 : ℝ) * (q₂ : ℝ) < (Fintype.card W : ℝ) ∧
    ∃ (G₁ G₂ : SimpleGraph V) (H₁ H₂ : SimpleGraph W),
      IsHamiltonDecomposable G₁ 1 ∧ IsHamiltonDecomposable G₂ 1 ∧
      IsHamiltonDecomposable H₁ q₁ ∧ IsHamiltonDecomposable H₂ q₂ ∧
      Disjoint (G₁ □ H₁) (G₂ □ H₂) ∧
      (G₁ □ H₁) ⊔ (G₂ □ H₂) = G □ H :=
  claim_1_r2_cycle_split_proved G H s hs hn hG hH

/-- **In-text claim (Section 1.2):** Swapping factors `G □ H ≃g H □ G` preserves
Hamilton-decomposability. -/
theorem claim_1_r_gt_s_swap {V W : Type} [Fintype V] [Fintype W]
    (G : SimpleGraph V) (H : SimpleGraph W) (r s : ℕ) :
    IsHamiltonDecomposable (G □ H) (r + s) ↔ IsHamiltonDecomposable (H □ G) (s + r) :=
  claim_1_r_gt_s_swap_proved G H r s

/-! ## Section 2: Base Wiring, Circuit Nullity, and Slab-Lift -/

/-- **Lemma 2.1 (`lem:base-wiring`):** Base two-cycle wiring of `C_m □ C_n` for
every odd `m ≥ 3` and every `n ≥ 5`. -/
theorem lem_2_1_base_wiring (m n : ℕ) (hm_odd : Odd m) (hm : 3 ≤ m) (hn : 5 ≤ n) :
    Nonempty (BaseWiringWitness m n hm hn) :=
  lem_2_1_base_wiring_proved m n hm_odd hm hn

/-- **Lemma 2.2 (`lem:nullity`):** Signed circuit-nullity identity — switching a
matching `M` of port edges on an oriented Hamilton cycle produces a `2`-regular
graph with precisely `1 + nullity_{F₂}(A(M))` connected components (including `M = ∅`). -/
theorem lem_2_2_signed_circuit_nullity {N : ℕ} [NeZero N]
    (σ : Fin N → Bool) (M : Finset (Sym2 (Fin N))) (hM : IsMatching M) :
    (∀ v : HalfEdge N, ((switchedGraph σ M).neighborSet v).ncard = 2) ∧
    Nat.card (switchedGraph σ M).ConnectedComponent =
      1 + f2Nullity (signedCrossingMatrix σ M) :=
  lem_2_2_signed_circuit_nullity_proved σ M hM

/-- **Theorem 2.3 (`thm:Kpp`):** Decoupled three-matching slab-lift theorem. -/
theorem thm_2_3_slab_lift (m n s : ℕ) [NeZero n]
    (hm_odd : Odd m) (hm : 3 ≤ m) (hs : 2 ≤ s)
    (H : SimpleGraph (Fin n)) (D : HamiltonDecomp H s)
    (hH₁ : D.cycles ⟨0, Nat.lt_of_lt_of_le (Nat.zero_lt_succ 1) hs⟩ = SimpleGraph.cycleGraph n)
    (k : Fin s → ℕ)
    (hk1 : k ⟨1, Nat.lt_of_lt_of_le (Nat.lt_succ_self 1) hs⟩ = 1 ∨
      k ⟨1, Nat.lt_of_lt_of_le (Nat.lt_succ_self 1) hs⟩ = 2)
    (hk_rest : ∀ j : Fin s, 2 ≤ j.1 → k j = 1)
    (C_colors : Finset (Fin s))
    (hC : C_colors = Finset.univ.erase ⟨0, Nat.lt_of_lt_of_le (Nat.zero_lt_succ 1) hs⟩)
    (hq_even : Even (∑ j ∈ C_colors, k j))
    (hn : 2 * (∑ j ∈ C_colors, k j) + 5 ≤ n)
    (M_od M_ev M_A : Finset (Sym2 (Fin (n - 4))))
    (hMod_rb : IsRainbowMatching D.cycles C_colors k (workingCols n) (liftWorkingMatching M_od))
    (hMev_rb : IsRainbowMatching D.cycles C_colors k (workingCols n) (liftWorkingMatching M_ev))
    (hMod_det : (signedCrossingMatrix (altPortSign n) M_od).det = 1)
    (hMev_det : (signedCrossingMatrix (altPortSign n) M_ev).det = 1)
    (hdisj_ev_od : Disjoint M_ev M_od)
    (halt_ev : k ⟨1, Nat.lt_of_lt_of_le (Nat.lt_succ_self 1) hs⟩ = 2 →
      ∃ S_ev S_od : Finset (Sym2 (Fin n)),
        (∀ e, e ∈ S_ev ↔ e ∈ liftWorkingMatching M_ev ∧
          e ∈ (D.cycles ⟨1, Nat.lt_of_lt_of_le (Nat.lt_succ_self 1) hs⟩).edgeSet) ∧
        (∀ e, e ∈ S_od ↔ e ∈ liftWorkingMatching M_od ∧
          e ∈ (D.cycles ⟨1, Nat.lt_of_lt_of_le (Nat.lt_succ_self 1) hs⟩).edgeSet) ∧
        CyclicallyAlternatesOnCycle (D.cycles ⟨1, Nat.lt_of_lt_of_le (Nat.lt_succ_self 1) hs⟩) S_ev S_od)
    (hMA : 5 ≤ m →
      IsRainbowMatching D.cycles C_colors k (workingCols n) (liftWorkingMatching M_A) ∧
      IsEvenPathForest (liftWorkingMatching M_A) (liftWorkingMatching M_od) ∧
      (k ⟨1, Nat.lt_of_lt_of_le (Nat.lt_succ_self 1) hs⟩ = 2 →
        ∃ S_A S_od : Finset (Sym2 (Fin n)),
          (∀ e, e ∈ S_A ↔ e ∈ liftWorkingMatching M_A ∧
            e ∈ (D.cycles ⟨1, Nat.lt_of_lt_of_le (Nat.lt_succ_self 1) hs⟩).edgeSet) ∧
          (∀ e, e ∈ S_od ↔ e ∈ liftWorkingMatching M_od ∧
            e ∈ (D.cycles ⟨1, Nat.lt_of_lt_of_le (Nat.lt_succ_self 1) hs⟩).edgeSet) ∧
          CyclicallyAlternatesOnCycle (D.cycles ⟨1, Nat.lt_of_lt_of_le (Nat.lt_succ_self 1) hs⟩) S_A S_od)) :
    IsHamiltonDecomposable (SimpleGraph.cycleGraph m □ H) (s + 1) :=
  thm_2_3_slab_lift_proved m n s hm_odd hm hs H D hH₁ k hk1 hk_rest C_colors hC hq_even hn
    M_od M_ev M_A hMod_rb hMev_rb hMod_det hMev_det hdisj_ev_od halt_ev hMA

/-! ## Section 3: Unified Full-Rank Signed-Tour Matchings -/

/-- **Theorem 3.1 (`thm:stage1`):** Unified full-rank signed-tour matching theorem
(with `O(ε n)` and `O(ε n²)` constants strictly independent of `ε`). -/
theorem thm_3_1_stage1_matching
    (c₁ f_min κ : ℝ) (hc₁ : 0 < c₁) (hf : 0 < f_min) (hκ : 0 < κ) (C_forb : ℕ) :
    ∃ (C_deg C_edge C_rect ε₀ : ℝ),
      0 < C_deg ∧ 0 < C_edge ∧ 0 < C_rect ∧ 0 < ε₀ ∧
      ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
        ∃ s_S1 : ℕ, ∀ (n s : ℕ) [NeZero n]
          (st : Stage1Setup n s c₁ f_min κ C_forb),
          s_S1 ≤ s →
          ∃ M : Finset (Sym2 (Fin (n - 4))),
            let toW : Sym2 (Fin (n - 4)) → Sym2 (Fin n) := Sym2.map fun i => (st.C_init i).1
            let M_W : Finset (Sym2 (Fin n)) := M.image toW
            let F : Finset (Fin n) := workingCols n \ matchingVerts M_W
            let f : ℝ := (F.card : ℝ) / (n : ℝ)
            st.M₀ ⊆ M ∧
            IsRainbowMatching st.decomp.cycles st.C_colors st.k (workingCols n) M_W ∧
            (∀ e ∈ M_W, e ∉ st.F_forb) ∧
            (∀ j₂ ∈ st.C_colors, st.k j₂ = 2 → st.M₀.card = 2 →
              ∀ e ∈ M \ st.M₀, toW e ∈ (st.decomp.cycles j₂).edgeSet → toW e ∈ st.I₂) ∧
            (signedCrossingMatrix st.σ M).det = 1 ∧
            (∀ z : Fin n,
              |(colorUnionDeg st.decomp.cycles st.C_colors z F : ℝ) -
                2 * (st.C_colors.card : ℝ) * f| ≤ C_deg * ε * (n : ℝ)) ∧
            (∀ j ∈ st.C_colors,
              |(inducedEdgeCount (st.decomp.cycles j) F : ℝ) -
                (n : ℝ) * f ^ 2| ≤ C_edge * ε * (n : ℝ)) ∧
            (∀ (S : Finset (Fin n)) (I : Finset (Fin s)), I ⊆ st.C_colors →
              |(incidenceSum st.decomp.cycles I S F : ℝ) -
                2 * f * (S.card : ℝ) * (I.card : ℝ)| ≤ C_rect * ε * (n : ℝ) ^ 2) :=
  thm_3_1_stage1_matching_proved c₁ f_min κ hc₁ hf hκ C_forb

/-- **Lemma 3.2 (`lem:seeds`):** Paired even-`s` lock seeds (`L₀ = 90040`,
three `30000`-edge windows separated by `10`-edge buffers). -/
theorem lem_3_2_even_s_lock_seeds :
    ∃ s_seed : ℕ, ∀ (n s : ℕ) [NeZero n]
      (H : SimpleGraph (Fin n)) (D : HamiltonDecomp H s)
      (_ : Even s) (hs2 : 2 ≤ s), s_seed ≤ s → 2 * s + 1 ≤ n → n ≤ 6 * s →
      D.cycles ⟨0, Nat.lt_of_lt_of_le (Nat.zero_lt_succ 1) hs2⟩ = SimpleGraph.cycleGraph n →
      ∃ (φ : SimpleGraph.cycleGraph n ≃g D.cycles ⟨1, Nat.lt_of_lt_of_le (Nat.lt_succ_self 1) hs2⟩) (start : ℕ),
        -- Contiguous `L₀ = 90040`-edge subpath `P₀ ⊆ H₂[W]`:
        (∀ t : ℕ, t ≤ 90040 → 4 ≤ (φ ⟨(start + t) % n, Nat.mod_lt _ (NeZero.pos n)⟩).1) ∧
        let edgeAt (t : ℕ) : Sym2 (Fin n) :=
          s(φ ⟨(start + t) % n, Nat.mod_lt _ (NeZero.pos n)⟩,
            φ ⟨(start + t + 1) % n, Nat.mod_lt _ (NeZero.pos n)⟩)
        let W₁ : Finset (Sym2 (Fin n)) := (Finset.range 30000).image edgeAt
        let W₂ : Finset (Sym2 (Fin n)) := (Finset.range 30000).image (fun t => edgeAt (30010 + t))
        let W₃ : Finset (Sym2 (Fin n)) := (Finset.range 30000).image (fun t => edgeAt (60020 + t))
        -- (1) Size-4 matching `M₀^od` with `f₁ ∈ W₁`, `f₂ ∈ W₃`, `g₁, g₂` distinct colors `≥ 2`, `det = 1`:
        ∃ (M₀_od : Finset (Sym2 (Fin (n - 4)))) (t₁ t₂ : ℕ),
          t₁ < 30000 ∧ t₂ < 30000 ∧
          IsMatching M₀_od ∧ M₀_od.card = 4 ∧
          (signedCrossingMatrix (altPortSign n) M₀_od).det = 1 ∧
          edgeAt t₁ ∈ liftWorkingMatching M₀_od ∧
          edgeAt (60020 + t₂) ∈ liftWorkingMatching M₀_od ∧
          (∃ (j₁ j₂ : Fin s) (g₁ g₂ : Sym2 (Fin n)),
            2 ≤ j₁.1 ∧ 2 ≤ j₂.1 ∧ j₁ ≠ j₂ ∧
            g₁ ∈ (D.cycles j₁).edgeSet ∧ g₂ ∈ (D.cycles j₂).edgeSet ∧
            liftWorkingMatching M₀_od = {edgeAt t₁, edgeAt (60020 + t₂), g₁, g₂}) ∧
          -- (2) For any `(2, 1, ..., 1)`-rainbow `M_od ⊇ M₀_od`, there exists `M₀^ev` size 2 in `W₂` avoiding `M_od`:
          (∀ M_od : Finset (Sym2 (Fin (n - 4))),
            let k : Fin s → ℕ := fun j => if j.1 = 1 then 2 else 1
            M₀_od ⊆ M_od →
            IsRainbowMatching D.cycles (Finset.univ.erase ⟨0, Nat.lt_of_lt_of_le (Nat.zero_lt_succ 1) hs2⟩) k (workingCols n)
              (liftWorkingMatching M_od) →
            ∃ (M₀_ev : Finset (Sym2 (Fin (n - 4)))) (e₁ g₃ : Sym2 (Fin n)) (j₃ : Fin s),
              IsMatching M₀_ev ∧ M₀_ev.card = 2 ∧
              Disjoint M₀_ev M_od ∧
              (signedCrossingMatrix (altPortSign n) M₀_ev).det = 1 ∧
              e₁ ∈ W₂ ∧ 2 ≤ j₃.1 ∧ g₃ ∈ (D.cycles j₃).edgeSet ∧
              liftWorkingMatching M₀_ev = {e₁, g₃}) ∧
          -- (3) The first edge `edgeAt (t₁ + 1)` of `I₁` facing `f₁` is vertex-disjoint from `f₂`:
          Disjoint (Sym2.toFinset (edgeAt (t₁ + 1))) (Sym2.toFinset (edgeAt (60020 + t₂))) :=
  lem_3_2_even_s_lock_seeds_proved

/-- **Lemma 3.3 (`lem:greedy`):** Full random greedy matching with simultaneous
scalar, rectangle, `4`-site quadruple, and `O(√(q log q))` nullity control with
probability at least `1/2 - O(n⁻⁴)`. -/
theorem lem_3_3_random_greedy
    (c₁ f_min κ : ℝ) (hc₁ : 0 < c₁) (hf : 0 < f_min) (hκ : 0 < κ) (C_forb : ℕ) :
    ∃ (C_deg C_edge C_rect C_null C_prob ε₀ : ℝ),
      0 < C_deg ∧ 0 < C_edge ∧ 0 < C_rect ∧ 0 < C_null ∧ 0 < C_prob ∧ 0 < ε₀ ∧
      ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
        ∃ s_gr : ℕ, ∀ (n s : ℕ) [NeZero n]
          (st : Stage1Setup n s c₁ f_min κ C_forb),
          s_gr ≤ s →
          let q := st.targetSize
          let toW : Sym2 (Fin (n - 4)) → Sym2 (Fin n) := Sym2.map fun i => (st.C_init i).1
          let Good (M_raw : Finset (Sym2 (Fin (n - 4)))) : Prop :=
            let M_W := M_raw.image toW
            let F_raw := workingCols n \ matchingVerts M_W
            let f_raw : ℝ := (F_raw.card : ℝ) / (n : ℝ)
            st.M₀ ⊆ M_raw ∧
            IsRainbowMatching st.decomp.cycles st.C_colors st.k (workingCols n) M_W ∧
            (∀ e ∈ M_W, e ∉ st.F_forb) ∧
            (∀ j ∈ st.C_colors,
              |(inducedEdgeCount (st.decomp.cycles j) F_raw : ℝ) -
                (n : ℝ) * f_raw ^ 2| ≤ C_edge * ε * (n : ℝ)) ∧
            (∀ z : Fin n,
              |(colorUnionDeg st.decomp.cycles st.C_colors z F_raw : ℝ) -
                2 * (st.C_colors.card : ℝ) * f_raw| ≤ C_deg * ε * (n : ℝ)) ∧
            (∀ j ∈ st.C_colors,
              ∃ Q_surv : Finset (Fin (n - 4) × Fin n),
                (∀ p ∈ Q_surv,
                  let u := (st.C_init p.1).1
                  let e := s(u, p.2)
                  e ∈ (st.decomp.cycles j).edgeSet ∧ e ∉ st.F_forb ∧
                  (st.k j = 2 → st.M₀.card = 2 → e ∈ st.I₂) ∧
                  ¬ @IsPerimeterEdge n (n - 4) ⟨Nat.sub_ne_zero_of_lt st.hW_pos⟩ (fun i => (st.C_init i).1) e ∧
                  @quadrupleTest n (n - 4) ⟨Nat.sub_ne_zero_of_lt st.hW_pos⟩ (fun i => (st.C_init i).1) p.1 p.2 ⊆ F_raw) ∧
                (1 : ℝ) / 2 * κ * f_min ^ 4 * (n : ℝ) ≤ (Q_surv.card : ℝ)) ∧
            (∀ (S : Finset (Fin n)) (I : Finset (Fin s)), I ⊆ st.C_colors →
              |(incidenceSum st.decomp.cycles I S F_raw : ℝ) -
                2 * f_raw * (S.card : ℝ) * (I.card : ℝ)| ≤ C_rect * ε * (n : ℝ) ^ 2) ∧
            (f2Nullity (signedCrossingMatrix st.σ M_raw) : ℝ) ≤
              C_null * Real.sqrt ((q : ℝ) * Real.log (q : ℝ))
          (1 : ℝ) / 2 - C_prob / (n : ℝ) ^ 4 ≤
            greedyEventProb st Good (q - st.M₀.card) st.M₀ :=
  lem_3_3_random_greedy_proved c₁ f_min κ hc₁ hf hκ C_forb

/-- **In-text claim (Section 3.4):** Alternating inverse `J_U = A_U⁻¹ + a aᵀ` of an
even-order invertible symmetric binary matrix `A_U` is alternating and nonsingular,
and `(J_U)_{ij} = 1` implies the complementary minor `U \ {i, j}` is nonsingular. -/
theorem claim_3_alternating_inverse_jacobi {ρ : ℕ} (hρ : Even ρ)
    (A : Matrix (Fin ρ) (Fin ρ) (ZMod 2))
    (hSymm : A.transpose = A) (hDet : A.det = 1) :
    let Ainv := A⁻¹
    let J : Matrix (Fin ρ) (Fin ρ) (ZMod 2) := fun i j => Ainv i j + Ainv i i * Ainv j j
    (∀ i, J i i = 0) ∧
    J.det = 1 ∧
    ∀ i j : Fin ρ, i ≠ j → J i j = 1 →
      (A.submatrix (fun x : {x : Fin ρ // x ≠ i ∧ x ≠ j} => x.1)
                   (fun y : {y : Fin ρ // y ≠ i ∧ y ≠ j} => y.1)).det = 1 :=
  claim_3_alternating_inverse_jacobi_proved hρ A hSymm hDet

/-- **Lemma 3.4(1) (`lem:localization` part 1):** Automatic strict-chord floor —
every surviving all-free `4`-site test `{u⁻, u, u⁺, v}` on `C_init` yields a
strict (non-perimeter) chord `{u, v}` on the switched free circle `C_U`. -/
theorem lem_3_4_part1_strict_chord_floor {M_len N : ℕ} [NeZero M_len] [NeZero N]
    (hM_len : 4 ≤ M_len) (hN : 4 ≤ N)
    (σ : Fin M_len → Bool) (U : Finset (Sym2 (Fin M_len))) (hU : IsMatching U)
    (circ : SwitchedFreeCircle σ U N)
    (u v : Fin M_len)
    (hnonperim : v ≠ u - 1 ∧ v ≠ u ∧ v ≠ u + 1)
    (hfree : ({u - 1, u, u + 1, v} : Finset (Fin M_len)) ∩ matchingVerts U = ∅) :
    ∃ iu iv : Fin N,
      circ.order iu = u ∧ circ.order iv = v ∧
      ¬ IsPerimeterEdge circ.order s(u, v) :=
  lem_3_4_part1_strict_chord_floor_proved hM_len hN σ U hU circ u v hnonperim hfree

/-- **Lemma 3.4(2) (`lem:localization` part 2):** Direct common-interval circuit
comparison — for invertible matchings `U` and `V` differing in at most `4`
deletions and insertions in total, there exist at most `16` interval boundaries
and `16` excluded sites on `C_U` together with a deterministic Boolean rule such
that for every disjoint pair `(p, y)` off the excluded sites whose addition to
`V` fails to produce a single circuit (`det A(V ∪ {p', y'}) = 0`), the crossing
bit `pairInterlace p y` on `C_U` is determined solely by `samePortSign` bits and
the interval labels of the four endpoints. -/
theorem lem_3_4_part2_common_interval_comparison {M_len N_U N_V : ℕ}
    [NeZero M_len] [NeZero N_U] [NeZero N_V]
    (σ : Fin M_len → Bool)
    (U V : Finset (Sym2 (Fin M_len)))
    (hU_match : IsMatching U) (hV_match : IsMatching V)
    (hU_det : (signedCrossingMatrix σ U).det = 1)
    (hV_det : (signedCrossingMatrix σ V).det = 1)
    (hdiff : symmDiffCard U V ≤ 4)
    (circU : SwitchedFreeCircle σ U N_U)
    (circV : SwitchedFreeCircle σ V N_V) :
    ∃ (bdry excl : Finset (Fin N_U))
      (rule : Bool → Bool → Fin 17 → Fin 17 → Fin 17 → Fin 17 → Bool),
      bdry.card ≤ 16 ∧ excl.card ≤ 16 ∧
      ∀ (p y : Sym2 (Fin N_U)),
        ¬ p.IsDiag → ¬ y.IsDiag →
        Disjoint (Sym2.toFinset p) (Sym2.toFinset y) →
        Disjoint (Sym2.toFinset p) excl →
        Disjoint (Sym2.toFinset y) excl →
        let p' := Sym2.map circU.order p
        let y' := Sym2.map circU.order y
        IsMatching (insert p' (insert y' V)) →
        (signedCrossingMatrix σ (insert p' (insert y' V))).det = 0 →
        ∀ (a b c d : Fin N_U), p = s(a, b) → y = s(c, d) → a < b → c < d →
          let lbl (x : Fin N_U) : Fin 17 :=
            ⟨min 16 (bdry.filter fun z => z < x).card, Nat.lt_succ_of_le (Nat.min_le_left 16 _)⟩
          (pairInterlace p y ↔
            rule (decide (circU.portSign a = circU.portSign b))
                 (decide (circU.portSign c = circU.portSign d))
                 (lbl a) (lbl b) (lbl c) (lbl d) = true) :=
  lem_3_4_part2_common_interval_comparison_proved σ U V hU_match hV_match hU_det hV_det hdiff circU circV

/-- **Lemma 3.4(3) (`lem:localization` part 3):** Crossing-independent
single-obstacle visibility exclusion (`|I| < q / 10` for sufficiently small `ε`,
with `C_U : Fin N ↪ Fin n` indexing the free set `F(U) ⊆ Fin n`). -/
theorem lem_3_4_part3_visibility_exclusion
    (c₁ f_min c₀ C_rect : ℝ) (hc₁ : 0 < c₁) (hf : 0 < f_min) (hc₀ : 0 < c₀) (hCr : 0 < C_rect)
    (K_int : ℕ) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧
      ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
        ∃ n_loc : ℕ, ∀ (n s q N : ℕ) [NeZero N]
          (H_cycles : Fin s → SimpleGraph (Fin n))
          (hSimple_disj : Pairwise fun j₁ j₂ => Disjoint (H_cycles j₁) (H_cycles j₂))
          (hDeg2 : ∀ j v, ((H_cycles j).neighborSet v).ncard ≤ 2)
          (C_U : Fin N ↪ Fin n) (σ_U : Fin N → Bool)
          (C_colors : Finset (Fin s)),
          n_loc ≤ n → c₁ * (n : ℝ) ≤ (q : ℝ) → f_min * (n : ℝ) ≤ (N : ℝ) →
          (∀ (S : Finset (Fin n)) (I : Finset (Fin s)), I ⊆ C_colors →
            |(incidenceSum H_cycles I S (Finset.univ.image C_U) : ℝ) -
              2 * ((N : ℝ) / (n : ℝ)) * (S.card : ℝ) * (I.card : ℝ)| ≤ C_rect * ε * (n : ℝ) ^ 2) →
          ∀ (P : Finset (Sym2 (Fin N))),
            (∀ e ∈ P, ¬ e.IsDiag ∧ ¬ IsPerimeterEdge C_U (Sym2.map C_U e)) →
            (∀ v : Fin N, (P.filter fun e => v ∈ e).card ≤ 2) →
            c₀ * (n : ℝ) ≤ (P.card : ℝ) →
            ∀ (I : Finset (Fin s)), I ⊆ C_colors →
              (∀ i ∈ I, ∃ (bdry excl : Finset (Fin N))
                (rule : Bool → Bool → Fin (K_int + 1) → Fin (K_int + 1) → Fin (K_int + 1) → Fin (K_int + 1) → Bool),
                bdry.card ≤ K_int ∧ excl.card ≤ K_int ∧
                ∀ (p y : Sym2 (Fin N)),
                  p ∈ P →
                  (Sym2.map C_U y) ∈ (H_cycles i).edgeSet →
                  Disjoint (Sym2.toFinset p) (Sym2.toFinset y) →
                  Disjoint (Sym2.toFinset p) excl →
                  Disjoint (Sym2.toFinset y) excl →
                  ∀ (a b c d : Fin N), p = s(a, b) → y = s(c, d) → a < b → c < d →
                    let lbl (x : Fin N) : Fin (K_int + 1) :=
                      ⟨min K_int (bdry.filter fun z => z < x).card, Nat.lt_succ_of_le (Nat.min_le_left K_int _)⟩
                    (pairInterlace p y ↔
                      rule (decide (σ_U a = σ_U b)) (decide (σ_U c = σ_U d))
                           (lbl a) (lbl b) (lbl c) (lbl d) = true)) →
              10 * I.card < q :=
  lem_3_4_part3_visibility_exclusion_proved c₁ f_min c₀ C_rect hc₁ hf hc₀ hCr K_int

/-! ## Section 4: Quasirandom Port-Split Max-Flow and Acyclic Absorption -/

/-- **In-text claim (Section 4.1):** Uncontracting a full size-`(s - 1)` acyclic
rainbow matching `M'_A` in the even-`s` pre-lock/contraction scheme yields an
even-path forest `M_A ∪ M_od` whose two `H₂`-edges cyclically alternate with `(f₁, f₂)`. -/
theorem claim_4_even_s_contraction {n s : ℕ} [NeZero n] (hs : 4 ≤ s) (heven : Even s)
    (H₂ : SimpleGraph (Fin n)) (φ₂ : SimpleGraph.cycleGraph n ≃g H₂)
    (i₁ j₁ : Fin n) (hij₁ : i₁ < j₁)
    (M_od : Finset (Sym2 (Fin n))) (f₁ f₂ a₂₁ : Sym2 (Fin n))
    (v₀ v₁ v₂ : Fin n)
    (hf₁_cycle : f₁ = s(φ₂ i₁, φ₂ (i₁ + 1)))
    (hf₂_cycle : f₂ = s(φ₂ j₁, φ₂ (j₁ + 1)))
    (hf₁ : f₁ = s(v₀, v₁)) (ha₂₁ : a₂₁ = s(v₁, v₂))
    (ha₂₁_arc : ∃ k₁ : Fin n, i₁ < k₁ ∧ k₁ < j₁ ∧ a₂₁ = s(φ₂ k₁, φ₂ (k₁ + 1)))
    (hMod_match : IsMatching M_od)
    (hf₁_mem : f₁ ∈ M_od) (hf₂_mem : f₂ ∈ M_od) (hf₁₂ : f₁ ≠ f₂)
    (hdisj_a₂₁_f₂ : Disjoint (Sym2.toFinset a₂₁) (Sym2.toFinset f₂))
    (hv₂_ne_v₀ : v₂ ≠ v₀)
    (ha₂₁_not_Mod : a₂₁ ∉ M_od)
    (pairs : Fin (s - 1) → Fin n × Fin n)
    (hpairs_disj : ∀ i j, i ≠ j →
      (pairs i).1 ≠ (pairs j).1 ∧ (pairs i).1 ≠ (pairs j).2 ∧
      (pairs i).2 ≠ (pairs j).1 ∧ (pairs i).2 ≠ (pairs j).2)
    (hpairs_ne : ∀ i, (pairs i).1 ≠ (pairs i).2)
    (U_W : Finset (Fin n))
    (hU_disj : ∀ i, (pairs i).1 ∉ U_W ∧ (pairs i).2 ∉ U_W)
    (hcontract :
      (v₂ ∉ matchingVerts M_od ∧
        (∀ e, e ∈ M_od.erase f₁ ↔ ∃ i, e = s((pairs i).1, (pairs i).2)) ∧
        v₀ ∈ U_W ∧ v₁ ∉ U_W ∧ v₂ ∉ U_W) ∨
      (∃ (a_j : Fin n) (f_j : Sym2 (Fin n)) (i₀ : Fin (s - 1)),
        f_j = s(a_j, v₂) ∧ f_j ∈ M_od ∧ f_j ≠ f₁ ∧ f_j ≠ f₂ ∧
        pairs i₀ = (v₀, a_j) ∧
        (∀ e, e ∈ (M_od.erase f₁).erase f_j ↔ ∃ i ≠ i₀, e = s((pairs i).1, (pairs i).2)) ∧
        v₀ ∉ U_W ∧ v₁ ∉ U_W ∧ v₂ ∉ U_W ∧ a_j ∉ U_W))
    (σ_split : Fin (s - 1) → Bool)
    (M'_A : Finset (Fin (s - 1) × Fin (s - 1) × Fin n))
    (hM'_card : M'_A.card = s - 1)
    (hM'_inj : ∀ t₁ ∈ M'_A, ∀ t₂ ∈ M'_A, t₁ ≠ t₂ → t₁.1 ≠ t₂.1 ∧ t₁.2.1 ≠ t₂.2.1 ∧ t₁.2.2 ≠ t₂.2.2)
    (hM'_dst : ∀ t ∈ M'_A, t.2.2 ∈ U_W ∨ ∃ j : Fin (s - 1), j ≠ t.1 ∧ t.2.2 = splitB pairs σ_split j)
    (hM'_no_forb : ∀ t ∈ M'_A, s(splitA pairs σ_split t.1, t.2.2) ∉ M_od ∧ s(splitA pairs σ_split t.1, t.2.2) ≠ a₂₁)
    (hM'_acyc : Tripartite3Graph.IsAcyclicUnion (splitB pairs σ_split) M'_A)
    -- Color slot `0` in `M'_A` supplies the long-arc `I₂` edge `a₂₂` of `H₂`:
    (hM'_H2 : ∃ t₂ ∈ M'_A, t₂.2.1 = ⟨0, Nat.sub_pos_of_lt (Nat.lt_of_lt_of_le (Nat.succ_lt_succ (Nat.zero_lt_succ 2)) hs)⟩ ∧
      ∃ k₂ : Fin n, (k₂ < i₁ ∨ j₁ < k₂) ∧
        s(splitA pairs σ_split t₂.1, t₂.2.2) = s(φ₂ k₂, φ₂ (k₂ + 1))) :
    let M_A : Finset (Sym2 (Fin n)) :=
      insert a₂₁ (M'_A.image fun t => s(splitA pairs σ_split t.1, t.2.2))
    IsEvenPathForest M_A M_od ∧
    ∃ a₂₂ ∈ M_A, a₂₂ ≠ a₂₁ ∧ CyclicallyAlternatesOnCycle H₂ {a₂₁, a₂₂} {f₁, f₂} :=
  claim_4_even_s_contraction_proved hs heven H₂ φ₂ i₁ j₁ hij₁ M_od f₁ f₂ a₂₁ v₀ v₁ v₂
    hf₁_cycle hf₂_cycle hf₁ ha₂₁ ha₂₁_arc hMod_match hf₁_mem hf₂_mem hf₁₂ hdisj_a₂₁_f₂
    hv₂_ne_v₀ ha₂₁_not_Mod pairs hpairs_disj hpairs_ne U_W hU_disj hcontract σ_split
    M'_A hM'_card hM'_inj hM'_dst hM'_no_forb hM'_acyc hM'_H2

/-- **Lemma 4.1 (`lem:port-flow`):** Quasirandom fair-coin port-split and exact
`D*`-regular integral flow with distinct-witness absorbing triples (including
support for `O(1)` forbidden edges such as the even-`s` short-arc exclusion). -/
theorem lem_4_1_port_flow (f_min : ℝ) (hf : 0 < f_min) (C_rect C_deg C_edge : ℝ)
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
              (fun _ => le_of_lt (half_pos (zero_lt_one' ℝ)))
              (fun _ => div_le_self (zero_le_one' ℝ) one_le_two)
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
                  δ₁ * (k' : ℝ) ^ 2 - C_abs * (k' : ℝ) ≤ (goodTriples.card : ℝ))) :=
  lem_4_1_port_flow_proved f_min hf C_rect C_deg C_edge hCr hCd hCe C_forb

/-- **Lemma 4.2 (`lem:absorber`):** Acyclic rainbow matching via Rödl nibble
and pure depth-`1` acyclic absorption. -/
theorem lem_4_2_acyclic_absorber
    (δ₁ C_abs : ℝ) (hδ : 0 < δ₁) (hC : 0 ≤ C_abs) :
    ∃ k₀ : ℕ, ∀ (k : ℕ) {B : Type} [Fintype B] [DecidableEq B]
      (mate : Fin k → B)
      (hmate_inj : Function.Injective mate)
      (Hstar : Tripartite3Graph (Fin k) (Fin k) B)
      (D_star : ℕ),
      k₀ ≤ k →
      (1 + δ₁) * (k : ℝ) ≤ (D_star : ℝ) →
      D_star ≤ 2 * k →
      (∀ t ∈ Hstar.edges, t.2.2 ≠ mate t.1) →
      (∀ a : Fin k, Hstar.degA a = D_star) →
      (∀ c : Fin k, Hstar.degC c = D_star) →
      (∀ b : B, Hstar.degB b ≤ k) →
      Hstar.CodegLe 2 →
      (∀ (a₀ β : Fin k),
        let goodTriples := Hstar.edges.filter fun t =>
          t.1 ≠ a₀ ∧ t.2.1 ≠ β ∧
          ∃ y₁ y₂ : B,
            t.2.2 ≠ y₁ ∧ t.2.2 ≠ y₂ ∧ y₁ ≠ y₂ ∧
            (a₀, t.2.1, y₁) ∈ Hstar.edges ∧
            (t.1, β, y₂) ∈ Hstar.edges
        δ₁ * (k : ℝ) ^ 2 - C_abs * (k : ℝ) ≤ (goodTriples.card : ℝ)) →
      ∃ M'_A : Finset (Fin k × Fin k × B),
        Hstar.IsRainbowMatching M'_A ∧
        M'_A.card = k ∧
        Tripartite3Graph.IsAcyclicUnion mate M'_A :=
  lem_4_2_acyclic_absorber_proved talagrand_1995 δ₁ C_abs hδ hC

/-! ## Section 6: Near-Complete Regime and Prescribed Linear Forests -/

/-- **In-text claim (Section 6.1):** If `F_t` is a valid pure-row permutation on
entering light set `S_t` of size `s`, then the harvested directed set `D_t` is
acyclic with no antiparallel pair, so its underlying undirected graph is a simple
`s`-edge linear forest. -/
theorem claim_6_harvested_linear_forest {V : Type} [Fintype V] [DecidableEq V]
    (S : Finset V) (F : Equiv.Perm V) (hF : IsPureRowPermutation S F) :
    (∀ v : V, ¬ Relation.TransGen (harvestedDigraph S F).Adj v v) ∧
    (harvestedDigraph S F).IsOriented ∧
    IsLinearForest (harvestedGraph S F) ∧
    (harvestedGraph S F).edgeSet.ncard = S.card :=
  claim_6_harvested_linear_forest_proved S F hF

/-- **Lemma 6.1 (`lem:rev-lift`):** Reversible pair lift from `C_{m₀} □ H` to
`C_{m₀ + 2b} □ H` for all `b ≥ 0`. -/
theorem lem_6_1_reversible_pair_lift {V : Type} [Fintype V]
    (m₀ s : ℕ) (hm₀_odd : Odd m₀) (hm₀ : 3 ≤ m₀)
    (H : SimpleGraph V) (S₀ : Finset V) (F₀ : Equiv.Perm V)
    (hrow : PureRow0ProductDecomp m₀ s hm₀ H S₀ F₀) (b : ℕ) :
    IsHamiltonDecomposable (SimpleGraph.cycleGraph (m₀ + 2 * b) □ H) (s + 1) :=
  lem_6_1_reversible_pair_lift_proved m₀ s hm₀_odd hm₀ H S₀ F₀ hrow b

/-- **Lemma 6.2 (`lem:three-row`):** Three-row cyclic exchange and auxiliary
host `H'` for every deficit `1 ≤ d < n / 25`. -/
theorem lem_6_2_three_row_exchange {V : Type} [Fintype V] [DecidableEq V]
    (s d : ℕ) (H : SimpleGraph V) [DecidableRel H.Adj]
    (hn : Fintype.card V = 2 * s + d)
    (hd_pos : 1 ≤ d) (hd_small : 25 * d < Fintype.card V)
    (hreg : H.IsRegularOfDegree (2 * s)) :
    ∃ (D₀ D₁ X : SimpleGraph V) (H' : SimpleGraph V),
      -- (1) `D₀, D₁ ≤ H`, `X ≤ H'`, `H'` simple `2s`-regular (`H' = H` if `d = 1`),
      --     and `D₀, D₁, X` are `s`-edge linear forests:
      D₀ ≤ H ∧ D₁ ≤ H ∧ X ≤ H' ∧
      (∀ v : V, (H'.neighborSet v).ncard = 2 * s) ∧
      (d = 1 → H' = H) ∧
      IsLinearForest D₀ ∧ D₀.edgeSet.ncard = s ∧
      IsLinearForest D₁ ∧ D₁.edgeSet.ncard = s ∧
      IsLinearForest X ∧ X.edgeSet.ncard = s ∧
      -- (2) Rainbow Hamilton decompositions of `(H, D₀)`, `(H, D₁)`, `(H', X)`
      --     yield a Hamilton decomposition of `C_m □ H` for every odd `m ≥ 3`:
      ((∃ dec₀ : HamiltonDecomp H s, IsRainbowIn D₀ dec₀) →
       (∃ dec₁ : HamiltonDecomp H s, IsRainbowIn D₁ dec₁) →
       (∃ dec₂ : HamiltonDecomp H' s, IsRainbowIn X dec₂) →
       ∀ m : ℕ, Odd m → 3 ≤ m →
         IsHamiltonDecomposable (SimpleGraph.cycleGraph m □ H) (s + 1)) :=
  lem_6_2_three_row_exchange_proved s d H hn hd_pos hd_small hreg

/-- **Theorem 6.3 (`thm:PFL`):** Prescribed linear forest rainbow Hamilton
decomposition for sufficiently large almost-complete `2s`-regular graphs. -/
theorem thm_6_3_prescribed_linear_forest
    (hKOT : KOT2010Thm16Hypothesis)
    (hKS : KS2022Hypothesis) :
    ∃ (ξ : ℝ) (n₀ : ℕ), 0 < ξ ∧ ξ ≤ (1 : ℝ) / 25 ∧
      ∀ (s : ℕ) {W : Type} [Fintype W] (H X : SimpleGraph W),
        n₀ ≤ Fintype.card W →
        (1 - ξ) * (Fintype.card W : ℝ) ≤ 2 * (s : ℝ) →
        (∀ v : W, (H.neighborSet v).ncard = 2 * s) →
        X ≤ H → IsLinearForest X → X.edgeSet.ncard = s →
        ∃ D : HamiltonDecomp H s, IsRainbowIn X D :=
  thm_6_3_prescribed_linear_forest_proved hKOT hKS

/-- **Lemma 6.4 (`lem:orientation`):** Regular typical orientation of every
sufficiently large almost-complete `2h`-regular graph. -/
theorem lem_6_4_regular_typical_orientation
    (t : ℕ) (ht : 1 ≤ t) (ε : ℝ) (hε_pos : 0 < ε) (hε_le : ε ≤ 1) :
    let ζ : ℝ := ε / (16 * (max t 2 : ℕ))
    ∃ n₁ : ℕ, ∀ (h : ℕ) {W : Type} [Fintype W] [DecidableEq W] (U : SimpleGraph W),
      n₁ ≤ Fintype.card W →
      (1 - ζ) * (Fintype.card W : ℝ) ≤ 2 * (h : ℝ) →
      (∀ v : W, (U.neighborSet v).ncard = 2 * h) →
      ∃ D : Digraph W, D.IsOrientationOf U ∧ D.IsTypicalOrientation h ε t :=
  lem_6_4_regular_typical_orientation_proved t ht ε hε_pos hε_le

/-! ## Section 7: Discussion Counterexample -/

/-- **In-text claim (Section 7, Open Problem 4):** For every `s ≥ 2`, there exists
a connected simple `2s`-regular graph on `4s + 2` vertices that admits no Hamilton
decomposition (the twin-clique `2`-edge-cut construction). -/
theorem claim_7_twin_clique_obstruction (s : ℕ) (hs : 2 ≤ s) :
    ∃ H : SimpleGraph (Fin (4 * s + 2)),
      H.Connected ∧
      (∀ v : Fin (4 * s + 2), (H.neighborSet v).ncard = 2 * s) ∧
      ¬ IsHamiltonDecomposable H s :=
  claim_7_twin_clique_obstruction_proved s hs

end Bermond
