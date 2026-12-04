-- Copyright (C) Dave Goel 2026--now.
-- SPDX-License-Identifier: Apache-2.0
module

public import Bermond.Defs.Core
public import Bermond.Defs.NearComplete
public import Bermond.Defs.FiniteProb
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Source-Faithful Interfaces for External Published Theorems

All external published results enter strictly as explicit named `Prop`
hypotheses on the theorems that use them (zero custom declarations or
unchecked assumptions):
- `Stong1991Hypothesis`: R. Stong, *Hamilton decompositions of Cartesian
  products of graphs*, Discrete Math. 90(2), 1991, 169–190 (refereed).
- `KOT2010Thm16Hypothesis`: D. Kühn, D. Osthus, A. Treglown, *Hamiltonian
  degree sequences in digraphs*, J. Combin. Theory Ser. B 100(4), 2010,
  367–380, Theorem 16 (refereed).
- `KS2022Hypothesis`: P. Keevash and K. Staden, *The generalised Oberwolfach
  problem*, J. Combin. Theory Ser. B 152, 2022, 281–318, §4.1, Lemmas 5.4,
  5.5(iii), 7.1, Setting 8.1, and Lemma 8.3 in all-Hamilton Case K (refereed).
- `Talagrand1995Hypothesis`: M. Talagrand, *Concentration of measure and
  isoperimetric inequalities in product spaces*, Publ. Math. IHÉS 81, 1995,
  73–205 (certifiable Lipschitz form; refereed).
-/

@[expose] public section

namespace Bermond

/-- **Stong (1991)** (Discrete Math. 90(2), 1991, 169–190; refereed):
If `G` (order `m`, rank `r`) and `H` (order `n`, rank `s`) are finite simple
Hamilton-decomposable graphs with `1 ≤ r ≤ s`, then `G □ H` is Hamilton-decomposable
of rank `r + s` whenever `s ≤ 3r`, or `r ≥ 3`, or `m` is even, or `n ≥ 6⌈s/r⌉ - 3`. -/
def Stong1991Hypothesis : Prop :=
  ∀ (m n r s : ℕ) (G : SimpleGraph (Fin m)) (H : SimpleGraph (Fin n)),
    1 ≤ r → r ≤ s →
    IsHamiltonDecomposable G r →
    IsHamiltonDecomposable H s →
    (s ≤ 3 * r ∨ 3 ≤ r ∨ Even m ∨ 6 * ceilDiv s r - 3 ≤ n) →
    IsHamiltonDecomposable (G □ H) (r + s)

/-- **Kühn–Osthus–Treglown (2010, Theorem 16)** (J. Combin. Theory Ser. B 100(4),
2010, 367–380; refereed):
For `0 < 1/n₀ ≪ ν ≤ τ ≪ η < 1`, every digraph `D` on `n ≥ n₀` vertices with
minimum semidegree `δ⁰(D) ≥ η n` that is a robust `(ν, τ)`-outexpander contains
a directed Hamilton cycle. -/
def KOT2010Thm16Hypothesis : Prop :=
  ∀ η : ℝ, 0 < η → η < 1 →
    ∃ τ₀ : ℝ, 0 < τ₀ ∧
      ∀ τ : ℝ, 0 < τ → τ ≤ τ₀ →
        ∃ ν₀ : ℝ, 0 < ν₀ ∧
          ∀ ν : ℝ, 0 < ν → ν ≤ ν₀ →
            ∃ n₀ : ℕ, ∀ (n : ℕ) (D : Digraph (Fin n)),
              n₀ ≤ n →
              D.MinSemidegreeGe (η * (n : ℝ)) →
              D.IsRobustOutexpander ν τ →
              D.HasDirectedHamiltonCycle

/-- **Talagrand (1995)** (Publ. Math. IHÉS 81, 1995, 73–205; certifiable
Lipschitz form; refereed):
For any `c`-Lipschitz `r`-certifiable `Z : (Fin m → Bool) → ℕ` on an independent
product Bernoulli space with median `M`, the lower and upper tails satisfy
`P(Z ≤ M - t) ≤ 2 exp(-t² / (4 c² r M))` and
`P(Z ≥ M + t) ≤ 2 exp(-t² / (4 c² r (M + t)))`. -/
def Talagrand1995Hypothesis : Prop :=
  ∀ (m : ℕ) (p : Fin m → ℝ) (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∀ i, p i ≤ 1)
    (Z : (Fin m → Bool) → ℕ) (c : ℝ) (r M : ℕ) (t : ℝ),
    0 < c → 0 < r → 0 < t →
    IsCoordLipschitz (fun ω => (Z ω : ℝ)) c →
    IsCertifiable Z r →
    (1 / 2 : ℝ) ≤ (bernoulliProd p hp0 hp1).prob (fun ω => Z ω ≤ M) →
    (1 / 2 : ℝ) ≤ (bernoulliProd p hp0 hp1).prob (fun ω => M ≤ Z ω) →
    (0 < M →
      (bernoulliProd p hp0 hp1).prob (fun ω => (Z ω : ℝ) ≤ (M : ℝ) - t) ≤
        2 * Real.exp (-(t ^ 2) / (4 * c ^ 2 * (r : ℝ) * (M : ℝ)))) ∧
    ((bernoulliProd p hp0 hp1).prob (fun ω => (M : ℝ) + t ≤ (Z ω : ℝ)) ≤
      2 * Real.exp (-(t ^ 2) / (4 * c ^ 2 * (r : ℝ) * ((M : ℝ) + t))))

/-- Parameters of the Keevash–Staden (2022) all-Hamilton Case K hierarchy
uniformly for directed semidegree density `α ∈ [0.45, 0.50]`. -/
structure KSHierarchy where
  ε_KS : ℝ
  η_KS : ℝ
  c_conn : ℝ
  t_KS : ℕ
  d_KS : ℕ
  n_KS : ℕ
  hε_pos : 0 < ε_KS
  hη_pos : 0 < η_KS
  hη_small : η_KS ≤ (1 : ℝ) / 1000
  hc_pos : 0 < c_conn
  hη_lt_c : 10 * η_KS ^ ((1 : ℝ) / 10) ≤ c_conn
  ht_ge : 2 ≤ t_KS
  hd_pos : 1 ≤ d_KS

/-- A good deterministic realization of `INTERVALS` (Keevash–Staden 2022, §4.1
and Lemma 5.4, p. 299) in all-Hamilton Case K on `n` vertices and `h` hubs.
Each entry `(a, b_plus, len) ∈ intervals1 w` represents a first-stage interval
`[a, b]` with start `a`, end-successor `b_plus = b⁺`, and site count `len = |[a, b]|`
(producing a path of length `8 * len` from `a` to `b_plus`, following the proof
of Lemma 8.3 on p. 310, whereas the printed statement writes `8 d(a, b)` with
cyclic distance `d(a, b) = |[a, b]| - 1`). -/
structure KSIntervals (n h : ℕ) where
  Y1 : Fin h → Finset (Fin n)
  Y2 : Fin h → Finset (Fin n)
  Y1_plus : Fin h → Finset (Fin n)
  Y2_plus : Fin h → Finset (Fin n)
  intervals1 : Fin h → Finset (Fin n × Fin n × ℕ)
  t1 : ℕ
  forbidden_hub_card : ∀ w : Fin h,
    (((Y1 w ∪ Y2 w ∪ Y1_plus w ∪ Y2_plus w).card : ℕ) : ℝ) ≤ (13 : ℝ) / 100 * (n : ℝ)
  forbidden_vert_card : ∀ x : Fin n,
    (((Finset.univ.filter fun w : Fin h =>
      x ∈ Y1 w ∪ Y2 w ∪ Y1_plus w ∪ Y2_plus w).card : ℕ) : ℝ) ≤ (13 : ℝ) / 100 * (h : ℝ)
  intervals1_site_sum : ∀ w : Fin h, (∑ iv ∈ intervals1 w, iv.2.2) = (Y1 w).card
  intervals1_card : ∀ w : Fin h, (intervals1 w).card = (Y1_plus w).card
  intervals1_disj_ends : ∀ w : Fin h, Disjoint (Y1 w) (Y1_plus w)
  intervals1_endpoints : ∀ w : Fin h, ∀ iv ∈ intervals1 w,
    iv.1 ∈ Y1 w ∧ iv.2.1 ∈ Y1_plus w ∧ 1 ≤ iv.2.2
  intervals1_disj_starts : ∀ w : Fin h, ∀ iv₁ ∈ intervals1 w, ∀ iv₂ ∈ intervals1 w,
    iv₁ ≠ iv₂ → iv₁.1 ≠ iv₂.1 ∧ iv₁.2.1 ≠ iv₂.2.1
  balanced_starts : ∀ x : Fin n,
    letI := Classical.decPred fun w : Fin h => ∃ b_plus len, (x, b_plus, len) ∈ intervals1 w
    (Finset.univ.filter fun w : Fin h => ∃ b_plus len, (x, b_plus, len) ∈ intervals1 w).card = t1
  balanced_ends : ∀ x : Fin n,
    letI := Classical.decPred fun w : Fin h => ∃ a len, (a, x, len) ∈ intervals1 w
    (Finset.univ.filter fun w : Fin h => ∃ a len, (a, x, len) ∈ intervals1 w).card = t1

/-- The forbidden vertex set `B_w = Y_w^1 ∪ Y_w^2 ∪ (Y_w^1)^+ ∪ (Y_w^2)^+`
for hub `w` in an `INTERVALS` realization `I`. -/
def KSIntervals.forbidden {n h : ℕ} (I : KSIntervals n h) (w : Fin h) : Finset (Fin n) :=
  I.Y1 w ∪ I.Y2 w ∪ I.Y1_plus w ∪ I.Y2_plus w

/-- Exact independent `DIGRAPH` sample space (Keevash–Staden 2022, §4.1, p. 297):
- `arcAlloc`: allocates each directed pair independently to `G_1` (`0`), `G_2` (`1`),
  or unallocated (`2`);
- `spoke0`: allocates each eligible vertex-hub pair `(x, w)` (`x ∉ B_w`)
  independently into the ordinary colour-`0` first-reservoir spokes `J_1^0`. -/
abbrev KSDigraphOutcome (n h : ℕ) :=
  (Fin n × Fin n → Fin 3) × (Fin n × Fin h → Bool)

/-- Host subgraph `G_1 ⊆ Hstar` determined by `ω : KSDigraphOutcome n h`. -/
def ksG1 {n h : ℕ} (Hstar : Digraph (Fin n)) (ω : KSDigraphOutcome n h) : Digraph (Fin n) where
  Adj u v := Hstar.Adj u v ∧ ω.1 (u, v) = 0
  loopless v h := Hstar.loopless v h.1

/-- Host subgraph `G_2 ⊆ Hstar` determined by `ω : KSDigraphOutcome n h`. -/
def ksG2 {n h : ℕ} (Hstar : Digraph (Fin n)) (ω : KSDigraphOutcome n h) : Digraph (Fin n) where
  Adj u v := Hstar.Adj u v ∧ ω.1 (u, v) = 1
  loopless v h := Hstar.loopless v h.1

/-- Ordinary colour-`0` first-reservoir spokes `N⁻_{J_1^0}(w)` determined by `ω`. -/
def ksSpoke0 {n h : ℕ} (I : KSIntervals n h) (ω : KSDigraphOutcome n h)
    (w : Fin h) : Finset (Fin n) :=
  Finset.univ.filter fun x : Fin n => x ∉ I.forbidden w ∧ ω.2 (x, w) = true

/-- Product probability weight on `KSDigraphOutcome n h` with independent arc
allocation `(p1, p2, 1 - p1 - p2)` and independent eligible spoke probabilities `pSpoke`. -/
def ksDigraphWeight {n h : ℕ} (p1 p2 : ℝ) (pSpoke : Fin h → ℝ)
    (ω : KSDigraphOutcome n h) : ℝ :=
  (∏ e : Fin n × Fin n,
      if ω.1 e = 0 then p1 else if ω.1 e = 1 then p2 else 1 - p1 - p2) *
  (∏ p : Fin n × Fin h,
      if ω.2 p then pSpoke p.2 else 1 - pSpoke p.2)

/-- A directed path collection `D` on `V` joining prescribed endpoint triples
`(start, finish, length) ∈ endpoints` and covering `coveredVerts`. -/
def IsDirectedPathCollection {V : Type*} [Fintype V] [DecidableEq V]
    (D : Digraph V) (endpoints : Finset (V × V × ℕ)) (coveredVerts : Finset V) : Prop := by
  classical
  exact
    (∀ u v, D.Adj u v → u ∈ coveredVerts ∧ v ∈ coveredVerts) ∧
    (∀ x ∈ coveredVerts,
      D.outDeg x = (if ∃ a len, (a, x, len) ∈ endpoints then 0 else 1) ∧
      D.inDeg x = (if ∃ b len, (x, b, len) ∈ endpoints then 0 else 1)) ∧
    (∀ v : V, ¬ Relation.TransGen D.Adj v v) ∧
    (∀ ep ∈ endpoints, ∃ k : ℕ, k = ep.2.2 ∧
      ∃ path : Fin (k + 1) → V,
        Function.Injective path ∧
        path ⟨0, by omega⟩ = ep.1 ∧
        path ⟨k, by omega⟩ = ep.2.1 ∧
        (∀ i : Fin k, D.Adj (path ⟨i.1, by omega⟩) (path ⟨i.1 + 1, by omega⟩)))

/-- SymmDiff cardinality of two finite sets. -/
def symmDiffCard {α : Type*} [DecidableEq α] (A B : Finset α) : ℕ :=
  ((A \ B) ∪ (B \ A)).card

/-- **Keevash–Staden (2022) Setting 8.1** (pp. 308, 316–317) relative to `(I, G_1, J_1)`
for an arbitrary oriented residual digraph `G_1'` (not required to lie inside `Hstar`)
and internal-vertex sets `Z : Fin h → Finset (Fin n)`. -/
def KSSetting81 {n h : ℕ} (P : KSHierarchy) (I : KSIntervals n h)
    (G1 : Digraph (Fin n)) (J1_in : Fin h → Finset (Fin n))
    (G1' : Digraph (Fin n)) (Z : Fin h → Finset (Fin n)) : Prop := by
  classical
  let Zvert (x : Fin n) : Finset (Fin h) := Finset.univ.filter fun w => x ∈ Z w
  let J1_out (x : Fin n) : Finset (Fin h) := Finset.univ.filter fun w => x ∈ J1_in w
  exact
    G1'.IsOriented ∧
    (∀ x : Fin n,
      (symmDiffCard
        (Finset.univ.filter fun y => G1'.Adj x y)
        (Finset.univ.filter fun y => G1.Adj x y) : ℝ) < P.η_KS ^ ((9 : ℝ) / 10) * (n : ℝ) ∧
      (symmDiffCard
        (Finset.univ.filter fun y => G1'.Adj y x)
        (Finset.univ.filter fun y => G1.Adj y x) : ℝ) < P.η_KS ^ ((9 : ℝ) / 10) * (n : ℝ)) ∧
    (∀ w : Fin h,
      Disjoint (Z w) (I.Y1 w ∪ I.Y1_plus w) ∧
      (symmDiffCard (Z w) (Finset.univ \ J1_in w) : ℝ) < 5 * P.η_KS * (n : ℝ)) ∧
    (∀ x : Fin n,
      (symmDiffCard (Zvert x) (Finset.univ \ J1_out x) : ℝ) < P.η_KS ^ ((9 : ℝ) / 10) * (n : ℝ)) ∧
    (∀ x : Fin n,
      G1'.outDeg x + I.t1 + (Zvert x).card = h ∧
      G1'.inDeg x + I.t1 + (Zvert x).card = h) ∧
    (∀ w : Fin h,
      8 * (I.Y1 w).card + (Z w).card + (I.Y1_plus w).card = n)

/-- A cyclic chain specification for hub `w`: a cyclic ordering of segments
`(start, finish, length, kind)` where each segment's finish equals the next
segment's start, partitioned into `G_2^w` segments, `I.intervals1 w` segments
(to be filled by Lemma 8.3), and connector segments `R_w` (including one
designated `11`-edge segment on `F_w^1` whose edge `6` receives the mark `e_w`). -/
structure KSCycleBlueprint (n : ℕ) where
  numSegs : ℕ
  hnum : 2 ≤ numSegs
  segStart : Fin numSegs → Fin n
  segLen : Fin numSegs → ℕ
  /-- `0` = `G_2^w` fragment, `1` = `I.intervals1 w` slot, `2` = connector slot in `R_w`. -/
  segKind : Fin numSegs → Fin 3
  /-- Designated connector slot on `F_w^1` of length at least `11` (with edge `6` reserved for `e_w`). -/
  markSlot : Fin numSegs
  hmark_kind : segKind markSlot = 2
  hmark_len : 11 ≤ segLen markSlot
  hconn_len_ge : ∀ i : Fin numSegs, segKind i = 2 → 2 ≤ segLen i
  hG2_len_ge : ∀ i : Fin numSegs, segKind i = 0 → 1 ≤ segLen i
  hkind2_alt : ∀ i : Fin numSegs,
    segKind i = 2 ↔ segKind ⟨(i.1 + 1) % numSegs, Nat.mod_lt _ (by omega)⟩ ≠ 2
  hstarts_inj : Function.Injective segStart
  htotal_len : (∑ i : Fin numSegs, segLen i) = n

/-- **Keevash–Staden (2022) Case K All-Hamilton Interface**
(J. Combin. Theory Ser. B 152, 2022, 281–318; refereed: §4.1 `INTERVALS`/`DIGRAPH`,
Lemma 5.4, Lemma 5.5(iii), Lemma 7.1, Setting 8.1, and Lemma 8.3). -/
def KS2022Hypothesis : Prop := by
  classical
  exact
    ∀ ε_max : ℝ, 0 < ε_max →
      ∃ P : KSHierarchy, P.ε_KS ≤ ε_max ∧
        ∀ (n h : ℕ) (Hstar : Digraph (Fin n)),
          P.n_KS ≤ n →
          (45 : ℝ) / 100 * (n : ℝ) ≤ (h : ℝ) →
          (h : ℝ) ≤ (50 : ℝ) / 100 * (n : ℝ) →
          Hstar.IsTypicalOrientation h P.ε_KS P.t_KS →
          ∃ (I : KSIntervals n h) (p1 p2 : ℝ) (pSpoke : Fin h → ℝ)
            (μ : FinProb (KSDigraphOutcome n h)),
            -- Exact DIGRAPH marginal parameters (KS §4.1, p. 297):
            (46 : ℝ) / 100 ≤ p1 ∧ p1 ≤ (50 : ℝ) / 100 ∧
            0 < p2 ∧ p1 + p2 ≤ 1 ∧ 1 - p1 - p2 ≤ P.η_KS ∧
            (∀ w : Fin h, (1 : ℝ) / 3 < pSpoke w ∧ pSpoke w ≤ 1) ∧
            (∀ ω, μ.weight ω = ksDigraphWeight p1 p2 pSpoke ω) ∧
            -- High-probability event combining KS Lemma 5.5(iii), Lemma 7.1, and Lemma 8.3:
            ∃ GoodKS : KSDigraphOutcome n h → Prop,
              (3 : ℝ) / 4 ≤ μ.prob GoodKS ∧
              ∀ ω, GoodKS ω →
                ∃ (J1_in : Fin h → Finset (Fin n))
                  (G2_frag : Fin h → Digraph (Fin n))
                  (G2_verts : Fin h → Finset (Fin n))
                  (bp : Fin h → KSCycleBlueprint n),
                  -- (a) `J_1^0` ordinary spokes are contained in `J_1`:
                  (∀ w, ksSpoke0 I ω w ⊆ J1_in w) ∧
                  -- (b) KS Lemma 5.5(iii) (p. 301): linear colour-0 common neighborhood:
                  (∀ (v v' : Fin n) (w : Fin h), v ≠ v' →
                    P.c_conn * (n : ℝ) ≤
                      (((ksSpoke0 I ω w).filter fun u =>
                        (ksG1 Hstar ω).Adj v u ∧ (ksG1 Hstar ω).Adj u v').card : ℝ)) ∧
                  -- (c) KS Lemma 7.1 (pp. 306–308): pairwise arc-disjoint `G_2^w ⊆ G_2`
                  --     matching the `segKind = 0` segments of `bp w`, disjoint from `J_1^0`
                  --     and `Y_w^1 ∪ (Y_w^1)^+`, with bounded uncovered degree and discrepancies:
                  (∀ w u v, (G2_frag w).Adj u v → (ksG2 Hstar ω).Adj u v) ∧
                  (∀ w₁ w₂ u v, w₁ ≠ w₂ → (G2_frag w₁).Adj u v → ¬ (G2_frag w₂).Adj u v) ∧
                  (∀ w,
                    Disjoint (G2_verts w) (ksSpoke0 I ω w) ∧
                    Disjoint (G2_verts w) (I.Y1 w ∪ I.Y1_plus w) ∧
                    (∀ i : Fin (bp w).numSegs, (bp w).segStart i ∉ ksSpoke0 I ω w) ∧
                    (symmDiffCard (G2_verts w) (Finset.univ \ J1_in w) : ℝ) < 2 * P.η_KS * (n : ℝ) ∧
                    -- `bp w`'s `segKind = 1` segments are precisely `I.intervals1 w` (scaled by 8):
                    ((Finset.univ.filter fun i : Fin (bp w).numSegs => (bp w).segKind i = 1).image
                      (fun i =>
                        let next : Fin (bp w).numSegs :=
                          ⟨(i.1 + 1) % (bp w).numSegs, Nat.mod_lt _ (by have := (bp w).hnum; omega)⟩
                        ((bp w).segStart i, (bp w).segStart next, (bp w).segLen i))) =
                      (I.intervals1 w).image (fun iv => (iv.1, iv.2.1, 8 * iv.2.2)) ∧
                    -- `G2_frag w` realizes the `segKind = 0` segments on `G2_verts w`:
                    IsDirectedPathCollection (G2_frag w)
                      ((Finset.univ.filter fun i : Fin (bp w).numSegs => (bp w).segKind i = 0).image
                        (fun i =>
                          let next : Fin (bp w).numSegs :=
                            ⟨(i.1 + 1) % (bp w).numSegs, Nat.mod_lt _ (by have := (bp w).hnum; omega)⟩
                          ((bp w).segStart i, (bp w).segStart next, (bp w).segLen i)))
                      (G2_verts w) ∧
                    -- Total internal connector vertices per hub is `≤ 2 * η_KS * n`:
                    ((∑ i ∈ Finset.univ.filter (fun i : Fin (bp w).numSegs => (bp w).segKind i = 2),
                        ((bp w).segLen i - 1) : ℕ) : ℝ) ≤ 2 * P.η_KS * (n : ℝ)) ∧
                  -- Vertex-wise uncovered `G_2` degree, connector-endpoint load, and `G2_verts` discrepancy:
                  (∀ x : Fin n,
                    (((Finset.univ.filter fun y =>
                      (ksG2 Hstar ω).Adj x y ∧ ∀ w, ¬ (G2_frag w).Adj x y).card : ℕ) : ℝ) ≤
                      (1 : ℝ) / 10 * P.η_KS ^ ((9 : ℝ) / 10) * (n : ℝ) ∧
                    (((Finset.univ.filter fun y =>
                      (ksG2 Hstar ω).Adj y x ∧ ∀ w, ¬ (G2_frag w).Adj y x).card : ℕ) : ℝ) ≤
                      (1 : ℝ) / 10 * P.η_KS ^ ((9 : ℝ) / 10) * (n : ℝ) ∧
                    (((Finset.univ.filter fun w : Fin h =>
                      ∃ i : Fin (bp w).numSegs, (bp w).segKind i = 2 ∧
                        let next : Fin (bp w).numSegs :=
                          ⟨(i.1 + 1) % (bp w).numSegs, Nat.mod_lt _ (by have := (bp w).hnum; omega)⟩
                        (bp w).segStart i = x ∨ (bp w).segStart next = x).card : ℕ) : ℝ) ≤
                      (1 : ℝ) / 10 * P.η_KS ^ ((9 : ℝ) / 10) * (n : ℝ) ∧
                    (symmDiffCard
                      (Finset.univ.filter fun w : Fin h => x ∈ G2_verts w)
                      (Finset.univ \ (Finset.univ.filter fun w : Fin h => x ∈ J1_in w)) : ℝ) <
                      (1 : ℝ) / 4 * P.η_KS ^ ((9 : ℝ) / 10) * (n : ℝ)) ∧
                  -- (d) KS Lemma 8.3 (pp. 310–312, 316–317): exact completion of any Setting 8.1
                  --     residual `G_1'` into vertex-disjoint directed paths of length `8 * |[a, b]|`
                  --     joining `a` to `b^+` on `Fin n \ Z w`:
                  (∀ (G1' : Digraph (Fin n)) (Z : Fin h → Finset (Fin n)),
                    KSSetting81 P I (ksG1 Hstar ω) J1_in G1' Z →
                    ∃ G1_part : Fin h → Digraph (Fin n),
                      (∀ w₁ w₂ u v, w₁ ≠ w₂ → (G1_part w₁).Adj u v → ¬ (G1_part w₂).Adj u v) ∧
                      (∀ u v, G1'.Adj u v ↔ ∃ w : Fin h, (G1_part w).Adj u v) ∧
                      (∀ w : Fin h,
                        IsDirectedPathCollection (G1_part w)
                          ((I.intervals1 w).image fun iv => (iv.1, iv.2.1, 8 * iv.2.2))
                          (Finset.univ \ Z w)))

end Bermond
