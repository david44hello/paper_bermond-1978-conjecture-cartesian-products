module

/-
RegistrySolution.lean — Palomar Registry solution bridge importing verified `Bermond.Paper.Statements`
"Bermond's (1978) Conjecture on Cartesian Products Holds at Large Rank" (Dave Goel).
Copyright (C) Dave Goel 2026--now.
SPDX-License-Identifier: Apache-2.0
-/

public import Bermond.Paper.Statements

set_option backward.proofsInPublic true
@[expose] public section

namespace BermondRegistry

open Classical in
/-- A simple graph `C` on a finite vertex type `V` is a Hamilton cycle if `|V| ≥ 3`
and `C` is isomorphic to `SimpleGraph.cycleGraph |V|`. -/
def IsHamiltonCycleGraph {V : Type*} [Fintype V] (C : SimpleGraph V) : Prop :=
  3 ≤ Fintype.card V ∧ Nonempty (SimpleGraph.cycleGraph (Fintype.card V) ≃g C)

/-- A Hamilton decomposition of `G` of rank `r`: `r` pairwise edge-disjoint
Hamilton cycles whose supremum equals `G`. -/
structure HamiltonDecomp {V : Type*} [Fintype V] (G : SimpleGraph V) (r : ℕ) where
  cycles : Fin r → SimpleGraph V
  isCycle : ∀ i, IsHamiltonCycleGraph (cycles i)
  pairwiseDisjoint : Pairwise fun i j => Disjoint (cycles i) (cycles j)
  iSup_eq : (⨆ i, cycles i) = G

/-- `G` is Hamilton-decomposable of rank `r` if it admits a `HamiltonDecomp` into
`r` pairwise edge-disjoint Hamilton cycles. -/
def IsHamiltonDecomposable {V : Type*} [Fintype V] (G : SimpleGraph V) (r : ℕ) : Prop :=
  Nonempty (HamiltonDecomp G r)

/-- A simple graph `F` is a linear forest if it is acyclic and every vertex has
at most `2` neighbors (so every connected component is a path). -/
def IsLinearForest {V : Type*} (F : SimpleGraph V) : Prop :=
  F.IsAcyclic ∧ ∀ v a b c : V, F.Adj v a → F.Adj v b → F.Adj v c → a = b ∨ a = c ∨ b = c

/-- A subgraph `X ≤ G` is rainbow in a Hamilton decomposition `D` of `G` if
each cycle of `D` contains a unique edge of `X`. -/
def IsRainbowIn {V : Type*} [Fintype V] {G : SimpleGraph V} {s : ℕ}
    (X : SimpleGraph V) (D : HamiltonDecomp G s) : Prop :=
  X ≤ G ∧ ∀ i : Fin s, ∃! e : Sym2 V, e ∈ (X ⊓ D.cycles i).edgeSet

/-- Ceiling integer division `⌈a / b⌉` for positive `b`. -/
def ceilDiv (a b : ℕ) : ℕ :=
  (a + b - 1) / b

/-- A finite probability distribution on a finite type `Ω`. -/
structure FinProb (Ω : Type*) [Fintype Ω] where
  weight : Ω → ℝ
  nonneg : ∀ ω, 0 ≤ weight ω
  sum_one : ∑ ω : Ω, weight ω = 1

namespace FinProb

/-- Probability of a predicate `E : Ω → Prop` under a finite distribution `μ`. -/
noncomputable def prob {Ω : Type*} [Fintype Ω] (μ : FinProb Ω) (E : Ω → Prop) : ℝ :=
  letI := Classical.decPred E
  ∑ ω ∈ Finset.univ.filter E, μ.weight ω

end FinProb

/-- A loopless directed graph on `V` (opposite arcs `u → v` and `v → u` are permitted). -/
structure Digraph (V : Type*) where
  Adj : V → V → Prop
  loopless : ∀ v : V, ¬ Adj v v

namespace Digraph

/-- An oriented graph is a digraph with no opposite arcs (no digons). -/
def IsOriented {V : Type*} (D : Digraph V) : Prop :=
  ∀ u v : V, D.Adj u v → ¬ D.Adj v u

/-- The underlying undirected simple graph of a digraph. -/
def underlying {V : Type*} (D : Digraph V) : SimpleGraph V where
  Adj u v := D.Adj u v ∨ D.Adj v u
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun v h => h.elim (D.loopless v) (D.loopless v)⟩

/-- `D` is an orientation of a simple graph `G` if it is oriented and its
underlying undirected graph is `G`. -/
def IsOrientationOf {V : Type*} (D : Digraph V) (G : SimpleGraph V) : Prop :=
  D.IsOriented ∧ D.underlying = G

/-- Out-degree of `v` in `D`. -/
noncomputable def outDeg {V : Type*} [Fintype V] (D : Digraph V) (v : V) : ℕ :=
  letI := Classical.decPred fun w => D.Adj v w
  (Finset.univ.filter fun w => D.Adj v w).card

/-- In-degree of `v` in `D`. -/
noncomputable def inDeg {V : Type*} [Fintype V] (D : Digraph V) (v : V) : ℕ :=
  letI := Classical.decPred fun u => D.Adj u v
  (Finset.univ.filter fun u => D.Adj u v).card

/-- `D` is `h`-regular if every vertex has out-degree `h` and in-degree `h`. -/
def IsRegular {V : Type*} [Fintype V] (D : Digraph V) (h : ℕ) : Prop :=
  ∀ v : V, D.outDeg v = h ∧ D.inDeg v = h

/-- `D` has minimum semidegree at least `d` (both `d⁺(v) ≥ d` and `d⁻(v) ≥ d`). -/
def MinSemidegreeGe {V : Type*} [Fintype V] (D : Digraph V) (d : ℝ) : Prop :=
  ∀ v : V, d ≤ (D.outDeg v : ℝ) ∧ d ≤ (D.inDeg v : ℝ)

/-- `D` contains a directed Hamilton cycle on `V` (`|V| ≥ 3`). -/
def HasDirectedHamiltonCycle {V : Type*} [Fintype V] (D : Digraph V) : Prop :=
  3 ≤ Fintype.card V ∧
  ∃ σ : Equiv.Perm V, σ.IsCycle ∧ (∀ v : V, σ v ≠ v) ∧ ∀ v : V, D.Adj v (σ v)

/-- Common signed neighborhood count: number of vertices `v ∈ V` that are
out-neighbors of every `u ∈ S_minus` and in-neighbors of every `w ∈ S_plus`. -/
noncomputable def commonSignedCount {V : Type*} [Fintype V] (D : Digraph V)
    (S_minus S_plus : Finset V) : ℕ :=
  letI := Classical.decPred fun v : V =>
    (∀ u ∈ S_minus, D.Adj u v) ∧ (∀ w ∈ S_plus, D.Adj v w)
  (Finset.univ.filter fun v : V =>
    (∀ u ∈ S_minus, D.Adj u v) ∧ (∀ w ∈ S_plus, D.Adj v w)).card

/-- Exact Keevash–Staden (§4.1 / Lemma 5.5) `(ε, t)`-typicality for an
`h`-regular oriented graph `D` at semidegree scale `α = h / |V|`. -/
def IsTypicalOrientation {V : Type*} [Fintype V] [DecidableEq V]
    (D : Digraph V) (h : ℕ) (ε : ℝ) (t : ℕ) : Prop :=
  D.IsOriented ∧ D.IsRegular h ∧
  ∀ (S_minus S_plus : Finset V),
    Disjoint S_minus S_plus →
    (S_minus ∪ S_plus).card ≤ t →
    let j := (S_minus ∪ S_plus).card
    let n : ℝ := (Fintype.card V : ℝ)
    let α : ℝ := (h : ℝ) / n
    ((1 - ε) * α) ^ j * n ≤ (D.commonSignedCount S_minus S_plus : ℝ) ∧
    (D.commonSignedCount S_minus S_plus : ℝ) ≤ ((1 + ε) * α) ^ j * n

/-- The `ν`-robust out-neighborhood `RN⁺_{ν, D}(S)` of `S ⊆ V`: vertices with
at least `ν |V|` in-neighbors in `S`. -/
noncomputable def robustOutNeighborhood {V : Type*} [Fintype V]
    (D : Digraph V) (ν : ℝ) (S : Finset V) : Finset V :=
  letI := Classical.decRel D.Adj
  letI := Classical.decPred fun v : V =>
    ν * (Fintype.card V : ℝ) ≤ ((S.filter fun u => D.Adj u v).card : ℝ)
  Finset.univ.filter fun v : V =>
    ν * (Fintype.card V : ℝ) ≤ ((S.filter fun u => D.Adj u v).card : ℝ)

/-- `D` is a robust `(ν, τ)`-outexpander (Kühn–Osthus–Treglown 2010). -/
def IsRobustOutexpander {V : Type*} [Fintype V]
    (D : Digraph V) (ν τ : ℝ) : Prop :=
  ∀ S : Finset V,
    τ * (Fintype.card V : ℝ) ≤ (S.card : ℝ) →
    (S.card : ℝ) ≤ (1 - τ) * (Fintype.card V : ℝ) →
    (S.card : ℝ) + ν * (Fintype.card V : ℝ) ≤
      ((D.robustOutNeighborhood ν S).card : ℝ)

end Digraph

/-- A permutation `F` of `V` is a valid pure-row map for entering light set `S`
if every vertex of `S` is moved by `F` and every nontrivial cycle of `F`
contains a unique vertex outside `S`. -/
def IsPureRowPermutation {V : Type*} [Fintype V] (S : Finset V) (F : Equiv.Perm V) : Prop :=
  (∀ x ∈ S, F x ≠ x) ∧
  (∀ x : V, F x ≠ x → ∃! y : V, y ∉ S ∧ F.SameCycle x y)

/-- Harvested undirected graph `D_t` of a pure-row permutation `F` on entering
light set `S`: all non-loop undirected edges `{x, F x}` for `x ∈ S`. -/
def harvestedGraph {V : Type*} (S : Finset V) (F : Equiv.Perm V) : SimpleGraph V where
  Adj u v := u ≠ v ∧ ((u ∈ S ∧ v = F u) ∨ (v ∈ S ∧ u = F v))
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- Harvested directed graph `D_t` of a pure-row permutation `F` on `S`:
arcs `x → F x` for `x ∈ S` (provided `F x ≠ x`). -/
def harvestedDigraph {V : Type*} (S : Finset V) (F : Equiv.Perm V) : Digraph V where
  Adj u v := u ≠ v ∧ u ∈ S ∧ v = F u
  loopless _ h := h.1 rfl

/-- A spanning path in `G` joining `u` to `v` (isomorphic to the path graph on
`|V|` vertices with endpoints `u` and `v`). -/
def IsSpanningPathBetween {V : Type*} [Fintype V] (P : SimpleGraph V) (u v : V) : Prop :=
  ∃ (e : Fin (Fintype.card V) ≃ V) (hn : 2 ≤ Fintype.card V),
    e ⟨0, Nat.lt_of_lt_of_le (Nat.zero_lt_succ 1) hn⟩ = u ∧
    e ⟨Fintype.card V - 1, Nat.sub_lt (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 1) hn) Nat.zero_lt_one⟩ = v ∧
    ∀ a b : Fin (Fintype.card V),
      P.Adj (e a) (e b) ↔ (a.1 + 1 = b.1 ∨ b.1 + 1 = a.1)

/-- Pure-row decomposition of `H` realizing `(S, F)`. -/
structure PureRowDecomp {V : Type*} [Fintype V] (H : SimpleGraph V)
    (S : Finset V) (F : Equiv.Perm V) where
  validPerm : IsPureRowPermutation S F
  harvested_le : harvestedGraph S F ≤ H
  paths : {x // x ∈ S} → SimpleGraph V
  isPath : ∀ x, IsSpanningPathBetween (paths x) x.1 (F x.1)
  disjoint_harvested : ∀ x, Disjoint (paths x) (harvestedGraph S F)
  pairwiseDisjoint : Pairwise fun x y => Disjoint (paths x) (paths y)
  partition_eq : (harvestedGraph S F) ⊔ (⨆ x, paths x) = H

/-- A Hamilton decomposition of `C_{m₀} □ H` whose Row `0` is an unmodified
pure row realizing `(S₀, F₀)` (hypothesis of Lemma 6.1). -/
structure PureRow0ProductDecomp {V : Type*} [Fintype V] (m₀ s : ℕ) (hm₀ : 3 ≤ m₀)
    (H : SimpleGraph V) (S₀ : Finset V) (F₀ : Equiv.Perm V) where
  hcardS : S₀.card = s
  row0 : PureRowDecomp H S₀ F₀
  decomp : HamiltonDecomp (SimpleGraph.cycleGraph m₀ □ H) (s + 1)
  lightEquiv : Fin s ≃ {x // x ∈ S₀}
  row0_light_horiz : ∀ (i : Fin s) (u v : V),
    (decomp.cycles i.castSucc).Adj (⟨0, Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hm₀⟩, u)
      (⟨0, Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hm₀⟩, v) ↔
      (row0.paths (lightEquiv i)).Adj u v
  row0_dark_horiz : ∀ u v : V,
    (decomp.cycles (Fin.last s)).Adj (⟨0, Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hm₀⟩, u)
      (⟨0, Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hm₀⟩, v) ↔
      (harvestedGraph S₀ F₀).Adj u v
  cut_in_light : ∀ (i : Fin s) (u : V),
    (decomp.cycles i.castSucc).Adj
      (⟨m₀ - 1, Nat.sub_lt (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hm₀) Nat.zero_lt_one⟩, u)
      (⟨0, Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hm₀⟩, u) ↔
      u = (lightEquiv i).1
  cut_out_light : ∀ (i : Fin s) (u : V),
    (decomp.cycles i.castSucc).Adj
      (⟨0, Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hm₀⟩, u)
      (⟨1, Nat.lt_of_lt_of_le (Nat.succ_lt_succ (Nat.zero_lt_succ 1)) hm₀⟩, u) ↔
      u = F₀ (lightEquiv i).1

/-- **Stong (1991)** (Discrete Math. 90(2), 1991, 169–190; refereed). -/
def Stong1991Hypothesis : Prop :=
  ∀ (m n r s : ℕ) (G : SimpleGraph (Fin m)) (H : SimpleGraph (Fin n)),
    1 ≤ r → r ≤ s →
    IsHamiltonDecomposable G r →
    IsHamiltonDecomposable H s →
    (s ≤ 3 * r ∨ 3 ≤ r ∨ Even m ∨ 6 * ceilDiv s r - 3 ≤ n) →
    IsHamiltonDecomposable (G □ H) (r + s)

/-- **Kühn–Osthus–Treglown (2010, Theorem 16)** (J. Combin. Theory Ser. B 100(4), 2010, 367–380). -/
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

/-- Parameters of the Keevash–Staden (2022) all-Hamilton Case K hierarchy. -/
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

/-- A good deterministic realization of `INTERVALS` (Keevash–Staden 2022, §4.1 and Lemma 5.4). -/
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

/-- The forbidden vertex set `B_w = Y_w^1 ∪ Y_w^2 ∪ (Y_w^1)^+ ∪ (Y_w^2)^+` for hub `w`. -/
def KSIntervals.forbidden {n h : ℕ} (I : KSIntervals n h) (w : Fin h) : Finset (Fin n) :=
  I.Y1 w ∪ I.Y2 w ∪ I.Y1_plus w ∪ I.Y2_plus w

/-- Exact independent `DIGRAPH` sample space (Keevash–Staden 2022, §4.1, p. 297). -/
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

/-- Product probability weight on `KSDigraphOutcome n h`. -/
def ksDigraphWeight {n h : ℕ} (p1 p2 : ℝ) (pSpoke : Fin h → ℝ)
    (ω : KSDigraphOutcome n h) : ℝ :=
  (∏ e : Fin n × Fin n,
      if ω.1 e = 0 then p1 else if ω.1 e = 1 then p2 else 1 - p1 - p2) *
  (∏ p : Fin n × Fin h,
      if ω.2 p then pSpoke p.2 else 1 - pSpoke p.2)

/-- A directed path collection `D` on `V` joining prescribed endpoint triples
`(start, finish, length) ∈ endpoints` and covering `coveredVerts`. -/
def IsDirectedPathCollection {V : Type*} [Fintype V] [DecidableEq V]
    (D : Digraph V) (endpoints : Finset (V × V × ℕ)) (coveredVerts : Finset V) : Prop :=
  letI := Classical.decPred fun x : V => ∃ a len, (a, x, len) ∈ endpoints
  letI := Classical.decPred fun x : V => ∃ b len, (x, b, len) ∈ endpoints
  (∀ u v, D.Adj u v → u ∈ coveredVerts ∧ v ∈ coveredVerts) ∧
  (∀ x ∈ coveredVerts,
    D.outDeg x = (if ∃ a len, (a, x, len) ∈ endpoints then 0 else 1) ∧
    D.inDeg x = (if ∃ b len, (x, b, len) ∈ endpoints then 0 else 1)) ∧
  (∀ v : V, ¬ Relation.TransGen D.Adj v v) ∧
  (∀ ep ∈ endpoints, ∃ k : ℕ, k = ep.2.2 ∧
    ∃ path : Fin (k + 1) → V,
      Function.Injective path ∧
      path ⟨0, Nat.zero_lt_succ k⟩ = ep.1 ∧
      path ⟨k, Nat.lt_succ_self k⟩ = ep.2.1 ∧
      (∀ i : Fin k, D.Adj (path ⟨i.1, Nat.lt_succ_of_lt i.2⟩) (path ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩)))

/-- SymmDiff cardinality of two finite sets. -/
def symmDiffCard {α : Type*} [DecidableEq α] (A B : Finset α) : ℕ :=
  ((A \ B) ∪ (B \ A)).card

/-- **Keevash–Staden (2022) Setting 8.1** (pp. 308, 316–317). -/
def KSSetting81 {n h : ℕ} (P : KSHierarchy) (I : KSIntervals n h)
    (G1 : Digraph (Fin n)) (J1_in : Fin h → Finset (Fin n))
    (G1' : Digraph (Fin n)) (Z : Fin h → Finset (Fin n)) : Prop :=
  letI := Classical.decRel G1.Adj
  letI := Classical.decRel G1'.Adj
  let Zvert (x : Fin n) : Finset (Fin h) := Finset.univ.filter fun w => x ∈ Z w
  let J1_out (x : Fin n) : Finset (Fin h) := Finset.univ.filter fun w => x ∈ J1_in w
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

/-- A cyclic chain specification for hub `w` (with the Section 6.3 connector slot `markSlot`). -/
structure KSCycleBlueprint (n : ℕ) where
  numSegs : ℕ
  hnum : 2 ≤ numSegs
  segStart : Fin numSegs → Fin n
  segLen : Fin numSegs → ℕ
  segKind : Fin numSegs → Fin 3
  markSlot : Fin numSegs
  hmark_kind : segKind markSlot = 2
  hmark_len : 11 ≤ segLen markSlot
  hconn_len_ge : ∀ i : Fin numSegs, segKind i = 2 → 2 ≤ segLen i
  hG2_len_ge : ∀ i : Fin numSegs, segKind i = 0 → 1 ≤ segLen i
  hkind2_alt : ∀ i : Fin numSegs,
    segKind i = 2 ↔
      segKind ⟨(i.1 + 1) % numSegs, Nat.mod_lt _ (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 1) hnum)⟩ ≠ 2
  hstarts_inj : Function.Injective segStart
  htotal_len : (∑ i : Fin numSegs, segLen i) = n

/-- **Keevash–Staden (2022) Case K All-Hamilton Interface** (with the Section 6.3 specialization). -/
def KS2022Hypothesis : Prop :=
  ∀ ε_max : ℝ, 0 < ε_max →
    ∃ P : KSHierarchy, P.ε_KS ≤ ε_max ∧
      ∀ (n h : ℕ) (Hstar : Digraph (Fin n)),
        P.n_KS ≤ n →
        (45 : ℝ) / 100 * (n : ℝ) ≤ (h : ℝ) →
        (h : ℝ) ≤ (50 : ℝ) / 100 * (n : ℝ) →
        Hstar.IsTypicalOrientation h P.ε_KS P.t_KS →
        ∃ (I : KSIntervals n h) (p1 p2 : ℝ) (pSpoke : Fin h → ℝ)
          (μ : FinProb (KSDigraphOutcome n h)),
          (46 : ℝ) / 100 ≤ p1 ∧ p1 ≤ (50 : ℝ) / 100 ∧
          0 < p2 ∧ p1 + p2 ≤ 1 ∧ 1 - p1 - p2 ≤ P.η_KS ∧
          (∀ w : Fin h, (1 : ℝ) / 3 < pSpoke w ∧ pSpoke w ≤ 1) ∧
          (∀ ω, μ.weight ω = ksDigraphWeight p1 p2 pSpoke ω) ∧
          ∃ GoodKS : KSDigraphOutcome n h → Prop,
            (3 : ℝ) / 4 ≤ μ.prob GoodKS ∧
            ∀ ω, GoodKS ω →
              ∃ (J1_in : Fin h → Finset (Fin n))
                (G2_frag : Fin h → Digraph (Fin n))
                (G2_verts : Fin h → Finset (Fin n))
                (bp : Fin h → KSCycleBlueprint n),
                (∀ w, ksSpoke0 I ω w ⊆ J1_in w) ∧
                (∀ (v v' : Fin n) (w : Fin h), v ≠ v' →
                  letI := Classical.decPred fun u : Fin n =>
                    (ksG1 Hstar ω).Adj v u ∧ (ksG1 Hstar ω).Adj u v'
                  P.c_conn * (n : ℝ) ≤
                    (((ksSpoke0 I ω w).filter fun u =>
                      (ksG1 Hstar ω).Adj v u ∧ (ksG1 Hstar ω).Adj u v').card : ℝ)) ∧
                (∀ w u v, (G2_frag w).Adj u v → (ksG2 Hstar ω).Adj u v) ∧
                (∀ w₁ w₂ u v, w₁ ≠ w₂ → (G2_frag w₁).Adj u v → ¬ (G2_frag w₂).Adj u v) ∧
                (∀ w,
                  Disjoint (G2_verts w) (ksSpoke0 I ω w) ∧
                  Disjoint (G2_verts w) (I.Y1 w ∪ I.Y1_plus w) ∧
                  (∀ i : Fin (bp w).numSegs, (bp w).segStart i ∉ ksSpoke0 I ω w) ∧
                  (symmDiffCard (G2_verts w) (Finset.univ \ J1_in w) : ℝ) < 2 * P.η_KS * (n : ℝ) ∧
                  ((Finset.univ.filter fun i : Fin (bp w).numSegs => (bp w).segKind i = 1).image
                    (fun i =>
                      let next : Fin (bp w).numSegs :=
                        ⟨(i.1 + 1) % (bp w).numSegs,
                          Nat.mod_lt _ (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 1) (bp w).hnum)⟩
                      ((bp w).segStart i, (bp w).segStart next, (bp w).segLen i))) =
                    (I.intervals1 w).image (fun iv => (iv.1, iv.2.1, 8 * iv.2.2)) ∧
                  IsDirectedPathCollection (G2_frag w)
                    ((Finset.univ.filter fun i : Fin (bp w).numSegs => (bp w).segKind i = 0).image
                      (fun i =>
                        let next : Fin (bp w).numSegs :=
                          ⟨(i.1 + 1) % (bp w).numSegs,
                            Nat.mod_lt _ (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 1) (bp w).hnum)⟩
                        ((bp w).segStart i, (bp w).segStart next, (bp w).segLen i)))
                    (G2_verts w) ∧
                  ((∑ i ∈ Finset.univ.filter (fun i : Fin (bp w).numSegs => (bp w).segKind i = 2),
                      ((bp w).segLen i - 1) : ℕ) : ℝ) ≤ 2 * P.η_KS * (n : ℝ)) ∧
                (∀ x : Fin n,
                  letI := Classical.decPred fun y : Fin n =>
                    (ksG2 Hstar ω).Adj x y ∧ ∀ w, ¬ (G2_frag w).Adj x y
                  letI := Classical.decPred fun y : Fin n =>
                    (ksG2 Hstar ω).Adj y x ∧ ∀ w, ¬ (G2_frag w).Adj y x
                  letI := Classical.decPred fun w : Fin h =>
                    ∃ i : Fin (bp w).numSegs, (bp w).segKind i = 2 ∧
                      let next : Fin (bp w).numSegs :=
                        ⟨(i.1 + 1) % (bp w).numSegs,
                          Nat.mod_lt _ (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 1) (bp w).hnum)⟩
                      (bp w).segStart i = x ∨ (bp w).segStart next = x
                  (((Finset.univ.filter fun y =>
                    (ksG2 Hstar ω).Adj x y ∧ ∀ w, ¬ (G2_frag w).Adj x y).card : ℕ) : ℝ) ≤
                    (1 : ℝ) / 10 * P.η_KS ^ ((9 : ℝ) / 10) * (n : ℝ) ∧
                  (((Finset.univ.filter fun y =>
                    (ksG2 Hstar ω).Adj y x ∧ ∀ w, ¬ (G2_frag w).Adj y x).card : ℕ) : ℝ) ≤
                    (1 : ℝ) / 10 * P.η_KS ^ ((9 : ℝ) / 10) * (n : ℝ) ∧
                  (((Finset.univ.filter fun w : Fin h =>
                    ∃ i : Fin (bp w).numSegs, (bp w).segKind i = 2 ∧
                      let next : Fin (bp w).numSegs :=
                        ⟨(i.1 + 1) % (bp w).numSegs,
                          Nat.mod_lt _ (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 1) (bp w).hnum)⟩
                      (bp w).segStart i = x ∨ (bp w).segStart next = x).card : ℕ) : ℝ) ≤
                    (1 : ℝ) / 10 * P.η_KS ^ ((9 : ℝ) / 10) * (n : ℝ) ∧
                  (symmDiffCard
                    (Finset.univ.filter fun w : Fin h => x ∈ G2_verts w)
                    (Finset.univ \ (Finset.univ.filter fun w : Fin h => x ∈ J1_in w)) : ℝ) <
                    (1 : ℝ) / 4 * P.η_KS ^ ((9 : ℝ) / 10) * (n : ℝ)) ∧
                (∀ (G1' : Digraph (Fin n)) (Z : Fin h → Finset (Fin n)),
                  KSSetting81 P I (ksG1 Hstar ω) J1_in G1' Z →
                  ∃ G1_part : Fin h → Digraph (Fin n),
                    (∀ w₁ w₂ u v, w₁ ≠ w₂ → (G1_part w₁).Adj u v → ¬ (G1_part w₂).Adj u v) ∧
                    (∀ u v, G1'.Adj u v ↔ ∃ w : Fin h, (G1_part w).Adj u v) ∧
                    (∀ w : Fin h,
                      IsDirectedPathCollection (G1_part w)
                        ((I.intervals1 w).image fun iv => (iv.1, iv.2.1, 8 * iv.2.2))
                        (Finset.univ \ Z w)))

/-! ## Private Bridge to Verified `Bermond` Library -/

private def HamiltonDecomp.toBermond {V : Type*} [Fintype V] {G : SimpleGraph V} {r : ℕ}
    (D : HamiltonDecomp G r) : Bermond.HamiltonDecomp G r where
  cycles := D.cycles
  isCycle := D.isCycle
  pairwiseDisjoint := D.pairwiseDisjoint
  iSup_eq := D.iSup_eq

private def HamiltonDecomp.ofBermond {V : Type*} [Fintype V] {G : SimpleGraph V} {r : ℕ}
    (D : Bermond.HamiltonDecomp G r) : HamiltonDecomp G r where
  cycles := D.cycles
  isCycle := D.isCycle
  pairwiseDisjoint := D.pairwiseDisjoint
  iSup_eq := D.iSup_eq

private theorem isHD_iff {V : Type*} [Fintype V] (G : SimpleGraph V) (r : ℕ) :
    IsHamiltonDecomposable G r ↔ Bermond.IsHamiltonDecomposable G r :=
  ⟨fun ⟨D⟩ => ⟨D.toBermond⟩, fun ⟨D⟩ => ⟨HamiltonDecomp.ofBermond D⟩⟩

private def FinProb.toBermond {Ω : Type*} [Fintype Ω] (μ : FinProb Ω) : Bermond.FinProb Ω where
  weight := μ.weight
  nonneg := μ.nonneg
  sum_one := μ.sum_one

private theorem filter_ext {α : Type*} {s₁ s₂ : Finset α} (hs : s₁ = s₂)
    {p q : α → Prop} {dp : DecidablePred p} {dq : DecidablePred q} (hpq : ∀ x, p x ↔ q x) :
    @Finset.filter α p dp s₁ = @Finset.filter α q dq s₂ := by
  subst hs
  ext x
  simp [hpq]

private theorem filter_card_eq {α : Type*} {s₁ s₂ : Finset α} (hs : s₁ = s₂)
    {p q : α → Prop} {dp : DecidablePred p} {dq : DecidablePred q} (hpq : ∀ x, p x ↔ q x) :
    (@Finset.filter α p dp s₁).card = (@Finset.filter α q dq s₂).card :=
  congrArg Finset.card (filter_ext hs hpq)

private theorem ite_dec_eq {p : Prop} {d1 d2 : Decidable p} {α : Type*} (a b : α) :
    @ite α p d1 a b = @ite α p d2 a b := by
  cases Subsingleton.elim d1 d2; rfl

private theorem symmDiffCard_filter_eq {α : Type*} [DecidableEq α] {s : Finset α}
    {p₁ q₁ p₂ q₂ : α → Prop} {dp₁ : DecidablePred p₁} {dq₁ : DecidablePred q₁}
    {dp₂ : DecidablePred p₂} {dq₂ : DecidablePred q₂}
    (h1 : ∀ x, p₁ x ↔ q₁ x) (h2 : ∀ x, p₂ x ↔ q₂ x) :
    symmDiffCard (@Finset.filter α p₁ dp₁ s) (@Finset.filter α p₂ dp₂ s) =
      Bermond.symmDiffCard (@Finset.filter α q₁ dq₁ s) (@Finset.filter α q₂ dq₂ s) := by
  rw [filter_ext rfl h1, filter_ext rfl h2]
  rfl

private theorem FinProb.prob_eq_bermond {Ω : Type*} [Fintype Ω] (μ : FinProb Ω) (E : Ω → Prop) :
    μ.prob E = μ.toBermond.prob E := by
  unfold FinProb.prob Bermond.FinProb.prob
  exact congrFun (congrArg Finset.sum (filter_ext rfl (fun _ => Iff.rfl))) _

private def Digraph.toBermond {V : Type*} (D : Digraph V) : Bermond.Digraph V where
  Adj := D.Adj
  loopless := D.loopless

private def Digraph.ofBermond {V : Type*} (D : Bermond.Digraph V) : Digraph V where
  Adj := D.Adj
  loopless := D.loopless

private theorem Digraph.outDeg_eq_bermond {V : Type*} [Fintype V] (D : Digraph V) (v : V) :
    D.outDeg v = D.toBermond.outDeg v := by
  unfold Digraph.outDeg Bermond.Digraph.outDeg
  exact filter_card_eq rfl (fun _ => Iff.rfl)

private theorem Digraph.inDeg_eq_bermond {V : Type*} [Fintype V] (D : Digraph V) (v : V) :
    D.inDeg v = D.toBermond.inDeg v := by
  unfold Digraph.inDeg Bermond.Digraph.inDeg
  exact filter_card_eq rfl (fun _ => Iff.rfl)

private theorem Digraph.commonSignedCount_eq_bermond {V : Type*} [Fintype V]
    (D : Digraph V) (S_minus S_plus : Finset V) :
    D.commonSignedCount S_minus S_plus = D.toBermond.commonSignedCount S_minus S_plus := by
  unfold Digraph.commonSignedCount Bermond.Digraph.commonSignedCount
  exact filter_card_eq rfl (fun _ => Iff.rfl)

private theorem Digraph.robustOutNeighborhood_eq_bermond {V : Type*} [Fintype V]
    (D : Digraph V) (ν : ℝ) (S : Finset V) :
    D.robustOutNeighborhood ν S = D.toBermond.robustOutNeighborhood ν S := by
  unfold Digraph.robustOutNeighborhood Bermond.Digraph.robustOutNeighborhood
  refine filter_ext rfl (fun v => ?_)
  exact (congrArg (fun k : ℕ => ν * (Fintype.card V : ℝ) ≤ (k : ℝ))
    (filter_card_eq rfl (fun _ => Iff.rfl))).to_iff

private theorem Digraph.isTypicalOrientation_iff {V : Type*} [Fintype V] [DecidableEq V]
    (D : Digraph V) (h : ℕ) (ε : ℝ) (t : ℕ) :
    D.IsTypicalOrientation h ε t ↔ D.toBermond.IsTypicalOrientation h ε t := by
  unfold Digraph.IsTypicalOrientation Bermond.Digraph.IsTypicalOrientation
  unfold Digraph.IsOriented Bermond.Digraph.IsOriented
  unfold Digraph.IsRegular Bermond.Digraph.IsRegular
  simp only [Digraph.toBermond, Digraph.outDeg_eq_bermond, Digraph.inDeg_eq_bermond,
    Digraph.commonSignedCount_eq_bermond]

private theorem Digraph.minSemidegreeGe_iff {V : Type*} [Fintype V]
    (D : Digraph V) (d : ℝ) :
    D.MinSemidegreeGe d ↔ D.toBermond.MinSemidegreeGe d := by
  unfold Digraph.MinSemidegreeGe Bermond.Digraph.MinSemidegreeGe
  simp only [Digraph.outDeg_eq_bermond, Digraph.inDeg_eq_bermond]

private theorem Digraph.isRobustOutexpander_iff {V : Type*} [Fintype V]
    (D : Digraph V) (ν τ : ℝ) :
    D.IsRobustOutexpander ν τ ↔ D.toBermond.IsRobustOutexpander ν τ := by
  unfold Digraph.IsRobustOutexpander Bermond.Digraph.IsRobustOutexpander
  simp only [Digraph.robustOutNeighborhood_eq_bermond]

private def KSHierarchy.toBermond (P : KSHierarchy) : Bermond.KSHierarchy where
  ε_KS := P.ε_KS
  η_KS := P.η_KS
  c_conn := P.c_conn
  t_KS := P.t_KS
  d_KS := P.d_KS
  n_KS := P.n_KS
  hε_pos := P.hε_pos
  hη_pos := P.hη_pos
  hη_small := P.hη_small
  hc_pos := P.hc_pos
  hη_lt_c := P.hη_lt_c
  ht_ge := P.ht_ge
  hd_pos := P.hd_pos

private def KSIntervals.toBermond {n h : ℕ} (I : KSIntervals n h) : Bermond.KSIntervals n h where
  Y1 := I.Y1
  Y2 := I.Y2
  Y1_plus := I.Y1_plus
  Y2_plus := I.Y2_plus
  intervals1 := I.intervals1
  t1 := I.t1
  forbidden_hub_card := I.forbidden_hub_card
  forbidden_vert_card := I.forbidden_vert_card
  intervals1_site_sum := I.intervals1_site_sum
  intervals1_card := I.intervals1_card
  intervals1_disj_ends := I.intervals1_disj_ends
  intervals1_endpoints := I.intervals1_endpoints
  intervals1_disj_starts := I.intervals1_disj_starts
  balanced_starts := I.balanced_starts
  balanced_ends := I.balanced_ends

private def KSCycleBlueprint.toBermond {n : ℕ} (bp : KSCycleBlueprint n) : Bermond.KSCycleBlueprint n where
  numSegs := bp.numSegs
  hnum := bp.hnum
  segStart := bp.segStart
  segLen := bp.segLen
  segKind := bp.segKind
  markSlot := bp.markSlot
  hmark_kind := bp.hmark_kind
  hmark_len := bp.hmark_len
  hconn_len_ge := bp.hconn_len_ge
  hG2_len_ge := bp.hG2_len_ge
  hkind2_alt := bp.hkind2_alt
  hstarts_inj := bp.hstarts_inj
  htotal_len := bp.htotal_len

private theorem isDirectedPathCollection_iff {V : Type*} [Fintype V] [DecidableEq V]
    (D : Digraph V) (endpoints : Finset (V × V × ℕ)) (coveredVerts : Finset V) :
    IsDirectedPathCollection D endpoints coveredVerts ↔
      Bermond.IsDirectedPathCollection D.toBermond endpoints coveredVerts := by
  unfold IsDirectedPathCollection Bermond.IsDirectedPathCollection
  simp only [Digraph.outDeg_eq_bermond, Digraph.inDeg_eq_bermond]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨h1, fun x hx => ?_, h3, h4⟩
    obtain ⟨ha, hb⟩ := h2 x hx
    exact ⟨ha.trans (ite_dec_eq _ _), hb.trans (ite_dec_eq _ _)⟩
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨h1, fun x hx => ?_, h3, h4⟩
    obtain ⟨ha, hb⟩ := h2 x hx
    exact ⟨ha.trans (ite_dec_eq _ _), hb.trans (ite_dec_eq _ _)⟩

private theorem ksSetting81_iff {n h : ℕ} (P : KSHierarchy) (I : KSIntervals n h)
    (G1 : Digraph (Fin n)) (J1_in : Fin h → Finset (Fin n))
    (G1' : Digraph (Fin n)) (Z : Fin h → Finset (Fin n)) :
    KSSetting81 P I G1 J1_in G1' Z ↔
      Bermond.KSSetting81 P.toBermond I.toBermond G1.toBermond J1_in G1'.toBermond Z := by
  unfold KSSetting81 Bermond.KSSetting81
  unfold Digraph.IsOriented Bermond.Digraph.IsOriented
  simp only [Digraph.outDeg_eq_bermond, Digraph.inDeg_eq_bermond]
  constructor
  · rintro ⟨ho, h1, h2, h3, h4, h5⟩
    refine ⟨ho, fun x => ?_, h2, h3, h4, h5⟩
    obtain ⟨ha, hb⟩ := h1 x
    refine ⟨?_, ?_⟩
    · exact lt_of_eq_of_lt (congrArg Nat.cast (symmDiffCard_filter_eq (fun _ => Iff.rfl) (fun _ => Iff.rfl)).symm) ha
    · exact lt_of_eq_of_lt (congrArg Nat.cast (symmDiffCard_filter_eq (fun _ => Iff.rfl) (fun _ => Iff.rfl)).symm) hb
  · rintro ⟨ho, h1, h2, h3, h4, h5⟩
    refine ⟨ho, fun x => ?_, h2, h3, h4, h5⟩
    obtain ⟨ha, hb⟩ := h1 x
    refine ⟨?_, ?_⟩
    · exact lt_of_eq_of_lt (congrArg Nat.cast (symmDiffCard_filter_eq (fun _ => Iff.rfl) (fun _ => Iff.rfl))) ha
    · exact lt_of_eq_of_lt (congrArg Nat.cast (symmDiffCard_filter_eq (fun _ => Iff.rfl) (fun _ => Iff.rfl))) hb

private theorem stong_toBermond (h : Stong1991Hypothesis) : Bermond.Stong1991Hypothesis := by
  intro m n r s G H hr hrs hG hH hcond
  exact (isHD_iff (G □ H) (r + s)).mp (h m n r s G H hr hrs
    ((isHD_iff G r).mpr hG) ((isHD_iff H s).mpr hH) hcond)

private theorem kot_toBermond (h : KOT2010Thm16Hypothesis) : Bermond.KOT2010Thm16Hypothesis := by
  intro η hη0 hη1
  obtain ⟨τ₀, hτ₀, h1⟩ := h η hη0 hη1
  refine ⟨τ₀, hτ₀, fun τ hτ0 hτ1 => ?_⟩
  obtain ⟨ν₀, hν₀, h2⟩ := h1 τ hτ0 hτ1
  refine ⟨ν₀, hν₀, fun ν hν0 hν1 => ?_⟩
  obtain ⟨n₀, h3⟩ := h2 ν hν0 hν1
  refine ⟨n₀, fun n D hn hdeg hexp => ?_⟩
  have hD : (Digraph.ofBermond D).toBermond = D := rfl
  have hdeg' : (Digraph.ofBermond D).MinSemidegreeGe (η * (n : ℝ)) :=
    (Digraph.minSemidegreeGe_iff (Digraph.ofBermond D) _).mpr hdeg
  have hexp' : (Digraph.ofBermond D).IsRobustOutexpander ν τ :=
    (Digraph.isRobustOutexpander_iff (Digraph.ofBermond D) ν τ).mpr hexp
  exact h3 n (Digraph.ofBermond D) hn hdeg' hexp'

private theorem ks_toBermond (h : KS2022Hypothesis) : Bermond.KS2022Hypothesis := by
  intro ε_max hε
  obtain ⟨P, hPε, hbody⟩ := h ε_max hε
  refine ⟨P.toBermond, hPε, fun n h_hubs Hstar hn hh1 hh2 htyp => ?_⟩
  have htyp' : (Digraph.ofBermond Hstar).IsTypicalOrientation h_hubs P.ε_KS P.t_KS :=
    (Digraph.isTypicalOrientation_iff (Digraph.ofBermond Hstar) h_hubs P.ε_KS P.t_KS).mpr htyp
  obtain ⟨I, p1, p2, pSpoke, μ, hp1a, hp1b, hp2, hp12, hη, hSp, hwt, GoodKS, hprob, hgood⟩ :=
    hbody n h_hubs (Digraph.ofBermond Hstar) hn hh1 hh2 htyp'
  refine ⟨I.toBermond, p1, p2, pSpoke, μ.toBermond, hp1a, hp1b, hp2, hp12, hη, hSp, hwt,
    GoodKS, ?_, fun ω hω => ?_⟩
  · rw [← μ.prob_eq_bermond]; exact hprob
  · obtain ⟨J1_in, G2_frag, G2_verts, bp, hsub, hconn, hG2sub, hG2disj, hwprop, hxprop, hlem83⟩ :=
      hgood ω hω
    refine ⟨J1_in, fun w => (G2_frag w).toBermond, G2_verts, fun w => (bp w).toBermond,
      hsub, ?_, hG2sub, hG2disj, ?_, ?_, ?_⟩
    · intro v v' w hne
      exact le_trans (hconn v v' w hne)
        (le_of_eq (congrArg Nat.cast (filter_card_eq rfl (fun _ => Iff.rfl))))
    · intro w
      obtain ⟨hd1, hd2, hs, hsym, himg1, hpath0, hsum⟩ := hwprop w
      refine ⟨hd1, hd2, hs, hsym, himg1, ?_, hsum⟩
      exact (isDirectedPathCollection_iff (G2_frag w) _ _).mp hpath0
    · intro x
      obtain ⟨ha, hb, hc, hd⟩ := hxprop x
      refine ⟨?_, ?_, ?_, hd⟩
      · exact le_trans (le_of_eq (congrArg Nat.cast (filter_card_eq rfl (fun _ => Iff.rfl)).symm)) ha
      · exact le_trans (le_of_eq (congrArg Nat.cast (filter_card_eq rfl (fun _ => Iff.rfl)).symm)) hb
      · exact le_trans (le_of_eq (congrArg Nat.cast (filter_card_eq rfl (fun _ => Iff.rfl)).symm)) hc
    · intro G1' Z hset
      have hset' : KSSetting81 P I (ksG1 (Digraph.ofBermond Hstar) ω) J1_in (Digraph.ofBermond G1') Z :=
        (ksSetting81_iff P I (ksG1 (Digraph.ofBermond Hstar) ω) J1_in (Digraph.ofBermond G1') Z).mpr hset
      obtain ⟨G1_part, hdisj, hiff, hcoll⟩ := hlem83 (Digraph.ofBermond G1') Z hset'
      refine ⟨fun w => (G1_part w).toBermond, hdisj, hiff, fun w => ?_⟩
      exact (isDirectedPathCollection_iff (G1_part w) _ _).mp (hcoll w)

private def PureRowDecomp.toBermond {V : Type*} [Fintype V] {H : SimpleGraph V}
    {S : Finset V} {F : Equiv.Perm V} (R : PureRowDecomp H S F) :
    Bermond.PureRowDecomp H S F where
  validPerm := R.validPerm
  harvested_le := R.harvested_le
  paths := R.paths
  isPath := R.isPath
  disjoint_harvested := R.disjoint_harvested
  pairwiseDisjoint := R.pairwiseDisjoint
  partition_eq := R.partition_eq

private def PureRow0ProductDecomp.toBermond {V : Type*} [Fintype V] {m₀ s : ℕ} {hm₀ : 3 ≤ m₀}
    {H : SimpleGraph V} {S₀ : Finset V} {F₀ : Equiv.Perm V}
    (R : PureRow0ProductDecomp m₀ s hm₀ H S₀ F₀) :
    Bermond.PureRow0ProductDecomp m₀ s hm₀ H S₀ F₀ where
  hcardS := R.hcardS
  row0 := R.row0.toBermond
  decomp := R.decomp.toBermond
  lightEquiv := R.lightEquiv
  row0_light_horiz := R.row0_light_horiz
  row0_dark_horiz := R.row0_dark_horiz
  cut_in_light := R.cut_in_light
  cut_out_light := R.cut_out_light

/-! ## Headline and Section 1 / 6 / 7 Proved Declarations (15 Targets) -/

theorem thm_1_1_bermond_large_rank
    (hStong : Stong1991Hypothesis)
    (hKOT : KOT2010Thm16Hypothesis)
    (hKS : KS2022Hypothesis) :
    ∃ s₀ : ℕ, ∀ (s r : ℕ) {V W : Type} [Fintype V] [Fintype W]
      (G : SimpleGraph V) (H : SimpleGraph W),
      s₀ ≤ s → 1 ≤ r → 3 ≤ Fintype.card V → 2 * s + 1 ≤ Fintype.card W →
      IsHamiltonDecomposable G r →
      IsHamiltonDecomposable H s →
      IsHamiltonDecomposable (G □ H) (r + s) := by
  obtain ⟨s₀, hs₀⟩ := Bermond.thm_1_1_bermond_large_rank
    (stong_toBermond hStong) (kot_toBermond hKOT) (ks_toBermond hKS)
  exact ⟨s₀, fun s r _ _ _ _ G H hs hr hV hW hG hH =>
    (isHD_iff _ _).mpr (hs₀ s r G H hs hr hV hW ((isHD_iff G r).mp hG) ((isHD_iff H s).mp hH))⟩

theorem thm_1_2_fixed_slack
    (hStong : Stong1991Hypothesis) :
    ∀ η : ℝ, 0 < η →
      ∃ s₁ : ℕ, ∀ (s r : ℕ) {V W : Type} [Fintype V] [Fintype W]
        (G : SimpleGraph V) (H : SimpleGraph W),
        s₁ ≤ s → 1 ≤ r → 3 ≤ Fintype.card V →
        (2 + η) * (s : ℝ) ≤ (Fintype.card W : ℝ) →
        IsHamiltonDecomposable G r →
        IsHamiltonDecomposable H s →
        IsHamiltonDecomposable (G □ H) (r + s) := by
  intro η hη
  obtain ⟨s₁, hs₁⟩ := Bermond.thm_1_2_fixed_slack (stong_toBermond hStong) η hη
  exact ⟨s₁, fun s r _ _ _ _ G H hs hr hV hW hG hH =>
    (isHD_iff _ _).mpr (hs₁ s r G H hs hr hV hW ((isHD_iff G r).mp hG) ((isHD_iff H s).mp hH))⟩

theorem cor_1_3_bipartite_large_rank
    (hStong : Stong1991Hypothesis) :
    ∃ s₂ : ℕ, ∀ (s r : ℕ) {V W : Type} [Fintype V] [Fintype W]
      (G : SimpleGraph V) (H : SimpleGraph W),
      s₂ ≤ s → 1 ≤ r → 3 ≤ Fintype.card V →
      IsHamiltonDecomposable G r →
      IsHamiltonDecomposable H s →
      H.IsBipartite →
      IsHamiltonDecomposable (G □ H) (r + s) := by
  obtain ⟨s₂, hs₂⟩ := Bermond.cor_1_3_bipartite_large_rank (stong_toBermond hStong)
  exact ⟨s₂, fun s r _ _ _ _ G H hs hr hV hG hH hbip =>
    (isHD_iff _ _).mpr (hs₂ s r G H hs hr hV ((isHD_iff G r).mp hG) ((isHD_iff H s).mp hH) hbip)⟩

theorem thm_1_4_fixed_odd_cycle
    (hStong : Stong1991Hypothesis) :
    ∀ m : ℕ, Odd m → 3 ≤ m →
      ∃ s₃ : ℕ, ∀ (s : ℕ) {W : Type} [Fintype W] (H : SimpleGraph W),
        s₃ ≤ s → 2 * s + 1 ≤ Fintype.card W →
        IsHamiltonDecomposable H s →
        IsHamiltonDecomposable (SimpleGraph.cycleGraph m □ H) (s + 1) := by
  intro m hm_odd hm
  obtain ⟨s₃, hs₃⟩ := Bermond.thm_1_4_fixed_odd_cycle (stong_toBermond hStong) m hm_odd hm
  exact ⟨s₃, fun s _ _ H hs hW hH =>
    (isHD_iff _ _).mpr (hs₃ s H hs hW ((isHD_iff H s).mp hH))⟩

theorem claim_1_open_frontier (s₀ r s m n : ℕ)
    (hr : 1 ≤ r) (hrs : r ≤ s) (hm : 3 ≤ m) (hn : 2 * s + 1 ≤ n)
    (hnot_large : ¬ s₀ ≤ s)
    (hnot_stong : ¬ (s ≤ 3 * r ∨ 3 ≤ r ∨ Even m ∨ 6 * ceilDiv s r - 3 ≤ n)) :
    4 ≤ s ∧ s < s₀ ∧ Odd m ∧ (r = 1 ∨ r = 2) ∧ 3 * r < s ∧
      2 * s + 1 ≤ n ∧ n ≤ 6 * ceilDiv s r - 4 :=
  Bermond.claim_1_open_frontier s₀ r s m n hr hrs hm hn hnot_large hnot_stong

theorem claim_1_bipartite_order_bound {W : Type} [Fintype W]
    (H : SimpleGraph W) (s : ℕ)
    (hH : IsHamiltonDecomposable H s) (hbip : H.IsBipartite) :
    4 * s ≤ Fintype.card W :=
  Bermond.claim_1_bipartite_order_bound H s ((isHD_iff H s).mp hH) hbip

theorem claim_1_regime_partition (ξ : ℝ) (hξ_pos : 0 < ξ) (hξ_le : ξ ≤ (1 : ℝ) / 25)
    (n s : ℕ) (hn : 2 * s + 1 ≤ n) :
    let η₀ : ℝ := 2 * ξ / (1 - ξ)
    0 < η₀ ∧
    ((2 + η₀) * (s : ℝ) ≤ (n : ℝ) ∨
      (1 ≤ n - 2 * s ∧ ((n - 2 * s : ℕ) : ℝ) < ξ * (n : ℝ) ∧
        (48 : ℝ) / 100 * (n : ℝ) < (s : ℝ))) :=
  Bermond.claim_1_regime_partition ξ hξ_pos hξ_le n s hn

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
      (G₁ □ H₁) ⊔ (G₂ □ H₂) = G □ H := by
  obtain ⟨h1, h2, G₁, G₂, H₁, H₂, hG₁, hG₂, hH₁, hH₂, hd, heq⟩ :=
    Bermond.claim_1_r2_cycle_split G H s hs hn ((isHD_iff G 2).mp hG) ((isHD_iff H s).mp hH)
  exact ⟨h1, h2, G₁, G₂, H₁, H₂, (isHD_iff _ _).mpr hG₁, (isHD_iff _ _).mpr hG₂,
    (isHD_iff _ _).mpr hH₁, (isHD_iff _ _).mpr hH₂, hd, heq⟩

theorem claim_1_r_gt_s_swap {V W : Type} [Fintype V] [Fintype W]
    (G : SimpleGraph V) (H : SimpleGraph W) (r s : ℕ) :
    IsHamiltonDecomposable (G □ H) (r + s) ↔ IsHamiltonDecomposable (H □ G) (s + r) := by
  rw [isHD_iff, isHD_iff]
  exact Bermond.claim_1_r_gt_s_swap G H r s

theorem claim_6_harvested_linear_forest {V : Type} [Fintype V] [DecidableEq V]
    (S : Finset V) (F : Equiv.Perm V) (hF : IsPureRowPermutation S F) :
    (∀ v : V, ¬ Relation.TransGen (harvestedDigraph S F).Adj v v) ∧
    (harvestedDigraph S F).IsOriented ∧
    IsLinearForest (harvestedGraph S F) ∧
    (harvestedGraph S F).edgeSet.ncard = S.card :=
  Bermond.claim_6_harvested_linear_forest S F hF

theorem lem_6_1_reversible_pair_lift {V : Type} [Fintype V]
    (m₀ s : ℕ) (hm₀_odd : Odd m₀) (hm₀ : 3 ≤ m₀)
    (H : SimpleGraph V) (S₀ : Finset V) (F₀ : Equiv.Perm V)
    (hrow : PureRow0ProductDecomp m₀ s hm₀ H S₀ F₀) (b : ℕ) :
    IsHamiltonDecomposable (SimpleGraph.cycleGraph (m₀ + 2 * b) □ H) (s + 1) :=
  (isHD_iff _ _).mpr (Bermond.lem_6_1_reversible_pair_lift m₀ s hm₀_odd hm₀ H S₀ F₀ hrow.toBermond b)

theorem lem_6_2_three_row_exchange {V : Type} [Fintype V] [DecidableEq V]
    (s d : ℕ) (H : SimpleGraph V) [DecidableRel H.Adj]
    (hn : Fintype.card V = 2 * s + d)
    (hd_pos : 1 ≤ d) (hd_small : 25 * d < Fintype.card V)
    (hreg : H.IsRegularOfDegree (2 * s)) :
    ∃ (D₀ D₁ X : SimpleGraph V) (H' : SimpleGraph V),
      D₀ ≤ H ∧ D₁ ≤ H ∧ X ≤ H' ∧
      (∀ v : V, (H'.neighborSet v).ncard = 2 * s) ∧
      (d = 1 → H' = H) ∧
      IsLinearForest D₀ ∧ D₀.edgeSet.ncard = s ∧
      IsLinearForest D₁ ∧ D₁.edgeSet.ncard = s ∧
      IsLinearForest X ∧ X.edgeSet.ncard = s ∧
      ((∃ dec₀ : HamiltonDecomp H s, IsRainbowIn D₀ dec₀) →
       (∃ dec₁ : HamiltonDecomp H s, IsRainbowIn D₁ dec₁) →
       (∃ dec₂ : HamiltonDecomp H' s, IsRainbowIn X dec₂) →
       ∀ m : ℕ, Odd m → 3 ≤ m →
         IsHamiltonDecomposable (SimpleGraph.cycleGraph m □ H) (s + 1)) := by
  obtain ⟨D₀, D₁, X, H', h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, himp⟩ :=
    Bermond.lem_6_2_three_row_exchange s d H hn hd_pos hd_small hreg
  refine ⟨D₀, D₁, X, H', h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, ?_⟩
  rintro ⟨dec₀, hr₀⟩ ⟨dec₁, hr₁⟩ ⟨dec₂, hr₂⟩ m hm_odd hm
  exact (isHD_iff _ _).mpr (himp ⟨dec₀.toBermond, hr₀⟩ ⟨dec₁.toBermond, hr₁⟩ ⟨dec₂.toBermond, hr₂⟩ m hm_odd hm)

theorem thm_6_3_prescribed_linear_forest
    (hKOT : KOT2010Thm16Hypothesis)
    (hKS : KS2022Hypothesis) :
    ∃ (ξ : ℝ) (n₀ : ℕ), 0 < ξ ∧ ξ ≤ (1 : ℝ) / 25 ∧
      ∀ (s : ℕ) {W : Type} [Fintype W] (H X : SimpleGraph W),
        n₀ ≤ Fintype.card W →
        (1 - ξ) * (Fintype.card W : ℝ) ≤ 2 * (s : ℝ) →
        (∀ v : W, (H.neighborSet v).ncard = 2 * s) →
        X ≤ H → IsLinearForest X → X.edgeSet.ncard = s →
        ∃ D : HamiltonDecomp H s, IsRainbowIn X D := by
  obtain ⟨ξ, n₀, hξ0, hξ1, hbody⟩ :=
    Bermond.thm_6_3_prescribed_linear_forest (kot_toBermond hKOT) (ks_toBermond hKS)
  refine ⟨ξ, n₀, hξ0, hξ1, fun s _ _ H X hn hdeg hreg hX hlf hcard => ?_⟩
  obtain ⟨D, hrb⟩ := hbody s H X hn hdeg hreg hX hlf hcard
  exact ⟨HamiltonDecomp.ofBermond D, hrb⟩

theorem lem_6_4_regular_typical_orientation
    (t : ℕ) (ht : 1 ≤ t) (ε : ℝ) (hε_pos : 0 < ε) (hε_le : ε ≤ 1) :
    let ζ : ℝ := ε / (16 * (max t 2 : ℕ))
    ∃ n₁ : ℕ, ∀ (h : ℕ) {W : Type} [Fintype W] [DecidableEq W] (U : SimpleGraph W),
      n₁ ≤ Fintype.card W →
      (1 - ζ) * (Fintype.card W : ℝ) ≤ 2 * (h : ℝ) →
      (∀ v : W, (U.neighborSet v).ncard = 2 * h) →
      ∃ D : Digraph W, D.IsOrientationOf U ∧ D.IsTypicalOrientation h ε t := by
  obtain ⟨n₁, hn₁⟩ := Bermond.lem_6_4_regular_typical_orientation t ht ε hε_pos hε_le
  refine ⟨n₁, fun h _ _ _ U hn hdeg hreg => ?_⟩
  obtain ⟨D, hor, htyp⟩ := hn₁ h U hn hdeg hreg
  exact ⟨Digraph.ofBermond D, hor, (Digraph.isTypicalOrientation_iff (Digraph.ofBermond D) h ε t).mpr htyp⟩

theorem claim_7_twin_clique_obstruction (s : ℕ) (hs : 2 ≤ s) :
    ∃ H : SimpleGraph (Fin (4 * s + 2)),
      H.Connected ∧
      (∀ v : Fin (4 * s + 2), (H.neighborSet v).ncard = 2 * s) ∧
      ¬ IsHamiltonDecomposable H s := by
  obtain ⟨H, hc, hreg, hnot⟩ := Bermond.claim_7_twin_clique_obstruction s hs
  exact ⟨H, hc, hreg, fun h => hnot ((isHD_iff H s).mp h)⟩

end BermondRegistry
