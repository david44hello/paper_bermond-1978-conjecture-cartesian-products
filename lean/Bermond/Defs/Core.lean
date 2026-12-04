-- Copyright (C) Dave Goel 2026--now.
-- SPDX-License-Identifier: Apache-2.0
module

public import Mathlib.Combinatorics.SimpleGraph.Prod
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.Basic.Real.Basic

/-!
# Core Graph-Theoretic Definitions for Bermond's Conjecture

Minimal trust-surface definitions built directly on Mathlib's `SimpleGraph`,
`SimpleGraph.boxProd`, `SimpleGraph.cycleGraph`, `SimpleGraph.IsBipartite`,
and `SimpleGraph.IsAcyclic`:
- `IsHamiltonCycleGraph`: a spanning cycle subgraph on at least `3` vertices;
- `HamiltonDecomp` / `IsHamiltonDecomposable`: partition of edges into `r`
  pairwise edge-disjoint Hamilton cycles;
- `IsLinearForest`: an acyclic simple graph of maximum degree at most `2`;
- `IsRainbowIn`: a prescribed subgraph meeting every cycle of a Hamilton
  decomposition in a unique edge.
-/

@[expose] public section

namespace Bermond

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

end Bermond
