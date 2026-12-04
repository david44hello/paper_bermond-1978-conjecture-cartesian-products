-- Copyright (C) Dave Goel 2026--now.
-- SPDX-License-Identifier: Apache-2.0
module

public import Bermond.Defs.Core
public import Mathlib.GroupTheory.Perm.Cycle.Basic

/-!
# Near-Complete Regime Definitions (Digraphs, Typical Orientations, Pure Rows)

Definitions for Section 6:
- `Digraph` (loopless directed graph, permitting opposite arcs as in KOT 2010),
  oriented subgraphs (no digons), semidegrees, and directed Hamilton cycles;
- `Digraph.IsTypicalOrientation`: exact Keevash–Staden §4.1 / Lemma 5.5
  `(ε, t)`-typicality at semidegree density `α = h / n`;
- `Digraph.IsRobustOutexpander`: exact Kühn–Osthus–Treglown (2010) robust
  `(ν, τ)`-outexpansion;
- `IsPureRowPermutation`, `PureRowDecomp`, and `PureRow0ProductDecomp`:
  pure-row spanning-path formalism for Lemma 6.1 and Lemma 6.2.
-/

@[expose] public section

namespace Bermond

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
noncomputable def outDeg {V : Type*} [Fintype V] (D : Digraph V) (v : V) : ℕ := by
  classical
  exact (Finset.univ.filter fun w => D.Adj v w).card

/-- In-degree of `v` in `D`. -/
noncomputable def inDeg {V : Type*} [Fintype V] (D : Digraph V) (v : V) : ℕ := by
  classical
  exact (Finset.univ.filter fun u => D.Adj u v).card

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
    (S_minus S_plus : Finset V) : ℕ := by
  classical
  exact (Finset.univ.filter fun v : V =>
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
    (D : Digraph V) (ν : ℝ) (S : Finset V) : Finset V := by
  classical
  exact Finset.univ.filter fun v : V =>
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
    e ⟨0, by omega⟩ = u ∧
    e ⟨Fintype.card V - 1, by omega⟩ = v ∧
    ∀ a b : Fin (Fintype.card V),
      P.Adj (e a) (e b) ↔ (a.1 + 1 = b.1 ∨ b.1 + 1 = a.1)

/-- Pure-row decomposition of `H` realizing `(S, F)`: the harvested graph `D_t`
lies in `H`, and `H \ D_t` partitions into `|S|` pairwise edge-disjoint spanning
paths `P_x` (`x ∈ S`) pairing `x` with `F x`. -/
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
pure row realizing `(S₀, F₀)` (hypothesis of Lemma 6.1 `lem:rev-lift`). -/
structure PureRow0ProductDecomp {V : Type*} [Fintype V] (m₀ s : ℕ) (hm₀ : 3 ≤ m₀)
    (H : SimpleGraph V) (S₀ : Finset V) (F₀ : Equiv.Perm V) where
  hcardS : S₀.card = s
  row0 : PureRowDecomp H S₀ F₀
  decomp : HamiltonDecomp (SimpleGraph.cycleGraph m₀ □ H) (s + 1)
  lightEquiv : Fin s ≃ {x // x ∈ S₀}
  row0_light_horiz : ∀ (i : Fin s) (u v : V),
    (decomp.cycles i.castSucc).Adj (⟨0, by omega⟩, u) (⟨0, by omega⟩, v) ↔
      (row0.paths (lightEquiv i)).Adj u v
  row0_dark_horiz : ∀ u v : V,
    (decomp.cycles (Fin.last s)).Adj (⟨0, by omega⟩, u) (⟨0, by omega⟩, v) ↔
      (harvestedGraph S₀ F₀).Adj u v
  cut_in_light : ∀ (i : Fin s) (u : V),
    (decomp.cycles i.castSucc).Adj (⟨m₀ - 1, by omega⟩, u) (⟨0, by omega⟩, u) ↔
      u = (lightEquiv i).1
  cut_out_light : ∀ (i : Fin s) (u : V),
    (decomp.cycles i.castSucc).Adj (⟨0, by omega⟩, u) (⟨1, by omega⟩, u) ↔
      u = F₀ (lightEquiv i).1

end Bermond
