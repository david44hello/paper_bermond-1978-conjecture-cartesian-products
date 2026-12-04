-- Copyright (C) Dave Goel 2026--now.
-- SPDX-License-Identifier: Apache-2.0
module

public import Bermond.Defs.Core
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.Data.Finset.Card

/-!
# Base Two-Cycle Wiring, Signed Port Switching, and Decoupled Slab-Lift

Definitions for Section 2:
- `IsMatching`: a set of pairwise vertex-disjoint non-diagonal unordered pairs;
- `switchedGraph`: the concrete `2`-regular graph obtained by half-edge
  reconnection along a signed port matching `M` on an oriented cycle of length `N`
  (with a distinct midpoint on each untouched arc so arc edges and port
  reconnection edges never collide, giving literal `2`-regularity for all `N ≥ 1`
  and all matchings `M` including `M = ∅` and adjacent chords);
- `signedCrossingMatrix`: the independent `ZMod 2` matrix of port-sign diagonal
  bits and strict cyclic interlacement off-diagonal bits;
- `BaseWiringWitness`: the blue/red Hamilton decomposition of `C_m □ C_n` with exact
  port geometry on `W = {4, ..., n - 1}`;
- `IsRainbowMatching`, `CyclicallyAlternatesOnCycle`, `IsEvenPathForest`:
  inputs to the decoupled slab-lift theorem.
-/

@[expose] public section

namespace Bermond

/-- A finite set of unordered pairs `M` is a matching if no pair is a loop and
distinct pairs are vertex-disjoint. Works uniformly for `M = ∅`. -/
def IsMatching {α : Type*} [DecidableEq α] (M : Finset (Sym2 α)) : Prop :=
  (∀ e ∈ M, ¬ e.IsDiag) ∧
  (∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁ ≠ e₂ → ∀ v : α, v ∈ e₁ → v ∉ e₂)

/-- The set of vertices incident to a matching `M`. -/
def matchingVerts {α : Type*} [DecidableEq α] (M : Finset (Sym2 α)) : Finset α :=
  M.biUnion (fun e => Sym2.toFinset e)

/-- Vertex type for the subdivided oriented `N`-port cycle:
- `(i, 0)`: incoming half-edge at port `i`;
- `(i, 1)`: outgoing half-edge at port `i`;
- `(i, 2)`: midpoint of the untouched arc from port `i` to port `i + 1`. -/
abbrev HalfEdge (N : ℕ) := Fin N × Fin 3

/-- Adjacency along the untouched arcs of the oriented `N`-port cycle:
each midpoint `(i, 2)` joins `(i, 1)` (outgoing half of port `i`) to
`(i + 1, 0)` (incoming half of port `i + 1`). -/
def arcAdj {N : ℕ} [NeZero N] (a b : HalfEdge N) : Prop :=
  (a.2 = 1 ∧ b = (a.1, 2)) ∨
  (a.2 = 2 ∧ b = (a.1, 1)) ∨
  (a.2 = 2 ∧ b = (a.1 + 1, 0)) ∨
  (a.2 = 0 ∧ b = (a.1 - 1, 2))

/-- Half-edge adjacency across port reconnections for a matching `M`
with port signs `σ : Fin N → Bool` (`true` = `+1`, `false` = `-1`):
acts strictly between port half-edges (`a.2, b.2 ∈ {0, 1}`), disjoint from
arc midpoints (`2`):
- unmatched port `i`: joins `(i, 0)` with `(i, 1)`;
- matched pair `{x, y} ∈ M` with `σ x = σ y`: joins `(x, 0) ↔ (y, 0)`
  and `(x, 1) ↔ (y, 1)`;
- matched pair `{x, y} ∈ M` with `σ x ≠ σ y`: joins `(x, 0) ↔ (y, 1)`
  and `(x, 1) ↔ (y, 0)`. -/
def portAdj {N : ℕ} (σ : Fin N → Bool) (M : Finset (Sym2 (Fin N)))
    (a b : HalfEdge N) : Prop :=
  (a.2 ≠ 2 ∧ b.2 ≠ 2) ∧
  ((a.1 = b.1 ∧ a.2 ≠ b.2 ∧ ∀ e ∈ M, a.1 ∉ e) ∨
   (s(a.1, b.1) ∈ M ∧ a.1 ≠ b.1 ∧
     ((σ a.1 = σ b.1 ∧ a.2 = b.2) ∨ (σ a.1 ≠ σ b.1 ∧ a.2 ≠ b.2))))

/-- The concrete `2`-regular graph on `Fin N × Fin 3` produced by switching
port matching `M` with port signs `σ` on an oriented `N`-port Hamilton cycle.
Defined purely by half-edge reconnections (independent of the binary crossing matrix). -/
def switchedGraph {N : ℕ} [NeZero N] (σ : Fin N → Bool)
    (M : Finset (Sym2 (Fin N))) : SimpleGraph (HalfEdge N) where
  Adj a b := a ≠ b ∧ (arcAdj a b ∨ portAdj σ M a b)
  symm := ⟨fun a b ⟨hne, h⟩ => by
    refine ⟨hne.symm, ?_⟩
    rcases h with ha | ⟨⟨ha2, hb2⟩, hp⟩
    · left
      rcases ha with ⟨h1, rfl⟩ | ⟨h1, rfl⟩ | ⟨h1, rfl⟩ | ⟨h1, rfl⟩
      · right; left; exact ⟨rfl, Prod.ext rfl h1⟩
      · left; exact ⟨rfl, Prod.ext rfl h1⟩
      · right; right; right; exact ⟨rfl, Prod.ext (by simp) h1⟩
      · right; right; left; exact ⟨rfl, Prod.ext (by simp) h1⟩
    · right
      refine ⟨⟨hb2, ha2⟩, ?_⟩
      rcases hp with ⟨h1, h2, h3⟩ | ⟨hmem, h1, h2⟩
      · left
        exact ⟨h1.symm, h2.symm, fun e he => h1 ▸ h3 e he⟩
      · right
        refine ⟨by simpa [Sym2.eq_swap] using hmem, h1.symm, ?_⟩
        rcases h2 with ⟨hs, hb⟩ | ⟨hs, hb⟩
        · exact Or.inl ⟨hs.symm, hb.symm⟩
        · exact Or.inr ⟨hs.symm, hb.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- Two unordered pairs `e, f` on `Fin N` strictly interlace (cross) in cyclic
order along `0, 1, ..., N - 1`. -/
def pairInterlace {N : ℕ} (e f : Sym2 (Fin N)) : Prop :=
  ∃ a b c d : Fin N,
    e = s(a, b) ∧ f = s(c, d) ∧ a < b ∧ c < d ∧
    ((a < c ∧ c < b ∧ b < d) ∨ (c < a ∧ a < d ∧ d < b))

/-- Both endpoints of a non-diagonal pair `e` carry the same port sign under `σ`. -/
def samePortSign {N : ℕ} (σ : Fin N → Bool) (e : Sym2 (Fin N)) : Prop :=
  ∃ x y : Fin N, e = s(x, y) ∧ x ≠ y ∧ σ x = σ y

/-- The symmetric binary signed-crossing matrix `A(M) ∈ F₂^{M × M}`:
- diagonal entry `(e, e)` is `1` iff the two endpoints of `e` have the same port sign;
- off-diagonal entry `(e, f)` (`e ≠ f`) is `1` iff `e` and `f` strictly interlace
  in the cyclic order `0, 1, ..., N - 1`. -/
noncomputable def signedCrossingMatrix {N : ℕ} (σ : Fin N → Bool)
    (M : Finset (Sym2 (Fin N))) :
    Matrix {e // e ∈ M} {e // e ∈ M} (ZMod 2) := by
  classical
  exact fun e f =>
    if e = f then
      if samePortSign σ e.1 then 1 else 0
    else
      if pairInterlace e.1 f.1 then 1 else 0

/-- The `F₂`-nullity `dim_{F₂}(ker A)` of a square matrix `A` over `ZMod 2`. -/
noncomputable def f2Nullity {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι (ZMod 2)) : ℕ :=
  Module.finrank (ZMod 2) (LinearMap.ker (Matrix.mulVecLin A))

/-- Working column subset `W = {4, ..., n - 1} ⊆ Fin n` (excluding `{0, 1, 2, 3}`). -/
def workingCols (n : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun x : Fin n => 4 ≤ x.1

/-- Canonical injection from `Fin (n - 4)` to the working columns `W = {4, ..., n - 1}`
in monotone order `4, 5, ..., n - 1`. -/
def workingColEquiv (n : ℕ) : Fin (n - 4) → Fin n :=
  fun i => ⟨i.1 + 4, by omega⟩

/-- Alternating port sign on working columns `W = {4, ..., n - 1}`: depends on
the parity of column index `x`. -/
def altPortSign (n : ℕ) : Fin (n - 4) → Bool :=
  fun i => decide (Even (i.1 + 4))

/-- Lift a matching on `Fin (n - 4)` to a matching on `Fin n` supported on `W`. -/
def liftWorkingMatching {n : ℕ} (M : Finset (Sym2 (Fin (n - 4)))) :
    Finset (Sym2 (Fin n)) :=
  M.image (Sym2.map (workingColEquiv n))

/-- A matching `M` on `Fin n` is `(k_j)`-rainbow for a family of Hamilton cycles
`H_cycles : Fin s → SimpleGraph (Fin n)` on color set `C_colors` inside `W`. -/
def IsRainbowMatching {n s : ℕ} (H_cycles : Fin s → SimpleGraph (Fin n))
    (C_colors : Finset (Fin s)) (k : Fin s → ℕ) (W : Finset (Fin n))
    (M : Finset (Sym2 (Fin n))) : Prop :=
  IsMatching M ∧
  (∀ e ∈ M, ∀ v ∈ e, v ∈ W) ∧
  (∀ e ∈ M, ∃ j ∈ C_colors, e ∈ (H_cycles j).edgeSet) ∧
  (∀ j ∈ C_colors,
    ∃ S : Finset (Sym2 (Fin n)),
      (∀ e, e ∈ S ↔ e ∈ M ∧ e ∈ (H_cycles j).edgeSet) ∧ S.card = k j)

/-- Two `2`-element subsets `S₁, S₂` of edges of a Hamilton cycle `C` on `Fin n`
cyclically alternate along `C` if each of the two edge-arcs of `C` between the
two edges of `S₁` contains one edge of `S₂` (possibly sharing an endpoint). -/
def CyclicallyAlternatesOnCycle {n : ℕ} [NeZero n] (C : SimpleGraph (Fin n))
    (S₁ S₂ : Finset (Sym2 (Fin n))) : Prop :=
  ∃ (φ : SimpleGraph.cycleGraph n ≃g C) (i₁ j₁ i₂ j₂ : Fin n),
    i₁ < j₁ ∧ i₂ < j₂ ∧
    ((i₁ < i₂ ∧ i₂ < j₁ ∧ j₁ < j₂) ∨ (i₂ < i₁ ∧ i₁ < j₂ ∧ j₂ < j₁)) ∧
    S₁ = {s(φ i₁, φ (i₁ + 1)), s(φ j₁, φ (j₁ + 1))} ∧
    S₂ = {s(φ i₂, φ (i₂ + 1)), s(φ j₂, φ (j₂ + 1))}

/-- Simple graph on `V` whose edge set is a finite set `E` of non-diagonal pairs. -/
def graphOfEdges {V : Type*} [DecidableEq V] (E : Finset (Sym2 V)) : SimpleGraph V where
  Adj u v := u ≠ v ∧ s(u, v) ∈ E
  symm := ⟨fun _ _ h => ⟨h.1.symm, by simpa [Sym2.eq_swap] using h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- `M₁ ∪ M₂` is an even-path forest: `M₁` and `M₂` are edge-disjoint matchings
whose union graph is acyclic and every connected component has an odd number of
vertices (hence an even number of edges, forming an even-length alternating path
or an isolated vertex). -/
def IsEvenPathForest {V : Type*} [Fintype V] [DecidableEq V]
    (M₁ M₂ : Finset (Sym2 V)) : Prop := by
  classical
  exact Disjoint M₁ M₂ ∧ IsMatching M₁ ∧ IsMatching M₂ ∧
    (graphOfEdges (M₁ ∪ M₂)).IsAcyclic ∧
    ∀ c : (graphOfEdges (M₁ ∪ M₂)).ConnectedComponent,
      Odd (Finset.univ.filter fun v : V => (graphOfEdges (M₁ ∪ M₂)).connectedComponentMk v = c).card

/-- Port-geometry witness for Lemma 2.1 (`lem:base-wiring`): a Hamilton
decomposition of `C_m □ C_n` into two Hamilton cycles (`blue` and `red`)
whose ports on `W = {4, ..., n - 1}` follow monotone column order with
alternating traversal signs (up to a global cut orientation bit, which leaves
`signedCrossingMatrix` invariant), intact interior vertical red paths at every
intermediate layer `1 ≤ h ≤ m - 1`, and at least `(n - 5) / 2` horizontal
`H_1`-edges in layer `m - 1` for each color. -/
structure BaseWiringWitness (m n : ℕ) (hm : 3 ≤ m) (hn : 5 ≤ n) where
  blue : SimpleGraph (Fin m × Fin n)
  red : SimpleGraph (Fin m × Fin n)
  blue_isCycle : IsHamiltonCycleGraph blue
  red_isCycle : IsHamiltonCycleGraph red
  disjoint : Disjoint blue red
  sup_eq : blue ⊔ red = SimpleGraph.cycleGraph m □ SimpleGraph.cycleGraph n
  /-- Cut `(0, 1)` vertical edges on `W` belong to `blue`. -/
  blue_cut01 : ∀ x : Fin n, 4 ≤ x.1 →
    blue.Adj (⟨0, by omega⟩, x) (⟨1, by omega⟩, x)
  /-- Cut `(m - 1, 0)` vertical edges on `W` belong to `blue`. -/
  blue_cutm0 : ∀ x : Fin n, 4 ≤ x.1 →
    blue.Adj (⟨m - 1, by omega⟩, x) (⟨0, by omega⟩, x)
  /-- Interior vertical edges `(h, x) - (h + 1, x)` (`1 ≤ h ≤ m - 2`) on `W` belong to `red`. -/
  red_interior : ∀ (h : Fin m) (x : Fin n) (_ : 1 ≤ h.1) (hh : h.1 + 1 < m), 4 ≤ x.1 →
    red.Adj (h, x) (⟨h.1 + 1, hh⟩, x)
  /-- Global orientation bits for cut `(0, 1)`, cut `(m - 1, 0)`, and the red interior strip
      (flipping all signs on a cut preserves `samePortSign` and `signedCrossingMatrix`). -/
  b_blue01 : Bool
  b_bluem0 : Bool
  b_red : Bool
  /-- Oriented Hamilton cycle parameterization of `blue` realizing cut `(0, 1)` `W`-ports
      in monotone column order with alternating directions. -/
  blue_orient : SimpleGraph.cycleGraph (m * n) ≃g blue
  blue_cut01_order : ∃ pos : Fin (n - 4) → Fin (m * n),
    StrictMono pos ∧
    ∀ i : Fin (n - 4),
      let x : Fin n := workingColEquiv n i
      if xor b_blue01 (altPortSign n i) then
        blue_orient (pos i) = (⟨0, by omega⟩, x) ∧
        blue_orient ⟨((pos i).1 + 1) % (m * n), Nat.mod_lt _ (Nat.mul_pos (by omega) (by omega))⟩ = (⟨1, by omega⟩, x)
      else
        blue_orient (pos i) = (⟨1, by omega⟩, x) ∧
        blue_orient ⟨((pos i).1 + 1) % (m * n), Nat.mod_lt _ (Nat.mul_pos (by omega) (by omega))⟩ = (⟨0, by omega⟩, x)
  /-- Oriented Hamilton cycle parameterization of `blue` realizing cut `(m - 1, 0)` `W`-ports
      in monotone column order with alternating directions. -/
  blue_cutm0_order : ∃ pos : Fin (n - 4) → Fin (m * n),
    StrictMono pos ∧
    ∀ i : Fin (n - 4),
      let x : Fin n := workingColEquiv n i
      let top : Fin m := ⟨m - 1, by omega⟩
      if xor b_bluem0 (altPortSign n i) then
        blue_orient (pos i) = (top, x) ∧
        blue_orient ⟨((pos i).1 + 1) % (m * n), Nat.mod_lt _ (Nat.mul_pos (by omega) (by omega))⟩ = (⟨0, by omega⟩, x)
      else
        blue_orient (pos i) = (⟨0, by omega⟩, x) ∧
        blue_orient ⟨((pos i).1 + 1) % (m * n), Nat.mod_lt _ (Nat.mul_pos (by omega) (by omega))⟩ = (top, x)
  /-- Oriented Hamilton cycle parameterization of `red` traversing the entire intact
      vertical path `(1, x) - (2, x) - ... - (m - 1, x)` for every `x ∈ W` in monotone
      column order with alternating directions (certifying every intermediate layer `0 ≤ k ≤ m - 2`). -/
  red_orient : SimpleGraph.cycleGraph (m * n) ≃g red
  red_W_order : ∃ pos : Fin (n - 4) → Fin (m * n),
    StrictMono pos ∧
    ∀ (i : Fin (n - 4)) (k : ℕ) (hk : k ≤ m - 2),
      let x : Fin n := workingColEquiv n i
      let idx : Fin (m * n) :=
        ⟨((pos i).1 + k) % (m * n), Nat.mod_lt _ (Nat.mul_pos (by omega) (by omega))⟩
      if xor b_red (altPortSign n i) then
        red_orient idx = (⟨1 + k, by omega⟩, x)
      else
        red_orient idx = (⟨m - 1 - k, by omega⟩, x)
  /-- At least `(n - 5) / 2` consecutive working-column pairs are joined by surviving
      blue horizontal `H_1`-edges in layer `m - 1`. -/
  blue_top_horiz :
    let top : Fin m := ⟨m - 1, by omega⟩
    ∃ S : Finset (Fin n),
      (∀ x ∈ S, 4 ≤ x.1 ∧ ∃ hx : x.1 + 1 < n, blue.Adj (top, x) (top, ⟨x.1 + 1, hx⟩)) ∧
      (n - 5) / 2 ≤ S.card
  /-- At least `(n - 5) / 2` consecutive working-column pairs are joined by surviving
      red horizontal `H_1`-edges in layer `m - 1`. -/
  red_top_horiz :
    let top : Fin m := ⟨m - 1, by omega⟩
    ∃ S : Finset (Fin n),
      (∀ x ∈ S, 4 ≤ x.1 ∧ ∃ hx : x.1 + 1 < n, red.Adj (top, x) (top, ⟨x.1 + 1, hx⟩)) ∧
      (n - 5) / 2 ≤ S.card

end Bermond
