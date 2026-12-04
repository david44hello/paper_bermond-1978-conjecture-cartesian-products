-- Copyright (C) Dave Goel 2026--now.
-- SPDX-License-Identifier: Apache-2.0
module

public import Bermond.Defs.SignedSwitch
public import Bermond.Defs.NearComplete

/-!
# Definitions for Sections 3 and 4 (Stage-1 Full-Rank Matchings & Absorber)

- `incidenceSum`: `E_I(S, F) = ∑_{z ∈ S} ∑_{j ∈ I} deg_{H_j}(z, F)`;
- `inducedEdgeCount`, `colorUnionDeg`, `IsPerimeterEdge`, `quadrupleTest`;
- `Stage1Setup`: unified input parameters for Theorem 3.1 (`thm:stage1`) and
  Lemma 3.3 (`lem:greedy`);
- `Tripartite3Graph`: simple `3`-uniform tripartite hypergraph on `A × C' × B`
  and acyclic union predicate for Lemma 4.1 (`lem:port-flow`) and Lemma 4.2
  (`lem:absorber`).
-/

@[expose] public section

namespace Bermond

/-- Degree of vertex `z` into vertex subset `F` in a simple graph `G`. -/
noncomputable def degInto {V : Type*} [Fintype V] (G : SimpleGraph V)
    (z : V) (F : Finset V) : ℕ := by
  classical
  exact (F.filter fun w => G.Adj z w).card

/-- Incidence sum `E_I(S, F) := ∑_{z ∈ S} ∑_{j ∈ I} deg_{H_j}(z, F)`. -/
noncomputable def incidenceSum {n s : ℕ} (H_cycles : Fin s → SimpleGraph (Fin n))
    (I : Finset (Fin s)) (S F : Finset (Fin n)) : ℕ :=
  ∑ z ∈ S, ∑ j ∈ I, degInto (H_cycles j) z F

/-- Degree of vertex `z` into `F` across the union `G_C = ⨁_{j ∈ C} H_j`. -/
noncomputable def colorUnionDeg {n s : ℕ} (H_cycles : Fin s → SimpleGraph (Fin n))
    (C_colors : Finset (Fin s)) (z : Fin n) (F : Finset (Fin n)) : ℕ :=
  ∑ j ∈ C_colors, degInto (H_cycles j) z F

/-- Number of edges of `G` with both endpoints in `F`. -/
noncomputable def inducedEdgeCount {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (F : Finset V) : ℕ := by
  classical
  exact (Finset.univ.filter fun e : Sym2 V => e ∈ G.edgeSet ∧ ∀ v ∈ e, v ∈ F).card

/-- Whether an unordered pair `e` is a perimeter (adjacent) edge along a cyclic
order `C_order : Fin N → Fin n` on `W` (`N ≥ 3`). -/
def IsPerimeterEdge {n N : ℕ} [NeZero N] (C_order : Fin N → Fin n)
    (e : Sym2 (Fin n)) : Prop :=
  ∃ i : Fin N, e = s(C_order i, C_order (i + 1))

/-- The `4`-site protected quadruple `{u⁻, u, u⁺, v}` associated to an oriented
non-perimeter edge `u → v` on a cyclic order `C_order` of length `N`. -/
def quadrupleTest {n N : ℕ} [NeZero N] (C_order : Fin N → Fin n)
    (i : Fin N) (v : Fin n) : Finset (Fin n) :=
  {C_order (i - 1), C_order i, C_order (i + 1), v}

/-- Edge-count of `F_forb` restricted to one cycle `H_j`. -/
noncomputable def forbCountInColor {n : ℕ} (H_j : SimpleGraph (Fin n))
    (F_forb : Finset (Sym2 (Fin n))) : ℕ := by
  classical
  exact (F_forb.filter fun e => e ∈ H_j.edgeSet).card

/-- Maximum vertex degree of an edge set `F_forb`. -/
def maxDegOfEdges {V : Type*} [DecidableEq V] (F_forb : Finset (Sym2 V))
    (d : ℕ) : Prop :=
  ∀ v : V, (F_forb.filter fun e => v ∈ e).card ≤ d

/-- Whether a subset `I₂ ⊆ E(H₂)` is a contiguous arc of `H₂` missing at most
`C_forb` edges of `H₂`. -/
def IsLargeArcOfCycle {n : ℕ} [NeZero n] (H₂ : SimpleGraph (Fin n))
    (I₂ : Finset (Sym2 (Fin n))) (C_forb : ℕ) : Prop :=
  ∃ (φ : SimpleGraph.cycleGraph n ≃g H₂) (start len : ℕ),
    n ≤ len + C_forb ∧ len ≤ n ∧
    ∀ e : Sym2 (Fin n), e ∈ I₂ ↔
      ∃ t : ℕ, t < len ∧
        let idx : Fin n := ⟨(start + t) % n, Nat.mod_lt _ (NeZero.pos n)⟩
        e = s(φ idx, φ (idx + 1))

/-- Unified Section 3.1 input setup for Theorem 3.1 (`thm:stage1`) and
Lemma 3.3 (`lem:greedy`), parameterized by constants `(c₁, f_min, κ, C_forb)`. -/
structure Stage1Setup (n s : ℕ) [NeZero n] (c₁ f_min κ : ℝ) (C_forb : ℕ) where
  H : SimpleGraph (Fin n)
  decomp : HamiltonDecomp H s
  hs : 2 ≤ s
  hn_lo : 2 * s + 1 ≤ n
  hn_hi : n ≤ 6 * s
  hW_pos : 5 ≤ n
  C_init : Fin (n - 4) ≃ {x : Fin n // 4 ≤ x.1}
  σ : Fin (n - 4) → Bool
  C_colors : Finset (Fin s)
  h0_not_mem : ⟨0, by omega⟩ ∉ C_colors
  k : Fin s → ℕ
  hk_range : ∀ j ∈ C_colors, k j = 1 ∨ k j = 2
  hk_at_most_one_two : ∀ j₁ ∈ C_colors, ∀ j₂ ∈ C_colors, k j₁ = 2 → k j₂ = 2 → j₁ = j₂
  hq_even : Even (∑ j ∈ C_colors, k j)
  hq_floor : c₁ * (n : ℝ) ≤ ((∑ j ∈ C_colors, k j : ℕ) : ℝ)
  hfree_floor : f_min * (n : ℝ) ≤ (n : ℝ) - 2 * ((∑ j ∈ C_colors, k j : ℕ) : ℝ)
  F_forb : Finset (Sym2 (Fin n))
  hforb_color : ∀ j ∈ C_colors, forbCountInColor (decomp.cycles j) F_forb ≤ C_forb
  hforb_deg : maxDegOfEdges F_forb C_forb
  hnonperim : ∀ j ∈ C_colors,
    ∃ E_np : Finset (Sym2 (Fin n)),
      (∀ e ∈ E_np, e ∈ (decomp.cycles j).edgeSet ∧ e ∉ F_forb ∧
        (∀ v ∈ e, 4 ≤ v.1) ∧
        ¬ @IsPerimeterEdge n (n - 4) ⟨by omega⟩ (fun i => (C_init i).1) e) ∧
      κ * (n : ℝ) ≤ (E_np.card : ℝ)
  M₀ : Finset (Sym2 (Fin (n - 4)))
  hM₀_match : IsMatching M₀
  hM₀_det : (signedCrossingMatrix σ M₀).det = 1
  hM₀_eligible : ∀ e ∈ M₀,
    let e' := Sym2.map (fun i => (C_init i).1) e
    e' ∉ F_forb ∧ ∃ j ∈ C_colors, e' ∈ (decomp.cycles j).edgeSet
  hM₀_quotas : ∀ j ∈ C_colors,
    ∃ S : Finset (Sym2 (Fin (n - 4))),
      (∀ e, e ∈ S ↔ e ∈ M₀ ∧ Sym2.map (fun i => (C_init i).1) e ∈ (decomp.cycles j).edgeSet) ∧
      S.card ≤ k j
  I₂ : Finset (Sym2 (Fin n))
  hM₀_cases :
    (∀ j ∈ C_colors, k j = 1) ∧ M₀ = ∅ ∨
    (∃ j₂ ∈ C_colors, k j₂ = 2 ∧
      ((M₀.card = 4 ∧
          ∃ S : Finset (Sym2 (Fin (n - 4))),
            (∀ e, e ∈ S ↔ e ∈ M₀ ∧ Sym2.map (fun i => (C_init i).1) e ∈ (decomp.cycles j₂).edgeSet) ∧
            S.card = 2) ∨
       (M₀.card = 2 ∧
          (∃ S : Finset (Sym2 (Fin (n - 4))),
            (∀ e, e ∈ S ↔ e ∈ M₀ ∧ Sym2.map (fun i => (C_init i).1) e ∈ (decomp.cycles j₂).edgeSet) ∧
            S.card = 1) ∧
          IsLargeArcOfCycle (decomp.cycles j₂) I₂ C_forb)))

/-- Eligible edges in `Fin (n - 4)` that can be added to a partial matching `M`
in the random greedy process of Lemma 3.3 (`lem:greedy`): non-forbidden,
disjoint from `V(M)`, belonging to a participating color `j ∈ C_colors` whose
quota `k j` is not yet full (and inside `I₂` if `j` is the doubled color with `|M₀| = 2`). -/
noncomputable def eligibleNextEdges {n s : ℕ} [NeZero n] {c₁ f_min κ : ℝ} {C_forb : ℕ}
    (st : Stage1Setup n s c₁ f_min κ C_forb)
    (M : Finset (Sym2 (Fin (n - 4)))) : Finset (Sym2 (Fin (n - 4))) := by
  classical
  let toW : Sym2 (Fin (n - 4)) → Sym2 (Fin n) := Sym2.map fun i => (st.C_init i).1
  let usedInColor (j : Fin s) : ℕ :=
    (M.filter fun e => toW e ∈ (st.decomp.cycles j).edgeSet).card
  exact Finset.univ.filter fun e : Sym2 (Fin (n - 4)) =>
    ¬ e.IsDiag ∧
    (∀ v ∈ e, v ∉ matchingVerts M) ∧
    toW e ∉ st.F_forb ∧
    ∃ j ∈ st.C_colors,
      toW e ∈ (st.decomp.cycles j).edgeSet ∧
      usedInColor j < st.k j ∧
      (st.k j = 2 → st.M₀.card = 2 → toW e ∈ st.I₂)

/-- Exact probability that the uniform random greedy process (Lemma 3.3) starting
from `M` executes `steps` uniformly random eligible insertions and satisfies `E`. -/
noncomputable def greedyEventProb {n s : ℕ} [NeZero n] {c₁ f_min κ : ℝ} {C_forb : ℕ}
    (st : Stage1Setup n s c₁ f_min κ C_forb)
    (E : Finset (Sym2 (Fin (n - 4))) → Prop) :
    ℕ → Finset (Sym2 (Fin (n - 4))) → ℝ
  | 0, M => by classical exact if E M then 1 else 0
  | steps + 1, M =>
    let avail := eligibleNextEdges st M
    if avail.card = 0 then 0
    else (∑ e ∈ avail, greedyEventProb st E steps (insert e M)) / (avail.card : ℝ)

/-- Target matching size `q = ∑_{j ∈ C_colors} k j` of a `Stage1Setup`. -/
def Stage1Setup.targetSize {n s : ℕ} [NeZero n] {c₁ f_min κ : ℝ} {C_forb : ℕ}
    (st : Stage1Setup n s c₁ f_min κ C_forb) : ℕ :=
  ∑ j ∈ st.C_colors, st.k j

/-- Left (`A`) endpoint of pair `i` under a port-split coin assignment `σ_split`. -/
def splitA {k' : ℕ} {V : Type*} (pairs : Fin k' → V × V) (σ_split : Fin k' → Bool)
    (i : Fin k') : V :=
  if σ_split i then (pairs i).1 else (pairs i).2

/-- Right (`B_od`) mate endpoint of pair `i` under a port-split coin assignment `σ_split`. -/
def splitB {k' : ℕ} {V : Type*} (pairs : Fin k' → V × V) (σ_split : Fin k' → Bool)
    (i : Fin k') : V :=
  if σ_split i then (pairs i).2 else (pairs i).1

/-- Switched free-circle witness for an invertible matching `U` on `Fin M_len`:
a cyclic order `C_U : Fin N ↪ Fin M_len` of the free ports `F(U) = univ \ V(U)`
and induced port signs `σ_U : Fin N → Bool` induced by walking the single
connected cycle of `switchedGraph σ U` in cyclic order (each step from `(C_U i, out)`
to `(C_U (i + 1), in)` passes only through matched ports in `V(U)`). -/
structure SwitchedFreeCircle {M_len : ℕ} [NeZero M_len]
    (σ : Fin M_len → Bool) (U : Finset (Sym2 (Fin M_len))) (N : ℕ) [NeZero N] where
  order : Fin N ↪ Fin M_len
  sign : Fin N → Bool
  range_eq_free : ∀ x : Fin M_len, (∃ i : Fin N, order i = x) ↔ x ∉ matchingVerts U
  /-- For every consecutive pair `(i, i + 1)` on the free circle, there is a path in
      `switchedGraph σ U` from the exit half-edge `(order i, if sign i then 1 else 0)`
      to the entry half-edge `(order (i + 1), if sign (i + 1) then 0 else 1)` whose
      internal vertices lie strictly outside free ports `{order j} × {0, 1}`. -/
  step_path : ∀ i : Fin N,
    let exitPort : HalfEdge M_len := (order i, if sign i then 1 else 0)
    let entryPort : HalfEdge M_len := (order (i + 1), if sign (i + 1) then 0 else 1)
    ∃ p : (switchedGraph σ U).Walk exitPort entryPort,
      p.IsPath ∧ 1 ≤ p.length ∧
      ∀ v ∈ p.support.tail.dropLast, v.2 = 2 ∨ v.1 ∈ matchingVerts U

/-- Induced port sign of free port `i` on the switched circle `C_U`:
equals `σ (order i)` when traversed forward and `!(σ (order i))` when reversed. -/
def SwitchedFreeCircle.portSign {M_len N : ℕ} [NeZero M_len] [NeZero N]
    {σ : Fin M_len → Bool} {U : Finset (Sym2 (Fin M_len))}
    (circ : SwitchedFreeCircle σ U N) (i : Fin N) : Bool :=
  circ.sign i == σ (circ.order i)

/-- A `3`-uniform tripartite hypergraph on `A ⊔ C' ⊔ B`, stored directly as its
finite set of triples `(a, c, b)`. -/
structure Tripartite3Graph (A C' B : Type*) [DecidableEq A] [DecidableEq C'] [DecidableEq B] where
  edges : Finset (A × C' × B)

namespace Tripartite3Graph

variable {A C' B : Type*} [DecidableEq A] [DecidableEq C'] [DecidableEq B]

def degA (H : Tripartite3Graph A C' B) (a : A) : ℕ :=
  (H.edges.filter fun t => t.1 = a).card

def degC (H : Tripartite3Graph A C' B) (c : C') : ℕ :=
  (H.edges.filter fun t => t.2.1 = c).card

def degB (H : Tripartite3Graph A C' B) (b : B) : ℕ :=
  (H.edges.filter fun t => t.2.2 = b).card

/-- Maximum pair codegree `Δ₂(H) ≤ d`: every pair `(a, c)`, `(a, b)`, or `(c, b)`
lies in at most `d` triples. -/
def CodegLe (H : Tripartite3Graph A C' B) (d : ℕ) : Prop :=
  (∀ a c, (H.edges.filter fun t => t.1 = a ∧ t.2.1 = c).card ≤ d) ∧
  (∀ a b, (H.edges.filter fun t => t.1 = a ∧ t.2.2 = b).card ≤ d) ∧
  (∀ c b, (H.edges.filter fun t => t.2.1 = c ∧ t.2.2 = b).card ≤ d)

/-- A rainbow matching in a tripartite `3`-graph: pairwise vertex-disjoint
triples in all three parts `A`, `C'`, `B`. -/
def IsRainbowMatching (H : Tripartite3Graph A C' B) (M : Finset (A × C' × B)) : Prop :=
  M ⊆ H.edges ∧
  (∀ t₁ ∈ M, ∀ t₂ ∈ M, t₁ ≠ t₂ → t₁.1 ≠ t₂.1 ∧ t₁.2.1 ≠ t₂.2.1 ∧ t₁.2.2 ≠ t₂.2.2)

/-- Directed union `M'_A ∪ M'_od` on `A ⊕ B`, where each `a ∈ A` has mate
`mate a ∈ B` oriented `mate a → a` and each `(a, c, b) ∈ M'_A` is oriented `a → b`. -/
def directedUnionGraph (mate : A → B) (M : Finset (A × C' × B)) : Digraph (A ⊕ B) where
  Adj u v :=
    match u, v with
    | Sum.inr b, Sum.inl a => mate a = b
    | Sum.inl a, Sum.inr b => ∃ c : C', (a, c, b) ∈ M
    | _, _ => False
  loopless v := by cases v <;> simp

/-- `M'_A ∪ M'_od` is acyclic (contains no directed cycle). -/
def IsAcyclicUnion (mate : A → B) (M : Finset (A × C' × B)) : Prop :=
  ∀ v : A ⊕ B, ¬ Relation.TransGen (directedUnionGraph mate M).Adj v v

end Tripartite3Graph

end Bermond
