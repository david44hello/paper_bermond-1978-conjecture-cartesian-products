-- Copyright (C) Dave Goel 2026--now.
-- SPDX-License-Identifier: Apache-2.0
module

public import Bermond.Proofs.Sec4AbsStep12
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Section 4: Lemma 4.2 Steps 2 and 4 (3-Copy Latin Regularization & Pure Depth-1 Acyclic Absorption)

- **Step 2 (`regularize_3graph_latin`):** Exact `D`-regularization of `H₁` into a
  `3`-uniform hypergraph `H_tilde` on `(Fin 3 × V₁) ⊕ (GadgetIdx × Fin 2 × Fin 3 × Fin D)`
  with `Δ₂(H_tilde) ≤ 2`, exact degree `D` everywhere, Copy-`0` embedding of `H₁`, and
  exact dummy edge count `D - H₁.degA a` at every `a ∈ A⁽⁰⁾`.
- **Step 4 (`acyclic_absorption_step4`):** Pure depth-`1` deterministic acyclic
  absorption turning any acyclic rainbow matching `M₁ ⊆ H₁` of size `k - q_rem`
  into a full size-`k` acyclic rainbow matching `M'_A` of `Hstar`.
-/

@[expose] public section

namespace Bermond

/-! ## Step 2: Exact `D`-Regularization via 3-Copy Latin-Square Gadget -/

section Step2Regularization

set_option maxHeartbeats 600000 in
/-- **Step 2 of Lemma 4.2:** Given `H₁ ⊆ A × C × B₁` with `CodegLe 2` and all degrees
`≤ D` (`2 ≤ D`), build an **exact `D`-regular** `3`-uniform hypergraph `H_tilde` on a
finite vertex type `V_tilde` with `Δ₂(H_tilde) ≤ 2`, an injection `embA, embC, embB` of
Copy `0` of `(A, C, B₁)` into `V_tilde` carrying `H₁.edges` into `H_tilde.edges`, and
exact dummy edge count `D - H₁.degA a` at every `a : Fin k`. -/
theorem regularize_3graph_latin {k : ℕ} {B : Type} [Fintype B] [DecidableEq B]
    (B₁ : Finset B) (H₁ : Tripartite3Graph (Fin k) (Fin k) B) (D : ℕ)
    (hD2 : 2 ≤ D)
    (hB₁ : ∀ t ∈ H₁.edges, t.2.2 ∈ B₁)
    (hdegA : ∀ a : Fin k, H₁.degA a ≤ D)
    (hdegC : ∀ c : Fin k, H₁.degC c ≤ D)
    (hdegB : ∀ b ∈ B₁, H₁.degB b ≤ D)
    (hcodeg : H₁.CodegLe 2) :
    ∃ (V_tilde : Type) (_ : Fintype V_tilde) (_ : DecidableEq V_tilde)
      (H_tilde : Uniform3Graph V_tilde)
      (embA : Fin k ↪ V_tilde) (embC : Fin k ↪ V_tilde) (embB : {b : B // b ∈ B₁} ↪ V_tilde),
      -- (1) Exact `D`-regularity and `Δ₂ ≤ 2`:
      (∀ v : V_tilde, H_tilde.deg v = D) ∧
      H_tilde.CodegLe 2 ∧
      -- (2) Vertex count bound `|V_tilde| ≤ (3 + 6 * D^2) * (2 * k + B₁.card)`:
      Fintype.card V_tilde ≤ (3 + 6 * D ^ 2) * (2 * k + B₁.card) ∧
      -- (3) Disjoint ranges of `embA, embC, embB`:
      (∀ a c, embA a ≠ embC c) ∧
      (∀ a b, embA a ≠ embB b) ∧
      (∀ c b, embC c ≠ embB b) ∧
      -- (4) Exact Copy-`0` embedding of `H₁.edges`:
      (∀ (a c : Fin k) (b : {b : B // b ∈ B₁}),
        ({embA a, embC c, embB b} : Finset V_tilde) ∈ H_tilde.edges ↔ (a, c, b.1) ∈ H₁.edges) ∧
      -- (5) Every `a : Fin k` has at most `D - H₁.degA a` non-Copy-`0` edges in `H_tilde`:
      (∀ a : Fin k,
        (H_tilde.edges.filter fun e => embA a ∈ e ∧
          ¬ ∃ (c : Fin k) (b : {b : B // b ∈ B₁}), e = {embA a, embC c, embB b}).card =
          D - H₁.degA a) := by
  classical
  have : NeZero D := ⟨by omega⟩
  -- Base vertex type `V₁ = A ⊕ C ⊕ B₁`:
  let V₁ := Fin k ⊕ Fin k ⊕ {b : B // b ∈ B₁}
  let deg₁ : V₁ → ℕ := fun v =>
    match v with
    | Sum.inl a => H₁.degA a
    | Sum.inr (Sum.inl c) => H₁.degC c
    | Sum.inr (Sum.inr b) => H₁.degB b.1
  have hdeg₁_le : ∀ v : V₁, deg₁ v ≤ D := by
    rintro (a | c | b)
    · exact hdegA a
    · exact hdegC c
    · exact hdegB b.1 b.2
  let defic (v : V₁) : ℕ := D - deg₁ v
  let GadgetIdx := (v : V₁) × Fin (defic v)
  let V_tilde := (Fin 3 × V₁) ⊕ (GadgetIdx × Fin 2 × Fin 3 × Fin D)
  -- Three families of `3`-element edges in `V_tilde`:
  -- (I) Three copies `r : Fin 3` of `H₁`:
  let edgeOfTriple (r : Fin 3) (t : Fin k × Fin k × B) (ht : t.2.2 ∈ B₁) : Finset V_tilde :=
    {Sum.inl (r, Sum.inl t.1), Sum.inl (r, Sum.inr (Sum.inl t.2.1)), Sum.inl (r, Sum.inr (Sum.inr ⟨t.2.2, ht⟩))}
  let E_copies : Finset (Finset V_tilde) :=
    (Finset.univ : Finset (Fin 3)).biUnion fun r =>
      H₁.edges.attach.image fun t => edgeOfTriple r t.1 (hB₁ t.1 t.2)
  -- (II) Punctured Latin-square edges for each gadget `g`, copy `cp : Fin 2`, `(x, y) ≠ (0, 0)`:
  let latinEdge (g : GadgetIdx) (cp : Fin 2) (x y : Fin D) : Finset V_tilde :=
    {Sum.inr (g, cp, 0, x), Sum.inr (g, cp, 1, y), Sum.inr (g, cp, 2, x + y)}
  let nonZeroPairs : Finset (Fin D × Fin D) := Finset.univ.filter fun p => p ≠ (0, 0)
  let E_latin : Finset (Finset V_tilde) :=
    (Finset.univ : Finset (GadgetIdx × Fin 2)).biUnion fun q =>
      nonZeroPairs.image fun p => latinEdge q.1 q.2 p.1 p.2
  -- (III) Bridge edges attaching gadget `g = ⟨v, idx⟩` to `(r, v)` for `r : Fin 3`:
  let bridgeEdge (g : GadgetIdx) (r : Fin 3) : Finset V_tilde :=
    {Sum.inl (r, g.1), Sum.inr (g, 0, r, 0), Sum.inr (g, 1, r, 0)}
  let E_bridge : Finset (Finset V_tilde) :=
    (Finset.univ : Finset (GadgetIdx × Fin 3)).image fun q => bridgeEdge q.1 q.2
  -- Verify `card = 3` for all three edge families:
  have hcard_copy : ∀ r t ht, (edgeOfTriple r t ht).card = 3 := by
    intro r t ht; dsimp only [edgeOfTriple]
    rw [Finset.card_insert_of_notMem, Finset.card_pair]
    · intro h; cases h
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      constructor <;> (intro h; cases h)
  have hcard_latin : ∀ g cp x y, (latinEdge g cp x y).card = 3 := by
    intro g cp x y; dsimp only [latinEdge]
    rw [Finset.card_insert_of_notMem, Finset.card_pair]
    · intro h; rcases Prod.mk.inj (Sum.inr.inj h) with ⟨_, h1⟩
      rcases Prod.mk.inj h1 with ⟨_, h2⟩
      exact absurd (Prod.mk.inj h2).1 (by decide)
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      constructor
      · intro h; rcases Prod.mk.inj (Sum.inr.inj h) with ⟨_, h1⟩
        rcases Prod.mk.inj h1 with ⟨_, h2⟩
        exact absurd (Prod.mk.inj h2).1 (by decide)
      · intro h; rcases Prod.mk.inj (Sum.inr.inj h) with ⟨_, h1⟩
        rcases Prod.mk.inj h1 with ⟨_, h2⟩
        exact absurd (Prod.mk.inj h2).1 (by decide)
  have hcard_bridge : ∀ g r, (bridgeEdge g r).card = 3 := by
    intro g r; dsimp only [bridgeEdge]
    rw [Finset.card_insert_of_notMem, Finset.card_pair]
    · intro h; rcases Prod.mk.inj (Sum.inr.inj h) with ⟨_, h1⟩
      exact absurd (Prod.mk.inj h1).1 (by decide)
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      constructor <;> (intro h; cases h)
  -- Pairwise disjointness of the three edge families (by number of `Sum.inl` elements: `3` vs `0` vs `1`!):
  have hinl_count : ∀ (e : Finset V_tilde),
      (e ∈ E_copies → (e.filter fun x => x.isLeft).card = 3) ∧
      (e ∈ E_latin → (e.filter fun x => x.isLeft).card = 0) ∧
      (e ∈ E_bridge → (e.filter fun x => x.isLeft).card = 1) := by
    intro e
    refine ⟨?_, ?_, ?_⟩
    · intro he
      rcases Finset.mem_biUnion.mp he with ⟨r, _, hre⟩
      rcases Finset.mem_image.mp hre with ⟨⟨t, ht⟩, _, rfl⟩
      have h1 : (edgeOfTriple r t (hB₁ t ht)).filter (fun x => x.isLeft) = edgeOfTriple r t (hB₁ t ht) := by
        rw [Finset.filter_eq_self]; intro x hx
        simp only [edgeOfTriple, Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl <;> rfl
      rw [h1]; exact hcard_copy r t _
    · intro he
      rcases Finset.mem_biUnion.mp he with ⟨⟨g, cp⟩, _, hqe⟩
      rcases Finset.mem_image.mp hqe with ⟨⟨x, y⟩, _, rfl⟩
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro v hv
      simp only [latinEdge, Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl <;> simp
    · intro he
      rcases Finset.mem_image.mp he with ⟨⟨g, r⟩, _, rfl⟩
      have h1 : (bridgeEdge g r).filter (fun x => x.isLeft) = {Sum.inl (r, g.1)} := by
        ext x; simp only [Finset.mem_filter, bridgeEdge, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨rfl | rfl | rfl, hl⟩
          · rfl
          · simp at hl
          · simp at hl
        · rintro rfl; exact ⟨Or.inl rfl, rfl⟩
      rw [h1, Finset.card_singleton]
  have hdisj_CL : Disjoint E_copies E_latin := by
    rw [Finset.disjoint_left]; intro e h1 h2
    have := (hinl_count e).1 h1; have := (hinl_count e).2.1 h2; omega
  have hdisj_CB : Disjoint E_copies E_bridge := by
    rw [Finset.disjoint_left]; intro e h1 h2
    have := (hinl_count e).1 h1; have := (hinl_count e).2.2 h2; omega
  have hdisj_LB : Disjoint E_latin E_bridge := by
    rw [Finset.disjoint_left]; intro e h1 h2
    have := (hinl_count e).2.1 h1; have := (hinl_count e).2.2 h2; omega
  let H_tilde : Uniform3Graph V_tilde := {
    edges := E_copies ∪ E_latin ∪ E_bridge
    card_three := by
      intro e he
      rcases Finset.mem_union.mp he with hCL | hB
      · rcases Finset.mem_union.mp hCL with hC | hL
        · rcases Finset.mem_biUnion.mp hC with ⟨r, _, hre⟩
          rcases Finset.mem_image.mp hre with ⟨⟨t, ht⟩, _, rfl⟩
          exact hcard_copy r t _
        · rcases Finset.mem_biUnion.mp hL with ⟨⟨g, cp⟩, _, hqe⟩
          rcases Finset.mem_image.mp hqe with ⟨⟨x, y⟩, _, rfl⟩
          exact hcard_latin g cp x y
      · rcases Finset.mem_image.mp hB with ⟨⟨g, r⟩, _, rfl⟩
        exact hcard_bridge g r
  }
  -- Injectivity helpers for the three edge constructors:
  have hedgeCopy_inj : ∀ r₁ r₂ t₁ ht₁ t₂ ht₂,
      edgeOfTriple r₁ t₁ ht₁ = edgeOfTriple r₂ t₂ ht₂ → r₁ = r₂ ∧ t₁ = t₂ := by
    intro r₁ r₂ ⟨a₁, c₁, b₁⟩ ht₁ ⟨a₂, c₂, b₂⟩ ht₂ heq
    have hmem1 : Sum.inl (r₁, Sum.inl a₁) ∈ edgeOfTriple r₂ (a₂, c₂, b₂) ht₂ := by
      rw [← heq]; exact Finset.mem_insert_self _ _
    have hmem2 : Sum.inl (r₁, Sum.inr (Sum.inl c₁)) ∈ edgeOfTriple r₂ (a₂, c₂, b₂) ht₂ := by
      rw [← heq]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
    have hmem3 : Sum.inl (r₁, Sum.inr (Sum.inr ⟨b₁, ht₁⟩)) ∈ edgeOfTriple r₂ (a₂, c₂, b₂) ht₂ := by
      rw [← heq]; exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    simp only [edgeOfTriple, Finset.mem_insert, Finset.mem_singleton, Sum.inl.injEq,
      Prod.mk.injEq, Sum.inr.injEq, Subtype.mk.injEq, reduceCtorEq, and_false, or_false, false_or] at hmem1 hmem2 hmem3
    exact ⟨hmem1.1, Prod.ext hmem1.2 (Prod.ext hmem2.2 hmem3.2)⟩
  have hlatin_inj : ∀ g₁ cp₁ x₁ y₁ g₂ cp₂ x₂ y₂,
      latinEdge g₁ cp₁ x₁ y₁ = latinEdge g₂ cp₂ x₂ y₂ → g₁ = g₂ ∧ cp₁ = cp₂ ∧ x₁ = x₂ ∧ y₁ = y₂ := by
    intro g₁ cp₁ x₁ y₁ g₂ cp₂ x₂ y₂ heq
    have hmem1 : Sum.inr (g₁, cp₁, (0 : Fin 3), x₁) ∈ latinEdge g₂ cp₂ x₂ y₂ := by
      rw [← heq]; exact Finset.mem_insert_self _ _
    have hmem2 : Sum.inr (g₁, cp₁, (1 : Fin 3), y₁) ∈ latinEdge g₂ cp₂ x₂ y₂ := by
      rw [← heq]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
    simp only [latinEdge, Finset.mem_insert, Finset.mem_singleton, Sum.inr.injEq,
      Prod.mk.injEq] at hmem1 hmem2
    have h1 : g₁ = g₂ ∧ cp₁ = cp₂ ∧ x₁ = x₂ := by
      rcases hmem1 with ⟨hg, hcp, _, hx⟩ | ⟨_, _, h01, _⟩ | ⟨_, _, h02, _⟩
      · exact ⟨hg, hcp, hx⟩
      · exact absurd h01 (by decide)
      · exact absurd h02 (by decide)
    have h2 : y₁ = y₂ := by
      rcases hmem2 with ⟨_, _, h10, _⟩ | ⟨_, _, _, hy⟩ | ⟨_, _, h12, _⟩
      · exact absurd h10 (by decide)
      · exact hy
      · exact absurd h12 (by decide)
    exact ⟨h1.1, h1.2.1, h1.2.2, h2⟩
  have hbridge_inj : ∀ g₁ r₁ g₂ r₂, bridgeEdge g₁ r₁ = bridgeEdge g₂ r₂ → g₁ = g₂ ∧ r₁ = r₂ := by
    intro g₁ r₁ g₂ r₂ heq
    have hmem : Sum.inr (g₁, (0 : Fin 2), r₁, (0 : Fin D)) ∈ bridgeEdge g₂ r₂ := by
      rw [← heq]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
    simp only [bridgeEdge, Finset.mem_insert, Finset.mem_singleton, Sum.inr.injEq,
      Prod.mk.injEq, reduceCtorEq, false_or] at hmem
    rcases hmem with ⟨hg, _, hr, _⟩ | ⟨_, h01, _, _⟩
    · exact ⟨hg, hr⟩
    · exact absurd h01 (by decide)
  -- (1a) Exact `D`-regularity for every `v : V_tilde`:
  have hdeg_D : ∀ v : V_tilde, H_tilde.deg v = D := by
    intro v
    unfold Uniform3Graph.deg
    have hsplit : (H_tilde.edges.filter fun e => v ∈ e).card =
        (E_copies.filter fun e => v ∈ e).card +
        (E_latin.filter fun e => v ∈ e).card +
        (E_bridge.filter fun e => v ∈ e).card := by
      have hu : H_tilde.edges.filter (fun e => v ∈ e) =
          (E_copies.filter fun e => v ∈ e) ∪ (E_latin.filter fun e => v ∈ e) ∪ (E_bridge.filter fun e => v ∈ e) := by
        ext e; simp only [H_tilde, Finset.mem_filter, Finset.mem_union]; tauto
      rw [hu, Finset.card_union_of_disjoint, Finset.card_union_of_disjoint]
      · exact Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) hdisj_CL
      · rw [Finset.disjoint_union_left]
        exact ⟨Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) hdisj_CB,
          Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) hdisj_LB⟩
    rw [hsplit]
    rcases v with ⟨r, v₁⟩ | ⟨g, cp, layer, x⟩
    · -- Case 1: `v = Sum.inl (r, v₁)` — `deg₁ v₁` edges in `E_copies`, `0` in `E_latin`, `defic v₁` in `E_bridge`:
      have hL0 : (E_latin.filter fun e => Sum.inl (r, v₁) ∈ e).card = 0 := by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro e he hm
        rcases Finset.mem_biUnion.mp he with ⟨⟨g, cp⟩, _, hqe⟩
        rcases Finset.mem_image.mp hqe with ⟨⟨x, y⟩, _, rfl⟩
        simp [latinEdge] at hm
      have hB_card : (E_bridge.filter fun e => Sum.inl (r, v₁) ∈ e).card = defic v₁ := by
        have himg : (E_bridge.filter fun e => Sum.inl (r, v₁) ∈ e) =
            (Finset.univ : Finset (Fin (defic v₁))).image fun idx => bridgeEdge ⟨v₁, idx⟩ r := by
          ext e; simp only [Finset.mem_filter, E_bridge, Finset.mem_image, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨⟨⟨⟨v', idx⟩, r'⟩, rfl⟩, hmem⟩
            simp only [bridgeEdge, Finset.mem_insert, Finset.mem_singleton, Sum.inl.injEq,
              Prod.mk.injEq, reduceCtorEq, or_false] at hmem
            rcases hmem with ⟨rfl, rfl⟩
            exact ⟨idx, rfl⟩
          · rintro ⟨idx, rfl⟩
            exact ⟨⟨(⟨v₁, idx⟩, r), rfl⟩, Finset.mem_insert_self _ _⟩
        rw [himg, Finset.card_image_of_injective]
        · simp
        · intro idx₁ idx₂ h
          have hg := (hbridge_inj _ _ _ _ h).1
          cases hg; rfl
      have hC_card : (E_copies.filter fun e => Sum.inl (r, v₁) ∈ e).card = deg₁ v₁ := by
        -- Bijection with the incident edges of `H₁`:
        let incH1 : Finset (Fin k × Fin k × B) :=
          match v₁ with
          | Sum.inl a => H₁.edges.filter fun t => t.1 = a
          | Sum.inr (Sum.inl c) => H₁.edges.filter fun t => t.2.1 = c
          | Sum.inr (Sum.inr b) => H₁.edges.filter fun t => t.2.2 = b.1
        have hinc_card : incH1.card = deg₁ v₁ := by
          rcases v₁ with a | c | b <;> rfl
        have hbij : (E_copies.filter fun e => Sum.inl (r, v₁) ∈ e).card = incH1.card := by
          symm
          refine Finset.card_bij (fun t ht => edgeOfTriple r t (hB₁ t (by
            rcases v₁ with a | c | b <;> exact (Finset.mem_filter.mp ht).1))) ?_ ?_ ?_
          · intro t ht
            have htE : t ∈ H₁.edges := by rcases v₁ with a | c | b <;> exact (Finset.mem_filter.mp ht).1
            refine Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ _,
              Finset.mem_image.mpr ⟨⟨t, htE⟩, Finset.mem_attach _ _, rfl⟩⟩, ?_⟩
            rcases v₁ with a | c | ⟨b, hb⟩
            · have ha : t.1 = a := (Finset.mem_filter.mp ht).2
              simp [edgeOfTriple, ha]
            · have hc : t.2.1 = c := (Finset.mem_filter.mp ht).2
              simp [edgeOfTriple, hc]
            · have hbe : t.2.2 = b := (Finset.mem_filter.mp ht).2
              simp [edgeOfTriple, hbe]
          · intro t₁ _ t₂ _ heq
            exact (hedgeCopy_inj r r t₁ _ t₂ _ heq).2
          · intro e he
            rcases Finset.mem_filter.mp he with ⟨heC, hmem⟩
            rcases Finset.mem_biUnion.mp heC with ⟨r', _, hre⟩
            rcases Finset.mem_image.mp hre with ⟨⟨t, htE⟩, _, rfl⟩
            simp only [edgeOfTriple, Finset.mem_insert, Finset.mem_singleton, Sum.inl.injEq,
              Prod.mk.injEq] at hmem
            rcases hmem with ⟨rfl, hv⟩ | ⟨rfl, hv⟩ | ⟨rfl, hv⟩
            · rcases v₁ with a | c | b
              · cases hv; exact ⟨t, Finset.mem_filter.mpr ⟨htE, rfl⟩, rfl⟩
              · cases hv
              · cases hv
            · rcases v₁ with a | c | b
              · cases hv
              · cases hv; exact ⟨t, Finset.mem_filter.mpr ⟨htE, rfl⟩, rfl⟩
              · cases hv
            · rcases v₁ with a | c | ⟨b, hb⟩
              · cases hv
              · cases hv
              · cases hv; exact ⟨t, Finset.mem_filter.mpr ⟨htE, rfl⟩, rfl⟩
        rw [hbij, hinc_card]
      have hle := hdeg₁_le v₁
      dsimp only [defic] at hB_card
      omega
    · -- Case 2: `v = Sum.inr (g, cp, layer, x)` — `0` in `E_copies`, `(D - 1 if x = 0 else D)` in `E_latin`, `(1 if x = 0 else 0)` in `E_bridge`:
      have hC0 : (E_copies.filter fun e => Sum.inr (g, cp, layer, x) ∈ e).card = 0 := by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro e he hm
        rcases Finset.mem_biUnion.mp he with ⟨r, _, hre⟩
        rcases Finset.mem_image.mp hre with ⟨⟨t, ht⟩, _, rfl⟩
        simp [edgeOfTriple] at hm
      have hB_card : (E_bridge.filter fun e => Sum.inr (g, cp, layer, x) ∈ e).card = if x = 0 then 1 else 0 := by
        by_cases hx : x = 0
        · subst hx; simp only [↓reduceIte]
          have hset : (E_bridge.filter fun e => Sum.inr (g, cp, layer, 0) ∈ e) = {bridgeEdge g layer} := by
            ext e; simp only [Finset.mem_filter, E_bridge, Finset.mem_image, Finset.mem_univ, true_and,
              Finset.mem_singleton]
            constructor
            · rintro ⟨⟨⟨g', r'⟩, rfl⟩, hm⟩
              simp only [bridgeEdge, Finset.mem_insert, Finset.mem_singleton, Sum.inr.injEq,
                Prod.mk.injEq, reduceCtorEq, false_or] at hm
              rcases hm with ⟨rfl, _, rfl, _⟩ | ⟨rfl, _, rfl, _⟩ <;> rfl
            · rintro rfl
              refine ⟨⟨(g, layer), rfl⟩, ?_⟩
              fin_cases cp <;> simp [bridgeEdge]
          rw [hset, Finset.card_singleton]
        · simp only [hx, ↓reduceIte]
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro e he hm
          rcases Finset.mem_image.mp he with ⟨⟨g', r'⟩, _, rfl⟩
          simp only [bridgeEdge, Finset.mem_insert, Finset.mem_singleton, Sum.inr.injEq,
            Prod.mk.injEq, reduceCtorEq, false_or] at hm
          rcases hm with ⟨_, _, _, h0⟩ | ⟨_, _, _, h0⟩ <;> exact hx h0
      have hL_card : (E_latin.filter fun e => Sum.inr (g, cp, layer, x) ∈ e).card =
          if x = 0 then D - 1 else D := by
        -- For each `layer : Fin 3`, the incident Latin edges correspond bijectively to `t : Fin D`
        -- (with `t ≠ 0` when `x = 0`):
        let S_t : Finset (Fin D) := if x = 0 then Finset.univ.erase 0 else Finset.univ
        have hSt_card : S_t.card = if x = 0 then D - 1 else D := by
          by_cases hx : x = 0
          · simp [S_t, hx]
          · simp [S_t, hx]
        let mkPair (t : Fin D) : Fin D × Fin D :=
          if layer = 0 then (x, t) else if layer = 1 then (t, x) else (t, x - t)
        have hbij : (E_latin.filter fun e => Sum.inr (g, cp, layer, x) ∈ e) =
            S_t.image fun t => latinEdge g cp (mkPair t).1 (mkPair t).2 := by
          ext e
          simp only [Finset.mem_filter, E_latin, Finset.mem_biUnion, Finset.mem_univ, true_and,
            Finset.mem_image, nonZeroPairs]
          constructor
          · rintro ⟨⟨⟨g', cp'⟩, ⟨a, b⟩, hab, rfl⟩, hm⟩
            simp only [latinEdge, Finset.mem_insert, Finset.mem_singleton, Sum.inr.injEq,
              Prod.mk.injEq] at hm
            rcases hm with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
            · refine ⟨b, ?_, by simp [mkPair]⟩
              by_cases hx0 : x = 0
              · subst hx0; simp only [S_t, ↓reduceIte, Finset.mem_erase, Finset.mem_univ, and_true]
                intro hb0; exact hab (Prod.ext rfl hb0)
              · simp [S_t, hx0]
            · refine ⟨a, ?_, by simp [mkPair]⟩
              by_cases hx0 : x = 0
              · subst hx0; simp only [S_t, ↓reduceIte, Finset.mem_erase, Finset.mem_univ, and_true]
                intro ha0; exact hab (Prod.ext ha0 rfl)
              · simp [S_t, hx0]
            · refine ⟨a, ?_, by simp [mkPair]⟩
              by_cases hab0 : a + b = 0
              · simp only [S_t, hab0, ↓reduceIte, Finset.mem_erase, Finset.mem_univ, and_true]
                intro ha0; rw [ha0, zero_add] at hab0; exact hab (Prod.ext ha0 hab0)
              · simp [S_t, hab0]
          · rintro ⟨t, ht, rfl⟩
            have hne0 : mkPair t ≠ (0, 0) := by
              intro h0
              have hx0 : x = 0 := by
                fin_cases layer <;> simp [mkPair] at h0
                · exact h0.1
                · exact h0.2
                · rcases h0 with ⟨rfl, h2⟩; simpa using h2
              simp only [S_t, hx0, ↓reduceIte, Finset.mem_erase, Finset.mem_univ, and_true] at ht
              fin_cases layer <;> simp [mkPair] at h0
              · exact ht h0.2
              · exact ht h0.1
              · exact ht h0.1
            refine ⟨⟨(g, cp), mkPair t, hne0, rfl⟩, ?_⟩
            fin_cases layer <;> simp [mkPair, latinEdge]
        rw [hbij, Finset.card_image_of_injective, hSt_card]
        intro t₁ t₂ h
        have hp := hlatin_inj g cp _ _ g cp _ _ h
        fin_cases layer <;> simp [mkPair] at hp <;> exact hp
      rw [hC0, hL_card, hB_card]
      by_cases hx : x = 0
      · simp [hx]; omega
      · simp [hx]
  -- (1b) Pair codegree `≤ 2`:
  have hcodeg_tilde : H_tilde.CodegLe 2 := by
    intro u v huv
    unfold Uniform3Graph.codeg
    have hsplit : (H_tilde.edges.filter fun e => u ∈ e ∧ v ∈ e).card =
        (E_copies.filter fun e => u ∈ e ∧ v ∈ e).card +
        (E_latin.filter fun e => u ∈ e ∧ v ∈ e).card +
        (E_bridge.filter fun e => u ∈ e ∧ v ∈ e).card := by
      have hu : H_tilde.edges.filter (fun e => u ∈ e ∧ v ∈ e) =
          (E_copies.filter fun e => u ∈ e ∧ v ∈ e) ∪
          (E_latin.filter fun e => u ∈ e ∧ v ∈ e) ∪
          (E_bridge.filter fun e => u ∈ e ∧ v ∈ e) := by
        ext e; simp only [H_tilde, Finset.mem_filter, Finset.mem_union]; tauto
      rw [hu, Finset.card_union_of_disjoint, Finset.card_union_of_disjoint]
      · exact Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) hdisj_CL
      · rw [Finset.disjoint_union_left]
        exact ⟨Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) hdisj_CB,
          Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) hdisj_LB⟩
    rw [hsplit]
    -- `E_bridge` codegree is ALWAYS `≤ 1` (`u ≠ v` determines `(g, r)` uniquely!):
    have hB_le1 : (E_bridge.filter fun e => u ∈ e ∧ v ∈ e).card ≤ 1 := by
      refine Finset.card_le_one.mpr ?_
      intro e₁ h1 e₂ h2
      rcases Finset.mem_filter.mp h1 with ⟨he1, hu1, hv1⟩
      rcases Finset.mem_filter.mp h2 with ⟨he2, hu2, hv2⟩
      rcases Finset.mem_image.mp he1 with ⟨⟨g₁, r₁⟩, _, rfl⟩
      rcases Finset.mem_image.mp he2 with ⟨⟨g₂, r₂⟩, _, rfl⟩
      -- At least one of `u, v` is `Sum.inr` (since `bridgeEdge` has only 1 `Sum.inl` element and `u ≠ v`!):
      have hex_inr : (∃ g cp r x, u = Sum.inr (g, cp, r, x)) ∨ (∃ g cp r x, v = Sum.inr (g, cp, r, x)) := by
        rcases u with ⟨ru, vu⟩ | ⟨gu, cpu, ru, xu⟩
        · rcases v with ⟨rv, vv⟩ | ⟨gv, cpv, rv, xv⟩
          · simp only [bridgeEdge, Finset.mem_insert, Finset.mem_singleton, reduceCtorEq, or_false] at hu1 hv1
            exact absurd (hu1.trans hv1.symm) huv
          · exact Or.inr ⟨gv, cpv, rv, xv, rfl⟩
        · exact Or.inl ⟨gu, cpu, ru, xu, rfl⟩
      rcases hex_inr with ⟨g, cp, r, x, rfl⟩ | ⟨g, cp, r, x, rfl⟩
      · simp only [bridgeEdge, Finset.mem_insert, Finset.mem_singleton, reduceCtorEq, false_or] at hu1 hu2
        rcases hu1 with h1 | h1 <;> rcases hu2 with h2 | h2
        all_goals
          have := (Sum.inr.inj h1).symm.trans (Sum.inr.inj h2)
          rcases Prod.mk.inj this with ⟨rfl, h1'⟩
          rcases Prod.mk.inj h1' with ⟨_, h2'⟩
          rcases Prod.mk.inj h2' with ⟨rfl, _⟩
          rfl
      · simp only [bridgeEdge, Finset.mem_insert, Finset.mem_singleton, reduceCtorEq, false_or] at hv1 hv2
        rcases hv1 with h1 | h1 <;> rcases hv2 with h2 | h2
        all_goals
          have := (Sum.inr.inj h1).symm.trans (Sum.inr.inj h2)
          rcases Prod.mk.inj this with ⟨rfl, h1'⟩
          rcases Prod.mk.inj h1' with ⟨_, h2'⟩
          rcases Prod.mk.inj h2' with ⟨rfl, _⟩
          rfl
    -- `E_latin` codegree is ALWAYS `≤ 1` (two distinct vertices in a Latin triple determine `(g, cp, x, y)` uniquely!):
    have hL_le1 : (E_latin.filter fun e => u ∈ e ∧ v ∈ e).card ≤ 1 := by
      refine Finset.card_le_one.mpr ?_
      intro e₁ h1 e₂ h2
      rcases Finset.mem_filter.mp h1 with ⟨he1, hu1, hv1⟩
      rcases Finset.mem_filter.mp h2 with ⟨he2, hu2, hv2⟩
      rcases Finset.mem_biUnion.mp he1 with ⟨⟨g₁, cp₁⟩, _, h1i⟩
      rcases Finset.mem_image.mp h1i with ⟨⟨x₁, y₁⟩, _, rfl⟩
      rcases Finset.mem_biUnion.mp he2 with ⟨⟨g₂, cp₂⟩, _, h2i⟩
      rcases Finset.mem_image.mp h2i with ⟨⟨x₂, y₂⟩, _, rfl⟩
      rcases u with _ | ⟨gu, cpu, lu, xu⟩
      · simp only [latinEdge, Finset.mem_insert, Finset.mem_singleton, reduceCtorEq, or_self] at hu1
      rcases v with _ | ⟨gv, cpv, lv, xv⟩
      · simp only [latinEdge, Finset.mem_insert, Finset.mem_singleton, reduceCtorEq, or_self] at hv1
      simp only [latinEdge, Finset.mem_insert, Finset.mem_singleton] at hu1 hu2 hv1 hv2
      have hinj4 : ∀ {g a : GadgetIdx} {c₁ c₂ : Fin 2} {l₁ l₂ : Fin 3} {z₁ z₂ : Fin D},
          (Sum.inr (g, c₁, l₁, z₁) : V_tilde) = Sum.inr (a, c₂, l₂, z₂) →
          g = a ∧ c₁ = c₂ ∧ l₁ = l₂ ∧ z₁ = z₂ := fun h => by
        rcases Prod.mk.inj (Sum.inr.inj h) with ⟨rfl, h1⟩
        rcases Prod.mk.inj h1 with ⟨rfl, h2⟩
        rcases Prod.mk.inj h2 with ⟨rfl, rfl⟩
        exact ⟨rfl, rfl, rfl, rfl⟩
      have hu1' : (gu = g₁ ∧ cpu = cp₁ ∧ lu = 0 ∧ xu = x₁) ∨ (gu = g₁ ∧ cpu = cp₁ ∧ lu = 1 ∧ xu = y₁) ∨ (gu = g₁ ∧ cpu = cp₁ ∧ lu = 2 ∧ xu = x₁ + y₁) :=
        hu1.imp hinj4 (fun h => h.imp hinj4 hinj4)
      have hu2' : (gu = g₂ ∧ cpu = cp₂ ∧ lu = 0 ∧ xu = x₂) ∨ (gu = g₂ ∧ cpu = cp₂ ∧ lu = 1 ∧ xu = y₂) ∨ (gu = g₂ ∧ cpu = cp₂ ∧ lu = 2 ∧ xu = x₂ + y₂) :=
        hu2.imp hinj4 (fun h => h.imp hinj4 hinj4)
      have hv1' : (gv = g₁ ∧ cpv = cp₁ ∧ lv = 0 ∧ xv = x₁) ∨ (gv = g₁ ∧ cpv = cp₁ ∧ lv = 1 ∧ xv = y₁) ∨ (gv = g₁ ∧ cpv = cp₁ ∧ lv = 2 ∧ xv = x₁ + y₁) :=
        hv1.imp hinj4 (fun h => h.imp hinj4 hinj4)
      have hv2' : (gv = g₂ ∧ cpv = cp₂ ∧ lv = 0 ∧ xv = x₂) ∨ (gv = g₂ ∧ cpv = cp₂ ∧ lv = 1 ∧ xv = y₂) ∨ (gv = g₂ ∧ cpv = cp₂ ∧ lv = 2 ∧ xv = x₂ + y₂) :=
        hv2.imp hinj4 (fun h => h.imp hinj4 hinj4)
      rcases hu1' with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, hxu1⟩ <;>
        rcases hu2' with ⟨hg, hcp, hlu, hxu⟩ | ⟨hg, hcp, hlu, hxu⟩ | ⟨hg, hcp, hlu, hxu⟩
      all_goals try exact absurd hlu (by decide)
      · subst hg; subst hcp; subst hxu
        rcases hv1' with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, hzv1⟩
        · exact absurd rfl huv
        · rcases hv2' with ⟨_, _, hlv, _⟩ | ⟨_, _, _, hyv⟩ | ⟨_, _, hlv, _⟩
          · exact absurd hlv (by decide)
          · subst hyv; rfl
          · exact absurd hlv (by decide)
        · rcases hv2' with ⟨_, _, hlv, _⟩ | ⟨_, _, hlv, _⟩ | ⟨_, _, _, hzv2⟩
          · exact absurd hlv (by decide)
          · exact absurd hlv (by decide)
          · have : y₁ = y₂ := add_left_cancel (hzv1.symm.trans hzv2); subst this; rfl
      · subst hg; subst hcp; subst hxu
        rcases hv1' with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, hzv1⟩
        · rcases hv2' with ⟨_, _, _, hxv⟩ | ⟨_, _, hlv, _⟩ | ⟨_, _, hlv, _⟩
          · subst hxv; rfl
          · exact absurd hlv (by decide)
          · exact absurd hlv (by decide)
        · exact absurd rfl huv
        · rcases hv2' with ⟨_, _, hlv, _⟩ | ⟨_, _, hlv, _⟩ | ⟨_, _, _, hzv2⟩
          · exact absurd hlv (by decide)
          · exact absurd hlv (by decide)
          · have : x₁ = x₂ := add_right_cancel (hzv1.symm.trans hzv2); subst this; rfl
      · subst hg; subst hcp
        have hsum_eq : x₁ + y₁ = x₂ + y₂ := hxu1.symm.trans hxu
        rcases hv1' with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, hzv1⟩
        · rcases hv2' with ⟨_, _, _, hxv⟩ | ⟨_, _, hlv, _⟩ | ⟨_, _, hlv, _⟩
          · subst hxv; have : y₁ = y₂ := add_left_cancel hsum_eq; subst this; rfl
          · exact absurd hlv (by decide)
          · exact absurd hlv (by decide)
        · rcases hv2' with ⟨_, _, hlv, _⟩ | ⟨_, _, _, hyv⟩ | ⟨_, _, hlv, _⟩
          · exact absurd hlv (by decide)
          · subst hyv; have : x₁ = x₂ := add_right_cancel hsum_eq; subst this; rfl
          · exact absurd hlv (by decide)
        · exact absurd (by rw [hxu1, hzv1]) huv
    -- Now case split on whether `u, v` are `Sum.inl` or `Sum.inr`:
    rcases u with ⟨ru, vu⟩ | ⟨gu, cpu, lu, xu⟩ <;> rcases v with ⟨rv, vv⟩ | ⟨gv, cpv, lv, xv⟩
    · -- Both `Sum.inl`: `E_latin = 0`, `E_bridge = 0` (since `bridgeEdge` has only 1 `Sum.inl` vertex!), `E_copies ≤ 2`:
      have hL0 : (E_latin.filter fun e => Sum.inl (ru, vu) ∈ e ∧ Sum.inl (rv, vv) ∈ e).card = 0 := by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]; intro e he ⟨hm, _⟩
        rcases Finset.mem_biUnion.mp he with ⟨⟨g, cp⟩, _, hqe⟩
        rcases Finset.mem_image.mp hqe with ⟨⟨x, y⟩, _, rfl⟩
        simp [latinEdge] at hm
      have hB0 : (E_bridge.filter fun e => Sum.inl (ru, vu) ∈ e ∧ Sum.inl (rv, vv) ∈ e).card = 0 := by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]; intro e he ⟨h1, h2⟩
        rcases Finset.mem_image.mp he with ⟨⟨g, r⟩, _, rfl⟩
        simp only [bridgeEdge, Finset.mem_insert, Finset.mem_singleton, Sum.inl.injEq, reduceCtorEq, or_false] at h1 h2
        exact huv (congrArg Sum.inl (h1.trans h2.symm))
      have hC_le2 : (E_copies.filter fun e => Sum.inl (ru, vu) ∈ e ∧ Sum.inl (rv, vv) ∈ e).card ≤ 2 := by
        by_cases hrr : ru = rv
        · subst hrr
          -- Inject into the corresponding pair-filter of `H₁.edges`:
          have hsub : ∀ (P : Fin k × Fin k × B → Prop) [DecidablePred P],
              (∀ t (ht : t ∈ H₁.edges), Sum.inl (ru, vu) ∈ edgeOfTriple ru t (hB₁ t ht) ∧
                Sum.inl (ru, vv) ∈ edgeOfTriple ru t (hB₁ t ht) → P t) →
              (H₁.edges.filter P).card ≤ 2 →
              (E_copies.filter fun e => Sum.inl (ru, vu) ∈ e ∧ Sum.inl (ru, vv) ∈ e).card ≤ 2 := by
            intro P _ hP hP2
            have hwit : ∀ e ∈ E_copies.filter (fun e => Sum.inl (ru, vu) ∈ e ∧ Sum.inl (ru, vv) ∈ e),
                ∃ t, ∃ (ht : t ∈ H₁.edges.filter P), e = edgeOfTriple ru t (hB₁ t (Finset.mem_filter.mp ht).1) := by
              intro e he
              rcases Finset.mem_filter.mp he with ⟨heC, hm1, hm2⟩
              rcases Finset.mem_biUnion.mp heC with ⟨r', _, hre⟩
              rcases Finset.mem_image.mp hre with ⟨⟨t, htE⟩, _, rfl⟩
              have hr' : ru = r' := by
                simp only [edgeOfTriple, Finset.mem_insert, Finset.mem_singleton, Sum.inl.injEq,
                  Prod.mk.injEq] at hm1
                rcases hm1 with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> exact h
              subst hr'
              exact ⟨t, Finset.mem_filter.mpr ⟨htE, hP t htE ⟨hm1, hm2⟩⟩, rfl⟩
            by_cases hemp : (E_copies.filter fun e => Sum.inl (ru, vu) ∈ e ∧ Sum.inl (ru, vv) ∈ e) = ∅
            · simp [hemp]
            · obtain ⟨e₀, he₀⟩ := Finset.nonempty_iff_ne_empty.mpr hemp
              let t₀ := Classical.choose (hwit e₀ he₀)
              let g : Finset V_tilde → Fin k × Fin k × B := fun e =>
                if h : e ∈ E_copies.filter (fun e => Sum.inl (ru, vu) ∈ e ∧ Sum.inl (ru, vv) ∈ e)
                then Classical.choose (hwit e h) else t₀
              have hle : (E_copies.filter fun e => Sum.inl (ru, vu) ∈ e ∧ Sum.inl (ru, vv) ∈ e).card ≤
                  (H₁.edges.filter P).card :=
                Finset.card_le_card_of_injOn g
                  (fun e he => by
                    have he' : e ∈ E_copies.filter (fun e => Sum.inl (ru, vu) ∈ e ∧ Sum.inl (ru, vv) ∈ e) := he
                    simp only [g, he', ↓reduceDIte]
                    exact (Classical.choose_spec (hwit e he')).1)
                  (fun e₁ h1 e₂ h2 hg => by
                    have h1' : e₁ ∈ E_copies.filter (fun e => Sum.inl (ru, vu) ∈ e ∧ Sum.inl (ru, vv) ∈ e) := h1
                    have h2' : e₂ ∈ E_copies.filter (fun e => Sum.inl (ru, vu) ∈ e ∧ Sum.inl (ru, vv) ∈ e) := h2
                    simp only [g, h1', h2', ↓reduceDIte] at hg
                    rcases Classical.choose_spec (hwit e₁ h1') with ⟨_, s1⟩
                    rcases Classical.choose_spec (hwit e₂ h2') with ⟨_, s2⟩
                    rw [s1, s2]; congr 1)
              omega
          have hmemA : ∀ a t ht, Sum.inl (ru, Sum.inl a) ∈ edgeOfTriple ru t ht → t.1 = a := by
            intro a t ht h; simp [edgeOfTriple] at h; exact h.symm
          have hmemC : ∀ c t ht, Sum.inl (ru, Sum.inr (Sum.inl c)) ∈ edgeOfTriple ru t ht → t.2.1 = c := by
            intro c t ht h; simp [edgeOfTriple] at h; exact h.symm
          have hmemB : ∀ b hb t ht, Sum.inl (ru, Sum.inr (Sum.inr ⟨b, hb⟩)) ∈ edgeOfTriple ru t ht → t.2.2 = b := by
            intro b hb t ht h; simp [edgeOfTriple] at h; exact h.symm
          rcases vu with a | c | ⟨b, hb⟩ <;> rcases vv with a' | c' | ⟨b', hb'⟩
          · exact hsub (fun _ => False) (fun t ht ⟨h1, h2⟩ =>
              huv (by rw [(hmemA a t (hB₁ t ht) h1).symm.trans (hmemA a' t (hB₁ t ht) h2)])) (by simp)
          · exact hsub (fun t => t.1 = a ∧ t.2.1 = c') (fun t ht ⟨h1, h2⟩ =>
              ⟨hmemA a t (hB₁ t ht) h1, hmemC c' t (hB₁ t ht) h2⟩) (hcodeg.1 a c')
          · exact hsub (fun t => t.1 = a ∧ t.2.2 = b') (fun t ht ⟨h1, h2⟩ =>
              ⟨hmemA a t (hB₁ t ht) h1, hmemB b' hb' t (hB₁ t ht) h2⟩) (hcodeg.2.1 a b')
          · exact hsub (fun t => t.1 = a' ∧ t.2.1 = c) (fun t ht ⟨h1, h2⟩ =>
              ⟨hmemA a' t (hB₁ t ht) h2, hmemC c t (hB₁ t ht) h1⟩) (hcodeg.1 a' c)
          · exact hsub (fun _ => False) (fun t ht ⟨h1, h2⟩ =>
              huv (by rw [(hmemC c t (hB₁ t ht) h1).symm.trans (hmemC c' t (hB₁ t ht) h2)])) (by simp)
          · exact hsub (fun t => t.2.1 = c ∧ t.2.2 = b') (fun t ht ⟨h1, h2⟩ =>
              ⟨hmemC c t (hB₁ t ht) h1, hmemB b' hb' t (hB₁ t ht) h2⟩) (hcodeg.2.2 c b')
          · exact hsub (fun t => t.1 = a' ∧ t.2.2 = b) (fun t ht ⟨h1, h2⟩ =>
              ⟨hmemA a' t (hB₁ t ht) h2, hmemB b hb t (hB₁ t ht) h1⟩) (hcodeg.2.1 a' b)
          · exact hsub (fun t => t.2.1 = c' ∧ t.2.2 = b) (fun t ht ⟨h1, h2⟩ =>
              ⟨hmemC c' t (hB₁ t ht) h2, hmemB b hb t (hB₁ t ht) h1⟩) (hcodeg.2.2 c' b)
          · exact hsub (fun _ => False) (fun t ht ⟨h1, h2⟩ => by
              have : b = b' := (hmemB b hb t (hB₁ t ht) h1).symm.trans (hmemB b' hb' t (hB₁ t ht) h2)
              subst this; exact huv rfl) (by simp)
        · -- `ru ≠ rv`: impossible in `E_copies`!
          have h0 : (E_copies.filter fun e => Sum.inl (ru, vu) ∈ e ∧ Sum.inl (rv, vv) ∈ e).card = 0 := by
            rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]; intro e he ⟨hm1, hm2⟩
            rcases Finset.mem_biUnion.mp he with ⟨r', _, hre⟩
            rcases Finset.mem_image.mp hre with ⟨⟨t, htE⟩, _, rfl⟩
            simp only [edgeOfTriple, Finset.mem_insert, Finset.mem_singleton, Sum.inl.injEq,
              Prod.mk.injEq] at hm1 hm2
            have h1 : ru = r' := by rcases hm1 with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> exact h
            have h2 : rv = r' := by rcases hm2 with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> exact h
            exact hrr (h1.trans h2.symm)
          omega
      omega
    · -- `Sum.inl` and `Sum.inr`: `E_copies = 0`, `E_latin = 0`, `E_bridge ≤ 1`:
      have hC0 : (E_copies.filter fun e => Sum.inl (ru, vu) ∈ e ∧ Sum.inr (gv, cpv, lv, xv) ∈ e).card = 0 := by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]; intro e he ⟨_, hm⟩
        rcases Finset.mem_biUnion.mp he with ⟨r, _, hre⟩
        rcases Finset.mem_image.mp hre with ⟨⟨t, ht⟩, _, rfl⟩
        simp [edgeOfTriple] at hm
      have hL0 : (E_latin.filter fun e => Sum.inl (ru, vu) ∈ e ∧ Sum.inr (gv, cpv, lv, xv) ∈ e).card = 0 := by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]; intro e he ⟨hm, _⟩
        rcases Finset.mem_biUnion.mp he with ⟨⟨g, cp⟩, _, hqe⟩
        rcases Finset.mem_image.mp hqe with ⟨⟨x, y⟩, _, rfl⟩
        simp [latinEdge] at hm
      omega
    · -- `Sum.inr` and `Sum.inl`: `E_copies = 0`, `E_latin = 0`, `E_bridge ≤ 1`:
      have hC0 : (E_copies.filter fun e => Sum.inr (gu, cpu, lu, xu) ∈ e ∧ Sum.inl (rv, vv) ∈ e).card = 0 := by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]; intro e he ⟨hm, _⟩
        rcases Finset.mem_biUnion.mp he with ⟨r, _, hre⟩
        rcases Finset.mem_image.mp hre with ⟨⟨t, ht⟩, _, rfl⟩
        simp [edgeOfTriple] at hm
      have hL0 : (E_latin.filter fun e => Sum.inr (gu, cpu, lu, xu) ∈ e ∧ Sum.inl (rv, vv) ∈ e).card = 0 := by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]; intro e he ⟨_, hm⟩
        rcases Finset.mem_biUnion.mp he with ⟨⟨g, cp⟩, _, hqe⟩
        rcases Finset.mem_image.mp hqe with ⟨⟨x, y⟩, _, rfl⟩
        simp [latinEdge] at hm
      omega
    · -- Both `Sum.inr`: `E_copies = 0`, `E_latin ≤ 1`, `E_bridge ≤ 1`, sum `≤ 2`!
      have hC0 : (E_copies.filter fun e => Sum.inr (gu, cpu, lu, xu) ∈ e ∧ Sum.inr (gv, cpv, lv, xv) ∈ e).card = 0 := by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]; intro e he ⟨hm, _⟩
        rcases Finset.mem_biUnion.mp he with ⟨r, _, hre⟩
        rcases Finset.mem_image.mp hre with ⟨⟨t, ht⟩, _, rfl⟩
        simp [edgeOfTriple] at hm
      omega
  -- (2) Vertex count bound:
  have hcard_Vtilde : Fintype.card V_tilde ≤ (3 + 6 * D ^ 2) * (2 * k + B₁.card) := by
    have hV1 : Fintype.card V₁ = 2 * k + B₁.card := by
      simp [V₁]; omega
    have hG_le : Fintype.card GadgetIdx ≤ D * Fintype.card V₁ := by
      dsimp only [GadgetIdx]
      rw [Fintype.card_sigma]
      calc ∑ v : V₁, Fintype.card (Fin (defic v))
          = ∑ v : V₁, defic v := Finset.sum_congr rfl fun _ _ => Fintype.card_fin _
        _ ≤ ∑ _v : V₁, D := Finset.sum_le_sum fun v _ => Nat.sub_le D (deg₁ v)
        _ = Fintype.card V₁ * D := by simp
        _ = D * Fintype.card V₁ := mul_comm _ _
    dsimp only [V_tilde]
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    nlinarith [hV1, hG_le]
  -- Embeddings for Copy `0`:
  let embA : Fin k ↪ V_tilde := ⟨fun a => Sum.inl (0, Sum.inl a), fun _ _ h => by cases h; rfl⟩
  let embC : Fin k ↪ V_tilde := ⟨fun c => Sum.inl (0, Sum.inr (Sum.inl c)), fun _ _ h => by cases h; rfl⟩
  let embB : {b : B // b ∈ B₁} ↪ V_tilde := ⟨fun b => Sum.inl (0, Sum.inr (Sum.inr b)), fun _ _ h => by cases h; rfl⟩
  refine ⟨V_tilde, inferInstance, inferInstance, H_tilde, embA, embC, embB,
    hdeg_D, hcodeg_tilde, hcard_Vtilde,
    (fun _ _ h => by change Sum.inl (0, Sum.inl _) = Sum.inl (0, Sum.inr (Sum.inl _)) at h; cases h),
    (fun _ _ h => by change Sum.inl (0, Sum.inl _) = Sum.inl (0, Sum.inr (Sum.inr _)) at h; cases h),
    (fun _ _ h => by change Sum.inl (0, Sum.inr (Sum.inl _)) = Sum.inl (0, Sum.inr (Sum.inr _)) at h; cases h), ?_, ?_⟩
  · -- (4) Copy-`0` membership equivalence:
    intro a c ⟨b, hb⟩
    constructor
    · intro he
      have hcnt : (({embA a, embC c, embB ⟨b, hb⟩} : Finset V_tilde).filter fun x => x.isLeft).card = 3 := by
        have h1 : (({embA a, embC c, embB ⟨b, hb⟩} : Finset V_tilde).filter fun x => x.isLeft) =
            {embA a, embC c, embB ⟨b, hb⟩} := by
          rw [Finset.filter_eq_self]; intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl <;> rfl
        rw [h1]; exact hcard_copy 0 (a, c, b) hb
      have heC : ({embA a, embC c, embB ⟨b, hb⟩} : Finset V_tilde) ∈ E_copies := by
        rcases Finset.mem_union.mp he with hCL | hB
        · rcases Finset.mem_union.mp hCL with hC | hL
          · exact hC
          · have := (hinl_count _).2.1 hL; omega
        · have := (hinl_count _).2.2 hB; omega
      rcases Finset.mem_biUnion.mp heC with ⟨r, _, hre⟩
      rcases Finset.mem_image.mp hre with ⟨⟨t, htE⟩, _, heq⟩
      have heq' : edgeOfTriple r t (hB₁ t htE) = edgeOfTriple 0 (a, c, b) hb := heq
      rcases hedgeCopy_inj r 0 t (hB₁ t htE) (a, c, b) hb heq' with ⟨_, rfl⟩
      exact htE
    · intro htE
      exact Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_biUnion.mpr ⟨0, Finset.mem_univ _,
          Finset.mem_image.mpr ⟨⟨(a, c, b), htE⟩, Finset.mem_attach _ _, rfl⟩⟩))
  · -- (5) Dummy edge count at `embA a` equals `D - H₁.degA a`:
    intro a
    have hset_eq : (H_tilde.edges.filter fun e => embA a ∈ e ∧
        ¬ ∃ (c : Fin k) (b : {b : B // b ∈ B₁}), e = {embA a, embC c, embB b}) =
        (E_bridge.filter fun e => embA a ∈ e) := by
      ext e
      simp only [Finset.mem_filter, H_tilde, Finset.mem_union]
      constructor
      · rintro ⟨(hC | hL) | hB, hmem, hnot⟩
        · exfalso
          rcases Finset.mem_biUnion.mp hC with ⟨r, _, hre⟩
          rcases Finset.mem_image.mp hre with ⟨⟨⟨a', c', b'⟩, htE⟩, _, rfl⟩
          change Sum.inl (0, Sum.inl a) ∈ edgeOfTriple r (a', c', b') (hB₁ (a', c', b') htE) at hmem
          simp [edgeOfTriple] at hmem
          rcases hmem with ⟨rfl, rfl⟩
          exact hnot ⟨c', ⟨b', hB₁ _ htE⟩, rfl⟩
        · exfalso
          rcases Finset.mem_biUnion.mp hL with ⟨⟨g, cp⟩, _, hqe⟩
          rcases Finset.mem_image.mp hqe with ⟨⟨x, y⟩, _, rfl⟩
          simp [latinEdge, embA] at hmem
        · exact ⟨hB, hmem⟩
      · rintro ⟨hB, hmem⟩
        refine ⟨Or.inr hB, hmem, ?_⟩
        rintro ⟨c, b, rfl⟩
        have h1 := (hinl_count _).2.2 hB
        have h2 : (({embA a, embC c, embB b} : Finset V_tilde).filter fun x => x.isLeft).card = 3 := by
          have hf : (({embA a, embC c, embB b} : Finset V_tilde).filter fun x => x.isLeft) =
              {embA a, embC c, embB b} := by
            rw [Finset.filter_eq_self]; intro x hx
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl | rfl <;> rfl
          rw [hf]; exact hcard_copy 0 (a, c, b.1) b.2
        omega
    rw [hset_eq]
    have himg : (E_bridge.filter fun e => embA a ∈ e) =
        (Finset.univ : Finset (Fin (defic (Sum.inl a)))).image fun idx => bridgeEdge ⟨Sum.inl a, idx⟩ 0 := by
      ext e; simp only [Finset.mem_filter, E_bridge, Finset.mem_image, Finset.mem_univ, true_and, embA]
      constructor
      · rintro ⟨⟨⟨⟨v', idx⟩, r'⟩, rfl⟩, hm⟩
        simp only [bridgeEdge, Finset.mem_insert, Finset.mem_singleton, reduceCtorEq, or_false] at hm
        rcases hm with ⟨rfl, rfl⟩
        exact ⟨idx, rfl⟩
      · rintro ⟨idx, rfl⟩
        exact ⟨⟨(⟨Sum.inl a, idx⟩, 0), rfl⟩, Finset.mem_insert_self _ _⟩
    rw [himg, Finset.card_image_of_injective]
    · simp [defic, deg₁]
    · intro idx₁ idx₂ h
      have hg := (hbridge_inj _ _ _ _ h).1
      cases hg; rfl

end Step2Regularization

end Bermond
