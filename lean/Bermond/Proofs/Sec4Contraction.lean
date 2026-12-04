-- Copyright (C) Dave Goel 2026--now.
-- SPDX-License-Identifier: Apache-2.0
module

public import Bermond.Defs.Stage1
public import Mathlib.Data.Finset.Card
public import Mathlib.Tactic.Linarith

/-!
# Section 4.1: Even-`s` Short-Arc Contraction and Uncontraction

Self-contained deterministic proof of the Section 4.1 in-text claim
(`claim_4_even_s_contraction`): uncontracting a full size-`(s - 1)` acyclic
rainbow matching `M'_A` yields an even-path forest `M_A ∪ M_od` whose two
`H₂`-edges `(a₂₁, a₂₂)` cyclically alternate with `(f₁, f₂)` on `H₂`.
-/

@[expose] public section

namespace Bermond

section EvenSContractionHelpers

private def DirChain {V : Type*} (D : Digraph V) (L : List V) : Prop :=
  ∀ (i : ℕ) (hi : i + 1 < L.length), D.Adj (L[i]'(by omega)) (L[i + 1]'hi)

private lemma dirChain_transGen {V : Type*} {D : Digraph V} {L : List V}
    (hL : DirChain D L) {i j : ℕ} (hij : i < j) (hj : j < L.length) :
    Relation.TransGen D.Adj (L[i]'(by omega)) (L[j]'hj) := by
  induction j with
  | zero => omega
  | succ k ih =>
    by_cases heq : i = k
    · subst heq; exact Relation.TransGen.single (hL i hj)
    · exact Relation.TransGen.tail (ih (by omega) (by omega)) (hL k hj)

private lemma dirChain_nodup {V : Type*} {D : Digraph V}
    (hAcyc : ∀ v : V, ¬ Relation.TransGen D.Adj v v)
    {L : List V} (hL : DirChain D L) : L.Nodup := by
  rw [List.nodup_iff_injective_getElem]
  intro i j heq
  by_contra hne
  have hne' : i.1 ≠ j.1 := fun h => hne (Fin.ext h)
  dsimp only at heq
  rcases lt_or_gt_of_ne hne' with hlt | hgt
  · have htr := dirChain_transGen hL hlt j.2
    rw [heq] at htr
    exact hAcyc _ htr
  · have htr := dirChain_transGen hL hgt i.2
    rw [← heq] at htr
    exact hAcyc _ htr

/-- Every finite acyclic digraph with `inDeg ≤ 1` and `outDeg ≤ 1` has an
acyclic underlying simple graph whose connected components are directed paths;
if moreover a `Bool` bipartition flips on every arc and every `true` vertex has
both an incoming and an outgoing arc, then every component has odd cardinality. -/
lemma odd_components_and_acyclic_of_functional_digraph
    {V : Type*} [Fintype V] [DecidableEq V]
    (D : Digraph V) (G : SimpleGraph V)
    (hUnd : D.underlying = G)
    (hAcyc : ∀ v : V, ¬ Relation.TransGen D.Adj v v)
    (hOut : ∀ u v₁ v₂ : V, D.Adj u v₁ → D.Adj u v₂ → v₁ = v₂)
    (hIn : ∀ u₁ u₂ v : V, D.Adj u₁ v → D.Adj u₂ v → u₁ = u₂)
    (parity : V → Bool)
    (hflip : ∀ u v : V, D.Adj u v → parity u ≠ parity v)
    (htrue_in : ∀ v : V, parity v = true → ∃ u : V, D.Adj u v)
    (htrue_out : ∀ v : V, parity v = true → ∃ w : V, D.Adj v w) :
    G.IsAcyclic ∧
    ∀ c : G.ConnectedComponent,
      letI := Classical.decPred fun v : V => G.connectedComponentMk v = c
      Odd (Finset.univ.filter fun v : V => G.connectedComponentMk v = c).card := by
  classical
  have hG_iff : ∀ u v : V, G.Adj u v ↔ D.Adj u v ∨ D.Adj v u := by
    intro u v; rw [← hUnd]; rfl
  -- Part 1: `G` is acyclic.
  have hG_acyc : G.IsAcyclic := by
    intro v p hp
    have hwalk_dir : ∀ {a b : V} (w : G.Walk a b), w.IsTrail →
        ∀ (hpos : 0 < w.length),
          (D.Adj a (w.getVert 1) → Relation.TransGen D.Adj a b) ∧
          (D.Adj (w.getVert 1) a → Relation.TransGen D.Adj b a) := by
      intro a b w
      induction w with
      | nil => intro _ hpos; simp at hpos
      | @cons u x b hux rest ih =>
        intro htrail _
        have hrest_trail : rest.IsTrail := htrail.of_cons
        constructor
        · intro hDux
          cases rest with
          | nil => exact Relation.TransGen.single hDux
          | @cons _ y _ hxy rest' =>
            have hne : y ≠ u := by
              intro heq; subst y
              have hmem : s(u, x) ∈ (SimpleGraph.Walk.cons hxy rest').edges := by
                simp [Sym2.eq_swap]
              have hnd := htrail.edges_nodup
              simp only [SimpleGraph.Walk.edges_cons, List.nodup_cons] at hnd
              exact hnd.1 hmem
            rcases (hG_iff x y).mp hxy with hDxy | hDyx
            · exact Relation.TransGen.head hDux ((ih hrest_trail (by simp)).1 (by simpa using hDxy))
            · exact absurd (hIn y u x hDyx hDux) hne
        · intro hDxu
          cases rest with
          | nil => exact Relation.TransGen.single hDxu
          | @cons _ y _ hxy rest' =>
            have hne : y ≠ u := by
              intro heq; subst y
              have hmem : s(u, x) ∈ (SimpleGraph.Walk.cons hxy rest').edges := by
                simp [Sym2.eq_swap]
              have hnd := htrail.edges_nodup
              simp only [SimpleGraph.Walk.edges_cons, List.nodup_cons] at hnd
              exact hnd.1 hmem
            rcases (hG_iff x y).mp hxy with hDxy | hDyx
            · exact absurd (hOut x y u hDxy hDxu) hne
            · exact Relation.TransGen.tail ((ih hrest_trail (by simp)).2 (by simpa using hDyx)) hDxu
    have hpos : 0 < p.length := by have := hp.three_le_length; omega
    have h1adj : G.Adj v (p.getVert 1) := by
      cases p with
      | nil => simp at hpos
      | cons h _ => simpa using h
    rcases (hG_iff v (p.getVert 1)).mp h1adj with hfwd | hbwd
    · exact hAcyc v ((hwalk_dir p hp.isTrail hpos).1 hfwd)
    · exact hAcyc v ((hwalk_dir p hp.isTrail hpos).2 hbwd)
  -- Part 2: Every connected component is a maximal directed path of odd length.
  refine ⟨hG_acyc, fun c => ?_⟩
  obtain ⟨v₀, hv₀⟩ := c.exists_rep
  have hlen_le : ∀ L : List V, DirChain D L → L.length ≤ Fintype.card V := by
    intro L hL
    have hnd := dirChain_nodup hAcyc hL
    rw [← List.toFinset_card_of_nodup hnd]
    exact Finset.card_le_univ _
  -- Extend any directed chain backward to a source:
  have hext_bwd : ∀ k : ℕ, ∀ L : List V, ∀ hne : L ≠ [], DirChain D L →
      Fintype.card V - L.length ≤ k →
      ∃ L' : List V, ∃ hne' : L' ≠ [], DirChain D L' ∧
        (∀ x ∈ L, x ∈ L') ∧ (∀ u : V, ¬ D.Adj u (L'.head hne')) := by
    intro k
    induction k with
    | zero =>
      intro L hne hL hrem
      by_cases hex : ∃ u : V, D.Adj u (L.head hne)
      · rcases hex with ⟨u, hu⟩
        have hL' : DirChain D (u :: L) := by
          intro i hi
          cases i with
          | zero => simpa [List.head_eq_getElem] using hu
          | succ j => exact hL j (by simpa using hi)
        have hle := hlen_le (u :: L) hL'
        simp at hle; omega
      · push Not at hex
        exact ⟨L, hne, hL, fun _ h => h, hex⟩
    | succ k ih =>
      intro L hne hL hrem
      by_cases hex : ∃ u : V, D.Adj u (L.head hne)
      · rcases hex with ⟨u, hu⟩
        have hL' : DirChain D (u :: L) := by
          intro i hi
          cases i with
          | zero => simpa [List.head_eq_getElem] using hu
          | succ j => exact hL j (by simpa using hi)
        have hle := hlen_le (u :: L) hL'
        obtain ⟨L'', hne'', hch'', hsub'', hsrc''⟩ :=
          ih (u :: L) (List.cons_ne_nil _ _) hL' (by simp at hle ⊢; omega)
        exact ⟨L'', hne'', hch'', fun x hx => hsub'' x (List.mem_cons_of_mem u hx), hsrc''⟩
      · push Not at hex
        exact ⟨L, hne, hL, fun _ h => h, hex⟩
  -- Extend any directed chain forward to a sink (preserving its head):
  have hext_fwd : ∀ k : ℕ, ∀ L : List V, ∀ hne : L ≠ [], DirChain D L →
      Fintype.card V - L.length ≤ k →
      ∃ L' : List V, ∃ hne' : L' ≠ [], DirChain D L' ∧
        L'.head hne' = L.head hne ∧
        (∀ x ∈ L, x ∈ L') ∧ (∀ w : V, ¬ D.Adj (L'.getLast hne') w) := by
    intro k
    induction k with
    | zero =>
      intro L hne hL hrem
      by_cases hex : ∃ w : V, D.Adj (L.getLast hne) w
      · rcases hex with ⟨w, hw⟩
        have hL' : DirChain D (L ++ [w]) := by
          intro i hi
          rw [List.length_append, List.length_singleton] at hi
          by_cases hlt : i + 1 < L.length
          · rw [List.getElem_append_left (by omega), List.getElem_append_left hlt]
            exact hL i hlt
          · have hieq : i = L.length - 1 := by omega
            have h1 : (L ++ [w])[i]'(by rw [List.length_append]; omega) = L.getLast hne := by
              rw [List.getElem_append_left (by omega), List.getLast_eq_getElem]; congr 1
            have h2 : (L ++ [w])[i + 1]'(by rw [List.length_append]; omega) = w := by
              rw [List.getElem_append_right (by omega)]
              have : i + 1 - L.length = 0 := by omega
              simp [this]
            rw [h1, h2]; exact hw
        have hle := hlen_le (L ++ [w]) hL'
        simp at hle; omega
      · push Not at hex
        exact ⟨L, hne, hL, rfl, fun _ h => h, hex⟩
    | succ k ih =>
      intro L hne hL hrem
      by_cases hex : ∃ w : V, D.Adj (L.getLast hne) w
      · rcases hex with ⟨w, hw⟩
        have hL' : DirChain D (L ++ [w]) := by
          intro i hi
          rw [List.length_append, List.length_singleton] at hi
          by_cases hlt : i + 1 < L.length
          · rw [List.getElem_append_left (by omega), List.getElem_append_left hlt]
            exact hL i hlt
          · have hieq : i = L.length - 1 := by omega
            have h1 : (L ++ [w])[i]'(by rw [List.length_append]; omega) = L.getLast hne := by
              rw [List.getElem_append_left (by omega), List.getLast_eq_getElem]; congr 1
            have h2 : (L ++ [w])[i + 1]'(by rw [List.length_append]; omega) = w := by
              rw [List.getElem_append_right (by omega)]
              have : i + 1 - L.length = 0 := by omega
              simp [this]
            rw [h1, h2]; exact hw
        have hle := hlen_le (L ++ [w]) hL'
        have hne1 : L ++ [w] ≠ [] := List.append_ne_nil_of_left_ne_nil hne _
        obtain ⟨L'', hne'', hch'', hhd'', hsub'', hsnk''⟩ :=
          ih (L ++ [w]) hne1 hL' (by simp at hle ⊢; omega)
        refine ⟨L'', hne'', hch'', ?_, fun x hx => hsub'' x (List.mem_append_left _ hx), hsnk''⟩
        rw [hhd'', List.head_append_of_ne_nil hne]
      · push Not at hex
        exact ⟨L, hne, hL, rfl, fun _ h => h, hex⟩
  obtain ⟨L₁, hne₁, hch₁, hv₀₁, hsrc₁⟩ :=
    hext_bwd (Fintype.card V) [v₀] (List.cons_ne_nil _ _) (fun _ h => by simp at h) (by omega)
  obtain ⟨L, hne, hch, hhd_eq, hsub₁, hsnk⟩ :=
    hext_fwd (Fintype.card V) L₁ hne₁ hch₁ (by omega)
  have hv₀L : v₀ ∈ L := hsub₁ v₀ (hv₀₁ v₀ (List.mem_singleton_self v₀))
  have hsrc : ∀ u : V, ¬ D.Adj u (L.head hne) := by rw [hhd_eq]; exact hsrc₁
  have hnd : L.Nodup := dirChain_nodup hAcyc hch
  -- Show `L.toFinset` equals the connected component of `v₀`:
  have hreach_in_L : ∀ (i : ℕ) (hi : i < L.length), G.Reachable (L.head hne) (L[i]'hi) := by
    intro i
    induction i with
    | zero => intro hi; rw [List.head_eq_getElem hne]
    | succ k ih =>
      intro hi
      have h1 := ih (by omega)
      have h2 : G.Adj (L[k]'(by omega)) (L[k + 1]'hi) := (hG_iff _ _).mpr (Or.inl (hch k hi))
      exact h1.trans (SimpleGraph.Adj.reachable h2)
  have hclosed : ∀ x y : V, x ∈ L → G.Adj x y → y ∈ L := by
    intro x y hx hxy
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hx
    rcases (hG_iff _ _).mp hxy with hDxy | hDyx
    · have hk1 : k + 1 < L.length := by
        by_contra hge
        have hkeq : k = L.length - 1 := by omega
        have hlast : L[k]'hk = L.getLast hne := by rw [List.getLast_eq_getElem]; congr 1
        rw [hlast] at hDxy
        exact hsnk y hDxy
      have hy : y = L[k + 1]'hk1 := hOut _ _ _ hDxy (hch k hk1)
      rw [hy]; exact List.getElem_mem _
    · have hk0 : 0 < k := by
        by_contra h0
        have hkeq : k = 0 := by omega
        have hhd : L[k]'hk = L.head hne := by rw [List.head_eq_getElem]; congr 1
        rw [hhd] at hDyx
        exact hsrc y hDyx
      have hstep : D.Adj (L[k - 1]'(by omega)) (L[k]'hk) := by
        have h := hch (k - 1) (by omega)
        convert h using 2; omega
      have hy : y = L[k - 1]'(by omega) := hIn _ _ _ hDyx hstep
      rw [hy]; exact List.getElem_mem _
  have hwalk_closed : ∀ {x y : V} (w : G.Walk x y), x ∈ L → y ∈ L := by
    intro x y w
    induction w with
    | nil => exact id
    | cons hadj _ ih => intro hx; exact ih (hclosed _ _ hx hadj)
  have hcomp_eq : (Finset.univ.filter fun v : V => G.connectedComponentMk v = G.connectedComponentMk v₀) =
      L.toFinset := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, List.mem_toFinset,
      SimpleGraph.ConnectedComponent.eq]
    constructor
    · intro hreach
      obtain ⟨w⟩ := hreach.symm
      exact hwalk_closed w hv₀L
    · intro hvL
      obtain ⟨iv, hiv, rfl⟩ := List.mem_iff_getElem.mp hvL
      obtain ⟨i0, hi0, hv0_eq⟩ := List.mem_iff_getElem.mp hv₀L
      have h1 := hreach_in_L iv hiv
      have h2 := hreach_in_L i0 hi0
      rw [hv0_eq] at h2
      exact h1.symm.trans h2
  have hcomp_card : (@Finset.filter V (fun v : V => G.connectedComponentMk v = c)
      (Classical.decPred _) Finset.univ).card = L.length := by
    have h1 : (@Finset.filter V (fun v : V => G.connectedComponentMk v = c)
        (Classical.decPred _) Finset.univ) = L.toFinset := by
      rw [← hcomp_eq]; ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hcv : c = G.connectedComponentMk v₀ := hv₀.symm
      rw [hcv]
    rw [h1, List.toFinset_card_of_nodup hnd]
  change Odd (@Finset.filter V (fun v : V => G.connectedComponentMk v = c)
      (Classical.decPred _) Finset.univ).card
  rw [hcomp_card]
  -- Parity alternates along `L`, starting and ending at `false`, so `L.length` is odd!
  have hp_head : parity (L.head hne) = false := by
    cases hp : parity (L.head hne)
    · rfl
    · rcases htrue_in _ hp with ⟨u, hu⟩; exact absurd hu (hsrc u)
  have hp_last : parity (L.getLast hne) = false := by
    cases hp : parity (L.getLast hne)
    · rfl
    · rcases htrue_out _ hp with ⟨w, hw⟩; exact absurd hw (hsnk w)
  have hp_idx : ∀ (i : ℕ) (hi : i < L.length), parity (L[i]'hi) = decide (i % 2 = 1) := by
    intro i
    induction i with
    | zero =>
      intro hi
      have : L[0]'hi = L.head hne := (List.head_eq_getElem hne).symm
      rw [this, hp_head]; rfl
    | succ k ih =>
      intro hi
      have hprev := ih (by omega)
      have hne_p := hflip _ _ (hch k hi)
      rw [hprev] at hne_p
      cases hmod : k % 2 with
      | zero =>
        have hk1 : (k + 1) % 2 = 1 := by omega
        simp only [hmod, hk1, Nat.zero_ne_one, decide_false, decide_true] at hne_p ⊢
        cases hp : parity (L[k + 1]'hi)
        · exact absurd hp.symm hne_p
        · rfl
      | succ r =>
        have hr : r = 0 := by omega
        subst hr
        have hk1 : (k + 1) % 2 = 0 := by omega
        simp only [hmod, hk1, Nat.zero_ne_one, decide_true, decide_false] at hne_p ⊢
        cases hp : parity (L[k + 1]'hi)
        · rfl
        · exact absurd hp.symm hne_p
  have hpos : 0 < L.length := List.length_pos_iff.mpr hne
  have hlast_eq := hp_idx (L.length - 1) (by omega)
  rw [← List.getLast_eq_getElem hne, hp_last] at hlast_eq
  have heven : (L.length - 1) % 2 = 0 := by
    have hne1 : (L.length - 1) % 2 ≠ 1 := by
      intro h1; rw [h1] at hlast_eq; simp at hlast_eq
    omega
  exact ⟨(L.length - 1) / 2, by omega⟩

end EvenSContractionHelpers

/-! ## Proof of Section 4.1 In-Text Claim (`claim_4_even_s_contraction`) -/

theorem claim_4_even_s_contraction_proved {n s : ℕ} [NeZero n] (hs : 4 ≤ s) (_heven : Even s)
    (H₂ : SimpleGraph (Fin n)) (φ₂ : SimpleGraph.cycleGraph n ≃g H₂)
    (i₁ j₁ : Fin n) (hij₁ : i₁ < j₁)
    (M_od : Finset (Sym2 (Fin n))) (f₁ f₂ a₂₁ : Sym2 (Fin n))
    (v₀ v₁ v₂ : Fin n)
    (hf₁_cycle : f₁ = s(φ₂ i₁, φ₂ (i₁ + 1)))
    (hf₂_cycle : f₂ = s(φ₂ j₁, φ₂ (j₁ + 1)))
    (hf₁ : f₁ = s(v₀, v₁)) (ha₂₁ : a₂₁ = s(v₁, v₂))
    (ha₂₁_arc : ∃ k₁ : Fin n, i₁ < k₁ ∧ k₁ < j₁ ∧ a₂₁ = s(φ₂ k₁, φ₂ (k₁ + 1)))
    (hMod_match : IsMatching M_od)
    (hf₁_mem : f₁ ∈ M_od) (_hf₂_mem : f₂ ∈ M_od) (_hf₁₂ : f₁ ≠ f₂)
    (_hdisj_a₂₁_f₂ : Disjoint (Sym2.toFinset a₂₁) (Sym2.toFinset f₂))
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
    (hM'_H2 : ∃ t₂ ∈ M'_A, t₂.2.1 = ⟨0, by omega⟩ ∧
      ∃ k₂ : Fin n, (k₂ < i₁ ∨ j₁ < k₂) ∧
        s(splitA pairs σ_split t₂.1, t₂.2.2) = s(φ₂ k₂, φ₂ (k₂ + 1))) :
    let M_A : Finset (Sym2 (Fin n)) :=
      insert a₂₁ (M'_A.image fun t => s(splitA pairs σ_split t.1, t.2.2))
    IsEvenPathForest M_A M_od ∧
    ∃ a₂₂ ∈ M_A, a₂₂ ≠ a₂₁ ∧ CyclicallyAlternatesOnCycle H₂ {a₂₁, a₂₂} {f₁, f₂} := by
  classical
  let A := splitA pairs σ_split
  let B := splitB pairs σ_split
  let M_A : Finset (Sym2 (Fin n)) := insert a₂₁ (M'_A.image fun t => s(A t.1, t.2.2))
  -- Basic injectivity & disjointness of `A` and `B`:
  have hAB_pair : ∀ i, s(A i, B i) = s((pairs i).1, (pairs i).2) := by
    intro i; unfold A B splitA splitB
    cases σ_split i <;> simp [Sym2.eq_swap]
  have hAB_ne : ∀ i j, A i ≠ B j := by
    intro i j
    unfold A B splitA splitB
    by_cases hij : i = j
    · subst hij; cases σ_split i
      · exact (hpairs_ne i).symm
      · exact hpairs_ne i
    · have hd := hpairs_disj i j hij
      cases σ_split i <;> cases σ_split j <;> simp [hd.1, hd.2.1, hd.2.2.1, hd.2.2.2]
  have hA_inj : Function.Injective A := by
    intro i j heq
    by_contra hne
    have hd := hpairs_disj i j hne
    unfold A splitA at heq
    cases h1 : σ_split i <;> cases h2 : σ_split j <;> simp [h1, h2] at heq
    · exact hd.2.2.2 heq
    · exact hd.2.2.1 heq
    · exact hd.2.1 heq
    · exact hd.1 heq
  have hB_inj : Function.Injective B := by
    intro i j heq
    by_contra hne
    have hd := hpairs_disj i j hne
    unfold B splitB at heq
    cases h1 : σ_split i <;> cases h2 : σ_split j <;> simp [h1, h2] at heq
    · exact hd.1 heq
    · exact hd.2.1 heq
    · exact hd.2.2.1 heq
    · exact hd.2.2.2 heq
  have hA_notU : ∀ i, A i ∉ U_W := by
    intro i; unfold A splitA; cases σ_split i <;> simp [(hU_disj i).1, (hU_disj i).2]
  have hB_notU : ∀ i, B i ∉ U_W := by
    intro i; unfold B splitB; cases σ_split i <;> simp [(hU_disj i).1, (hU_disj i).2]
  -- Every `i : Fin (s - 1)` has a UNIQUE triple in `M'_A`:
  have hM'_cov : ∀ i : Fin (s - 1), ∃! t, t ∈ M'_A ∧ t.1 = i := by
    have hinj_img : (M'_A.image Prod.fst).card = M'_A.card :=
      Finset.card_image_of_injOn fun t₁ ht₁ t₂ ht₂ heq => by
        by_contra hne; exact (hM'_inj t₁ ht₁ t₂ ht₂ hne).1 heq
    have hsub_eq : M'_A.image Prod.fst = Finset.univ := by
      apply Finset.eq_univ_of_card
      rw [hinj_img, hM'_card, Fintype.card_fin]
    intro i
    have hi : i ∈ M'_A.image Prod.fst := hsub_eq ▸ Finset.mem_univ i
    rcases Finset.mem_image.mp hi with ⟨t, ht, ht1⟩
    exact ⟨t, ⟨ht, ht1⟩, fun t' ⟨ht', ht'1⟩ => by
      by_contra hne; exact (hM'_inj t' ht' t ht hne).1 (ht'1.trans ht1.symm)⟩
  -- Basic facts about `v₀, v₁, v₂`:
  have hv₀_ne_v₁ : v₀ ≠ v₁ := by
    have hnd := hMod_match.1 f₁ hf₁_mem
    rw [hf₁, Sym2.mk_isDiag_iff] at hnd
    exact hnd
  have hv₁_ne_v₂ : v₁ ≠ v₂ := by
    rcases ha₂₁_arc with ⟨k₁, hk1, hk2, hark⟩
    have hn3 : 3 ≤ n := by have := i₁.2; have := k₁.2; have := j₁.2; omega
    have hne : k₁ ≠ k₁ + 1 := by
      intro heq
      have hval := congrArg Fin.val heq
      have h1 : (1 : Fin n).1 = 1 := by change 1 % n = 1; exact Nat.mod_eq_of_lt (by omega)
      rw [Fin.val_add, h1] at hval
      have := k₁.2
      by_cases hlt : k₁.1 + 1 < n
      · rw [Nat.mod_eq_of_lt hlt] at hval; omega
      · have : k₁.1 + 1 = n := by omega
        rw [this, Nat.mod_self] at hval; omega
    have hnd : ¬ a₂₁.IsDiag := by
      rw [hark, Sym2.mk_isDiag_iff]
      exact fun heq => hne (φ₂.injective heq)
    rw [ha₂₁, Sym2.mk_isDiag_iff] at hnd
    exact hnd
  -- `v₁` and `v₂` are disjoint from all `pairs` endpoints and `U_W`:
  have hv12_disj_pairs : ∀ i : Fin (s - 1),
      v₁ ≠ (pairs i).1 ∧ v₁ ≠ (pairs i).2 ∧ v₂ ≠ (pairs i).1 ∧ v₂ ≠ (pairs i).2 ∧
      v₁ ∉ U_W ∧ v₂ ∉ U_W := by
    rcases hcontract with ⟨hv2_free, hMod_er, _, hv1U, hv2U⟩ |
      ⟨a_j, f_j, i₀, hfj, hfj_mem, hfj_f1, _, hpi0, hMod_er, _, hv1U, hv2U, _⟩
    · intro i
      have hpi_mem : s((pairs i).1, (pairs i).2) ∈ M_od.erase f₁ := (hMod_er _).mpr ⟨i, rfl⟩
      have hpi_Mod : s((pairs i).1, (pairs i).2) ∈ M_od := Finset.mem_of_mem_erase hpi_mem
      have hpi_ne : s((pairs i).1, (pairs i).2) ≠ f₁ := Finset.ne_of_mem_erase hpi_mem
      have hv1_f1 : v₁ ∈ f₁ := by rw [hf₁]; simp
      have hv1_not : v₁ ∉ s((pairs i).1, (pairs i).2) :=
        hMod_match.2 f₁ hf₁_mem _ hpi_Mod hpi_ne.symm v₁ hv1_f1
      have hv2_not : v₂ ∉ s((pairs i).1, (pairs i).2) := by
        intro hm
        apply hv2_free
        exact Finset.mem_biUnion.mpr ⟨s((pairs i).1, (pairs i).2), hpi_Mod, Sym2.mem_toFinset.mpr hm⟩
      simp only [Sym2.mem_iff] at hv1_not hv2_not
      push Not at hv1_not hv2_not
      exact ⟨hv1_not.1, hv1_not.2, hv2_not.1, hv2_not.2, hv1U, hv2U⟩
    · intro i
      by_cases hi0 : i = i₀
      · subst hi0
        rw [hpi0]
        have hvfj_disj : v₁ ∉ f_j :=
          hMod_match.2 f₁ hf₁_mem f_j hfj_mem hfj_f1.symm v₁ (by rw [hf₁]; simp)
        have haj_ne_v2 : a_j ≠ v₂ := by
          have := hMod_match.1 f_j hfj_mem; rw [hfj, Sym2.mk_isDiag_iff] at this; exact this
        rw [hfj, Sym2.mem_iff] at hvfj_disj; push Not at hvfj_disj
        exact ⟨hv₀_ne_v₁.symm, hvfj_disj.1, hv₂_ne_v₀, haj_ne_v2.symm, hv1U, hv2U⟩
      · have hpi_mem : s((pairs i).1, (pairs i).2) ∈ (M_od.erase f₁).erase f_j :=
          (hMod_er _).mpr ⟨i, hi0, rfl⟩
        have hpi_ne_fj : s((pairs i).1, (pairs i).2) ≠ f_j := Finset.ne_of_mem_erase hpi_mem
        have hpi_er1 : s((pairs i).1, (pairs i).2) ∈ M_od.erase f₁ := Finset.mem_of_mem_erase hpi_mem
        have hpi_ne_f1 : s((pairs i).1, (pairs i).2) ≠ f₁ := Finset.ne_of_mem_erase hpi_er1
        have hpi_Mod : s((pairs i).1, (pairs i).2) ∈ M_od := Finset.mem_of_mem_erase hpi_er1
        have hv1_not : v₁ ∉ s((pairs i).1, (pairs i).2) :=
          hMod_match.2 f₁ hf₁_mem _ hpi_Mod hpi_ne_f1.symm v₁ (by rw [hf₁]; simp)
        have hv2_not : v₂ ∉ s((pairs i).1, (pairs i).2) :=
          hMod_match.2 f_j hfj_mem _ hpi_Mod hpi_ne_fj.symm v₂ (by rw [hfj]; simp)
        simp only [Sym2.mem_iff] at hv1_not hv2_not; push Not at hv1_not hv2_not
        exact ⟨hv1_not.1, hv1_not.2, hv2_not.1, hv2_not.2, hv1U, hv2U⟩
  have hv12_notAB : ∀ i : Fin (s - 1), v₁ ≠ A i ∧ v₁ ≠ B i ∧ v₂ ≠ A i ∧ v₂ ≠ B i := by
    intro i
    have h := hv12_disj_pairs i
    unfold A B splitA splitB
    cases σ_split i <;> simp [h.1, h.2.1, h.2.2.1, h.2.2.2.1]
  have hA_ne_dst : ∀ t ∈ M'_A, ∀ i : Fin (s - 1), A i ≠ t.2.2 := by
    intro t ht i
    rcases hM'_dst t ht with hU | ⟨j, _, hB⟩
    · intro heq; exact hA_notU i (heq ▸ hU)
    · rw [hB]; exact hAB_ne i j
  have hv12_ne_dst : ∀ t ∈ M'_A, v₁ ≠ t.2.2 ∧ v₂ ≠ t.2.2 := by
    intro t ht
    rcases hM'_dst t ht with hU | ⟨j, _, hB⟩
    · have h0 := hv12_disj_pairs ⟨0, by omega⟩
      exact ⟨fun heq => h0.2.2.2.2.1 (heq ▸ hU), fun heq => h0.2.2.2.2.2 (heq ▸ hU)⟩
    · rw [hB]; exact ⟨(hv12_notAB j).2.1, (hv12_notAB j).2.2.2⟩
  -- Part B: Cyclically alternating `a₂₂ ∈ M_A`:
  have hpartB : ∃ a₂₂ ∈ M_A, a₂₂ ≠ a₂₁ ∧ CyclicallyAlternatesOnCycle H₂ {a₂₁, a₂₂} {f₁, f₂} := by
    rcases hM'_H2 with ⟨t₂, ht₂, _, k₂, hk₂_side, ha₂₂_eq⟩
    rcases ha₂₁_arc with ⟨k₁, hik1, hk1j, ha₂₁_eq⟩
    let a₂₂ : Sym2 (Fin n) := s(A t₂.1, t₂.2.2)
    refine ⟨a₂₂, Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ ht₂), (hM'_no_forb t₂ ht₂).2, ?_⟩
    rcases hk₂_side with hk2_lt | hk2_gt
    · refine ⟨φ₂, k₂, k₁, i₁, j₁, lt_trans hk2_lt hik1, hij₁,
        Or.inl ⟨hk2_lt, hik1, hk1j⟩, ?_, ?_⟩
      · dsimp only [a₂₂, A]; rw [ha₂₁_eq, ← ha₂₂_eq]; ext e; simp [or_comm]
      · rw [hf₁_cycle, hf₂_cycle]
    · refine ⟨φ₂, k₁, k₂, i₁, j₁, lt_trans hk1j hk2_gt, hij₁,
        Or.inr ⟨hik1, hk1j, hk2_gt⟩, ?_, ?_⟩
      · dsimp only [a₂₂, A]; rw [ha₂₁_eq, ← ha₂₂_eq]
      · rw [hf₁_cycle, hf₂_cycle]
  -- Part A1: `Disjoint M_A M_od` and `IsMatching M_A`:
  have hdisj_MA_Mod : Disjoint M_A M_od := by
    rw [Finset.disjoint_left]
    intro e he
    rcases Finset.mem_insert.mp he with rfl | himg
    · exact ha₂₁_not_Mod
    · rcases Finset.mem_image.mp himg with ⟨t, ht, rfl⟩
      exact (hM'_no_forb t ht).1
  have hMA_match : IsMatching M_A := by
    refine ⟨?_, ?_⟩
    · intro e he
      rcases Finset.mem_insert.mp he with rfl | himg
      · rw [ha₂₁, Sym2.mk_isDiag_iff]; exact hv₁_ne_v₂
      · rcases Finset.mem_image.mp himg with ⟨t, ht, rfl⟩
        rw [Sym2.mk_isDiag_iff]; exact hA_ne_dst t ht t.1
    · intro e₁ he₁ e₂ he₂ hne v hv₁ hv₂
      rcases Finset.mem_insert.mp he₁ with rfl | himg1
      · rcases Finset.mem_insert.mp he₂ with rfl | himg2
        · exact hne rfl
        · rcases Finset.mem_image.mp himg2 with ⟨t, ht, rfl⟩
          rw [ha₂₁, Sym2.mem_iff] at hv₁
          rw [Sym2.mem_iff] at hv₂
          rcases hv₁ with rfl | rfl <;> rcases hv₂ with h | h
          · exact (hv12_notAB t.1).1 h
          · exact (hv12_ne_dst t ht).1 h
          · exact (hv12_notAB t.1).2.2.1 h
          · exact (hv12_ne_dst t ht).2 h
      · rcases Finset.mem_image.mp himg1 with ⟨t₁, ht₁, rfl⟩
        rcases Finset.mem_insert.mp he₂ with rfl | himg2
        · rw [ha₂₁, Sym2.mem_iff] at hv₂
          rw [Sym2.mem_iff] at hv₁
          rcases hv₂ with rfl | rfl <;> rcases hv₁ with h | h
          · exact (hv12_notAB t₁.1).1 h
          · exact (hv12_ne_dst t₁ ht₁).1 h
          · exact (hv12_notAB t₁.1).2.2.1 h
          · exact (hv12_ne_dst t₁ ht₁).2 h
        · rcases Finset.mem_image.mp himg2 with ⟨t₂, ht₂, rfl⟩
          have htne : t₁ ≠ t₂ := fun h => hne (by subst h; rfl)
          have hinj := hM'_inj t₁ ht₁ t₂ ht₂ htne
          rw [Sym2.mem_iff] at hv₁ hv₂
          rcases hv₁ with rfl | rfl <;> rcases hv₂ with h | h
          · exact hinj.1 (hA_inj h)
          · exact hA_ne_dst t₂ ht₂ t₁.1 h
          · exact (hA_ne_dst t₁ ht₁ t₂.1 h.symm)
          · exact hinj.2.2 h
  -- Part A2: Build functional acyclic digraph `D` orienting `graphOfEdges (M_A ∪ M_od)` + bipartition `parity`!
  have hpartA_forest : (graphOfEdges (M_A ∪ M_od)).IsAcyclic ∧
      ∀ c : (graphOfEdges (M_A ∪ M_od)).ConnectedComponent,
        Odd (Finset.univ.filter fun v : Fin n =>
          (graphOfEdges (M_A ∪ M_od)).connectedComponentMk v = c).card := by
    -- Helper: lift any directed walk on `M'_A` + `pairs` back to `directedUnionGraph B M'_A`:
    let DU := Tripartite3Graph.directedUnionGraph B M'_A
    have hDU_step_pair : ∀ i : Fin (s - 1), DU.Adj (Sum.inr (B i)) (Sum.inl i) := fun _ => rfl
    have hDU_step_M : ∀ t ∈ M'_A, DU.Adj (Sum.inl t.1) (Sum.inr t.2.2) := fun t ht => ⟨t.2.1, ht⟩
    -- Split by the two contraction cases in `hcontract`:
    rcases hcontract with ⟨hv2_free, hMod_er, hv0U, hv1U, hv2U⟩ |
      ⟨a_j, f_j, i₀, hfj, hfj_mem, hfj_f1, hfj_f2, hpi0, hMod_er, hv0U, hv1U, hv2U, hajU⟩
    · -- CASE 1: `v₂ ∉ V(M_od)`, `v₀ ∈ U_W`:
      -- Arcs: `B i → A i`, `A t.1 → t.2.2` (`t ∈ M'_A`), `v₀ → v₁`, `v₁ → v₂`.
      let D : Digraph (Fin n) := {
        Adj := fun u v =>
          (∃ i : Fin (s - 1), u = B i ∧ v = A i) ∨
          (∃ t ∈ M'_A, u = A t.1 ∧ v = t.2.2) ∨
          (u = v₀ ∧ v = v₁) ∨ (u = v₁ ∧ v = v₂)
        loopless := by
          intro v hv
          rcases hv with ⟨i, rfl, h⟩ | ⟨t, ht, rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩
          · exact (hAB_ne i i) h.symm
          · exact hA_ne_dst t ht t.1 h
          · exact hv₀_ne_v₁ h
          · exact hv₁_ne_v₂ h
      }
      have hUnd : D.underlying = graphOfEdges (M_A ∪ M_od) := by
        ext u v
        simp only [Digraph.underlying, graphOfEdges, Finset.mem_union]
        constructor
        · intro h
          have hdir : ∀ x y, D.Adj x y → x ≠ y ∧ (s(x, y) ∈ M_A ∨ s(x, y) ∈ M_od) := by
            intro x y hxy
            rcases hxy with ⟨i, rfl, rfl⟩ | ⟨t, ht, rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · refine ⟨(hAB_ne i i).symm, Or.inr ?_⟩
              rw [Sym2.eq_swap, hAB_pair i]
              exact Finset.mem_of_mem_erase ((hMod_er _).mpr ⟨i, rfl⟩)
            · exact ⟨hA_ne_dst t ht t.1, Or.inl (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ ht))⟩
            · exact ⟨hv₀_ne_v₁, Or.inr (hf₁ ▸ hf₁_mem)⟩
            · exact ⟨hv₁_ne_v₂, Or.inl (ha₂₁ ▸ Finset.mem_insert_self _ _)⟩
          rcases h with h | h
          · exact hdir u v h
          · have ⟨hne, hm⟩ := hdir v u h
            exact ⟨hne.symm, by simpa [Sym2.eq_swap] using hm⟩
        · rintro ⟨hne, hMA | hMod⟩
          · rcases Finset.mem_insert.mp hMA with h | himg
            · rw [ha₂₁] at h
              rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact Or.inl (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))
              · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))
            · rcases Finset.mem_image.mp himg with ⟨t, ht, heq⟩
              rcases Sym2.eq_iff.mp heq with ⟨hu, hv⟩ | ⟨hu, hv⟩
              · exact Or.inl (Or.inr (Or.inl ⟨t, ht, hu.symm, hv.symm⟩))
              · exact Or.inr (Or.inr (Or.inl ⟨t, ht, hu.symm, hv.symm⟩))
          · by_cases heq1 : s(u, v) = f₁
            · rw [hf₁] at heq1
              rcases Sym2.eq_iff.mp heq1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact Or.inl (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
              · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
            · rcases (hMod_er _).mp (Finset.mem_erase.mpr ⟨heq1, hMod⟩) with ⟨i, hi⟩
              rw [← hAB_pair i] at hi
              rcases Sym2.eq_iff.mp hi with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact Or.inr (Or.inl ⟨i, rfl, rfl⟩)
              · exact Or.inl (Or.inl ⟨i, rfl, rfl⟩)
      have hOut : ∀ u x₁ x₂, D.Adj u x₁ → D.Adj u x₂ → x₁ = x₂ := by
        intro u x₁ x₂ h1 h2
        rcases h1 with ⟨i₁, rfl, rfl⟩ | ⟨t₁, ht₁, rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rcases h2 with ⟨i₂, heq, rfl⟩ | ⟨t₂, _, heq, rfl⟩ | ⟨heq, rfl⟩ | ⟨heq, rfl⟩
          · rw [hB_inj heq]
          · exact absurd heq.symm (hAB_ne t₂.1 i₁)
          · exact absurd (heq ▸ hv0U) (hB_notU i₁)
          · exact absurd heq.symm (hv12_notAB i₁).2.1
        · rcases h2 with ⟨i₂, heq, rfl⟩ | ⟨t₂, ht₂, heq, rfl⟩ | ⟨heq, rfl⟩ | ⟨heq, rfl⟩
          · exact absurd heq (hAB_ne t₁.1 i₂)
          · have hi := hA_inj heq
            have ht : t₁ = t₂ := by
              by_contra hne; exact (hM'_inj t₁ ht₁ t₂ ht₂ hne).1 hi
            subst ht; rfl
          · exact absurd (heq ▸ hv0U) (hA_notU t₁.1)
          · exact absurd heq.symm (hv12_notAB t₁.1).1
        · rcases h2 with ⟨i₂, heq, rfl⟩ | ⟨t₂, _, heq, rfl⟩ | ⟨_, rfl⟩ | ⟨heq, rfl⟩
          · exact absurd (heq ▸ hv0U) (hB_notU i₂)
          · exact absurd (heq ▸ hv0U) (hA_notU t₂.1)
          · rfl
          · exact absurd heq hv₀_ne_v₁
        · rcases h2 with ⟨i₂, heq, rfl⟩ | ⟨t₂, _, heq, rfl⟩ | ⟨heq, rfl⟩ | ⟨_, rfl⟩
          · exact absurd heq (hv12_notAB i₂).2.1
          · exact absurd heq (hv12_notAB t₂.1).1
          · exact absurd heq.symm hv₀_ne_v₁
          · rfl
      have hIn : ∀ u₁ u₂ v, D.Adj u₁ v → D.Adj u₂ v → u₁ = u₂ := by
        intro u₁ u₂ v h1 h2
        rcases h1 with ⟨i₁, rfl, rfl⟩ | ⟨t₁, ht₁, rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rcases h2 with ⟨i₂, rfl, heq⟩ | ⟨t₂, ht₂, rfl, heq⟩ | ⟨rfl, heq⟩ | ⟨rfl, heq⟩
          · rw [hA_inj heq]
          · exact absurd heq (hA_ne_dst t₂ ht₂ i₁)
          · exact absurd heq.symm (hv12_notAB i₁).1
          · exact absurd heq.symm (hv12_notAB i₁).2.2.1
        · rcases h2 with ⟨i₂, rfl, heq⟩ | ⟨t₂, ht₂, rfl, heq⟩ | ⟨rfl, heq⟩ | ⟨rfl, heq⟩
          · exact absurd heq.symm (hA_ne_dst t₁ ht₁ i₂)
          · have ht : t₁ = t₂ := by
              by_contra hne; exact (hM'_inj t₁ ht₁ t₂ ht₂ hne).2.2 heq
            subst ht; rfl
          · exact absurd heq.symm (hv12_ne_dst t₁ ht₁).1
          · exact absurd heq.symm (hv12_ne_dst t₁ ht₁).2
        · rcases h2 with ⟨i₂, rfl, heq⟩ | ⟨t₂, ht₂, rfl, heq⟩ | ⟨rfl, _⟩ | ⟨rfl, heq⟩
          · exact absurd heq (hv12_notAB i₂).1
          · exact absurd heq (hv12_ne_dst t₂ ht₂).1
          · rfl
          · exact absurd heq hv₁_ne_v₂
        · rcases h2 with ⟨i₂, rfl, heq⟩ | ⟨t₂, ht₂, rfl, heq⟩ | ⟨rfl, heq⟩ | ⟨rfl, _⟩
          · exact absurd heq (hv12_notAB i₂).2.2.1
          · exact absurd heq (hv12_ne_dst t₂ ht₂).2
          · exact absurd heq.symm hv₁_ne_v₂
          · rfl
      -- Acyclicity of `D`: map non-`{v₁, v₂}` vertices into `Fin (s - 1) ⊕ Fin n`:
      have hv2_no_out : ∀ w, ¬ D.Adj v₂ w := by
        intro w hw
        rcases hw with ⟨i, heq, _⟩ | ⟨t, _, heq, _⟩ | ⟨heq, _⟩ | ⟨heq, _⟩
        · exact (hv12_notAB i).2.2.2 heq
        · exact (hv12_notAB t.1).2.2.1 heq
        · exact hv₂_ne_v₀ heq
        · exact hv₁_ne_v₂ heq.symm
      have hAcyc : ∀ v : Fin n, ¬ Relation.TransGen D.Adj v v := by
        let φ : Fin n → Fin (s - 1) ⊕ Fin n := fun x =>
          if h : ∃ i, x = A i then Sum.inl (Classical.choose h) else Sum.inr x
        have hφ_A : ∀ i, φ (A i) = Sum.inl i := by
          intro i
          have h : ∃ j, A i = A j := ⟨i, rfl⟩
          simp only [φ, h, ↓reduceDIte]
          exact congrArg Sum.inl (hA_inj (Classical.choose_spec h).symm)
        have hφ_notA : ∀ x, (∀ i, x ≠ A i) → φ x = Sum.inr x := by
          intro x hx
          have h : ¬ ∃ i, x = A i := by push Not; exact hx
          simp only [φ, h, ↓reduceDIte]
        have hstep_map : ∀ u v, D.Adj u v → u ≠ v₀ → u ≠ v₁ → DU.Adj (φ u) (φ v) := by
          intro u v huv hu0 hu1
          rcases huv with ⟨i, rfl, rfl⟩ | ⟨t, ht, rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · rw [hφ_notA (B i) (fun j => (hAB_ne j i).symm), hφ_A i]
            exact hDU_step_pair i
          · rw [hφ_A t.1, hφ_notA t.2.2 (fun j => (hA_ne_dst t ht j).symm)]
            exact hDU_step_M t ht
          · exact absurd rfl hu0
          · exact absurd rfl hu1
        have hno_v0_out : ∀ x, Relation.TransGen D.Adj v₀ x → x = v₁ ∨ x = v₂ := by
          intro x hx
          induction hx with
          | @single y h =>
            have : y = v₁ := hOut v₀ y v₁ h (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
            exact Or.inl this
          | @tail b c _ hstep ih =>
            rcases ih with hb | hb
            · rw [hb] at hstep
              have : c = v₂ := hOut v₁ c v₂ hstep (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))
              exact Or.inr this
            · rw [hb] at hstep; exact absurd hstep (hv2_no_out c)
        have hno_v1_out : ∀ x, Relation.TransGen D.Adj v₁ x → x = v₂ := by
          intro x hx
          induction hx with
          | single h => exact hOut v₁ _ v₂ h (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))
          | tail _ hstep ih => rw [ih] at hstep; exact absurd hstep (hv2_no_out _)
        have htr_rtr : ∀ {a b c : Fin n}, Relation.TransGen D.Adj a b →
            Relation.ReflTransGen D.Adj b c → Relation.TransGen D.Adj a c := by
          intro a b c hab hbc
          induction hbc with
          | refl => exact hab
          | tail _ h ih => exact Relation.TransGen.tail ih h
        have hnot_cyc : ∀ x, Relation.TransGen D.Adj x x → x ≠ v₀ ∧ x ≠ v₁ := by
          intro x hxx
          refine ⟨?_, ?_⟩
          · intro hx0; rw [hx0] at hxx; rcases hno_v0_out v₀ hxx with h | h
            · exact hv₀_ne_v₁ h
            · exact hv₂_ne_v₀ h.symm
          · intro hx1; rw [hx1] at hxx; exact hv₁_ne_v₂ (hno_v1_out v₁ hxx)
        have htr_map : ∀ {u w}, Relation.TransGen D.Adj u w →
            Relation.ReflTransGen D.Adj w u → Relation.TransGen DU.Adj (φ u) (φ w) := by
          intro u w huw
          induction huw with
          | @single b h =>
            intro hwu
            have hu_cyc : Relation.TransGen D.Adj u u := htr_rtr (Relation.TransGen.single h) hwu
            have hu := hnot_cyc u hu_cyc
            exact Relation.TransGen.single (hstep_map u b h hu.1 hu.2)
          | @tail b c hub hbc ih =>
            intro hcu
            have hbu : Relation.ReflTransGen D.Adj b u := Relation.ReflTransGen.head hbc hcu
            have hb_cyc : Relation.TransGen D.Adj b b :=
              htr_rtr (Relation.TransGen.single hbc) (hcu.trans hub.to_reflTransGen)
            have hb := hnot_cyc b hb_cyc
            exact Relation.TransGen.tail (ih hbu) (hstep_map b c hbc hb.1 hb.2)
        intro v hvv
        exact hM'_acyc (φ v) (htr_map hvv Relation.ReflTransGen.refl)
      let parity : Fin n → Bool := fun x => decide ((∃ i : Fin (s - 1), x = A i) ∨ x = v₁)
      have hflip : ∀ u v, D.Adj u v → parity u ≠ parity v := by
        intro u v huv
        rcases huv with ⟨i, hu, hv⟩ | ⟨t, ht, hu, hv⟩ | ⟨hu, hv⟩ | ⟨hu, hv⟩
        · rw [hu, hv]
          have h1 : parity (B i) = false := by
            simp only [parity, decide_eq_false_iff_not]; push Not
            exact ⟨fun j => (hAB_ne j i).symm, (hv12_notAB i).2.1.symm⟩
          have h2 : parity (A i) = true := by simp [parity]
          rw [h1, h2]; decide
        · rw [hu, hv]
          have h1 : parity (A t.1) = true := by simp [parity]
          have h2 : parity t.2.2 = false := by
            simp only [parity, decide_eq_false_iff_not]; push Not
            exact ⟨fun j => (hA_ne_dst t ht j).symm, (hv12_ne_dst t ht).1.symm⟩
          rw [h1, h2]; decide
        · rw [hu, hv]
          have h1 : parity v₀ = false := by
            simp only [parity, decide_eq_false_iff_not]; push Not
            exact ⟨fun j h => hA_notU j (h ▸ hv0U), hv₀_ne_v₁⟩
          have h2 : parity v₁ = true := by simp [parity]
          rw [h1, h2]; decide
        · rw [hu, hv]
          have h1 : parity v₁ = true := by simp [parity]
          have h2 : parity v₂ = false := by
            simp only [parity, decide_eq_false_iff_not]; push Not
            exact ⟨fun j => (hv12_notAB j).2.2.1, hv₁_ne_v₂.symm⟩
          rw [h1, h2]; decide
      have htrue_in : ∀ v, parity v = true → ∃ u, D.Adj u v := by
        intro v hv
        simp only [parity, decide_eq_true_eq] at hv
        rcases hv with ⟨i, rfl⟩ | rfl
        · exact ⟨B i, Or.inl ⟨i, rfl, rfl⟩⟩
        · exact ⟨v₀, Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩
      have htrue_out : ∀ v, parity v = true → ∃ w, D.Adj v w := by
        intro v hv
        simp only [parity, decide_eq_true_eq] at hv
        rcases hv with ⟨i, rfl⟩ | rfl
        · rcases hM'_cov i with ⟨t, ⟨ht, rfl⟩, _⟩
          exact ⟨t.2.2, Or.inr (Or.inl ⟨t, ht, rfl, rfl⟩)⟩
        · exact ⟨v₂, Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))⟩
      exact odd_components_and_acyclic_of_functional_digraph D (graphOfEdges (M_A ∪ M_od))
        hUnd hAcyc hOut hIn parity hflip htrue_in htrue_out
    · -- CASE 2: `f_j = s(a_j, v₂) ∈ M_od`, `pairs i₀ = (v₀, a_j)`:
      let mid1 : Fin n := if σ_split i₀ then v₂ else v₁
      let mid2 : Fin n := if σ_split i₀ then v₁ else v₂
      have hmid_ne : mid1 ≠ mid2 := by
        dsimp only [mid1, mid2]; cases σ_split i₀
        · exact hv₁_ne_v₂
        · exact hv₁_ne_v₂.symm
      have hmid_notAB : ∀ i : Fin (s - 1),
          mid1 ≠ A i ∧ mid1 ≠ B i ∧ mid2 ≠ A i ∧ mid2 ≠ B i := by
        intro i; have h := hv12_notAB i
        dsimp only [mid1, mid2]; cases σ_split i₀ <;> simp [h]
      have hmid_ne_dst : ∀ t ∈ M'_A, mid1 ≠ t.2.2 ∧ mid2 ≠ t.2.2 := by
        intro t ht; have h := hv12_ne_dst t ht
        dsimp only [mid1, mid2]; cases σ_split i₀ <;> simp [h]
      have hchain_edges :
          s(B i₀, mid1) ∈ ({f₁, f_j} : Finset (Sym2 (Fin n))) ∧
          s(mid1, mid2) = a₂₁ ∧
          s(mid2, A i₀) ∈ ({f₁, f_j} : Finset (Sym2 (Fin n))) ∧
          ({s(B i₀, mid1), s(mid2, A i₀)} : Finset (Sym2 (Fin n))) = {f₁, f_j} := by
        dsimp only [A, B, splitA, splitB, mid1, mid2]
        rw [hpi0]
        cases hσ : σ_split i₀
        · simp only [Bool.false_eq_true, ↓reduceIte, hf₁, hfj, ha₂₁]
          refine ⟨by simp, trivial, by simp [Sym2.eq_swap], ?_⟩
          ext e; simp [Sym2.eq_swap]
        · simp only [↓reduceIte, hf₁, hfj, ha₂₁]
          refine ⟨by simp, Sym2.eq_swap, by simp [Sym2.eq_swap], ?_⟩
          ext e; simp [Sym2.eq_swap, or_comm]
      let D : Digraph (Fin n) := {
        Adj := fun u v =>
          (∃ i : Fin (s - 1), i ≠ i₀ ∧ u = B i ∧ v = A i) ∨
          (∃ t ∈ M'_A, u = A t.1 ∧ v = t.2.2) ∨
          (u = B i₀ ∧ v = mid1) ∨ (u = mid1 ∧ v = mid2) ∨ (u = mid2 ∧ v = A i₀)
        loopless := by
          intro v hv
          rcases hv with ⟨i, _, rfl, h⟩ | ⟨t, ht, rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩
          · exact (hAB_ne i i) h.symm
          · exact hA_ne_dst t ht t.1 h
          · exact (hmid_notAB i₀).2.1 h.symm
          · exact hmid_ne h
          · exact (hmid_notAB i₀).2.2.1 h
      }
      have hUnd : D.underlying = graphOfEdges (M_A ∪ M_od) := by
        ext u v
        simp only [Digraph.underlying, graphOfEdges, Finset.mem_union]
        constructor
        · intro h
          have hdir : ∀ x y, D.Adj x y → x ≠ y ∧ (s(x, y) ∈ M_A ∨ s(x, y) ∈ M_od) := by
            intro x y hxy
            rcases hxy with ⟨i, hi0, rfl, rfl⟩ | ⟨t, ht, rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · refine ⟨(hAB_ne i i).symm, Or.inr ?_⟩
              rw [Sym2.eq_swap, hAB_pair i]
              exact Finset.mem_of_mem_erase (Finset.mem_of_mem_erase ((hMod_er _).mpr ⟨i, hi0, rfl⟩))
            · exact ⟨hA_ne_dst t ht t.1, Or.inl (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ ht))⟩
            · refine ⟨(hmid_notAB i₀).2.1.symm, Or.inr ?_⟩
              rcases Finset.mem_insert.mp hchain_edges.1 with h1 | h2
              · exact h1.symm ▸ hf₁_mem
              · rw [Finset.mem_singleton] at h2; exact h2.symm ▸ hfj_mem
            · exact ⟨hmid_ne, Or.inl (hchain_edges.2.1 ▸ Finset.mem_insert_self _ _)⟩
            · refine ⟨(hmid_notAB i₀).2.2.1, Or.inr ?_⟩
              rcases Finset.mem_insert.mp hchain_edges.2.2.1 with h1 | h2
              · exact h1.symm ▸ hf₁_mem
              · rw [Finset.mem_singleton] at h2; exact h2.symm ▸ hfj_mem
          rcases h with h | h
          · exact hdir u v h
          · have ⟨hne, hm⟩ := hdir v u h
            exact ⟨hne.symm, by simpa [Sym2.eq_swap] using hm⟩
        · rintro ⟨hne, hMA | hMod⟩
          · rcases Finset.mem_insert.mp hMA with h | himg
            · rw [← hchain_edges.2.1] at h
              rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))
              · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))
            · rcases Finset.mem_image.mp himg with ⟨t, ht, heq⟩
              rcases Sym2.eq_iff.mp heq with ⟨hu, hv⟩ | ⟨hu, hv⟩
              · exact Or.inl (Or.inr (Or.inl ⟨t, ht, hu.symm, hv.symm⟩))
              · exact Or.inr (Or.inr (Or.inl ⟨t, ht, hu.symm, hv.symm⟩))
          · by_cases heq12 : s(u, v) = f₁ ∨ s(u, v) = f_j
            · have hmem : s(u, v) ∈ ({s(B i₀, mid1), s(mid2, A i₀)} : Finset (Sym2 (Fin n))) := by
                rw [hchain_edges.2.2.2]; simp [heq12]
              rcases Finset.mem_insert.mp hmem with h1 | h2
              · rcases Sym2.eq_iff.mp h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                · exact Or.inl (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
                · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
              · rw [Finset.mem_singleton] at h2
                rcases Sym2.eq_iff.mp h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))))
                · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))))
            · push Not at heq12
              have hmem : s(u, v) ∈ (M_od.erase f₁).erase f_j :=
                Finset.mem_erase.mpr ⟨heq12.2, Finset.mem_erase.mpr ⟨heq12.1, hMod⟩⟩
              rcases (hMod_er _).mp hmem with ⟨i, hi0, hi⟩
              rw [← hAB_pair i] at hi
              rcases Sym2.eq_iff.mp hi with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact Or.inr (Or.inl ⟨i, hi0, rfl, rfl⟩)
              · exact Or.inl (Or.inl ⟨i, hi0, rfl, rfl⟩)
      have hOut : ∀ u x₁ x₂, D.Adj u x₁ → D.Adj u x₂ → x₁ = x₂ := by
        intro u x₁ x₂ h1 h2
        rcases h1 with ⟨i₁, hi₁, rfl, rfl⟩ | ⟨t₁, ht₁, rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rcases h2 with ⟨i₂, _, heq, rfl⟩ | ⟨t₂, _, heq, rfl⟩ | ⟨heq, rfl⟩ | ⟨heq, rfl⟩ | ⟨heq, rfl⟩
          · rw [hB_inj heq]
          · exact absurd heq.symm (hAB_ne t₂.1 i₁)
          · exact absurd (hB_inj heq) hi₁
          · exact absurd heq.symm (hmid_notAB i₁).2.1
          · exact absurd heq.symm (hmid_notAB i₁).2.2.2
        · rcases h2 with ⟨i₂, _, heq, rfl⟩ | ⟨t₂, ht₂, heq, rfl⟩ | ⟨heq, rfl⟩ | ⟨heq, rfl⟩ | ⟨heq, rfl⟩
          · exact absurd heq (hAB_ne t₁.1 i₂)
          · have hi := hA_inj heq
            have ht : t₁ = t₂ := by by_contra hne; exact (hM'_inj t₁ ht₁ t₂ ht₂ hne).1 hi
            subst ht; rfl
          · exact absurd heq (hAB_ne t₁.1 i₀)
          · exact absurd heq.symm (hmid_notAB t₁.1).1
          · exact absurd heq.symm (hmid_notAB t₁.1).2.2.1
        · rcases h2 with ⟨i₂, hi₂, heq, rfl⟩ | ⟨t₂, _, heq, rfl⟩ | ⟨_, rfl⟩ | ⟨heq, rfl⟩ | ⟨heq, rfl⟩
          · exact absurd (hB_inj heq).symm hi₂
          · exact absurd heq.symm (hAB_ne t₂.1 i₀)
          · rfl
          · exact absurd heq.symm (hmid_notAB i₀).2.1
          · exact absurd heq.symm (hmid_notAB i₀).2.2.2
        · rcases h2 with ⟨i₂, _, heq, rfl⟩ | ⟨t₂, _, heq, rfl⟩ | ⟨heq, rfl⟩ | ⟨_, rfl⟩ | ⟨heq, rfl⟩
          · exact absurd heq (hmid_notAB i₂).2.1
          · exact absurd heq (hmid_notAB t₂.1).1
          · exact absurd heq (hmid_notAB i₀).2.1
          · rfl
          · exact absurd heq hmid_ne
        · rcases h2 with ⟨i₂, _, heq, rfl⟩ | ⟨t₂, _, heq, rfl⟩ | ⟨heq, rfl⟩ | ⟨heq, rfl⟩ | ⟨_, rfl⟩
          · exact absurd heq (hmid_notAB i₂).2.2.2
          · exact absurd heq (hmid_notAB t₂.1).2.2.1
          · exact absurd heq (hmid_notAB i₀).2.2.2
          · exact absurd heq.symm hmid_ne
          · rfl
      have hIn : ∀ u₁ u₂ v, D.Adj u₁ v → D.Adj u₂ v → u₁ = u₂ := by
        intro u₁ u₂ v h1 h2
        rcases h1 with ⟨i₁, hi₁, rfl, rfl⟩ | ⟨t₁, ht₁, rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rcases h2 with ⟨i₂, _, rfl, heq⟩ | ⟨t₂, ht₂, rfl, heq⟩ | ⟨rfl, heq⟩ | ⟨rfl, heq⟩ | ⟨rfl, heq⟩
          · rw [hA_inj heq]
          · exact absurd heq (hA_ne_dst t₂ ht₂ i₁)
          · exact absurd heq.symm (hmid_notAB i₁).1
          · exact absurd heq.symm (hmid_notAB i₁).2.2.1
          · exact absurd (hA_inj heq) hi₁
        · rcases h2 with ⟨i₂, _, rfl, heq⟩ | ⟨t₂, ht₂, rfl, heq⟩ | ⟨rfl, heq⟩ | ⟨rfl, heq⟩ | ⟨rfl, heq⟩
          · exact absurd heq.symm (hA_ne_dst t₁ ht₁ i₂)
          · have ht : t₁ = t₂ := by by_contra hne; exact (hM'_inj t₁ ht₁ t₂ ht₂ hne).2.2 heq
            subst ht; rfl
          · exact absurd heq.symm (hmid_ne_dst t₁ ht₁).1
          · exact absurd heq.symm (hmid_ne_dst t₁ ht₁).2
          · exact absurd heq.symm (hA_ne_dst t₁ ht₁ i₀)
        · rcases h2 with ⟨i₂, _, rfl, heq⟩ | ⟨t₂, ht₂, rfl, heq⟩ | ⟨rfl, _⟩ | ⟨rfl, heq⟩ | ⟨rfl, heq⟩
          · exact absurd heq (hmid_notAB i₂).1
          · exact absurd heq (hmid_ne_dst t₂ ht₂).1
          · rfl
          · exact absurd heq hmid_ne
          · exact absurd heq (hmid_notAB i₀).1
        · rcases h2 with ⟨i₂, _, rfl, heq⟩ | ⟨t₂, ht₂, rfl, heq⟩ | ⟨rfl, heq⟩ | ⟨rfl, _⟩ | ⟨rfl, heq⟩
          · exact absurd heq (hmid_notAB i₂).2.2.1
          · exact absurd heq (hmid_ne_dst t₂ ht₂).2
          · exact absurd heq.symm hmid_ne
          · rfl
          · exact absurd heq (hmid_notAB i₀).2.2.1
        · rcases h2 with ⟨i₂, hi₂, rfl, heq⟩ | ⟨t₂, ht₂, rfl, heq⟩ | ⟨rfl, heq⟩ | ⟨rfl, heq⟩ | ⟨rfl, _⟩
          · exact absurd (hA_inj heq.symm) hi₂
          · exact absurd heq (hA_ne_dst t₂ ht₂ i₀)
          · exact absurd heq.symm (hmid_notAB i₀).1
          · exact absurd heq.symm (hmid_notAB i₀).2.2.1
          · rfl
      -- Acyclicity of Case 2 via collapsing `B i₀ → mid1 → mid2` onto `Sum.inr (B i₀)`:
      have hAcyc : ∀ v : Fin n, ¬ Relation.TransGen D.Adj v v := by
        let φ : Fin n → Fin (s - 1) ⊕ Fin n := fun x =>
          if h : ∃ i, x = A i then Sum.inl (Classical.choose h)
          else if x = mid1 ∨ x = mid2 then Sum.inr (B i₀)
          else Sum.inr x
        have hφ_A : ∀ i, φ (A i) = Sum.inl i := by
          intro i
          have h : ∃ j, A i = A j := ⟨i, rfl⟩
          simp only [φ, h, ↓reduceDIte]
          exact congrArg Sum.inl (hA_inj (Classical.choose_spec h).symm)
        have hφ_mid1 : φ mid1 = Sum.inr (B i₀) := by
          have h1 : ¬ ∃ i, mid1 = A i := by push Not; exact fun i => (hmid_notAB i).1
          simp [φ, h1]
        have hφ_mid2 : φ mid2 = Sum.inr (B i₀) := by
          have h1 : ¬ ∃ i, mid2 = A i := by push Not; exact fun i => (hmid_notAB i).2.2.1
          simp [φ, h1]
        have hφ_plain : ∀ x, (∀ i, x ≠ A i) → x ≠ mid1 → x ≠ mid2 → φ x = Sum.inr x := by
          intro x hA hm1 hm2
          have h1 : ¬ ∃ i, x = A i := by push Not; exact hA
          have h2 : ¬ (x = mid1 ∨ x = mid2) := by push Not; exact ⟨hm1, hm2⟩
          simp only [φ, h1, h2, ↓reduceDIte, ↓reduceIte]
        have hstep_map : ∀ u v, D.Adj u v →
            DU.Adj (φ u) (φ v) ∨ (φ u = φ v ∧ ((u = B i₀ ∧ v = mid1) ∨ (u = mid1 ∧ v = mid2))) := by
          intro u v huv
          rcases huv with ⟨i, _, rfl, rfl⟩ | ⟨t, ht, rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · left
            rw [hφ_plain (B i) (fun j => (hAB_ne j i).symm) (hmid_notAB i).2.1.symm (hmid_notAB i).2.2.2.symm, hφ_A i]
            exact hDU_step_pair i
          · left
            rw [hφ_A t.1, hφ_plain t.2.2 (fun j => (hA_ne_dst t ht j).symm) (hmid_ne_dst t ht).1.symm (hmid_ne_dst t ht).2.symm]
            exact hDU_step_M t ht
          · right
            refine ⟨?_, Or.inl ⟨rfl, rfl⟩⟩
            rw [hφ_plain (B i₀) (fun j => (hAB_ne j i₀).symm) (hmid_notAB i₀).2.1.symm (hmid_notAB i₀).2.2.2.symm, hφ_mid1]
          · right
            exact ⟨by rw [hφ_mid1, hφ_mid2], Or.inr ⟨rfl, rfl⟩⟩
          · left
            rw [hφ_mid2, hφ_A i₀]
            exact hDU_step_pair i₀
        have htr_map : ∀ {u w}, Relation.TransGen D.Adj u w →
            Relation.TransGen DU.Adj (φ u) (φ w) ∨
            ((u = B i₀ ∧ (w = mid1 ∨ w = mid2)) ∨ (u = mid1 ∧ w = mid2)) := by
          intro u w huw
          induction huw with
          | @single b h =>
            rcases hstep_map u b h with hdu | ⟨_, hch⟩
            · exact Or.inl (Relation.TransGen.single hdu)
            · rcases hch with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact Or.inr (Or.inl ⟨rfl, Or.inl rfl⟩)
              · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
          | @tail b c _ hbc ih =>
            rcases ih with hdu_ub | hch_ub
            · rcases hstep_map b c hbc with hdu_bc | ⟨heq_bc, _⟩
              · exact Or.inl (Relation.TransGen.tail hdu_ub hdu_bc)
              · exact Or.inl (heq_bc ▸ hdu_ub)
            · rcases hstep_map b c hbc with hdu_bc | ⟨_, hch_bc⟩
              · have heq_ub : φ u = φ b := by
                  rcases hch_ub with ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl⟩
                  · rw [hφ_plain (B i₀) (fun j => (hAB_ne j i₀).symm) (hmid_notAB i₀).2.1.symm (hmid_notAB i₀).2.2.2.symm, hφ_mid1]
                  · rw [hφ_plain (B i₀) (fun j => (hAB_ne j i₀).symm) (hmid_notAB i₀).2.1.symm (hmid_notAB i₀).2.2.2.symm, hφ_mid2]
                  · rw [hφ_mid1, hφ_mid2]
                exact Or.inl (Relation.TransGen.single (heq_ub ▸ hdu_bc))
              · rcases hch_ub with ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl⟩
                · rcases hch_bc with ⟨h, _⟩ | ⟨_, rfl⟩
                  · exact absurd h (hmid_notAB i₀).2.1
                  · exact Or.inr (Or.inl ⟨rfl, Or.inr rfl⟩)
                · rcases hch_bc with ⟨h, _⟩ | ⟨h, _⟩
                  · exact absurd h (hmid_notAB i₀).2.2.2
                  · exact absurd h.symm hmid_ne
                · rcases hch_bc with ⟨h, _⟩ | ⟨h, _⟩
                  · exact absurd h (hmid_notAB i₀).2.2.2
                  · exact absurd h.symm hmid_ne
        intro v hvv
        rcases htr_map hvv with hdu | hch
        · exact hM'_acyc (φ v) hdu
        · rcases hch with ⟨rfl, h | h⟩ | ⟨rfl, h⟩
          · exact (hmid_notAB i₀).2.1 h.symm
          · exact (hmid_notAB i₀).2.2.2 h.symm
          · exact hmid_ne h
      let parity : Fin n → Bool := fun x => decide ((∃ i : Fin (s - 1), x = A i) ∨ x = mid1)
      have hflip : ∀ u v, D.Adj u v → parity u ≠ parity v := by
        intro u v huv
        rcases huv with ⟨i, _, rfl, rfl⟩ | ⟨t, ht, rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · have hu : parity (B i) = false := by
            simp only [parity, decide_eq_false_iff_not]; push Not
            exact ⟨fun j => (hAB_ne j i).symm, (hmid_notAB i).2.1.symm⟩
          have hv : parity (A i) = true := by simp [parity]
          rw [hu, hv]; decide
        · have hu : parity (A t.1) = true := by simp [parity]
          have hv : parity t.2.2 = false := by
            simp only [parity, decide_eq_false_iff_not]; push Not
            exact ⟨fun j => (hA_ne_dst t ht j).symm, (hmid_ne_dst t ht).1.symm⟩
          rw [hu, hv]; decide
        · have hu : parity (B i₀) = false := by
            simp only [parity, decide_eq_false_iff_not]; push Not
            exact ⟨fun j => (hAB_ne j i₀).symm, (hmid_notAB i₀).2.1.symm⟩
          have hv : parity mid1 = true := by simp [parity]
          rw [hu, hv]; decide
        · have hu : parity mid1 = true := by simp [parity]
          have hv : parity mid2 = false := by
            simp only [parity, decide_eq_false_iff_not]; push Not
            exact ⟨fun j => (hmid_notAB j).2.2.1, hmid_ne.symm⟩
          rw [hu, hv]; decide
        · have hu : parity mid2 = false := by
            simp only [parity, decide_eq_false_iff_not]; push Not
            exact ⟨fun j => (hmid_notAB j).2.2.1, hmid_ne.symm⟩
          have hv : parity (A i₀) = true := by simp [parity]
          rw [hu, hv]; decide
      have htrue_in : ∀ v, parity v = true → ∃ u, D.Adj u v := by
        intro v hv
        simp only [parity, decide_eq_true_eq] at hv
        rcases hv with ⟨i, rfl⟩ | rfl
        · by_cases hi0 : i = i₀
          · subst hi0; exact ⟨mid2, Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))⟩
          · exact ⟨B i, Or.inl ⟨i, hi0, rfl, rfl⟩⟩
        · exact ⟨B i₀, Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩
      have htrue_out : ∀ v, parity v = true → ∃ w, D.Adj v w := by
        intro v hv
        simp only [parity, decide_eq_true_eq] at hv
        rcases hv with ⟨i, rfl⟩ | rfl
        · rcases hM'_cov i with ⟨t, ⟨ht, rfl⟩, _⟩
          exact ⟨t.2.2, Or.inr (Or.inl ⟨t, ht, rfl, rfl⟩)⟩
        · exact ⟨mid2, Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))⟩
      exact odd_components_and_acyclic_of_functional_digraph D (graphOfEdges (M_A ∪ M_od))
        hUnd hAcyc hOut hIn parity hflip htrue_in htrue_out
  exact ⟨⟨hdisj_MA_Mod, hMA_match, hMod_match, hpartA_forest.1, hpartA_forest.2⟩, hpartB⟩

end Bermond
