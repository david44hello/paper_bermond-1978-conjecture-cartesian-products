-- Copyright (C) Dave Goel 2026--now.
-- SPDX-License-Identifier: Apache-2.0
module

public import Bermond.Defs.External
public import Bermond.Proofs.GraphTools
public import Mathlib.Tactic.Linarith

/-!
# Section 6: Theorem 6.3 Step 1 & Arc-Contraction (Dirac Extension + KOT Contraction)

Self-contained deterministic building blocks for Theorem 6.3 (`thm:PFL`):
- `linearForest_path_decomp`: decomposes any `s`-edge linear forest `X` on `Fin n`
  into `n - s` vertex-disjoint nonempty paths covering all vertices and edges of `X`;
- `extend_linearForest_to_cycle`: extends `X` inside an almost-complete `2s`-regular
  graph `H` (`2s ≥ (1 - ξ) n`, `ξ ≤ 1/25`) to a spanning nodup cyclic list `L` via
  Dirac's theorem (`GraphTools.dirac_hamilton_list`);
- `kot_contract_arc_hamilton_path`: contracts a distinguished arc `x₀ → y₀` inside a
  robust outexpander `G₁` and applies `KOT2010Thm16Hypothesis` to obtain a directed
  Hamilton cycle `C₀` using `x₀ → y₀` and remaining arcs in `G₁`.
-/

@[expose] public section

namespace Bermond

section LinearForestExtension

/-- A maximal simple path in a linear forest `X` starting at a vertex `v` of degree `≤ 1`
in `X`: every edge of `X` incident to a vertex of `L` lies inside `L`. -/
private lemma linearForest_component_path {V : Type*} [Fintype V] [DecidableEq V]
    (X : SimpleGraph V) (hX : IsLinearForest X) (v₀ : V) :
    ∃ L : List V, L ≠ [] ∧ L.Nodup ∧ v₀ ∈ L ∧
      (∀ (i : ℕ) (hi : i + 1 < L.length), X.Adj (L[i]'(by omega)) (L[i + 1]'hi)) ∧
      (∀ u ∈ L, ∀ w : V, X.Adj u w → w ∈ L) ∧
      (∀ u ∈ L, ∀ w ∈ L, X.Adj u w ↔
        ∃ (i : ℕ) (hi : i + 1 < L.length),
          (L[i]'(by omega) = u ∧ L[i + 1]'hi = w) ∨
          (L[i]'(by omega) = w ∧ L[i + 1]'hi = u)) := by
  classical
  let IsPath (L : List V) : Prop :=
    L ≠ [] ∧ L.Nodup ∧ v₀ ∈ L ∧
      ∀ (i : ℕ) (hi : i + 1 < L.length), X.Adj (L[i]'(by omega)) (L[i + 1]'hi)
  have hlen_le : ∀ L : List V, IsPath L → L.length ≤ Fintype.card V := by
    intro L ⟨_, hnd, _, _⟩
    rw [← List.toFinset_card_of_nodup hnd]; exact Finset.card_le_univ _
  -- Pick a maximum-length simple path `L` in `X` containing `v₀`:
  let S : Finset ℕ := (Finset.range (Fintype.card V + 1)).filter fun k =>
    ∃ L : List V, IsPath L ∧ L.length = k
  have h0 : IsPath [v₀] :=
    ⟨List.cons_ne_nil _ _, List.nodup_singleton v₀, List.mem_singleton_self _, fun _ h => by simp at h⟩
  have hSne : S.Nonempty := ⟨1, Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hlen_le [v₀] h0)), [v₀], h0, rfl⟩⟩
  let M := S.max' hSne
  rcases (Finset.mem_filter.mp (Finset.max'_mem S hSne)).2 with ⟨L, hL, hLlen⟩
  have hLmax : ∀ L' : List V, IsPath L' → L'.length ≤ L.length := by
    intro L' hL'
    rw [hLlen]
    exact Finset.le_max' S L'.length (Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hlen_le L' hL')), L', hL', rfl⟩)
  rcases hL with ⟨hLne, hLnd, hv0L, hLstep⟩
  -- Helper: consecutive indices in `L` give a walk in `X` of length `j - i`:
  have hwalk_sub : ∀ (i j : ℕ) (hij : i ≤ j) (hj : j < L.length),
      ∃ w : X.Walk (L[i]'(by omega)) (L[j]'hj),
        w.IsPath ∧ w.length = j - i ∧
        ∀ x ∈ w.support, ∃ k : ℕ, ∃ hk : k < L.length, i ≤ k ∧ k ≤ j ∧ L[k]'hk = x := by
    intro i j hij hj
    induction j with
    | zero =>
      have hi0 : i = 0 := by omega
      subst hi0
      exact ⟨SimpleGraph.Walk.nil, SimpleGraph.Walk.IsPath.nil, rfl,
        fun x hx => by simp at hx; exact ⟨0, hj, le_refl _, le_refl _, hx.symm⟩⟩
    | succ k ih =>
      by_cases hik : i = k + 1
      · subst hik
        exact ⟨SimpleGraph.Walk.nil, SimpleGraph.Walk.IsPath.nil, by simp,
          fun x hx => by simp at hx; exact ⟨k + 1, hj, le_refl _, le_refl _, hx.symm⟩⟩
      · obtain ⟨w, hw_path, hw_len, hw_sup⟩ := ih (by omega) (by omega)
        have hstep : X.Adj (L[k]'(by omega)) (L[k + 1]'hj) := hLstep k hj
        let w' := w.concat hstep
        have hnot_mem : L[k + 1]'hj ∉ w.support := by
          intro hm
          rcases hw_sup _ hm with ⟨r, hr, _, hrk, heq⟩
          have hr_eq := congrArg Fin.val
            (List.nodup_iff_injective_getElem.mp hLnd (a₁ := ⟨r, hr⟩) (a₂ := ⟨k + 1, hj⟩) heq)
          dsimp only at hr_eq
          omega
        refine ⟨w', ?_, by simp [w', hw_len]; omega, fun x hx => ?_⟩
        · rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_concat]
          exact List.nodup_append.mpr ⟨hw_path.support_nodup, List.nodup_singleton _,
            fun a ha b hb => by simp only [List.mem_singleton] at hb; subst b; intro heq; exact hnot_mem (heq ▸ ha)⟩
        · rw [SimpleGraph.Walk.support_concat, List.mem_append, List.mem_singleton] at hx
          rcases hx with hm | rfl
          · rcases hw_sup x hm with ⟨r, hr, h1, h2, heq⟩
            exact ⟨r, hr, h1, by omega, heq⟩
          · exact ⟨k + 1, hj, by omega, le_refl _, rfl⟩
  -- Because `X` is acyclic, NO chord `X.Adj L[i] L[j]` can exist with `i + 2 ≤ j`!
  have hno_chord : ∀ (i j : ℕ) (hij : i + 2 ≤ j) (hj : j < L.length),
      ¬ X.Adj (L[i]'(by omega)) (L[j]'hj) := by
    intro i j hij hj hadj
    obtain ⟨w, hw_path, hw_len, _⟩ := hwalk_sub i j (by omega) hj
    let cyc := SimpleGraph.Walk.cons hadj.symm w
    have hne_edge : s(L[j]'hj, L[i]'(by omega)) ∉ w.edges := by
      have hpath_edge_len1 : ∀ {a b : V} (p : X.Walk a b), p.IsPath → a ≠ b →
          s(b, a) ∈ p.edges → p.length = 1 := by
        intro a b p hp hne hmem
        cases p with
        | nil => simp at hmem
        | @cons _ x _ hax rest =>
          simp only [SimpleGraph.Walk.edges_cons, List.mem_cons] at hmem
          rcases hmem with heq | hrest
          · rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, _⟩
            · exact absurd h1.symm hne
            · subst h1
              cases rest with
              | nil => rfl
              | cons _ p' =>
                have hnd := hp.support_nodup
                simp only [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd
                exact absurd (SimpleGraph.Walk.end_mem_support p') hnd.2.1
          · have hv_mem : a ∈ rest.support :=
              SimpleGraph.Walk.fst_mem_support_of_mem_edges rest (by simpa [Sym2.eq_swap] using hrest)
            have hnd := hp.support_nodup
            simp only [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd
            exact absurd hv_mem hnd.1
      intro hmem
      have := hpath_edge_len1 w hw_path (X.ne_of_adj hadj) hmem
      omega
    have hcyc : cyc.IsCycle := by
      refine ⟨⟨⟨by rw [SimpleGraph.Walk.edges_cons, List.nodup_cons]; exact ⟨hne_edge, hw_path.isTrail.edges_nodup⟩⟩,
        by simp [cyc]⟩, ?_⟩
      simpa [cyc, SimpleGraph.Walk.support_cons] using hw_path.support_nodup
    exact hX.1 cyc hcyc
  -- No vertex of `L` has a neighbor outside `L`:
  have hclosed : ∀ u ∈ L, ∀ w : V, X.Adj u w → w ∈ L := by
    intro u hu w huw
    by_contra hw_not
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hu
    by_cases hk0 : k = 0
    · subst hk0
      have hvalid : IsPath (w :: L) := by
        refine ⟨List.cons_ne_nil _ _, List.nodup_cons.mpr ⟨hw_not, hLnd⟩,
          List.mem_cons_of_mem w hv0L, fun i hi => ?_⟩
        cases i with
        | zero => simpa using huw.symm
        | succ r => exact hLstep r (by simpa using hi)
      have hle := hLmax (w :: L) hvalid
      simp at hle
    · by_cases hklast : k = L.length - 1
      · have hvalid : IsPath (L ++ [w]) := by
          refine ⟨List.append_ne_nil_of_left_ne_nil hLne _,
            List.nodup_append.mpr ⟨hLnd, List.nodup_singleton w, fun a ha b hb => by
              simp only [List.mem_singleton] at hb; subst hb; intro heq; exact hw_not (heq ▸ ha)⟩,
            List.mem_append_left _ hv0L, fun i hi => ?_⟩
          rw [List.length_append, List.length_singleton] at hi
          by_cases hlt : i + 1 < L.length
          · rw [List.getElem_append_left (by omega), List.getElem_append_left hlt]
            exact hLstep i hlt
          · have hieq : i = k := by omega
            have h1 : (L ++ [w])[i]'(by rw [List.length_append]; omega) = L[k]'hk := by
              rw [List.getElem_append_left (by omega)]; congr 1
            have h2 : (L ++ [w])[i + 1]'(by rw [List.length_append]; omega) = w := by
              rw [List.getElem_append_right (by omega)]
              have : i + 1 - L.length = 0 := by omega
              simp [this]
            rw [h1, h2]; exact huw
        have hle := hLmax (L ++ [w]) hvalid
        simp at hle
      · -- Interior vertex `0 < k < L.length - 1` already has two distinct neighbors `L[k-1]` and `L[k+1]`!
        have hprev : X.Adj (L[k]'hk) (L[k - 1]'(by omega)) := by
          have h := hLstep (k - 1) (by omega)
          exact (show X.Adj (L[k - 1]'(by omega)) (L[k]'hk) by convert h using 2; omega).symm
        have hnext : X.Adj (L[k]'hk) (L[k + 1]'(by omega)) := hLstep k (by omega)
        rcases hX.2 (L[k]'hk) (L[k - 1]'(by omega)) (L[k + 1]'(by omega)) w hprev hnext huw with h1 | h2 | h3
        · have heq := congrArg Fin.val
            (List.nodup_iff_injective_getElem.mp hLnd (a₁ := ⟨k - 1, by omega⟩) (a₂ := ⟨k + 1, by omega⟩) h1)
          dsimp only at heq
          omega
        · exact hw_not (h2 ▸ List.getElem_mem _)
        · exact hw_not (h3 ▸ List.getElem_mem _)
  refine ⟨L, hLne, hLnd, hv0L, hLstep, hclosed, fun u hu w hw => ?_⟩
  constructor
  · intro huw
    obtain ⟨iu, hiu, rfl⟩ := List.mem_iff_getElem.mp hu
    obtain ⟨iw, hiw, rfl⟩ := List.mem_iff_getElem.mp hw
    rcases lt_trichotomy iu iw with hlt | rfl | hgt
    · have h1 : iu + 1 = iw := by
        by_contra hne
        exact hno_chord iu iw (by omega) hiw huw
      exact ⟨iu, by omega, Or.inl ⟨rfl, by congr 1⟩⟩
    · exact absurd huw (X.loopless.irrefl _)
    · have h1 : iw + 1 = iu := by
        by_contra hne
        exact hno_chord iw iu (by omega) hiu huw.symm
      exact ⟨iw, by omega, Or.inr ⟨rfl, by congr 1⟩⟩
  · rintro ⟨i, hi, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact hLstep i hi
    · exact (hLstep i hi).symm

/-- Decompose any `s`-edge linear forest `X` on `Fin n` into `k = n - s` pairwise
vertex-disjoint nonempty nodup paths covering `Fin n` and containing every edge of `X`. -/
theorem linearForest_path_decomp {n s : ℕ} (X : SimpleGraph (Fin n))
    (hX : IsLinearForest X) (hcard : X.edgeSet.ncard = s) :
    s ≤ n ∧
    ∃ (paths : List (List (Fin n))),
      paths.length = n - s ∧
      (∀ P ∈ paths, P ≠ [] ∧ P.Nodup ∧
        ∀ (i : ℕ) (hi : i + 1 < P.length), X.Adj (P[i]'(by omega)) (P[i + 1]'hi)) ∧
      (∀ v : Fin n, ∃! (idx : Fin paths.length), v ∈ paths[idx.1]'idx.2) ∧
      (∀ u v : Fin n, X.Adj u v →
        ∃ (idx : Fin paths.length) (i : ℕ) (hi : i + 1 < (paths[idx.1]'idx.2).length),
          ((paths[idx.1]'idx.2)[i]'(by omega) = u ∧ (paths[idx.1]'idx.2)[i + 1]'hi = v) ∨
          ((paths[idx.1]'idx.2)[i]'(by omega) = v ∧ (paths[idx.1]'idx.2)[i + 1]'hi = u)) := by
  classical
  -- Build the list of path components by induction on remaining uncovered vertices `rem`:
  have hbuild : ∀ (m : ℕ) (rem : Finset (Fin n)),
      rem.card ≤ m →
      (∀ u ∈ rem, ∀ w : Fin n, X.Adj u w → w ∈ rem) →
      ∃ paths : List (List (Fin n)),
        (∀ P ∈ paths, P ≠ [] ∧ P.Nodup ∧
          (∀ v ∈ P, v ∈ rem) ∧
          (∀ (i : ℕ) (hi : i + 1 < P.length), X.Adj (P[i]'(by omega)) (P[i + 1]'hi)) ∧
          (∀ u ∈ P, ∀ w ∈ P, X.Adj u w ↔
            ∃ (i : ℕ) (hi : i + 1 < P.length),
              (P[i]'(by omega) = u ∧ P[i + 1]'hi = w) ∨
              (P[i]'(by omega) = w ∧ P[i + 1]'hi = u)) ∧
          (∀ u ∈ P, ∀ w : Fin n, X.Adj u w → w ∈ P)) ∧
        (∀ v ∈ rem, ∃! (idx : Fin paths.length), v ∈ paths[idx.1]'idx.2) := by
    intro m
    induction m with
    | zero =>
      intro rem hle _
      have hemp : rem = ∅ := Finset.card_eq_zero.mp (by omega)
      subst hemp
      exact ⟨[], fun _ h => by simp at h, fun v hv => by simp at hv⟩
    | succ m ih =>
      intro rem hle hcl
      by_cases hemp : rem = ∅
      · subst hemp
        exact ⟨[], fun _ h => by simp at h, fun v hv => by simp at hv⟩
      · obtain ⟨v₀, hv₀⟩ := Finset.nonempty_iff_ne_empty.mpr hemp
        obtain ⟨L, hLne, hLnd, hv0L, hLstep, hLcl, hLiff⟩ :=
          linearForest_component_path X hX v₀
        have hL_in_rem : ∀ v ∈ L, v ∈ rem := by
          have hreach_rem : ∀ {a b : Fin n}, X.Reachable a b → a ∈ rem → b ∈ rem := by
            intro a b ⟨w⟩
            induction w with
            | nil => exact id
            | cons hadj _ ihw => intro ha; exact ihw (hcl _ ha _ hadj)
          have hreach_L : ∀ (k : ℕ) (hk : k < L.length), X.Reachable (L[0]'(List.length_pos_iff.mpr hLne)) (L[k]'hk) := by
            intro k
            induction k with
            | zero => intro _; exact SimpleGraph.Reachable.refl _
            | succ r ihr =>
              intro hr
              exact (ihr (by omega)).trans (SimpleGraph.Adj.reachable (hLstep r hr))
          intro v hv
          obtain ⟨i0, hi0, hv0eq⟩ := List.mem_iff_getElem.mp hv0L
          obtain ⟨iv, hiv, rfl⟩ := List.mem_iff_getElem.mp hv
          have h0_to_v0 := hreach_L i0 hi0
          rw [hv0eq] at h0_to_v0
          exact hreach_rem (h0_to_v0.symm.trans (hreach_L iv hiv)) hv₀
        let rem' := rem \ L.toFinset
        have hrem'_card : rem'.card ≤ m := by
          have hsub : L.toFinset ⊆ rem := fun v hv => hL_in_rem v (List.mem_toFinset.mp hv)
          have hpos : 0 < L.toFinset.card := Finset.card_pos.mpr ⟨v₀, List.mem_toFinset.mpr hv0L⟩
          rw [Finset.card_sdiff_of_subset hsub]; omega
        have hrem'_cl : ∀ u ∈ rem', ∀ w : Fin n, X.Adj u w → w ∈ rem' := by
          intro u hu w huw
          rcases Finset.mem_sdiff.mp hu with ⟨hu_rem, hu_notL⟩
          refine Finset.mem_sdiff.mpr ⟨hcl u hu_rem w huw, fun hwL => ?_⟩
          exact hu_notL (List.mem_toFinset.mpr (hLcl w (List.mem_toFinset.mp hwL) u huw.symm))
        obtain ⟨rest, hrest_spec, hrest_uniq⟩ := ih rem' hrem'_card hrem'_cl
        refine ⟨L :: rest, ?_, ?_⟩
        · intro P hP
          rcases List.mem_cons.mp hP with rfl | hPr
          · exact ⟨hLne, hLnd, hL_in_rem, hLstep, hLiff, hLcl⟩
          · have hs := hrest_spec P hPr
            exact ⟨hs.1, hs.2.1, fun v hv => (Finset.mem_sdiff.mp (hs.2.2.1 v hv)).1,
              hs.2.2.2.1, hs.2.2.2.2.1, hs.2.2.2.2.2⟩
        · intro v hv
          by_cases hvL : v ∈ L
          · refine ⟨⟨0, by simp⟩, by simpa using hvL, ?_⟩
            intro idx hidx
            cases idx with | mk k hk =>
            cases k with
            | zero => rfl
            | succ r =>
              exfalso
              have hv_rest : v ∈ rest[r]'(by simpa using hk) := by simpa using hidx
              have hr_mem : rest[r]'(by simpa using hk) ∈ rest := List.getElem_mem _
              have hv_rem' : v ∈ rem' := (hrest_spec _ hr_mem).2.2.1 v hv_rest
              exact (Finset.mem_sdiff.mp hv_rem').2 (List.mem_toFinset.mpr hvL)
          · have hv_rem' : v ∈ rem' := Finset.mem_sdiff.mpr ⟨hv, fun h => hvL (List.mem_toFinset.mp h)⟩
            obtain ⟨⟨r, hr⟩, hvr, huniq⟩ := hrest_uniq v hv_rem'
            refine ⟨⟨r + 1, by simpa using Nat.succ_lt_succ hr⟩, by simpa using hvr, ?_⟩
            intro idx hidx
            cases idx with | mk k hk =>
            cases k with
            | zero => exact absurd (by simpa using hidx) hvL
            | succ r' =>
              have hvr' : v ∈ rest[r']'(by simpa using hk) := by simpa using hidx
              have heq := huniq ⟨r', by simpa using hk⟩ hvr'
              exact Fin.ext (congrArg (fun x : Fin rest.length => x.1 + 1) heq)
  obtain ⟨paths, hspec, huniq⟩ := hbuild n Finset.univ (by simp) (fun _ _ _ _ => Finset.mem_univ _)
  -- Count vertices (`∑ P.length = n`) and edges (`∑ (P.length - 1) = s`) to get `paths.length = n - s`!
  have hsum_verts : (∑ idx : Fin paths.length, (paths[idx.1]'idx.2).length) = n := by
    have hdisj : ((Finset.univ : Finset (Fin paths.length)) : Set (Fin paths.length)).PairwiseDisjoint
        (fun idx => (paths[idx.1]'idx.2).toFinset) := by
      intro i _ j _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro v hvi hvj
      rcases huniq v (Finset.mem_univ v) with ⟨x, _, hx⟩
      exact hne ((hx i (List.mem_toFinset.mp hvi)).trans (hx j (List.mem_toFinset.mp hvj)).symm)
    have hunion : Finset.univ.biUnion (fun idx : Fin paths.length => (paths[idx.1]'idx.2).toFinset) =
        Finset.univ := by
      ext v
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, List.mem_toFinset, iff_true]
      obtain ⟨idx, hidx, _⟩ := huniq v (Finset.mem_univ v)
      exact ⟨idx, hidx⟩
    calc ∑ idx : Fin paths.length, (paths[idx.1]'idx.2).length
        = ∑ idx : Fin paths.length, (paths[idx.1]'idx.2).toFinset.card :=
          Finset.sum_congr rfl fun idx _ =>
            (List.toFinset_card_of_nodup (hspec _ (List.getElem_mem _)).2.1).symm
      _ = (Finset.univ.biUnion fun idx : Fin paths.length => (paths[idx.1]'idx.2).toFinset).card :=
          (Finset.card_biUnion (fun i hi j hj hne => hdisj hi hj hne)).symm
      _ = n := by rw [hunion, Finset.card_univ, Fintype.card_fin]
  have hedge_cover : ∀ u v : Fin n, X.Adj u v →
      ∃ (idx : Fin paths.length) (i : ℕ) (hi : i + 1 < (paths[idx.1]'idx.2).length),
        ((paths[idx.1]'idx.2)[i]'(by omega) = u ∧ (paths[idx.1]'idx.2)[i + 1]'hi = v) ∨
        ((paths[idx.1]'idx.2)[i]'(by omega) = v ∧ (paths[idx.1]'idx.2)[i + 1]'hi = u) := by
    intro u v huv
    obtain ⟨idx, hu, _⟩ := huniq u (Finset.mem_univ u)
    have hs := hspec _ (List.getElem_mem idx.2)
    have hv : v ∈ paths[idx.1]'idx.2 := hs.2.2.2.2.2 u hu v huv
    obtain ⟨i, hi, hpair⟩ := (hs.2.2.2.2.1 u hu v hv).mp huv
    exact ⟨idx, i, hi, hpair⟩
  have hsum_edges : (∑ idx : Fin paths.length, ((paths[idx.1]'idx.2).length - 1)) = s := by
    let E_idx (idx : Fin paths.length) : Finset (Sym2 (Fin n)) :=
      (Finset.univ : Finset (Fin ((paths[idx.1]'idx.2).length - 1))).image fun i =>
        s((paths[idx.1]'idx.2)[i.1]'(by omega), (paths[idx.1]'idx.2)[i.1 + 1]'(by omega))
    have hE_card : ∀ idx : Fin paths.length, (E_idx idx).card = (paths[idx.1]'idx.2).length - 1 := by
      intro idx
      rw [Finset.card_image_of_injOn]
      · simp
      · intro i₁ _ i₂ _ heq
        have hnd := (hspec _ (List.getElem_mem idx.2)).2.1
        have hinj : ∀ {a b : ℕ} (ha : a < (paths[idx.1]'idx.2).length)
            (hb : b < (paths[idx.1]'idx.2).length),
            (paths[idx.1]'idx.2)[a]'ha = (paths[idx.1]'idx.2)[b]'hb → a = b := fun {a b} ha hb h =>
          congrArg Fin.val (List.nodup_iff_injective_getElem.mp hnd (a₁ := ⟨a, ha⟩) (a₂ := ⟨b, hb⟩) h)
        rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, h2⟩
        · exact Fin.ext (hinj _ _ h1)
        · have ha := hinj _ _ h1; have hb := hinj _ _ h2; omega
    have hE_disj : ((Finset.univ : Finset (Fin paths.length)) : Set (Fin paths.length)).PairwiseDisjoint E_idx := by
      intro i₁ _ i₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro e he1 he2
      rcases Finset.mem_image.mp he1 with ⟨a₁, _, rfl⟩
      rcases Finset.mem_image.mp he2 with ⟨a₂, _, heq⟩
      have hv_in1 : (paths[i₁.1]'i₁.2)[a₁.1]'(by omega) ∈ paths[i₁.1]'i₁.2 := List.getElem_mem _
      have hv_in2 : (paths[i₁.1]'i₁.2)[a₁.1]'(by omega) ∈ paths[i₂.1]'i₂.2 := by
        rcases Sym2.eq_iff.mp heq with ⟨h, _⟩ | ⟨_, h⟩
        · rw [← h]; exact List.getElem_mem _
        · rw [← h]; exact List.getElem_mem _
      rcases huniq _ (Finset.mem_univ _) with ⟨x, _, hx⟩
      exact hne ((hx i₁ hv_in1).trans (hx i₂ hv_in2).symm)
    have hE_union : Finset.univ.biUnion E_idx = X.edgeFinset := by
      ext e
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, SimpleGraph.mem_edgeFinset]
      induction e using Sym2.ind with
      | _ u v =>
        simp only [SimpleGraph.mem_edgeSet]
        constructor
        · rintro ⟨idx, he⟩
          rcases Finset.mem_image.mp he with ⟨i, _, heq⟩
          have hstep := (hspec _ (List.getElem_mem idx.2)).2.2.2.1 i.1 (by omega)
          rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hstep
          · exact hstep.symm
        · intro huv
          obtain ⟨idx, i, hi, hpair⟩ := hedge_cover u v huv
          refine ⟨idx, Finset.mem_image.mpr ⟨⟨i, by omega⟩, Finset.mem_univ _, ?_⟩⟩
          rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · rfl
          · exact Sym2.eq_swap
    have hXcard : X.edgeFinset.card = s := by
      rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset] at hcard
      exact hcard
    calc ∑ idx : Fin paths.length, ((paths[idx.1]'idx.2).length - 1)
        = ∑ idx : Fin paths.length, (E_idx idx).card :=
          Finset.sum_congr rfl fun idx _ => (hE_card idx).symm
      _ = (Finset.univ.biUnion E_idx).card :=
          (Finset.card_biUnion (fun i hi j hj hne => hE_disj hi hj hne)).symm
      _ = s := by rw [hE_union, hXcard]
  have hlen_rel : (∑ idx : Fin paths.length, ((paths[idx.1]'idx.2).length - 1)) + paths.length =
      ∑ idx : Fin paths.length, (paths[idx.1]'idx.2).length := by
    have h1 : ∀ idx : Fin paths.length, ((paths[idx.1]'idx.2).length - 1) + 1 =
        (paths[idx.1]'idx.2).length := by
      intro idx
      have hne := (hspec _ (List.getElem_mem idx.2)).1
      have hpos : 0 < (paths[idx.1]'idx.2).length := List.length_pos_iff.mpr hne
      omega
    calc (∑ idx : Fin paths.length, ((paths[idx.1]'idx.2).length - 1)) + paths.length
        = (∑ idx : Fin paths.length, ((paths[idx.1]'idx.2).length - 1)) +
          ∑ _idx : Fin paths.length, 1 := by simp
      _ = ∑ idx : Fin paths.length, (((paths[idx.1]'idx.2).length - 1) + 1) :=
          (Finset.sum_add_distrib).symm
      _ = ∑ idx : Fin paths.length, (paths[idx.1]'idx.2).length :=
          Finset.sum_congr rfl fun idx _ => h1 idx
  refine ⟨by omega, paths, by omega,
    fun P hP => ⟨(hspec P hP).1, (hspec P hP).2.1, (hspec P hP).2.2.2.1⟩,
    fun v => huniq v (Finset.mem_univ v), hedge_cover⟩

/-- **Step 1 of Theorem 6.3 (`thm:PFL`):** Extend any `s`-edge linear forest `X ≤ H`
inside a `2s`-regular graph `H` on `n ≥ 100` vertices with `2s ≥ (1 - ξ) n` (`ξ ≤ 1/25`)
to a spanning nodup cyclic list `L` whose consecutive cyclic pairs lie in `H` and cover
every edge of `X`. -/
theorem extend_linearForest_to_cycle {n s : ℕ} {ξ : ℝ}
    (hξ_le : ξ ≤ (1 : ℝ) / 25) (hn : 100 ≤ n)
    (H X : SimpleGraph (Fin n))
    (h2s_ge : (1 - ξ) * (n : ℝ) ≤ 2 * (s : ℝ))
    (hreg : ∀ v : Fin n, (H.neighborSet v).ncard = 2 * s)
    (hXle : X ≤ H) (hX : IsLinearForest X) (hXcard : X.edgeSet.ncard = s) :
    ∃ L : List (Fin n), L.Nodup ∧ (∀ v : Fin n, v ∈ L) ∧ L.length = n ∧
      (∀ (i : ℕ) (hi : i < L.length),
        H.Adj (L[i]'hi) (L[(i + 1) % L.length]'(Nat.mod_lt _ (by omega)))) ∧
      (∀ u v : Fin n, X.Adj u v →
        ∃ (i : ℕ) (hi : i < L.length),
          (L[i]'hi = u ∧ L[(i + 1) % L.length]'(Nat.mod_lt _ (by omega)) = v) ∨
          (L[i]'hi = v ∧ L[(i + 1) % L.length]'(Nat.mod_lt _ (by omega)) = u)) := by
  classical
  obtain ⟨hs_le_n, paths, hplen, hp_spec, hp_uniq, hp_edge⟩ :=
    linearForest_path_decomp X hX hXcard
  have h2s_lt : 2 * s < n := by
    have hcard := hreg ⟨0, by omega⟩
    have hsub : (Finset.univ.filter fun w => H.Adj ⟨0, by omega⟩ w) ⊆
        Finset.univ.erase ⟨0, by omega⟩ := by
      intro w hw
      exact Finset.mem_erase.mpr ⟨(H.ne_of_adj (Finset.mem_filter.mp hw).2).symm, Finset.mem_univ _⟩
    have hle : (Finset.univ.filter fun w => H.Adj ⟨0, by omega⟩ w).card ≤ n - 1 := by
      simpa using Finset.card_le_card hsub
    have heq : (Finset.univ.filter fun w => H.Adj ⟨0, by omega⟩ w).card = 2 * s := by
      have hset : ((Finset.univ.filter fun w => H.Adj ⟨0, by omega⟩ w : Finset (Fin n)) :
          Set (Fin n)) = H.neighborSet ⟨0, by omega⟩ := by
        ext w; simp [SimpleGraph.mem_neighborSet]
      rw [← hset, Set.ncard_coe_finset] at hcard; exact hcard
    omega
  set k := paths.length
  have hk_eq : k = n - s := hplen
  have hk_ge3 : 3 ≤ k := by omega
  let pHead (i : Fin k) : Fin n := (paths[i.1]'i.2).head (hp_spec _ (List.getElem_mem i.2)).1
  let pLast (i : Fin k) : Fin n := (paths[i.1]'i.2).getLast (hp_spec _ (List.getElem_mem i.2)).1
  have hp_uniq_eq : ∀ (v : Fin n) (i j : Fin k), v ∈ paths[i.1]'i.2 → v ∈ paths[j.1]'j.2 → i = j := by
    intro v i j hi hj
    rcases hp_uniq v with ⟨x, _, hx⟩
    exact (hx i hi).trans (hx j hj).symm
  have hpHead_inj : Function.Injective pHead := by
    intro i j heq
    exact hp_uniq_eq (pHead i) i j (List.head_mem _) (heq ▸ List.head_mem _)
  have hpLast_inj : Function.Injective pLast := by
    intro i j heq
    exact hp_uniq_eq (pLast i) i j (List.getLast_mem _) (heq ▸ List.getLast_mem _)
  -- Auxiliary undirected simple graph on `Fin k`:
  let G_aux : SimpleGraph (Fin k) := {
    Adj := fun i j => i ≠ j ∧ H.Adj (pLast i) (pHead j) ∧ H.Adj (pLast j) (pHead i)
    symm := ⟨fun _ _ ⟨hne, h1, h2⟩ => ⟨hne.symm, h2, h1⟩⟩
    loopless := ⟨fun _ h => h.1 rfl⟩
  }
  -- Dirac condition `k ≤ 2 * deg_{G_aux}(i)`:
  have hdirac : ∀ i : Fin k, Fintype.card (Fin k) ≤ 2 * (G_aux.neighborSet i).ncard := by
    intro i
    have hnonadj_H : ∀ v : Fin n, (Finset.univ.filter fun w => ¬ H.Adj v w).card = n - 2 * s := by
      intro v
      have hadj : (Finset.univ.filter fun w => H.Adj v w).card = 2 * s := by
        have hset : ((Finset.univ.filter fun w => H.Adj v w : Finset (Fin n)) : Set (Fin n)) =
            H.neighborSet v := by ext w; simp [SimpleGraph.mem_neighborSet]
        have hnc := hreg v
        rw [← hset, Set.ncard_coe_finset] at hnc; exact hnc
      have htot := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
        (p := fun w => H.Adj v w)
      simp only [Finset.card_univ, Fintype.card_fin] at htot
      omega
    let bad1 := Finset.univ.filter fun j : Fin k => ¬ H.Adj (pLast i) (pHead j)
    let bad2 := Finset.univ.filter fun j : Fin k => ¬ H.Adj (pHead i) (pLast j)
    have hbad1_le : bad1.card ≤ n - 2 * s := by
      have hsub : bad1.image pHead ⊆ Finset.univ.filter fun w => ¬ H.Adj (pLast i) w := by
        intro w hw
        rcases Finset.mem_image.mp hw with ⟨j, hj, rfl⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩
      rw [← Finset.card_image_of_injective bad1 hpHead_inj]
      exact le_trans (Finset.card_le_card hsub) (by rw [hnonadj_H])
    have hbad2_le : bad2.card ≤ n - 2 * s := by
      have hsub : bad2.image pLast ⊆ Finset.univ.filter fun w => ¬ H.Adj (pHead i) w := by
        intro w hw
        rcases Finset.mem_image.mp hw with ⟨j, hj, rfl⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩
      rw [← Finset.card_image_of_injective bad2 hpLast_inj]
      exact le_trans (Finset.card_le_card hsub) (by rw [hnonadj_H])
    have hnon_aux : (Finset.univ.filter fun j : Fin k => ¬ G_aux.Adj i j) ⊆
        insert i (bad1 ∪ bad2) := by
      intro j hj
      have hna : ¬ G_aux.Adj i j := (Finset.mem_filter.mp hj).2
      by_cases hji : j = i
      · exact Finset.mem_insert.mpr (Or.inl hji)
      · refine Finset.mem_insert.mpr (Or.inr ?_)
        by_cases h1 : H.Adj (pLast i) (pHead j)
        · have h2 : ¬ H.Adj (pLast j) (pHead i) := fun h => hna ⟨Ne.symm hji, h1, h⟩
          exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h => h2 h.symm⟩)
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩)
    have hnon_card : (Finset.univ.filter fun j : Fin k => ¬ G_aux.Adj i j).card ≤
        1 + 2 * (n - 2 * s) := by
      calc (Finset.univ.filter fun j : Fin k => ¬ G_aux.Adj i j).card
          ≤ (insert i (bad1 ∪ bad2)).card := Finset.card_le_card hnon_aux
        _ ≤ (bad1 ∪ bad2).card + 1 := Finset.card_insert_le _ _
        _ ≤ bad1.card + bad2.card + 1 := Nat.add_le_add_right (Finset.card_union_le _ _) 1
        _ ≤ 1 + 2 * (n - 2 * s) := by omega
    have hdeg_aux : (G_aux.neighborSet i).ncard = (Finset.univ.filter fun j : Fin k => G_aux.Adj i j).card := by
      have hset : ((Finset.univ.filter fun j : Fin k => G_aux.Adj i j : Finset (Fin k)) : Set (Fin k)) =
          G_aux.neighborSet i := by ext j; simp [SimpleGraph.mem_neighborSet]
      rw [← hset, Set.ncard_coe_finset]
    have htot := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin k)))
      (p := fun j => G_aux.Adj i j)
    simp only [Finset.card_univ, Fintype.card_fin] at htot ⊢
    -- Show `2 * (1 + 2 * (n - 2 * s)) ≤ k` from `2s ≥ (1 - 1/25) n` and `n ≥ 100`:
    have hmiss_le : 25 * (n - 2 * s) ≤ n := by
      have h1 : (n : ℝ) - 2 * (s : ℝ) ≤ ξ * (n : ℝ) := by linarith
      have h2 : (25 : ℝ) * ((n - 2 * s : ℕ) : ℝ) ≤ (n : ℝ) := by
        rw [Nat.cast_sub (le_of_lt h2s_lt)]; push_cast
        have hn_pos : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
        nlinarith [h1, hξ_le, hn_pos]
      exact_mod_cast h2
    rw [hdeg_aux]
    omega
  obtain ⟨order, hord_nd, hord_mem, hord_step⟩ :=
    dirac_hamilton_list G_aux (by simpa using hk_ge3) hdirac
  have hord_len : order.length = k := by
    have hto : order.toFinset = Finset.univ := by ext i; simp [hord_mem i]
    rw [← List.toFinset_card_of_nodup hord_nd, hto, Finset.card_univ, Fintype.card_fin]
  -- Concatenate the paths in the Dirac cycle order `order`:
  let L : List (Fin n) := order.flatMap fun i => paths[i.1]'i.2
  have hL_mem : ∀ v : Fin n, v ∈ L := by
    intro v
    obtain ⟨idx, hidx, _⟩ := hp_uniq v
    exact List.mem_flatMap.mpr ⟨idx, hord_mem idx, hidx⟩
  have hL_nd : L.Nodup := by
    rw [List.nodup_flatMap]
    refine ⟨fun i _ => (hp_spec _ (List.getElem_mem i.2)).2.1, ?_⟩
    rw [List.pairwise_iff_getElem]
    intro a b ha hb hab v hva hvb
    have hne : order[a]'ha ≠ order[b]'hb := fun heq => by
      have hval := congrArg Fin.val
        (List.nodup_iff_injective_getElem.mp hord_nd (a₁ := ⟨a, ha⟩) (a₂ := ⟨b, hb⟩) heq)
      dsimp only at hval
      omega
    exact hne (hp_uniq_eq v (order[a]'ha) (order[b]'hb) hva hvb)
  have hL_len : L.length = n := by
    have hto : L.toFinset = Finset.univ := by ext v; simp [hL_mem v]
    rw [← List.toFinset_card_of_nodup hL_nd, hto, Finset.card_univ, Fintype.card_fin]
  -- Helper: flatMap of a prefix of `order` tracks consecutive adjacencies AND contains every block edge!
  have hL_ne : L ≠ [] := fun h => by rw [h] at hL_len; simp at hL_len; omega
  have hflat_step : ∀ (xs : List (Fin k)),
      (∀ (r : ℕ) (hr : r + 1 < xs.length), H.Adj (pLast (xs[r]'(by omega))) (pHead (xs[r + 1]'hr))) →
      (∀ (i : ℕ) (hi : i + 1 < (xs.flatMap fun idx => paths[idx.1]'idx.2).length),
        H.Adj ((xs.flatMap fun idx => paths[idx.1]'idx.2)[i]'(by omega))
              ((xs.flatMap fun idx => paths[idx.1]'idx.2)[i + 1]'hi)) ∧
      (∀ (hne_xs : xs ≠ []),
        have hne_f : (xs.flatMap fun idx => paths[idx.1]'idx.2) ≠ [] := by
          cases xs with
          | nil => exact absurd rfl hne_xs
          | cons a _ =>
            simp only [List.flatMap_cons]
            exact List.append_ne_nil_of_left_ne_nil (hp_spec _ (List.getElem_mem a.2)).1 _
        (xs.flatMap fun idx => paths[idx.1]'idx.2).head hne_f = pHead (xs.head hne_xs) ∧
        (xs.flatMap fun idx => paths[idx.1]'idx.2).getLast hne_f = pLast (xs.getLast hne_xs)) := by
    intro xs
    induction xs with
    | nil =>
      intro _
      exact ⟨fun _ h => by simp at h, fun hne => absurd rfl hne⟩
    | cons a tail ih =>
      intro hjoin
      cases tail with
      | nil =>
        simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
        refine ⟨fun i hi => hXle ((hp_spec _ (List.getElem_mem a.2)).2.2 i hi),
          fun _ => ⟨rfl, rfl⟩⟩
      | cons b rest =>
        have hjoin' : ∀ (r : ℕ) (hr : r + 1 < (b :: rest).length),
            H.Adj (pLast ((b :: rest)[r]'(by omega))) (pHead ((b :: rest)[r + 1]'hr)) :=
          fun r hr => hjoin (r + 1) (by simpa using hr)
        obtain ⟨ht_step, ht_ends⟩ := ih hjoin'
        have hne_t : (b :: rest) ≠ [] := List.cons_ne_nil _ _
        obtain ⟨ht_hd, ht_lst⟩ := ht_ends hne_t
        have hne_a : paths[a.1]'a.2 ≠ [] := (hp_spec _ (List.getElem_mem a.2)).1
        have hne_ft : ((b :: rest).flatMap fun idx => paths[idx.1]'idx.2) ≠ [] := by
          simp only [List.flatMap_cons]
          exact List.append_ne_nil_of_left_ne_nil (hp_spec _ (List.getElem_mem b.2)).1 _
        have hbridge : H.Adj ((paths[a.1]'a.2).getLast hne_a)
            (((b :: rest).flatMap fun idx => paths[idx.1]'idx.2).head hne_ft) := by
          rw [ht_hd]
          exact hjoin 0 (by simp)
        have hflat_eq : ((a :: b :: rest).flatMap fun idx => paths[idx.1]'idx.2) =
            (paths[a.1]'a.2) ++ ((b :: rest).flatMap fun idx => paths[idx.1]'idx.2) := List.flatMap_cons
        refine ⟨?_, fun hne_ab => ?_⟩
        · have hsub : ∀ l : List (Fin n),
              l = (paths[a.1]'a.2) ++ ((b :: rest).flatMap fun idx => paths[idx.1]'idx.2) →
              ∀ (i : ℕ) (hi : i + 1 < l.length), H.Adj (l[i]'(by omega)) (l[i + 1]'hi) := by
            intro l hl; subst hl
            intro i hi
            rw [List.length_append] at hi
            by_cases hlt : i + 1 < (paths[a.1]'a.2).length
            · rw [List.getElem_append_left (by omega), List.getElem_append_left hlt]
              exact hXle ((hp_spec _ (List.getElem_mem a.2)).2.2 i hlt)
            · by_cases heq : i + 1 = (paths[a.1]'a.2).length
              · have h1 : ((paths[a.1]'a.2) ++ (b :: rest).flatMap fun idx => paths[idx.1]'idx.2)[i]'(by rw [List.length_append]; omega) =
                    (paths[a.1]'a.2).getLast hne_a := by
                  rw [List.getElem_append_left (by omega), List.getLast_eq_getElem]; congr 1; omega
                have h2 : ((paths[a.1]'a.2) ++ (b :: rest).flatMap fun idx => paths[idx.1]'idx.2)[i + 1]'(by rw [List.length_append]; omega) =
                    ((b :: rest).flatMap fun idx => paths[idx.1]'idx.2).head hne_ft := by
                  rw [List.getElem_append_right (by omega), List.head_eq_getElem]; congr 1; omega
                rw [h1, h2]; exact hbridge
              · rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
                have hs := ht_step (i - (paths[a.1]'a.2).length) (by omega)
                convert hs using 2; omega
          exact hsub _ hflat_eq
        · have hsub_ends : ∀ (l : List (Fin n)) (hl : l = (paths[a.1]'a.2) ++ ((b :: rest).flatMap fun idx => paths[idx.1]'idx.2))
              (hne_l : l ≠ []),
              l.head hne_l = pHead ((a :: b :: rest).head hne_ab) ∧
              l.getLast hne_l = pLast ((a :: b :: rest).getLast hne_ab) := by
            intro l hl; subst hl; intro hne_l
            refine ⟨?_, ?_⟩
            · rw [List.head_append_of_ne_nil hne_a]; rfl
            · rw [List.getLast_append_of_ne_nil _ hne_ft, ht_lst]; rfl
          exact hsub_ends _ hflat_eq _
  have hord_join : ∀ (r : ℕ) (hr : r + 1 < order.length),
      H.Adj (pLast (order[r]'(by omega))) (pHead (order[r + 1]'hr)) := by
    intro r hr
    have hs := hord_step r (by omega)
    have hmod : (r + 1) % order.length = r + 1 := Nat.mod_eq_of_lt hr
    have heq : order[(r + 1) % order.length]'(Nat.mod_lt _ (by omega)) = order[r + 1]'hr := by congr 1
    rw [heq] at hs
    exact hs.2.1
  obtain ⟨hL_step_lin, hL_ends⟩ := hflat_step order hord_join
  have hord_ne : order ≠ [] := fun h => by rw [h] at hord_len; simp at hord_len; omega
  obtain ⟨hL_hd, hL_lst⟩ := hL_ends hord_ne
  have hL_wrap : H.Adj (L.getLast hL_ne) (L.head hL_ne) := by
    rw [hL_hd, hL_lst]
    have hs := hord_step (order.length - 1) (by omega)
    have h1 : order[order.length - 1]'(by omega) = order.getLast hord_ne :=
      (List.getLast_eq_getElem hord_ne).symm
    have h2 : order[(order.length - 1 + 1) % order.length]'(Nat.mod_lt _ (by omega)) =
        order.head hord_ne := by
      have hmod : (order.length - 1 + 1) % order.length = 0 := by
        have : order.length - 1 + 1 = order.length := by omega
        rw [this, Nat.mod_self]
      rw [List.head_eq_getElem hord_ne]; congr 1
    rw [h1, h2] at hs
    exact hs.2.1
  -- Every consecutive pair inside any `paths[idx]` appears as a consecutive pair in `L`:
  have hblock_in_L : ∀ (xs : List (Fin k)) (idx : Fin k), idx ∈ xs →
      ∀ (j : ℕ) (hj : j + 1 < (paths[idx.1]'idx.2).length),
        ∃ (i : ℕ) (hi : i + 1 < (xs.flatMap fun a => paths[a.1]'a.2).length),
          (xs.flatMap fun a => paths[a.1]'a.2)[i]'(by omega) = (paths[idx.1]'idx.2)[j]'(by omega) ∧
          (xs.flatMap fun a => paths[a.1]'a.2)[i + 1]'hi = (paths[idx.1]'idx.2)[j + 1]'hj := by
    intro xs
    induction xs with
    | nil => intro _ h; simp at h
    | cons a tail ih =>
      intro idx hidx j hj
      simp only [List.flatMap_cons]
      rcases List.mem_cons.mp hidx with rfl | htail
      · refine ⟨j, by rw [List.length_append]; omega, ?_, ?_⟩
        · rw [List.getElem_append_left (by omega)]
        · rw [List.getElem_append_left hj]
      · obtain ⟨i, hi, h1, h2⟩ := ih idx htail j hj
        refine ⟨(paths[a.1]'a.2).length + i, by rw [List.length_append]; omega, ?_, ?_⟩
        · rw [List.getElem_append_right (by omega)]
          convert h1 using 2; omega
        · rw [List.getElem_append_right (by omega)]
          convert h2 using 2; omega
  refine ⟨L, hL_nd, hL_mem, hL_len, fun i hi => ?_, fun u v huv => ?_⟩
  · by_cases hlt : i + 1 < L.length
    · have hmod : (i + 1) % L.length = i + 1 := Nat.mod_eq_of_lt hlt
      have heq : L[(i + 1) % L.length]'(Nat.mod_lt _ (by omega)) = L[i + 1]'hlt := by congr 1
      rw [heq]; exact hL_step_lin i hlt
    · have hmod : (i + 1) % L.length = 0 := by
        have : i + 1 = L.length := by omega
        rw [this, Nat.mod_self]
      have h1 : L[i]'hi = L.getLast hL_ne := by rw [List.getLast_eq_getElem]; congr 1; omega
      have h2 : L[(i + 1) % L.length]'(Nat.mod_lt _ (by omega)) = L.head hL_ne := by
        rw [List.head_eq_getElem]; congr 1
      rw [h1, h2]; exact hL_wrap
  · obtain ⟨idx, j, hj, hpair⟩ := hp_edge u v huv
    obtain ⟨i, hi, h1, h2⟩ := hblock_in_L order idx (hord_mem idx) j hj
    have hiL : i + 1 < L.length := hi
    refine ⟨i, by omega, ?_⟩
    have hmod : (i + 1) % L.length = i + 1 := Nat.mod_eq_of_lt hiL
    have h2' : L[(i + 1) % L.length]'(Nat.mod_lt _ (by omega)) = (paths[idx.1]'idx.2)[j + 1]'hj := by
      convert h2 using 1; congr 1
    rw [h1, h2']; exact hpair

end LinearForestExtension

/-! ## Step 2 Arc Contraction via Kühn–Osthus–Treglown (2010, Theorem 16) -/

/-- Contract `x₀ → y₀` inside a robust outexpander `G₁` and invoke
`KOT2010Thm16Hypothesis` to obtain a directed Hamilton cycle permutation `σ₀`
with `σ₀ x₀ = y₀` and `∀ v ≠ x₀, G₁.Adj v (σ₀ v)`. -/
theorem kot_contract_arc_hamilton_path
    {τ_c ν_c : ℝ} (_hτ_pos : 0 < τ_c) (hτ_le : τ_c ≤ (1 : ℝ) / 100)
    (hν_pos : 0 < ν_c) (hν_le : ν_c ≤ τ_c / 100)
    {n_KOT : ℕ}
    (hKOT_n : ∀ (m : ℕ) (D : Digraph (Fin m)),
      n_KOT ≤ m →
      D.MinSemidegreeGe ((14 : ℝ) / 100 * (m : ℝ)) →
      D.IsRobustOutexpander ν_c τ_c →
      D.HasDirectedHamiltonCycle)
    {n : ℕ} (hn_KOT : n_KOT + 1 ≤ n)
    (hn_big : (10 : ℝ) / ν_c + 1000 ≤ (n : ℝ))
    (G₁ : Digraph (Fin n))
    (hdeg : G₁.MinSemidegreeGe ((15 : ℝ) / 100 * (n : ℝ)))
    (hexp : G₁.IsRobustOutexpander (2 * ν_c) (τ_c / 2))
    (x₀ y₀ : Fin n) (hx₀y₀ : x₀ ≠ y₀) :
    ∃ σ₀ : Equiv.Perm (Fin n),
      σ₀.IsCycle ∧ (∀ v : Fin n, σ₀ v ≠ v) ∧
      σ₀ x₀ = y₀ ∧ ∀ v : Fin n, v ≠ x₀ → G₁.Adj v (σ₀ v) := by
  classical
  have hn_ge1000 : 1000 ≤ n := by
    have h1 : (1000 : ℝ) ≤ (n : ℝ) := by
      have : 0 < (10 : ℝ) / ν_c := by positivity
      linarith
    exact_mod_cast h1
  let m := n - 1
  have hm_card : Fintype.card {v : Fin n // v ≠ y₀} = m := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin]
    have h1 : Fintype.card {x : Fin n // x = y₀} = 1 := Fintype.card_unique
    omega
  let ec : {v : Fin n // v ≠ y₀} ≃ Fin m := Fintype.equivFinOfCardEq hm_card
  let z_star : Fin m := ec ⟨x₀, hx₀y₀⟩
  let toV (u : Fin m) : Fin n := (ec.symm u).1
  have htoV_inj : Function.Injective toV := fun a b h =>
    ec.symm.injective (Subtype.ext h)
  have htoV_ne_y0 : ∀ u : Fin m, toV u ≠ y₀ := fun u => (ec.symm u).2
  have htoV_z : toV z_star = x₀ := by simp [toV, z_star]
  -- Contracted digraph `Gc` on `Fin m`:
  let Gc : Digraph (Fin m) := {
    Adj := fun u v => u ≠ v ∧ G₁.Adj (if u = z_star then y₀ else toV u) (toV v)
    loopless := fun _ h => h.1 rfl
  }
  -- Minimum semidegree of `Gc` is `≥ 0.14 * m`:
  have hGc_deg : Gc.MinSemidegreeGe ((14 : ℝ) / 100 * (m : ℝ)) := by
    intro u
    constructor
    · -- Out-degree of `u` in `Gc`:
      let src : Fin n := if u = z_star then y₀ else toV u
      have hsrc_deg := (hdeg src).1
      have hsub : ((Finset.univ.filter fun w : Fin n => G₁.Adj src w) \ {toV u, y₀}) ⊆
          (Finset.univ.filter fun v : Fin m => Gc.Adj u v).image toV := by
        intro w hw
        rcases Finset.mem_sdiff.mp hw with ⟨hw_adj, hw_not⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw_not
        push Not at hw_not
        let v : Fin m := ec ⟨w, hw_not.2⟩
        have hv_toV : toV v = w := by simp [toV, v]
        have hvu : u ≠ v := fun h => hw_not.1 (by rw [← hv_toV, ← h])
        refine Finset.mem_image.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvu, ?_⟩, hv_toV⟩
        rw [hv_toV]; exact (Finset.mem_filter.mp hw_adj).2
      have hcard_le : (G₁.outDeg src) - 2 ≤ Gc.outDeg u := by
        have h1 : ((Finset.univ.filter fun w : Fin n => G₁.Adj src w) \ {toV u, y₀}).card ≤
            (Finset.univ.filter fun v : Fin m => Gc.Adj u v).card := by
          rw [← Finset.card_image_of_injective _ htoV_inj]
          exact Finset.card_le_card hsub
        have h2 : (Finset.univ.filter fun w : Fin n => G₁.Adj src w).card - 2 ≤
            ((Finset.univ.filter fun w : Fin n => G₁.Adj src w) \ {toV u, y₀}).card := by
          have hs := Finset.le_card_sdiff ({toV u, y₀} : Finset (Fin n))
            (Finset.univ.filter fun w : Fin n => G₁.Adj src w)
          have hpair : ({toV u, y₀} : Finset (Fin n)).card ≤ 2 :=
            le_trans (Finset.card_insert_le _ _) (by simp)
          omega
        unfold Digraph.outDeg
        have heq1 : (@Finset.filter (Fin n) (fun w => G₁.Adj src w) (Classical.decPred _) Finset.univ).card =
            (Finset.univ.filter fun w : Fin n => G₁.Adj src w).card := by congr 1
        have heq2 : (@Finset.filter (Fin m) (fun v => Gc.Adj u v) (Classical.decPred _) Finset.univ).card =
            (Finset.univ.filter fun v : Fin m => Gc.Adj u v).card := by congr 1; ext v; simp
        omega
      have hcard_r : (G₁.outDeg src : ℝ) - 2 ≤ (Gc.outDeg u : ℝ) := by
        have : G₁.outDeg src ≤ Gc.outDeg u + 2 := by omega
        have hr : (G₁.outDeg src : ℝ) ≤ (Gc.outDeg u : ℝ) + 2 := by exact_mod_cast this
        linarith
      have hm_r : (m : ℝ) = (n : ℝ) - 1 := by
        dsimp only [m]; rw [Nat.cast_sub (by omega)]; simp
      have hn1000 : (1000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_ge1000
      linarith
    · -- In-degree of `u` in `Gc`:
      have hdst_deg := (hdeg (toV u)).2
      have hsub : ((Finset.univ.filter fun w : Fin n => G₁.Adj w (toV u)) \ {x₀, y₀}) ⊆
          (Finset.univ.filter fun a : Fin m => Gc.Adj a u).image toV := by
        intro w hw
        rcases Finset.mem_sdiff.mp hw with ⟨hw_adj, hw_not⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw_not
        push Not at hw_not
        let a : Fin m := ec ⟨w, hw_not.2⟩
        have ha_toV : toV a = w := by simp [toV, a]
        have ha_nz : a ≠ z_star := fun h => hw_not.1 (by rw [← ha_toV, h, htoV_z])
        have ha_ne_u : a ≠ u := by
          intro h; subst h; rw [ha_toV] at hw_adj
          exact G₁.loopless w (Finset.mem_filter.mp hw_adj).2
        refine Finset.mem_image.mpr ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha_ne_u, ?_⟩, ha_toV⟩
        simp only [ha_nz, ↓reduceIte, ha_toV]
        exact (Finset.mem_filter.mp hw_adj).2
      have hcard_le : (G₁.inDeg (toV u)) - 2 ≤ Gc.inDeg u := by
        have h1 : ((Finset.univ.filter fun w : Fin n => G₁.Adj w (toV u)) \ {x₀, y₀}).card ≤
            (Finset.univ.filter fun a : Fin m => Gc.Adj a u).card := by
          rw [← Finset.card_image_of_injective _ htoV_inj]
          exact Finset.card_le_card hsub
        have h2 : (Finset.univ.filter fun w : Fin n => G₁.Adj w (toV u)).card - 2 ≤
            ((Finset.univ.filter fun w : Fin n => G₁.Adj w (toV u)) \ {x₀, y₀}).card := by
          have hs := Finset.le_card_sdiff ({x₀, y₀} : Finset (Fin n))
            (Finset.univ.filter fun w : Fin n => G₁.Adj w (toV u))
          have hpair : ({x₀, y₀} : Finset (Fin n)).card ≤ 2 :=
            le_trans (Finset.card_insert_le _ _) (by simp)
          omega
        unfold Digraph.inDeg
        have heq1 : (@Finset.filter (Fin n) (fun w => G₁.Adj w (toV u)) (Classical.decPred _) Finset.univ).card =
            (Finset.univ.filter fun w : Fin n => G₁.Adj w (toV u)).card := by congr 1
        have heq2 : (@Finset.filter (Fin m) (fun a => Gc.Adj a u) (Classical.decPred _) Finset.univ).card =
            (Finset.univ.filter fun a : Fin m => Gc.Adj a u).card := by congr 1; ext a; simp
        omega
      have hcard_r : (G₁.inDeg (toV u) : ℝ) - 2 ≤ (Gc.inDeg u : ℝ) := by
        have : G₁.inDeg (toV u) ≤ Gc.inDeg u + 2 := by omega
        have hr : (G₁.inDeg (toV u) : ℝ) ≤ (Gc.inDeg u : ℝ) + 2 := by exact_mod_cast this
        linarith
      have hm_r : (m : ℝ) = (n : ℝ) - 1 := by
        dsimp only [m]; rw [Nat.cast_sub (by omega)]; simp
      have hn1000 : (1000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_ge1000
      linarith
  -- Robust `(ν_c, τ_c)`-outexpansion of `Gc` from `(2 * ν_c, τ_c / 2)`-outexpansion of `G₁`:
  have hGc_exp : Gc.IsRobustOutexpander ν_c τ_c := by
    intro S' hS'_lo hS'_hi
    simp only [Fintype.card_fin] at hS'_lo hS'_hi ⊢
    let S : Finset (Fin n) := (S'.erase z_star).image toV
    have hS_card_ge : S'.card - 1 ≤ S.card := by
      rw [Finset.card_image_of_injective _ htoV_inj]
      exact Finset.pred_card_le_card_erase
    have hS_card_le : S.card ≤ S'.card := by
      rw [Finset.card_image_of_injective _ htoV_inj]
      exact Finset.card_erase_le
    have hm_r : (m : ℝ) = (n : ℝ) - 1 := by
      dsimp only [m]; rw [Nat.cast_sub (by omega)]; simp
    have hνn : (10 : ℝ) ≤ ν_c * (n : ℝ) := by
      have : (10 : ℝ) / ν_c ≤ (n : ℝ) := by linarith
      rwa [div_le_iff₀ hν_pos, mul_comm] at this
    have hτn : (1000 : ℝ) ≤ τ_c * (n : ℝ) := by
      have hn_pos : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      nlinarith [hν_le, hνn]
    have hS_lo : (τ_c / 2) * (Fintype.card (Fin n) : ℝ) ≤ (S.card : ℝ) := by
      simp only [Fintype.card_fin]
      have h1 : (S'.card : ℝ) - 1 ≤ (S.card : ℝ) := by
        have : S'.card ≤ S.card + 1 := by omega
        have hr : (S'.card : ℝ) ≤ (S.card : ℝ) + 1 := by exact_mod_cast this
        linarith
      nlinarith [hS'_lo, hm_r, hτn, hτ_le]
    have hS_hi : (S.card : ℝ) ≤ (1 - τ_c / 2) * (Fintype.card (Fin n) : ℝ) := by
      simp only [Fintype.card_fin]
      have h1 : (S.card : ℝ) ≤ (S'.card : ℝ) := by exact_mod_cast hS_card_le
      nlinarith [hS'_hi, hm_r]
    have hexp_S := hexp S hS_lo hS_hi
    simp only [Fintype.card_fin] at hexp_S
    -- Every `v ∈ RN⁺_{2 ν_c, G₁}(S) \ {x₀, y₀}` corresponds to `ec ⟨v, _⟩ ∈ RN⁺_{ν_c, Gc}(S')`!
    have hsub_RN : (G₁.robustOutNeighborhood (2 * ν_c) S \ {x₀, y₀}) ⊆
        (Gc.robustOutNeighborhood ν_c S').image toV := by
      intro w hw
      rcases Finset.mem_sdiff.mp hw with ⟨hw_RN, hw_not⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw_not
      push Not at hw_not
      let v : Fin m := ec ⟨w, hw_not.2⟩
      have hv_toV : toV v = w := by simp [toV, v]
      refine Finset.mem_image.mpr ⟨v, ?_, hv_toV⟩
      unfold Digraph.robustOutNeighborhood at hw_RN ⊢
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.card_fin] at hw_RN ⊢
      have hin_sub : (S.filter fun u => G₁.Adj u w) ⊆
          (S'.filter fun a => Gc.Adj a v).image toV := by
        intro u hu
        rcases Finset.mem_filter.mp hu with ⟨huS, huw⟩
        rcases Finset.mem_image.mp huS with ⟨a, ha_er, rfl⟩
        have haS' : a ∈ S' := Finset.mem_of_mem_erase ha_er
        have ha_nz : a ≠ z_star := Finset.ne_of_mem_erase ha_er
        have ha_ne_v : a ≠ v := by
          intro h; subst h; rw [hv_toV] at huw; exact G₁.loopless w huw
        refine Finset.mem_image.mpr ⟨a, Finset.mem_filter.mpr ⟨haS', ha_ne_v, ?_⟩, rfl⟩
        simp only [ha_nz, ↓reduceIte, hv_toV]; exact huw
      have hcard_in : (S.filter fun u => G₁.Adj u w).card ≤
          (S'.filter fun a => Gc.Adj a v).card := by
        rw [← Finset.card_image_of_injective _ htoV_inj]
        exact Finset.card_le_card hin_sub
      have hcard_in_r : ((S.filter fun u => G₁.Adj u w).card : ℝ) ≤
          ((S'.filter fun a => Gc.Adj a v).card : ℝ) := by exact_mod_cast hcard_in
      have hcard_eq1 : ((@Finset.filter (Fin n) (fun u => G₁.Adj u w) (Classical.decPred _) S).card : ℝ) =
          ((S.filter fun u => G₁.Adj u w).card : ℝ) := by
        exact_mod_cast (show (@Finset.filter (Fin n) (fun u => G₁.Adj u w) (Classical.decPred _) S).card =
          (S.filter fun u => G₁.Adj u w).card by congr 1)
      have hcard_eq2 : ((@Finset.filter (Fin m) (fun a => Gc.Adj a v) (Classical.decPred _) S').card : ℝ) =
          ((S'.filter fun a => Gc.Adj a v).card : ℝ) := by
        exact_mod_cast (show (@Finset.filter (Fin m) (fun a => Gc.Adj a v) (Classical.decPred _) S').card =
          (S'.filter fun a => Gc.Adj a v).card by congr 1; ext a; simp)
      rw [hcard_eq1] at hw_RN
      rw [hcard_eq2]
      nlinarith [hw_RN, hcard_in_r, hm_r, hν_pos]
    have hRN_ge : (G₁.robustOutNeighborhood (2 * ν_c) S).card - 2 ≤
        (Gc.robustOutNeighborhood ν_c S').card := by
      have h1 : (G₁.robustOutNeighborhood (2 * ν_c) S \ {x₀, y₀}).card ≤
          (Gc.robustOutNeighborhood ν_c S').card := by
        rw [← Finset.card_image_of_injective _ htoV_inj]
        exact Finset.card_le_card hsub_RN
      have h2 : (G₁.robustOutNeighborhood (2 * ν_c) S).card - 2 ≤
          (G₁.robustOutNeighborhood (2 * ν_c) S \ {x₀, y₀}).card := by
        have hs := Finset.le_card_sdiff ({x₀, y₀} : Finset (Fin n))
          (G₁.robustOutNeighborhood (2 * ν_c) S)
        have hpair : ({x₀, y₀} : Finset (Fin n)).card ≤ 2 :=
          le_trans (Finset.card_insert_le _ _) (by simp)
        omega
      omega
    have hRN_r : ((G₁.robustOutNeighborhood (2 * ν_c) S).card : ℝ) - 2 ≤
        ((Gc.robustOutNeighborhood ν_c S').card : ℝ) := by
      have : (G₁.robustOutNeighborhood (2 * ν_c) S).card ≤
          (Gc.robustOutNeighborhood ν_c S').card + 2 := by omega
      have hr : ((G₁.robustOutNeighborhood (2 * ν_c) S).card : ℝ) ≤
          ((Gc.robustOutNeighborhood ν_c S').card : ℝ) + 2 := by exact_mod_cast this
      linarith
    have hS_r : (S'.card : ℝ) - 1 ≤ (S.card : ℝ) := by
      have : S'.card ≤ S.card + 1 := by omega
      have hr : (S'.card : ℝ) ≤ (S.card : ℝ) + 1 := by exact_mod_cast this
      linarith
    nlinarith [hexp_S, hRN_r, hS_r, hνn, hm_r, hν_pos]
  -- Apply `hKOT_n` to `Gc`:
  obtain ⟨_, σc, hσc_cyc, hσc_nofix, hσc_adj⟩ :=
    hKOT_n m Gc (by omega) hGc_deg hGc_exp
  -- Expand `z_star` back into `x₀ → y₀` to obtain `σ₀ : Equiv.Perm (Fin n)`:
  let fwd : Fin n → Fin n := fun v =>
    if hv : v = y₀ then toV (σc z_star)
    else if v = x₀ then y₀
    else toV (σc (ec ⟨v, hv⟩))
  let bwd : Fin n → Fin n := fun v =>
    if hv : v = y₀ then x₀
    else
      let u := σc.symm (ec ⟨v, hv⟩)
      if u = z_star then y₀ else toV u
  have hfb : Function.LeftInverse bwd fwd := by
    intro v
    dsimp only [fwd, bwd]
    by_cases hvy : v = y₀
    · subst v
      simp only [↓reduceDIte]
      have hne : toV (σc z_star) ≠ y₀ := htoV_ne_y0 _
      simp only [hne, ↓reduceDIte]
      have hec : ec ⟨toV (σc z_star), hne⟩ = σc z_star := by
        simp [toV]
      rw [hec, Equiv.symm_apply_apply]; simp
    · simp only [hvy, ↓reduceDIte]
      by_cases hvx : v = x₀
      · subst hvx; simp
      · simp only [hvx, ↓reduceIte]
        have hne : toV (σc (ec ⟨v, hvy⟩)) ≠ y₀ := htoV_ne_y0 _
        simp only [hne, ↓reduceDIte]
        have hec : ec ⟨toV (σc (ec ⟨v, hvy⟩)), hne⟩ = σc (ec ⟨v, hvy⟩) := by simp [toV]
        rw [hec, Equiv.symm_apply_apply]
        have hnz : ec ⟨v, hvy⟩ ≠ z_star := fun h => hvx (by
          have := ec.injective h; exact congrArg Subtype.val this)
        simp [hnz, toV]
  have hbf : Function.RightInverse bwd fwd := by
    intro v
    dsimp only [fwd, bwd]
    by_cases hvy : v = y₀
    · subst hvy; simp [hx₀y₀]
    · simp only [hvy, ↓reduceDIte]
      by_cases huz : σc.symm (ec ⟨v, hvy⟩) = z_star
      · simp only [huz, ↓reduceIte, ↓reduceDIte]
        have heq : σc z_star = ec ⟨v, hvy⟩ := by rw [← huz, Equiv.apply_symm_apply]
        rw [heq]; simp [toV]
      · simp only [huz, ↓reduceIte]
        have hne_y : toV (σc.symm (ec ⟨v, hvy⟩)) ≠ y₀ := htoV_ne_y0 _
        have hne_x : toV (σc.symm (ec ⟨v, hvy⟩)) ≠ x₀ := fun h => huz (by
          have : toV (σc.symm (ec ⟨v, hvy⟩)) = toV z_star := h.trans htoV_z.symm
          exact htoV_inj this)
        simp only [hne_y, hne_x, ↓reduceDIte, ↓reduceIte]
        have hec : ec ⟨toV (σc.symm (ec ⟨v, hvy⟩)), hne_y⟩ = σc.symm (ec ⟨v, hvy⟩) := by simp [toV]
        rw [hec, Equiv.apply_symm_apply]; simp [toV]
  let σ₀ : Equiv.Perm (Fin n) := ⟨fwd, bwd, hfb, hbf⟩
  have hσ₀_x0 : σ₀ x₀ = y₀ := by simp [σ₀, fwd, hx₀y₀]
  have hσ₀_y0 : σ₀ y₀ = toV (σc z_star) := by simp [σ₀, fwd]
  have hσ₀_other : ∀ (v : Fin n) (hvy : v ≠ y₀), v ≠ x₀ → σ₀ v = toV (σc (ec ⟨v, hvy⟩)) := by
    intro v hvy hvx; simp [σ₀, fwd, hvy, hvx]
  have hσ₀_nofix : ∀ v : Fin n, σ₀ v ≠ v := by
    intro v
    by_cases hvy : v = y₀
    · subst hvy; rw [hσ₀_y0]; exact htoV_ne_y0 _
    · by_cases hvx : v = x₀
      · subst hvx; rw [hσ₀_x0]; exact hx₀y₀.symm
      · rw [hσ₀_other v hvy hvx]
        intro heq
        have hec : σc (ec ⟨v, hvy⟩) = ec ⟨v, hvy⟩ := by
          apply htoV_inj; simpa [toV] using heq
        exact hσc_nofix _ hec
  have hσ₀_adj : ∀ v : Fin n, v ≠ x₀ → G₁.Adj v (σ₀ v) := by
    intro v hvx
    by_cases hvy : v = y₀
    · subst hvy; rw [hσ₀_y0]
      have h := (hσc_adj z_star).2
      simpa using h
    · rw [hσ₀_other v hvy hvx]
      have hnz : ec ⟨v, hvy⟩ ≠ z_star := fun h => hvx (congrArg Subtype.val (ec.injective h))
      have h := (hσc_adj (ec ⟨v, hvy⟩)).2
      simp only [hnz, ↓reduceIte, toV, Equiv.symm_apply_apply] at h
      exact h
  -- `σ₀.IsCycle`: every `v : Fin n` lies in the same cycle of `σ₀` as `y₀`!
  have hσ₀_cyc : σ₀.IsCycle := by
    -- First show `σ₀.SameCycle (toV u) (toV (σc u))` for every `u : Fin m`:
    have hstep_same : ∀ u : Fin m, σ₀.SameCycle (toV u) (toV (σc u)) := by
      intro u
      by_cases huz : u = z_star
      · subst huz
        rw [htoV_z]
        refine ⟨2, ?_⟩
        change σ₀ (σ₀ x₀) = toV (σc z_star)
        rw [hσ₀_x0, hσ₀_y0]
      · have hvx : toV u ≠ x₀ := fun h => huz (htoV_inj (h.trans htoV_z.symm))
        refine ⟨1, ?_⟩
        change σ₀ (toV u) = toV (σc u)
        rw [hσ₀_other (toV u) (htoV_ne_y0 u) hvx]
        simp [toV]
    have hzpow_same : ∀ (k : ℤ) (u : Fin m), σ₀.SameCycle (toV u) (toV ((σc ^ k) u)) := by
      intro k
      induction k using Int.induction_on with
      | zero => intro u; simp [Equiv.Perm.SameCycle.refl]
      | succ r ih =>
        intro u
        have h1 : (σc ^ ((r : ℤ) + 1)) u = σc ((σc ^ (r : ℤ)) u) := by
          rw [show (r : ℤ) + 1 = 1 + (r : ℤ) by ring, zpow_add, zpow_one]; rfl
        rw [h1]
        exact (ih u).trans (hstep_same _)
      | pred r ih =>
        intro u
        have h1 : σc ((σc ^ (-(r : ℤ) - 1)) u) = (σc ^ (-(r : ℤ))) u := by
          have : (-(r : ℤ) - 1) + 1 = -(r : ℤ) := by ring
          calc σc ((σc ^ (-(r : ℤ) - 1)) u)
              = (σc ^ (1 : ℤ) * σc ^ (-(r : ℤ) - 1)) u := by simp
            _ = (σc ^ (1 + (-(r : ℤ) - 1))) u := by rw [← zpow_add]
            _ = (σc ^ (-(r : ℤ))) u := by ring_nf
        exact (ih u).trans (h1 ▸ (hstep_same _).symm)
    refine ⟨x₀, hσ₀_nofix x₀, fun v _ => ?_⟩
    by_cases hvy : v = y₀
    · subst hvy; exact ⟨1, by simpa using hσ₀_x0⟩
    · have hsc := hσc_cyc.sameCycle (hσc_nofix z_star) (hσc_nofix (ec ⟨v, hvy⟩))
      rcases hsc with ⟨k, hk⟩
      have h := hzpow_same k z_star
      rw [htoV_z, hk] at h
      simpa [toV] using h
  exact ⟨σ₀, hσ₀_cyc, hσ₀_nofix, hσ₀_x0, hσ₀_adj⟩

end Bermond
