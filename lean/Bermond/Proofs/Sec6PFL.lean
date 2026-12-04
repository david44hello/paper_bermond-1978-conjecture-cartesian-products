-- Copyright (C) Dave Goel 2026--now.
-- SPDX-License-Identifier: Apache-2.0
module

public import Bermond.Defs.External
public import Bermond.Proofs.Sec6Orientation
public import Bermond.Proofs.Sec6PFLStep1
public import Bermond.Proofs.Sec6PFLStep23
public import Bermond.Proofs.Sec6PFLStep4B
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Section 6: Prescribed Linear Forest Rainbow Hamilton Decomposition (Theorem 6.3)

Completes the proof of Theorem 6.3 (`thm:PFL`) by assembling:
- Step 1 (`Sec6PFLStep1` + `Sec6Orientation`): extend `X` to a spanning cycle `C`,
  peel `H* = H \ C`, and obtain a regular typical orientation `Hstar` via Lemma 6.4.
- Step 2 & 3 (`Sec6PFLStep23` + `Sec6PFLStep1`): find a joint good `DIGRAPH` outcome `ω`
  yielding `GoodKS ω`, `G₁` semidegree & robust outexpansion, conditional Hall matching
  of the `h = s - 1` remaining marks to `ksSpoke0`, and bounded unallocated arcs; build
  the `0`-th Hamilton cycle `C₀` containing `e₀` via KOT arc contraction.
- Step 4 (`Sec6PFLStep4B` + `KS2022Hypothesis` Lemma 8.3 + `Sec6PFLGlue`): sequentially
  embed all connector subgraphs `R_w` with planted marks `e_w`, verify all six conditions
  of `KSSetting81` for `G₁' = (H_vec \ C₀) \ ⋃_w (G₂^w ∪ R_w)`, apply KS Lemma 8.3,
  glue each hub into a directed Hamilton cycle `C_w`, and assemble the rainbow Hamilton
  decomposition `D` of `H`.
-/

@[expose] public section

namespace Bermond

section Sec6PFLHelpers

/-- Triangle inequality for `symmDiffCard` when adjoining a set `B`. -/
private lemma symmDiffCard_union_le {α : Type*} [DecidableEq α]
    (A B C : Finset α) :
    symmDiffCard (A ∪ B) C ≤ symmDiffCard A C + B.card := by
  unfold symmDiffCard
  have hsub : ((A ∪ B) \ C) ∪ (C \ (A ∪ B)) ⊆ ((A \ C) ∪ (C \ A)) ∪ B := by
    intro x hx
    simp only [Finset.mem_union, Finset.mem_sdiff] at hx ⊢
    rcases hx with ⟨hA | hB, hC⟩ | ⟨hC, hAB⟩
    · exact Or.inl (Or.inl ⟨hA, hC⟩)
    · exact Or.inr hB
    · exact Or.inl (Or.inr ⟨hC, fun hA => hAB (Or.inl hA)⟩)
  exact le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)

/-- Every vertex of a directed path collection lies on one of its realizing paths,
so `cov.card = ∑ ep ∈ eps, (ep.2.2 + 1)`. -/
private lemma pathCollection_card_eq_sum {V : Type*} [Fintype V] [DecidableEq V]
    {D : Digraph V} {eps : Finset (V × V × ℕ)} {cov : Finset V}
    (hD : IsDirectedPathCollection D eps cov)
    (hpos_len : ∀ ep ∈ eps, 1 ≤ ep.2.2)
    (hstarts : ∀ ep₁ ∈ eps, ∀ ep₂ ∈ eps, ep₁ ≠ ep₂ → ep₁.1 ≠ ep₂.1) :
    cov.card = ∑ ep ∈ eps, (ep.2.2 + 1) := by
  classical
  have hle : ∑ ep ∈ eps, (ep.2.2 + 1) ≤ cov.card :=
    pathCollection_sum_le_card hD hpos_len hstarts
  -- Also `cov.card ≤ ∑ ep ∈ eps, (ep.2.2 + 1)` by walking backwards to an `inDeg = 0` start:
  have hback : ∀ (m : ℕ) (v : V), v ∈ cov →
      (Finset.univ.filter fun u : V => Relation.TransGen D.Adj u v).card ≤ m →
      ∃ s ∈ cov, D.inDeg s = 0 ∧ Relation.ReflTransGen D.Adj s v := by
    intro m
    induction m with
    | zero =>
      intro v hv hcard
      have h0 : D.inDeg v = 0 := by
        unfold Digraph.inDeg
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro u _ huv
        have hmem : u ∈ Finset.univ.filter fun w : V => Relation.TransGen D.Adj w v :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Relation.TransGen.single huv⟩
        have hpos : 0 < (Finset.univ.filter fun w : V => Relation.TransGen D.Adj w v).card :=
          Finset.card_pos.mpr ⟨u, hmem⟩
        omega
      exact ⟨v, hv, h0, Relation.ReflTransGen.refl⟩
    | succ m ih =>
      intro v hv hcard
      by_cases h0 : D.inDeg v = 0
      · exact ⟨v, hv, h0, Relation.ReflTransGen.refl⟩
      · have hne : (Finset.univ.filter fun u : V => D.Adj u v).Nonempty := by
          apply Finset.card_pos.mp
          have : (Finset.univ.filter fun u : V => D.Adj u v).card = D.inDeg v := by
            unfold Digraph.inDeg; congr 1
          omega
        rcases hne with ⟨u, hu⟩
        have huv : D.Adj u v := (Finset.mem_filter.mp hu).2
        have hlt : (Finset.univ.filter fun w : V => Relation.TransGen D.Adj w u).card <
            (Finset.univ.filter fun w : V => Relation.TransGen D.Adj w v).card := by
          apply Finset.card_lt_card
          rw [Finset.ssubset_iff_of_subset]
          · exact ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Relation.TransGen.single huv⟩,
              fun h => hD.2.2.1 u (Finset.mem_filter.mp h).2⟩
          · intro w hw
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              Relation.TransGen.tail (Finset.mem_filter.mp hw).2 huv⟩
        rcases ih u (hD.1 u v huv).1 (by omega) with ⟨s, hs_cov, hs0, hs_reach⟩
        exact ⟨s, hs_cov, hs0, Relation.ReflTransGen.tail hs_reach huv⟩
  let chosen : V × V × ℕ → Finset V := fun ep =>
    if h : ep ∈ eps then
      let hk := Classical.choose (hD.2.2.2 ep h)
      let hspec := Classical.choose_spec (hD.2.2.2 ep h)
      let p := Classical.choose hspec.2
      Finset.univ.image p
    else ∅
  have hcov_sub : cov ⊆ eps.biUnion chosen := by
    intro v hv
    rcases hback (Fintype.card V) v hv (by
      have := Finset.card_le_univ (Finset.univ.filter fun u : V => Relation.TransGen D.Adj u v)
      simpa using this) with ⟨s, hs_cov, hs0, hreach⟩
    have hin := (hD.2.1 s hs_cov).2
    rw [hs0] at hin
    have hex_ep : ∃ b len, (s, b, len) ∈ eps := by
      by_contra hno
      simp only [hno, ↓reduceIte] at hin
      exact Nat.zero_ne_one hin
    rcases hex_ep with ⟨b, len, hep⟩
    refine Finset.mem_biUnion.mpr ⟨(s, b, len), hep, ?_⟩
    have hch : chosen (s, b, len) = Finset.univ.image (Classical.choose (Classical.choose_spec (hD.2.2.2 (s, b, len) hep)).2) := by
      simp only [chosen, hep, ↓reduceDIte]
    rw [hch]
    set k := Classical.choose (hD.2.2.2 (s, b, len) hep)
    have hspec := Classical.choose_spec (hD.2.2.2 (s, b, len) hep)
    set p := Classical.choose hspec.2
    have hp := Classical.choose_spec hspec.2
    -- Walk forwards along `hreach` inside `Finset.univ.image p`:
    have hwalk : ∀ {x : V}, Relation.ReflTransGen D.Adj s x → x ∈ Finset.univ.image p := by
      intro x hx
      induction hx with
      | refl =>
        exact Finset.mem_image.mpr ⟨⟨0, by omega⟩, Finset.mem_univ _, hp.2.1⟩
      | @tail y z _ hyz ihx =>
        rcases Finset.mem_image.mp ihx with ⟨idx, _, rfl⟩
        have hlt : idx.1 < k := by
          by_contra hge
          have hkeq : idx = ⟨k, by omega⟩ := Fin.ext (by dsimp only; omega)
          have hpk : p ⟨k, by omega⟩ = b := hp.2.2.1
          rw [hkeq, hpk] at hyz
          have hout := (hD.2.1 b (hD.1 b z hyz).1).1
          have hyes : ∃ a l, (a, b, l) ∈ eps := ⟨s, len, hep⟩
          simp only [hyes, ↓reduceIte] at hout
          have hpos : 0 < D.outDeg b := by
            unfold Digraph.outDeg
            exact Finset.card_pos.mpr ⟨z, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyz⟩⟩
          omega
        have hadj_next : D.Adj (p idx) (p ⟨idx.1 + 1, by omega⟩) :=
          hp.2.2.2 ⟨idx.1, hlt⟩
        have hzeq := (pathCollection_out_in_unique hD).1 (p idx) z (p ⟨idx.1 + 1, by omega⟩) hyz hadj_next
        rw [hzeq]
        exact Finset.mem_image.mpr ⟨⟨idx.1 + 1, by omega⟩, Finset.mem_univ _, rfl⟩
    exact hwalk hreach
  have hcard_each : ∀ ep ∈ eps, (chosen ep).card = ep.2.2 + 1 := by
    intro ep hep
    have hch : chosen ep = Finset.univ.image (Classical.choose (Classical.choose_spec (hD.2.2.2 ep hep)).2) := by
      simp only [chosen, hep, ↓reduceDIte]
    rw [hch]
    have hspec := Classical.choose_spec (hD.2.2.2 ep hep)
    have hp := Classical.choose_spec hspec.2
    rw [Finset.card_image_of_injective _ hp.1, Finset.card_univ, Fintype.card_fin, hspec.1]
  have hge : cov.card ≤ ∑ ep ∈ eps, (ep.2.2 + 1) := by
    calc cov.card ≤ (eps.biUnion chosen).card := Finset.card_le_card hcov_sub
      _ ≤ ∑ ep ∈ eps, (chosen ep).card := Finset.card_biUnion_le
      _ = ∑ ep ∈ eps, (ep.2.2 + 1) := Finset.sum_congr rfl hcard_each
  omega

/-- A spanning single-cycle permutation `σ : Equiv.Perm (Fin n)` (`n ≥ 3`) induces
a Hamilton cycle graph on `Fin n`. -/
private lemma hamiltonCycleGraph_of_perm {n : ℕ} (hn3 : 3 ≤ n)
    (σ : Equiv.Perm (Fin n)) (hcyc : σ.IsCycle) (hnofix : ∀ v : Fin n, σ v ≠ v) :
    let D : Digraph (Fin n) := { Adj := fun u v => v = σ u, loopless := fun v h => hnofix v h.symm }
    IsHamiltonCycleGraph D.underlying := by
  intro D
  have : NeZero n := ⟨by omega⟩
  have hsupp : σ.support = Finset.univ := by
    ext v; simp [Equiv.Perm.mem_support, hnofix v]
  have hord : orderOf σ = n := by
    rw [hcyc.orderOf, hsupp, Finset.card_univ, Fintype.card_fin]
  let x₀ : Fin n := ⟨0, by omega⟩
  let f : Fin n → Fin n := fun k => (σ ^ k.1) x₀
  have hf_inj : Function.Injective f := by
    intro a b hab
    wlog hle : a.1 ≤ b.1 generalizing a b
    · exact (this hab.symm (by omega)).symm
    have hpow : (σ ^ (b.1 - a.1)) x₀ = x₀ := by
      have h1 : (σ ^ a.1) ((σ ^ (b.1 - a.1)) x₀) = (σ ^ a.1) x₀ := by
        change ((σ ^ a.1) * (σ ^ (b.1 - a.1))) x₀ = (σ ^ a.1) x₀
        rw [← pow_add, show a.1 + (b.1 - a.1) = b.1 by omega]
        exact hab.symm
      exact (σ ^ a.1).injective h1
    have hmod : orderOf σ ∣ (b.1 - a.1) := by
      have hfix : ∀ y : Fin n, (σ ^ (b.1 - a.1)) y = y := by
        intro y
        rcases hcyc.sameCycle (hnofix x₀) (hnofix y) with ⟨z, rfl⟩
        calc (σ ^ (b.1 - a.1)) ((σ ^ z) x₀)
            = ((σ ^ (b.1 - a.1) : Equiv.Perm (Fin n)) * σ ^ z) x₀ := rfl
          _ = (σ ^ z * (σ ^ (b.1 - a.1) : Equiv.Perm (Fin n))) x₀ := by
              congr 1
              rw [← zpow_natCast, ← zpow_add, ← zpow_add, add_comm]
          _ = (σ ^ z) ((σ ^ (b.1 - a.1)) x₀) := rfl
          _ = (σ ^ z) x₀ := by rw [hpow]
      have h1 : σ ^ (b.1 - a.1) = 1 := Equiv.ext hfix
      exact orderOf_dvd_of_pow_eq_one h1
    rw [hord] at hmod
    have h0 : b.1 - a.1 = 0 := Nat.eq_zero_of_dvd_of_lt hmod (by omega)
    exact Fin.ext (by omega)
  let e : Fin n ≃ Fin n := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj)
  have he_succ : ∀ a : Fin n, σ (e a) = e (a + 1) := by
    intro a
    change σ ((σ ^ a.1) x₀) = (σ ^ (a + 1).1) x₀
    have h1 : σ ((σ ^ a.1) x₀) = (σ ^ (a.1 + 1)) x₀ := by
      rw [pow_succ']; rfl
    rw [h1]
    have h1val : (1 : Fin n).1 = 1 := by change 1 % n = 1; exact Nat.mod_eq_of_lt (by omega)
    by_cases hlt : a.1 + 1 < n
    · have ha1 : (a + 1).1 = a.1 + 1 := by rw [Fin.val_add, h1val, Nat.mod_eq_of_lt hlt]
      rw [ha1]
    · have ha1 : (a + 1).1 = 0 := by
        rw [Fin.val_add, h1val]
        have : a.1 + 1 = n := by omega
        rw [this, Nat.mod_self]
      rw [ha1, show a.1 + 1 = orderOf σ by omega, pow_orderOf_eq_one, pow_zero]
  unfold IsHamiltonCycleGraph
  rw [Fintype.card_fin]
  refine ⟨hn3, ⟨{
    toEquiv := e
    map_rel_iff' := by
      intro a b
      have hcyc_iff : (SimpleGraph.cycleGraph n).Adj a b ↔ b = a + 1 ∨ a = b + 1 := by
        obtain ⟨k, hk⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
        have hsub : ∀ {m : ℕ} [NeZero m] (_ : m = k + 2) (x y : Fin m),
            (SimpleGraph.cycleGraph m).Adj x y ↔ y = x + 1 ∨ x = y + 1 := by
          intro m _ hm; subst hm; intro x y
          rw [SimpleGraph.cycleGraph_adj]
          constructor
          · rintro (h | h)
            · right; have := congrArg (fun z => z + y) h; simpa [sub_add_cancel, add_comm] using this
            · left; have := congrArg (fun z => z + x) h; simpa [sub_add_cancel, add_comm] using this
          · rintro (rfl | rfl)
            · right; simp
            · left; simp
        exact hsub hk a b
      rw [hcyc_iff]
      change (e b = σ (e a) ∨ e a = σ (e b)) ↔ b = a + 1 ∨ a = b + 1
      rw [he_succ a, he_succ b]
      constructor
      · rintro (h | h)
        · exact Or.inl (e.injective h)
        · exact Or.inr (e.injective h)
      · rintro (rfl | rfl)
        · exact Or.inl rfl
        · exact Or.inr rfl
  }⟩⟩

/-- Transfer `IsLinearForest` across a graph equivalence `H₁ ≃g H₂`. -/
private lemma isLinearForest_of_iso {V W : Type*} {F₁ : SimpleGraph V} {F₂ : SimpleGraph W}
    (e : F₁ ≃g F₂) (hF₁ : IsLinearForest F₁) : IsLinearForest F₂ := by
  refine ⟨?_, ?_⟩
  · intro v c hc
    exact hF₁.1 (c.map e.symm.toHom)
      { isCircuit :=
          { edges_nodup := by
              rw [SimpleGraph.Walk.edges_map]
              exact hc.edges_nodup.map (Sym2.map.injective e.symm.injective)
            ne_nil := fun hnil => hc.ne_nil (by cases c <;> simp at hnil ⊢) }
        support_nodup := by
          have hnd := hc.support_nodup
          simpa [SimpleGraph.Walk.support_map] using hnd.map e.symm.injective }
  · intro v a b c ha hb hc
    have ha' : F₁.Adj (e.symm v) (e.symm a) := e.symm.map_rel_iff.mpr ha
    have hb' : F₁.Adj (e.symm v) (e.symm b) := e.symm.map_rel_iff.mpr hb
    have hc' : F₁.Adj (e.symm v) (e.symm c) := e.symm.map_rel_iff.mpr hc
    rcases hF₁.2 (e.symm v) (e.symm a) (e.symm b) (e.symm c) ha' hb' hc' with h | h | h
    · exact Or.inl (e.symm.injective h)
    · exact Or.inr (Or.inl (e.symm.injective h))
    · exact Or.inr (Or.inr (e.symm.injective h))

/-- Transfer a rainbow Hamilton decomposition across a vertex equivalence `eW : W ≃ Fin n`. -/
private lemma pullback_rainbow_decomp {W : Type*} [Fintype W] {n s : ℕ}
    (eW : W ≃ Fin n) (H X : SimpleGraph W)
    (D' : HamiltonDecomp (H.map eW.toEmbedding) s)
    (hrb' : IsRainbowIn (X.map eW.toEmbedding) D') :
    ∃ D : HamiltonDecomp H s, IsRainbowIn X D := by
  have hcard : Fintype.card W = n := by simpa using Fintype.card_congr eW
  let pull : SimpleGraph (Fin n) → SimpleGraph W := fun G => G.comap eW
  let D : HamiltonDecomp H s := {
    cycles := fun i => pull (D'.cycles i)
    isCycle := fun i => by
      rcases D'.isCycle i with ⟨hn3, ⟨iso⟩⟩
      refine ⟨by rw [hcard]; simpa using hn3, ⟨?_⟩⟩
      have hcard' : Fintype.card (Fin n) = Fintype.card W := by simp [hcard]
      let iso0 : SimpleGraph.cycleGraph (Fintype.card W) ≃g SimpleGraph.cycleGraph (Fintype.card (Fin n)) :=
        hcard'.symm ▸ SimpleGraph.Iso.refl
      let iso2 : D'.cycles i ≃g pull (D'.cycles i) := {
        toEquiv := eW.symm
        map_rel_iff' := by intro a b; simp [pull]
      }
      exact iso0.trans (iso.trans iso2)
    pairwiseDisjoint := by
      intro i j hij
      rw [disjoint_iff]
      ext u v
      simp only [SimpleGraph.inf_adj, SimpleGraph.bot_adj, iff_false, not_and, pull,
        SimpleGraph.comap_adj]
      intro h1 h2
      have hbot : D'.cycles i ⊓ D'.cycles j ≤ ⊥ := (D'.pairwiseDisjoint hij).le_bot
      exact hbot (show (D'.cycles i ⊓ D'.cycles j).Adj (eW u) (eW v) from ⟨h1, h2⟩)
    iSup_eq := by
      ext u v
      simp only [SimpleGraph.iSup_adj, pull, SimpleGraph.comap_adj]
      have hsup := congrArg (fun G : SimpleGraph (Fin n) => G.Adj (eW u) (eW v)) D'.iSup_eq
      simp only [SimpleGraph.iSup_adj, SimpleGraph.map_adj] at hsup
      rw [hsup]
      constructor
      · rintro ⟨a, b, hab, ha, hb⟩
        rw [← eW.injective ha, ← eW.injective hb]; exact hab
      · intro huv
        exact ⟨u, v, huv, rfl, rfl⟩
  }
  refine ⟨D, ?_, ?_⟩
  · intro u v huv
    have hmap : (X.map eW.toEmbedding).Adj (eW u) (eW v) := by
      rw [SimpleGraph.map_adj]; exact ⟨u, v, huv, rfl, rfl⟩
    have hH := hrb'.1 hmap
    rw [SimpleGraph.map_adj] at hH
    rcases hH with ⟨a, b, hab, ha, hb⟩
    rw [← eW.injective ha, ← eW.injective hb]; exact hab
  · intro i
    rcases hrb'.2 i with ⟨e', he', huniq'⟩
    refine ⟨Sym2.map eW.symm e', ?_, ?_⟩
    · induction e' using Sym2.ind with
      | _ a b =>
        simp only [SimpleGraph.mem_edgeSet, SimpleGraph.inf_adj] at he' ⊢
        have h1 := he'.1
        rw [SimpleGraph.map_adj] at h1
        rcases h1 with ⟨u, v, huv, hu, hv⟩
        have ha : eW.symm a = u := by rw [← hu]; exact Equiv.symm_apply_apply eW u
        have hb : eW.symm b = v := by rw [← hv]; exact Equiv.symm_apply_apply eW v
        change X.Adj (eW.symm a) (eW.symm b) ∧ (D.cycles i).Adj (eW.symm a) (eW.symm b)
        exact ⟨by rwa [ha, hb], by simpa [D, pull] using he'.2⟩
    · intro e he
      have hmap_mem : Sym2.map eW e ∈ (X.map eW.toEmbedding ⊓ D'.cycles i).edgeSet := by
        induction e using Sym2.ind with
        | _ u v =>
          simp only [SimpleGraph.mem_edgeSet, SimpleGraph.inf_adj] at he ⊢
          change (X.map eW.toEmbedding).Adj (eW u) (eW v) ∧ (D'.cycles i).Adj (eW u) (eW v)
          exact ⟨by rw [SimpleGraph.map_adj]; exact ⟨u, v, he.1, rfl, rfl⟩, by simpa [D, pull] using he.2⟩
      have heq := huniq' (Sym2.map eW e) hmap_mem
      calc e = Sym2.map eW.symm (Sym2.map eW e) := by
              rw [Sym2.map_map]; simp
        _ = Sym2.map eW.symm e' := by rw [heq]

/-- Rainbow certification by cardinality: if `X ≤ H = ⨆ i, D.cycles i`, `X` has `s` edges,
and each `D.cycles i` contains at least one edge of `X`, then `IsRainbowIn X D`. -/
private lemma isRainbowIn_of_exists_each {n s : ℕ}
    {H X : SimpleGraph (Fin n)} (D : HamiltonDecomp H s)
    (hXle : X ≤ H) (hXcard : X.edgeSet.ncard = s)
    (heach : ∀ i : Fin s, ∃ e : Sym2 (Fin n), e ∈ (X ⊓ D.cycles i).edgeSet) :
    IsRainbowIn X D := by
  classical
  let E : Fin s → Finset (Sym2 (Fin n)) := fun i => (X ⊓ D.cycles i).edgeFinset
  have hE_disj : ((Finset.univ : Finset (Fin s)) : Set (Fin s)).PairwiseDisjoint E := by
    intro i _ j _ hij
    change Disjoint (E i) (E j)
    rw [Finset.disjoint_left]
    intro e h1 h2
    induction e using Sym2.ind with
    | _ u v =>
      simp only [E, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, SimpleGraph.inf_adj] at h1 h2
      have hbot : D.cycles i ⊓ D.cycles j ≤ ⊥ := (D.pairwiseDisjoint hij).le_bot
      exact hbot (show (D.cycles i ⊓ D.cycles j).Adj u v from ⟨h1.2, h2.2⟩)
  have hE_sub : Finset.univ.biUnion E ⊆ X.edgeFinset := by
    intro e he
    rcases Finset.mem_biUnion.mp he with ⟨i, _, hei⟩
    simp only [E, SimpleGraph.mem_edgeFinset] at hei ⊢
    induction e using Sym2.ind with
    | _ u v => exact hei.1
  have hXfin : X.edgeFinset.card = s := by
    rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset] at hXcard; exact hXcard
  have hE_pos : ∀ i : Fin s, 1 ≤ (E i).card := by
    intro i
    rcases heach i with ⟨e, he⟩
    exact Finset.card_pos.mpr ⟨e, SimpleGraph.mem_edgeFinset.mpr he⟩
  have hsum_le : ∑ i : Fin s, (E i).card ≤ s := by
    calc ∑ i : Fin s, (E i).card = (Finset.univ.biUnion E).card :=
          (Finset.card_biUnion (fun i hi j hj hne => hE_disj hi hj hne)).symm
      _ ≤ X.edgeFinset.card := Finset.card_le_card hE_sub
      _ = s := hXfin
  have hE_eq1 : ∀ i : Fin s, (E i).card = 1 := by
    intro i
    have hrest : s - 1 ≤ ∑ j ∈ Finset.univ.erase i, (E j).card := by
      calc s - 1 = (Finset.univ.erase i).card := by simp
        _ = ∑ _j ∈ Finset.univ.erase i, 1 := by simp
        _ ≤ ∑ j ∈ Finset.univ.erase i, (E j).card := Finset.sum_le_sum fun j _ => hE_pos j
    have hadd := Finset.add_sum_erase Finset.univ (fun j => (E j).card) (Finset.mem_univ i)
    have h1 := hE_pos i
    omega
  refine ⟨hXle, fun i => ?_⟩
  rcases Finset.card_eq_one.mp (hE_eq1 i) with ⟨e₀, he₀⟩
  refine ⟨e₀, SimpleGraph.mem_edgeFinset.mp (by change e₀ ∈ E i; rw [he₀]; exact Finset.mem_singleton_self e₀),
    fun e he => ?_⟩
  have hmem : e ∈ E i := SimpleGraph.mem_edgeFinset.mpr he
  rw [he₀] at hmem
  exact Finset.mem_singleton.mp hmem

/-- Verification of `KSSetting81` for the residual digraph
`G1' = (H_vec \ D_zero) \ ⋃_w (G2_frag w ∪ R_paths w)` and `Z w = G2_verts w ∪ R_int w`. -/
private lemma verify_ks_setting81 {n h : ℕ}
    (P : KSHierarchy) (I : KSIntervals n h)
    (Hstar C_dir D_zero : Digraph (Fin n))
    (ω : KSDigraphOutcome n h)
    (J1_in : Fin h → Finset (Fin n))
    (G2_frag : Fin h → Digraph (Fin n))
    (G2_verts : Fin h → Finset (Fin n))
    (bp : Fin h → KSCycleBlueprint n)
    (e_w : Fin h → Fin n × Fin n)
    (R_paths : Fin h → Digraph (Fin n))
    (R_int : Fin h → Finset (Fin n))
    (cap_load maxEndLoad : ℕ)
    (h1000 : (1000 : ℝ) ≤ P.η_KS * (n : ℝ))
    (hHvec_orient : (Digraph.mk (fun u v => Hstar.Adj u v ∨ C_dir.Adj u v)
      (fun v hv => hv.elim (Hstar.loopless v) (C_dir.loopless v))).IsOriented)
    (hHstar_disj_C : ∀ u v, Hstar.Adj u v → ¬ C_dir.Adj u v)
    (hHstar_reg : Hstar.IsRegular h)
    (hC_reg : C_dir.IsRegular 1)
    (hD0_sub : ∀ u v, D_zero.Adj u v → Hstar.Adj u v ∨ C_dir.Adj u v)
    (hD0_reg : D_zero.IsRegular 1)
    (hD0_not_G2 : ∀ w u v, D_zero.Adj u v → ¬ (G2_frag w).Adj u v)
    (hG2_sub : ∀ w u v, (G2_frag w).Adj u v → (ksG2 Hstar ω).Adj u v)
    (hG2_disj : ∀ w₁ w₂ u v, w₁ ≠ w₂ → (G2_frag w₁).Adj u v → ¬ (G2_frag w₂).Adj u v)
    (hstart_not_spoke : ∀ w i, (bp w).segStart i ∉ ksSpoke0 I ω w)
    (hG2_hub : ∀ w : Fin h,
      Disjoint (G2_verts w) (ksSpoke0 I ω w) ∧
      Disjoint (G2_verts w) (I.Y1 w ∪ I.Y1_plus w) ∧
      (symmDiffCard (G2_verts w) (Finset.univ \ J1_in w) : ℝ) < 2 * P.η_KS * (n : ℝ) ∧
      bpSegEndpoints (bp w) 1 = (I.intervals1 w).image (fun iv => (iv.1, iv.2.1, 8 * iv.2.2)) ∧
      IsDirectedPathCollection (G2_frag w) (bpSegEndpoints (bp w) 0) (G2_verts w) ∧
      ((∑ i ∈ Finset.univ.filter (fun i : Fin (bp w).numSegs => (bp w).segKind i = 2),
          ((bp w).segLen i - 1) : ℕ) : ℝ) ≤ 2 * P.η_KS * (n : ℝ))
    (hG2_vert : ∀ x : Fin n,
      letI := Classical.decPred fun y : Fin n => (ksG2 Hstar ω).Adj x y ∧ ∀ w, ¬ (G2_frag w).Adj x y
      letI := Classical.decPred fun y : Fin n => (ksG2 Hstar ω).Adj y x ∧ ∀ w, ¬ (G2_frag w).Adj y x
      (((Finset.univ.filter fun y =>
        (ksG2 Hstar ω).Adj x y ∧ ∀ w, ¬ (G2_frag w).Adj x y).card : ℕ) : ℝ) ≤
        (1 : ℝ) / 10 * P.η_KS ^ ((9 : ℝ) / 10) * (n : ℝ) ∧
      (((Finset.univ.filter fun y =>
        (ksG2 Hstar ω).Adj y x ∧ ∀ w, ¬ (G2_frag w).Adj y x).card : ℕ) : ℝ) ≤
        (1 : ℝ) / 10 * P.η_KS ^ ((9 : ℝ) / 10) * (n : ℝ) ∧
      (symmDiffCard
        (Finset.univ.filter fun w : Fin h => x ∈ G2_verts w)
        (Finset.univ \ (Finset.univ.filter fun w : Fin h => x ∈ J1_in w)) : ℝ) <
        (1 : ℝ) / 4 * P.η_KS ^ ((9 : ℝ) / 10) * (n : ℝ))
    (hunalloc : ∀ x : Fin n,
      (((@Finset.filter (Fin n) (fun y => Hstar.Adj x y ∧ ω.1 (x, y) = 2)
        (Classical.decPred _) Finset.univ).card : ℕ) : ℝ) ≤ P.η_KS * (n : ℝ) ∧
      (((@Finset.filter (Fin n) (fun y => Hstar.Adj y x ∧ ω.1 (y, x) = 2)
        (Classical.decPred _) Finset.univ).card : ℕ) : ℝ) ≤ P.η_KS * (n : ℝ))
    (he_w_in_C : ∀ w, C_dir.Adj (e_w w).1 (e_w w).2 ∧ ¬ D_zero.Adj (e_w w).1 (e_w w).2)
    (hR_sub : ∀ w u v, (R_paths w).Adj u v →
      (u, v) = e_w w ∨ ((ksG1 Hstar ω).Adj u v ∧ ¬ D_zero.Adj u v))
    (hR_disj : ∀ w₁ w₂ u v, w₁ ≠ w₂ → (R_paths w₁).Adj u v → ¬ (R_paths w₂).Adj u v)
    (hR_int_sub : ∀ w, R_int w ⊆ ksSpoke0 I ω w)
    (hR_int_card : ∀ w, (R_int w).card =
      ∑ i ∈ Finset.univ.filter (fun i : Fin (bp w).numSegs => (bp w).segKind i = 2),
        ((bp w).segLen i - 1))
    (hR_pc : ∀ w, IsDirectedPathCollection (R_paths w) (bpSegEndpoints (bp w) 2)
      (R_int w ∪ Finset.univ.image (bp w).segStart))
    (hR_int_load : ∀ x : Fin n, (Finset.univ.filter fun w : Fin h => x ∈ R_int w).card ≤ cap_load + 2)
    (hR_arc_load : ∀ x : Fin n,
      letI := Classical.decPred fun y : Fin n => ∃ w : Fin h, (R_paths w).Adj x y ∧ (x, y) ≠ e_w w
      letI := Classical.decPred fun y : Fin n => ∃ w : Fin h, (R_paths w).Adj y x ∧ (y, x) ≠ e_w w
      (Finset.univ.filter fun y : Fin n => ∃ w : Fin h, (R_paths w).Adj x y ∧ (x, y) ≠ e_w w).card ≤
        maxEndLoad + cap_load + 2 ∧
      (Finset.univ.filter fun y : Fin n => ∃ w : Fin h, (R_paths w).Adj y x ∧ (y, x) ≠ e_w w).card ≤
        maxEndLoad + cap_load + 2)
    (hcap_le : (cap_load : ℝ) ≤ (1 : ℝ) / 4 * P.η_KS ^ ((9 : ℝ) / 10) * (n : ℝ))
    (hend_le : (maxEndLoad : ℝ) ≤ (1 : ℝ) / 10 * P.η_KS ^ ((9 : ℝ) / 10) * (n : ℝ)) :
    let H_rem : Digraph (Fin n) := {
      Adj := fun u v => (Hstar.Adj u v ∨ C_dir.Adj u v) ∧ ¬ D_zero.Adj u v
      loopless := fun v hv => hv.1.elim (Hstar.loopless v) (C_dir.loopless v)
    }
    let G1' : Digraph (Fin n) := {
      Adj := fun u v => H_rem.Adj u v ∧ (∀ w : Fin h, ¬ (G2_frag w).Adj u v) ∧
        (∀ w : Fin h, ¬ (R_paths w).Adj u v)
      loopless := fun v hv => H_rem.loopless v hv.1
    }
    let Z : Fin h → Finset (Fin n) := fun w => G2_verts w ∪ R_int w
    KSSetting81 P I (ksG1 Hstar ω) J1_in G1' Z := by
  classical
  intro H_rem G1' Z
  obtain ⟨_, _, hη_vs_9, _⟩ := eta_rpow_bounds P.hη_pos P.hη_small
  have hη9_big : (1000 : ℝ) ≤ P.η_KS ^ ((9 : ℝ) / 10) * (n : ℝ) := by
    have hn_nonneg : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    have hmul := mul_le_mul_of_nonneg_right hη_vs_9 hn_nonneg
    linarith
  have hηn_le : P.η_KS * (n : ℝ) ≤ (51 : ℝ) / 100 * P.η_KS ^ ((9 : ℝ) / 10) * (n : ℝ) := by
    have hn_nonneg : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    have hmul := mul_le_mul_of_nonneg_right hη_vs_9 hn_nonneg
    linarith
  -- Auxiliary: `H_rem` is `h`-regular, and every `G2_frag w` and `R_paths w` lies in `H_rem` and are mutually disjoint:
  have hHrem_reg : H_rem.IsRegular h := by
    intro x
    constructor
    · have hA : (Finset.univ.filter fun y => Hstar.Adj x y ∨ C_dir.Adj x y).card = h + 1 := by
        have hunion : (Finset.univ.filter fun y => Hstar.Adj x y ∨ C_dir.Adj x y) =
            (Finset.univ.filter fun y => Hstar.Adj x y) ∪ (Finset.univ.filter fun y => C_dir.Adj x y) := by
          ext y; simp
        rw [hunion, Finset.card_union_of_disjoint]
        · have h1 : (Finset.univ.filter fun y => Hstar.Adj x y).card = Hstar.outDeg x := by
            unfold Digraph.outDeg; congr 1
          have h2 : (Finset.univ.filter fun y => C_dir.Adj x y).card = C_dir.outDeg x := by
            unfold Digraph.outDeg; congr 1
          rw [h1, h2, (hHstar_reg x).1, (hC_reg x).1]
        · rw [Finset.disjoint_left]
          intro y hy1 hy2
          exact hHstar_disj_C x y (Finset.mem_filter.mp hy1).2 (Finset.mem_filter.mp hy2).2
      have hsub : (Finset.univ.filter fun y => D_zero.Adj x y) ⊆
          (Finset.univ.filter fun y => Hstar.Adj x y ∨ C_dir.Adj x y) := fun y hy =>
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hD0_sub x y (Finset.mem_filter.mp hy).2⟩
      have hsdiff : (Finset.univ.filter fun y => H_rem.Adj x y) =
          (Finset.univ.filter fun y => Hstar.Adj x y ∨ C_dir.Adj x y) \
          (Finset.univ.filter fun y => D_zero.Adj x y) := by
        ext y; simp [H_rem]
      have hcard : H_rem.outDeg x = (Finset.univ.filter fun y => H_rem.Adj x y).card := by
        unfold Digraph.outDeg; congr 1; ext y; simp
      have hD0c : (Finset.univ.filter fun y => D_zero.Adj x y).card = 1 := by
        have : (Finset.univ.filter fun y => D_zero.Adj x y).card = D_zero.outDeg x := by
          unfold Digraph.outDeg; congr 1
        rw [this, (hD0_reg x).1]
      rw [hcard, hsdiff, Finset.card_sdiff_of_subset hsub, hA, hD0c]; omega
    · have hA : (Finset.univ.filter fun y => Hstar.Adj y x ∨ C_dir.Adj y x).card = h + 1 := by
        have hunion : (Finset.univ.filter fun y => Hstar.Adj y x ∨ C_dir.Adj y x) =
            (Finset.univ.filter fun y => Hstar.Adj y x) ∪ (Finset.univ.filter fun y => C_dir.Adj y x) := by
          ext y; simp
        rw [hunion, Finset.card_union_of_disjoint]
        · have h1 : (Finset.univ.filter fun y => Hstar.Adj y x).card = Hstar.inDeg x := by
            unfold Digraph.inDeg; congr 1
          have h2 : (Finset.univ.filter fun y => C_dir.Adj y x).card = C_dir.inDeg x := by
            unfold Digraph.inDeg; congr 1
          rw [h1, h2, (hHstar_reg x).2, (hC_reg x).2]
        · rw [Finset.disjoint_left]
          intro y hy1 hy2
          exact hHstar_disj_C y x (Finset.mem_filter.mp hy1).2 (Finset.mem_filter.mp hy2).2
      have hsub : (Finset.univ.filter fun y => D_zero.Adj y x) ⊆
          (Finset.univ.filter fun y => Hstar.Adj y x ∨ C_dir.Adj y x) := fun y hy =>
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hD0_sub y x (Finset.mem_filter.mp hy).2⟩
      have hsdiff : (Finset.univ.filter fun y => H_rem.Adj y x) =
          (Finset.univ.filter fun y => Hstar.Adj y x ∨ C_dir.Adj y x) \
          (Finset.univ.filter fun y => D_zero.Adj y x) := by
        ext y; simp [H_rem]
      have hcard : H_rem.inDeg x = (Finset.univ.filter fun y => H_rem.Adj y x).card := by
        unfold Digraph.inDeg; congr 1; ext y; simp
      have hD0c : (Finset.univ.filter fun y => D_zero.Adj y x).card = 1 := by
        have : (Finset.univ.filter fun y => D_zero.Adj y x).card = D_zero.inDeg x := by
          unfold Digraph.inDeg; congr 1
        rw [this, (hD0_reg x).2]
      rw [hcard, hsdiff, Finset.card_sdiff_of_subset hsub, hA, hD0c]; omega
  have hG2_in_Hrem : ∀ w u v, (G2_frag w).Adj u v → H_rem.Adj u v := fun w u v huv =>
    ⟨Or.inl (hG2_sub w u v huv).1, fun h0 => hD0_not_G2 w u v h0 huv⟩
  have hR_in_Hrem : ∀ w u v, (R_paths w).Adj u v → H_rem.Adj u v := by
    intro w u v huv
    rcases hR_sub w u v huv with heq | ⟨hG1, hn0⟩
    · have h1 : (e_w w).1 = u := congrArg Prod.fst heq.symm
      have h2 : (e_w w).2 = v := congrArg Prod.snd heq.symm
      rw [← h1, ← h2]
      exact ⟨Or.inr (he_w_in_C w).1, (he_w_in_C w).2⟩
    · exact ⟨Or.inl hG1.1, hn0⟩
  have hG2_disj_R : ∀ w₁ w₂ u v, (G2_frag w₁).Adj u v → ¬ (R_paths w₂).Adj u v := by
    intro w₁ w₂ u v h2 hR
    have h2' := hG2_sub w₁ u v h2
    rcases hR_sub w₂ u v hR with heq | ⟨hG1, _⟩
    · have h1 : (e_w w₂).1 = u := congrArg Prod.fst heq.symm
      have h2e : (e_w w₂).2 = v := congrArg Prod.snd heq.symm
      exact hHstar_disj_C u v h2'.1 (by rw [← h1, ← h2e]; exact (he_w_in_C w₂).1)
    · have := hG1.2; have := h2'.2; omega
  -- Now verify all 6 conjuncts of `KSSetting81`:
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- (1) `G1'.IsOriented`:
    intro u v huv hvu
    exact hHvec_orient u v huv.1.1 hvu.1.1
  · -- (2) `symmDiffCard` perturbation on out- and in-neighborhoods `< η^(9/10) * n`:
    intro x
    constructor
    · -- Out-neighborhood:
      let A' := Finset.univ.filter fun y => G1'.Adj x y
      let A := Finset.univ.filter fun y => (ksG1 Hstar ω).Adj x y
      have hsub1 : A' \ A ⊆
          (Finset.univ.filter fun y => C_dir.Adj x y) ∪
          (Finset.univ.filter fun y => (ksG2 Hstar ω).Adj x y ∧ ∀ w, ¬ (G2_frag w).Adj x y) ∪
          (Finset.univ.filter fun y => Hstar.Adj x y ∧ ω.1 (x, y) = 2) := by
        intro y hy
        rcases Finset.mem_sdiff.mp hy with ⟨hy', hny⟩
        have hG1' : G1'.Adj x y := (Finset.mem_filter.mp hy').2
        have hnot1 : ¬ (ksG1 Hstar ω).Adj x y := fun h => hny (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
        rcases hG1'.1.1 with hH | hC
        · have h0 : ω.1 (x, y) ≠ 0 := fun h => hnot1 ⟨hH, h⟩
          have hfin : (ω.1 (x, y)).1 < 3 := (ω.1 (x, y)).2
          by_cases h1 : ω.1 (x, y) = 1
          · exact Finset.mem_union_left _ (Finset.mem_union_right _
              (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨hH, h1⟩, hG1'.2.1⟩))
          · have h2 : ω.1 (x, y) = 2 := by
              apply Fin.ext
              have h0' : (ω.1 (x, y)).1 ≠ 0 := fun h => h0 (Fin.ext h)
              have h1' : (ω.1 (x, y)).1 ≠ 1 := fun h => h1 (Fin.ext h)
              omega
            exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hH, h2⟩)
        · exact Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hC⟩))
      have hsub2 : A \ A' ⊆
          (Finset.univ.filter fun y => D_zero.Adj x y) ∪
          (Finset.univ.filter fun y => ∃ w : Fin h, (R_paths w).Adj x y ∧ (x, y) ≠ e_w w) := by
        intro y hy
        rcases Finset.mem_sdiff.mp hy with ⟨hy1, hny'⟩
        have h1 : (ksG1 Hstar ω).Adj x y := (Finset.mem_filter.mp hy1).2
        have hnot' : ¬ G1'.Adj x y := fun h => hny' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
        by_cases h0 : D_zero.Adj x y
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0⟩)
        · have hnoG2 : ∀ w, ¬ (G2_frag w).Adj x y := fun w h2 => by
            have := (hG2_sub w x y h2).2; have := h1.2; omega
          have hexR : ∃ w : Fin h, (R_paths w).Adj x y := by
            by_contra hnoR
            push Not at hnoR
            exact hnot' ⟨⟨Or.inl h1.1, h0⟩, hnoG2, hnoR⟩
          rcases hexR with ⟨w, hwR⟩
          have hne_ew : (x, y) ≠ e_w w := by
            intro heq
            have h1e : (e_w w).1 = x := congrArg Prod.fst heq.symm
            have h2e : (e_w w).2 = y := congrArg Prod.snd heq.symm
            exact hHstar_disj_C x y h1.1 (by rw [← h1e, ← h2e]; exact (he_w_in_C w).1)
          exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, w, hwR, hne_ew⟩)
      have hc1 : ((A' \ A).card : ℝ) ≤ 1 + (1 : ℝ) / 10 * P.η_KS ^ ((9 : ℝ) / 10) * (n : ℝ) + P.η_KS * (n : ℝ) := by
        have hle := le_trans (Finset.card_le_card hsub1)
          (le_trans (Finset.card_union_le _ _) (Nat.add_le_add_right (Finset.card_union_le _ _) _))
        have hr : ((A' \ A).card : ℝ) ≤
            ((Finset.univ.filter fun y => C_dir.Adj x y).card : ℝ) +
            ((Finset.univ.filter fun y => (ksG2 Hstar ω).Adj x y ∧ ∀ w, ¬ (G2_frag w).Adj x y).card : ℝ) +
            ((Finset.univ.filter fun y => Hstar.Adj x y ∧ ω.1 (x, y) = 2).card : ℝ) := by
          exact_mod_cast hle
        have hCc : ((Finset.univ.filter fun y => C_dir.Adj x y).card : ℝ) = 1 := by
          have : (Finset.univ.filter fun y => C_dir.Adj x y).card = C_dir.outDeg x := by
            unfold Digraph.outDeg; congr 1
          rw [this, (hC_reg x).1]; norm_num
        have hG2c : ((Finset.univ.filter fun y => (ksG2 Hstar ω).Adj x y ∧ ∀ w, ¬ (G2_frag w).Adj x y).card : ℝ) ≤
            (1 : ℝ) / 10 * P.η_KS ^ ((9 : ℝ) / 10) * (n : ℝ) := by
          convert (hG2_vert x).1
        have hunc : ((Finset.univ.filter fun y => Hstar.Adj x y ∧ ω.1 (x, y) = 2).card : ℝ) ≤ P.η_KS * (n : ℝ) := by
          convert (hunalloc x).1
        linarith
      have hc2 : ((A \ A').card : ℝ) ≤ 1 + (maxEndLoad : ℝ) + (cap_load : ℝ) + 2 := by
        have hle := le_trans (Finset.card_le_card hsub2) (Finset.card_union_le _ _)
        have hr : ((A \ A').card : ℝ) ≤
            ((Finset.univ.filter fun y => D_zero.Adj x y).card : ℝ) +
            ((Finset.univ.filter fun y => ∃ w : Fin h, (R_paths w).Adj x y ∧ (x, y) ≠ e_w w).card : ℝ) := by
          exact_mod_cast hle
        have hD0c : ((Finset.univ.filter fun y => D_zero.Adj x y).card : ℝ) = 1 := by
          have : (Finset.univ.filter fun y => D_zero.Adj x y).card = D_zero.outDeg x := by
            unfold Digraph.outDeg; congr 1
          rw [this, (hD0_reg x).1]; norm_num
        have hRc : ((Finset.univ.filter fun y => ∃ w : Fin h, (R_paths w).Adj x y ∧ (x, y) ≠ e_w w).card : ℝ) ≤
            (maxEndLoad : ℝ) + (cap_load : ℝ) + 2 := by
          have h' : (Finset.univ.filter fun y => ∃ w : Fin h, (R_paths w).Adj x y ∧ (x, y) ≠ e_w w).card ≤
              maxEndLoad + cap_load + 2 := by convert (hR_arc_load x).1
          exact_mod_cast h'
        linarith
      have htot : (symmDiffCard A' A : ℝ) ≤ ((A' \ A).card : ℝ) + ((A \ A').card : ℝ) := by
        have := Finset.card_union_le (A' \ A) (A \ A')
        exact_mod_cast this
      have hlt : (symmDiffCard A' A : ℝ) < P.η_KS ^ ((9 : ℝ) / 10) * (n : ℝ) := by linarith
      convert hlt
    · -- In-neighborhood (symmetric):
      let A' := Finset.univ.filter fun y => G1'.Adj y x
      let A := Finset.univ.filter fun y => (ksG1 Hstar ω).Adj y x
      have hsub1 : A' \ A ⊆
          (Finset.univ.filter fun y => C_dir.Adj y x) ∪
          (Finset.univ.filter fun y => (ksG2 Hstar ω).Adj y x ∧ ∀ w, ¬ (G2_frag w).Adj y x) ∪
          (Finset.univ.filter fun y => Hstar.Adj y x ∧ ω.1 (y, x) = 2) := by
        intro y hy
        rcases Finset.mem_sdiff.mp hy with ⟨hy', hny⟩
        have hG1' : G1'.Adj y x := (Finset.mem_filter.mp hy').2
        have hnot1 : ¬ (ksG1 Hstar ω).Adj y x := fun h => hny (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
        rcases hG1'.1.1 with hH | hC
        · have h0 : ω.1 (y, x) ≠ 0 := fun h => hnot1 ⟨hH, h⟩
          have hfin : (ω.1 (y, x)).1 < 3 := (ω.1 (y, x)).2
          by_cases h1 : ω.1 (y, x) = 1
          · exact Finset.mem_union_left _ (Finset.mem_union_right _
              (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨hH, h1⟩, hG1'.2.1⟩))
          · have h2 : ω.1 (y, x) = 2 := by
              apply Fin.ext
              have h0' : (ω.1 (y, x)).1 ≠ 0 := fun h => h0 (Fin.ext h)
              have h1' : (ω.1 (y, x)).1 ≠ 1 := fun h => h1 (Fin.ext h)
              omega
            exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hH, h2⟩)
        · exact Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hC⟩))
      have hsub2 : A \ A' ⊆
          (Finset.univ.filter fun y => D_zero.Adj y x) ∪
          (Finset.univ.filter fun y => ∃ w : Fin h, (R_paths w).Adj y x ∧ (y, x) ≠ e_w w) := by
        intro y hy
        rcases Finset.mem_sdiff.mp hy with ⟨hy1, hny'⟩
        have h1 : (ksG1 Hstar ω).Adj y x := (Finset.mem_filter.mp hy1).2
        have hnot' : ¬ G1'.Adj y x := fun h => hny' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
        by_cases h0 : D_zero.Adj y x
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0⟩)
        · have hnoG2 : ∀ w, ¬ (G2_frag w).Adj y x := fun w h2 => by
            have := (hG2_sub w y x h2).2; have := h1.2; omega
          have hexR : ∃ w : Fin h, (R_paths w).Adj y x := by
            by_contra hnoR
            push Not at hnoR
            exact hnot' ⟨⟨Or.inl h1.1, h0⟩, hnoG2, hnoR⟩
          rcases hexR with ⟨w, hwR⟩
          have hne_ew : (y, x) ≠ e_w w := by
            intro heq
            have h1e : (e_w w).1 = y := congrArg Prod.fst heq.symm
            have h2e : (e_w w).2 = x := congrArg Prod.snd heq.symm
            exact hHstar_disj_C y x h1.1 (by rw [← h1e, ← h2e]; exact (he_w_in_C w).1)
          exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, w, hwR, hne_ew⟩)
      have hc1 : ((A' \ A).card : ℝ) ≤ 1 + (1 : ℝ) / 10 * P.η_KS ^ ((9 : ℝ) / 10) * (n : ℝ) + P.η_KS * (n : ℝ) := by
        have hle := le_trans (Finset.card_le_card hsub1)
          (le_trans (Finset.card_union_le _ _) (Nat.add_le_add_right (Finset.card_union_le _ _) _))
        have hr : ((A' \ A).card : ℝ) ≤
            ((Finset.univ.filter fun y => C_dir.Adj y x).card : ℝ) +
            ((Finset.univ.filter fun y => (ksG2 Hstar ω).Adj y x ∧ ∀ w, ¬ (G2_frag w).Adj y x).card : ℝ) +
            ((Finset.univ.filter fun y => Hstar.Adj y x ∧ ω.1 (y, x) = 2).card : ℝ) := by
          exact_mod_cast hle
        have hCc : ((Finset.univ.filter fun y => C_dir.Adj y x).card : ℝ) = 1 := by
          have : (Finset.univ.filter fun y => C_dir.Adj y x).card = C_dir.inDeg x := by
            unfold Digraph.inDeg; congr 1
          rw [this, (hC_reg x).2]; norm_num
        have hG2c : ((Finset.univ.filter fun y => (ksG2 Hstar ω).Adj y x ∧ ∀ w, ¬ (G2_frag w).Adj y x).card : ℝ) ≤
            (1 : ℝ) / 10 * P.η_KS ^ ((9 : ℝ) / 10) * (n : ℝ) := by
          convert (hG2_vert x).2.1
        have hunc : ((Finset.univ.filter fun y => Hstar.Adj y x ∧ ω.1 (y, x) = 2).card : ℝ) ≤ P.η_KS * (n : ℝ) := by
          convert (hunalloc x).2
        linarith
      have hc2 : ((A \ A').card : ℝ) ≤ 1 + (maxEndLoad : ℝ) + (cap_load : ℝ) + 2 := by
        have hle := le_trans (Finset.card_le_card hsub2) (Finset.card_union_le _ _)
        have hr : ((A \ A').card : ℝ) ≤
            ((Finset.univ.filter fun y => D_zero.Adj y x).card : ℝ) +
            ((Finset.univ.filter fun y => ∃ w : Fin h, (R_paths w).Adj y x ∧ (y, x) ≠ e_w w).card : ℝ) := by
          exact_mod_cast hle
        have hD0c : ((Finset.univ.filter fun y => D_zero.Adj y x).card : ℝ) = 1 := by
          have : (Finset.univ.filter fun y => D_zero.Adj y x).card = D_zero.inDeg x := by
            unfold Digraph.inDeg; congr 1
          rw [this, (hD0_reg x).2]; norm_num
        have hRc : ((Finset.univ.filter fun y => ∃ w : Fin h, (R_paths w).Adj y x ∧ (y, x) ≠ e_w w).card : ℝ) ≤
            (maxEndLoad : ℝ) + (cap_load : ℝ) + 2 := by
          have h' : (Finset.univ.filter fun y => ∃ w : Fin h, (R_paths w).Adj y x ∧ (y, x) ≠ e_w w).card ≤
              maxEndLoad + cap_load + 2 := by convert (hR_arc_load x).2
          exact_mod_cast h'
        linarith
      have htot : (symmDiffCard A' A : ℝ) ≤ ((A' \ A).card : ℝ) + ((A \ A').card : ℝ) := by
        have := Finset.card_union_le (A' \ A) (A \ A')
        exact_mod_cast this
      have hlt : (symmDiffCard A' A : ℝ) < P.η_KS ^ ((9 : ℝ) / 10) * (n : ℝ) := by linarith
      convert hlt
  · -- (3) Hub-wise disjointness & discrepancy of `Z w = G2_verts w ∪ R_int w`:
    intro w
    constructor
    · rw [Finset.disjoint_union_left]
      refine ⟨(hG2_hub w).2.1, ?_⟩
      rw [Finset.disjoint_left]
      intro x hxR hxY
      have hsp := hR_int_sub w hxR
      have hnf : x ∉ I.forbidden w := (Finset.mem_filter.mp hsp).2.1
      apply hnf
      unfold KSIntervals.forbidden
      rcases Finset.mem_union.mp hxY with h1 | h2
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ h1))
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ h2)
    · have htri : (symmDiffCard (Z w) (Finset.univ \ J1_in w) : ℝ) ≤
          (symmDiffCard (G2_verts w) (Finset.univ \ J1_in w) : ℝ) + ((R_int w).card : ℝ) := by
        exact_mod_cast symmDiffCard_union_le (G2_verts w) (R_int w) (Finset.univ \ J1_in w)
      have h1 := (hG2_hub w).2.2.1
      have h2 : ((R_int w).card : ℝ) ≤ 2 * P.η_KS * (n : ℝ) := by
        rw [hR_int_card w]; exact (hG2_hub w).2.2.2.2.2
      linarith
  · -- (4) Vertex-wise discrepancy of `Zvert x`:
    intro x
    have heq : (Finset.univ.filter fun w : Fin h => x ∈ Z w) =
        (Finset.univ.filter fun w : Fin h => x ∈ G2_verts w) ∪
        (Finset.univ.filter fun w : Fin h => x ∈ R_int w) := by
      ext w; simp [Z]
    have htri : (symmDiffCard (Finset.univ.filter fun w : Fin h => x ∈ Z w)
          (Finset.univ \ (Finset.univ.filter fun w : Fin h => x ∈ J1_in w)) : ℝ) ≤
        (symmDiffCard (Finset.univ.filter fun w : Fin h => x ∈ G2_verts w)
          (Finset.univ \ (Finset.univ.filter fun w : Fin h => x ∈ J1_in w)) : ℝ) +
        ((Finset.univ.filter fun w : Fin h => x ∈ R_int w).card : ℝ) := by
      rw [heq]; exact_mod_cast symmDiffCard_union_le _ _ _
    have h1 := (hG2_vert x).2.2
    have h2 : ((Finset.univ.filter fun w : Fin h => x ∈ R_int w).card : ℝ) ≤ (cap_load : ℝ) + 2 := by
      exact_mod_cast hR_int_load x
    have hlt : (symmDiffCard (Finset.univ.filter fun w : Fin h => x ∈ Z w)
        (Finset.univ \ (Finset.univ.filter fun w : Fin h => x ∈ J1_in w)) : ℝ) <
        P.η_KS ^ ((9 : ℝ) / 10) * (n : ℝ) := by linarith
    convert hlt
  · -- (5) Exact semidegree identity `G1'.outDeg x + I.t1 + (Zvert x).card = h` (and `inDeg`):
    -- First characterize `(G2_frag w).outDeg x + (R_paths w).outDeg x` for every `x, w`!
    have hhub_deg : ∀ (x : Fin n) (w : Fin h),
        (G2_frag w).outDeg x + (R_paths w).outDeg x =
          (if x ∈ Z w then 1 else 0) +
          (if ∃ a len, (a, x, len) ∈ I.intervals1 w then 1 else 0) ∧
        (G2_frag w).inDeg x + (R_paths w).inDeg x =
          (if x ∈ Z w then 1 else 0) +
          (if ∃ b_plus len, (x, b_plus, len) ∈ I.intervals1 w then 1 else 0) := by
      intro x w
      have hG2pc := (hG2_hub w).2.2.2.2.1
      have hRpc := hR_pc w
      have hbp1 := (hG2_hub w).2.2.2.1
      have hdisj_G2_Rint : Disjoint (G2_verts w) (R_int w) :=
        Disjoint.mono_right (hR_int_sub w) (hG2_hub w).1
      -- Helper: any vertex outside `cov` has `outDeg = 0` and `inDeg = 0`:
      have hout_zero_of_not_mem : ∀ {D : Digraph (Fin n)} {eps cov},
          IsDirectedPathCollection D eps cov → x ∉ cov → D.outDeg x = 0 := by
        intro D eps cov hpc hnx
        unfold Digraph.outDeg
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro y _ hxy; exact hnx (hpc.1 x y hxy).1
      have hin_zero_of_not_mem : ∀ {D : Digraph (Fin n)} {eps cov},
          IsDirectedPathCollection D eps cov → x ∉ cov → D.inDeg x = 0 := by
        intro D eps cov hpc hnx
        unfold Digraph.inDeg
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro y _ hyx; exact hnx (hpc.1 y x hyx).2
      -- Helper: characterize `(∃ a len, (a, x, len) ∈ I.intervals1 w)` via `bpSegEndpoints (bp w) 1`:
      have hfin1_iff : (∃ a len, (a, x, len) ∈ I.intervals1 w) ↔
          (∃ i : Fin (bp w).numSegs, (bp w).segKind i = 1 ∧ (bp w).segStart (bpNext (bp w) i) = x) := by
        constructor
        · rintro ⟨a, len, hiv⟩
          have hmem : (a, x, 8 * len) ∈ bpSegEndpoints (bp w) 1 := by
            rw [hbp1]; exact Finset.mem_image.mpr ⟨(a, x, len), hiv, rfl⟩
          rcases Finset.mem_image.mp hmem with ⟨i, hi, heq⟩
          exact ⟨i, (Finset.mem_filter.mp hi).2, congrArg (fun t => t.2.1) heq⟩
        · rintro ⟨i, hk, hx⟩
          have hmem : bpSegTriple (bp w) i ∈ (I.intervals1 w).image (fun iv => (iv.1, iv.2.1, 8 * iv.2.2)) := by
            rw [← hbp1]; exact Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩, rfl⟩
          rcases Finset.mem_image.mp hmem with ⟨iv, hiv, heq⟩
          have hx' : iv.2.1 = x := (congrArg (fun t => t.2.1) heq).trans hx
          exact ⟨iv.1, iv.2.2, by rcases iv with ⟨a, b, l⟩; dsimp only at hx'; subst hx'; exact hiv⟩
      have hst1_iff : (∃ b_plus len, (x, b_plus, len) ∈ I.intervals1 w) ↔
          (∃ i : Fin (bp w).numSegs, (bp w).segKind i = 1 ∧ (bp w).segStart i = x) := by
        constructor
        · rintro ⟨b, len, hiv⟩
          have hmem : (x, b, 8 * len) ∈ bpSegEndpoints (bp w) 1 := by
            rw [hbp1]; exact Finset.mem_image.mpr ⟨(x, b, len), hiv, rfl⟩
          rcases Finset.mem_image.mp hmem with ⟨i, hi, heq⟩
          exact ⟨i, (Finset.mem_filter.mp hi).2, congrArg Prod.fst heq⟩
        · rintro ⟨i, hk, hx⟩
          have hmem : bpSegTriple (bp w) i ∈ (I.intervals1 w).image (fun iv => (iv.1, iv.2.1, 8 * iv.2.2)) := by
            rw [← hbp1]; exact Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩, rfl⟩
          rcases Finset.mem_image.mp hmem with ⟨iv, hiv, heq⟩
          have hx' : iv.1 = x := (congrArg Prod.fst heq).trans hx
          exact ⟨iv.2.1, iv.2.2, by rcases iv with ⟨a, b, l⟩; dsimp only at hx'; subst hx'; exact hiv⟩
      -- Note: if `x ∈ I.Y1 w ∪ I.Y1_plus w`, then `x ∉ Z w`:
      have hZ_disj_Y1 : Disjoint (Z w) (I.Y1 w ∪ I.Y1_plus w) := by
        rw [Finset.disjoint_union_left]
        refine ⟨(hG2_hub w).2.1, ?_⟩
        rw [Finset.disjoint_left]
        intro y hyR hyY
        have hnf := (Finset.mem_filter.mp (hR_int_sub w hyR)).2.1
        apply hnf; unfold KSIntervals.forbidden
        rcases Finset.mem_union.mp hyY with h1 | h2
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ h1))
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ h2)
      -- Note: every `segKind = 0` start and finish lies in `G2_verts w`:
      have h0_ends_in_G2 : ∀ i : Fin (bp w).numSegs, (bp w).segKind i = 0 →
          (bp w).segStart i ∈ G2_verts w ∧ (bp w).segStart (bpNext (bp w) i) ∈ G2_verts w := by
        intro i hk
        have hep : bpSegTriple (bp w) i ∈ bpSegEndpoints (bp w) 0 :=
          Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩, rfl⟩
        rcases hG2pc.2.2.2 _ hep with ⟨k, hkeq, path, _, hp0, hplast, hadj⟩
        have hpos : 1 ≤ k := by rw [hkeq]; exact (bp w).hG2_len_ge i hk
        have ha0 := hG2pc.1 _ _ (hadj ⟨0, by omega⟩)
        have ha1 := hG2pc.1 _ _ (hadj ⟨k - 1, by omega⟩)
        rw [hp0] at ha0
        have heq_last : (⟨k - 1 + 1, by omega⟩ : Fin (k + 1)) = ⟨k, by omega⟩ := Fin.ext (by dsimp only; omega)
        rw [heq_last, hplast] at ha1
        exact ⟨ha0.1, ha1.2⟩
      -- Note: `R_int w` contains NO `segStart`:
      have hRint_no_start : ∀ j : Fin (bp w).numSegs, (bp w).segStart j ∉ R_int w := fun j hj =>
        hstart_not_spoke w j (hR_int_sub w hj)
      -- Helper: characterize `R_paths w` degrees:
      have hR_out_of_start : ∀ j : Fin (bp w).numSegs, (bp w).segStart j = x →
          (R_paths w).outDeg x = (if (bp w).segKind j = 2 then 1 else 0) ∧
          (R_paths w).inDeg x = (if (bp w).segKind j = 2 then 0 else 1) := by
        intro j hj
        have hmem_cov : x ∈ R_int w ∪ Finset.univ.image (bp w).segStart :=
          Finset.mem_union_right _ (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, hj⟩)
        have hd := hRpc.2.1 x hmem_cov
        by_cases hkj : (bp w).segKind j = 2
        · have hno_fin : ¬ ∃ a len, (a, x, len) ∈ bpSegEndpoints (bp w) 2 := by
            rintro ⟨a, len, hep⟩
            rcases Finset.mem_image.mp hep with ⟨k, hk, heq⟩
            have hnxt : bpNext (bp w) k = j := (bp w).hstarts_inj ((congrArg (fun t => t.2.1) heq).trans hj.symm)
            have hne2 := (bp_hkind2_alt (bp w) k).mp (Finset.mem_filter.mp hk).2
            rw [hnxt] at hne2; exact hne2 hkj
          have hyes_st : ∃ b len, (x, b, len) ∈ bpSegEndpoints (bp w) 2 :=
            ⟨(bp w).segStart (bpNext (bp w) j), (bp w).segLen j,
              Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hkj⟩, by simp [bpSegTriple, hj]⟩⟩
          simp only [hno_fin, hyes_st, hkj, ↓reduceIte] at hd ⊢
          exact hd
        · let k := bpPrev (bp w) j
          have hkk : (bp w).segKind k = 2 := (bp_hkind2_alt (bp w) k).mpr (by rwa [bpNext_bpPrev])
          have hyes_fin : ∃ a len, (a, x, len) ∈ bpSegEndpoints (bp w) 2 :=
            ⟨(bp w).segStart k, (bp w).segLen k,
              Finset.mem_image.mpr ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hkk⟩, by
                simp [bpSegTriple, k, bpNext_bpPrev, hj]⟩⟩
          have hno_st : ¬ ∃ b len, (x, b, len) ∈ bpSegEndpoints (bp w) 2 := by
            rintro ⟨b, len, hep⟩
            rcases Finset.mem_image.mp hep with ⟨k', hk', heq⟩
            have heq' : k' = j := (bp w).hstarts_inj ((congrArg Prod.fst heq).trans hj.symm)
            subst heq'; exact hkj (Finset.mem_filter.mp hk').2
          simp only [hyes_fin, hno_st, hkj, ↓reduceIte] at hd ⊢
          exact hd
      -- Case split on `x ∈ G2_verts w`, `x ∈ R_int w`, or `x ∉ Z w`:
      by_cases hxG2 : x ∈ G2_verts w
      · have hxZ : x ∈ Z w := Finset.mem_union_left _ hxG2
        have hnxR : x ∉ R_int w := Finset.disjoint_left.mp hdisj_G2_Rint hxG2
        have hno_fin1 : ¬ ∃ a len, (a, x, len) ∈ I.intervals1 w := by
          rintro ⟨a, len, hiv⟩
          exact Finset.disjoint_left.mp hZ_disj_Y1 hxZ
            (Finset.mem_union_right _ (I.intervals1_endpoints w _ hiv).2.1)
        have hno_st1 : ¬ ∃ b len, (x, b, len) ∈ I.intervals1 w := by
          rintro ⟨b, len, hiv⟩
          exact Finset.disjoint_left.mp hZ_disj_Y1 hxZ
            (Finset.mem_union_left _ (I.intervals1_endpoints w _ hiv).1)
        simp only [hxZ, hno_fin1, hno_st1, ↓reduceIte, Nat.add_zero]
        have hG2d := hG2pc.2.1 x hxG2
        by_cases hst : ∃ j : Fin (bp w).numSegs, (bp w).segStart j = x
        · rcases hst with ⟨j, hj⟩
          have hRd := hR_out_of_start j hj
          have h0fin_iff : (∃ a len, (a, x, len) ∈ bpSegEndpoints (bp w) 0) ↔ (bp w).segKind j = 2 := by
            constructor
            · rintro ⟨a, len, hep⟩
              rcases Finset.mem_image.mp hep with ⟨k, hk, heq⟩
              have hnxt : bpNext (bp w) k = j := (bp w).hstarts_inj ((congrArg (fun t => t.2.1) heq).trans hj.symm)
              have hk0 : (bp w).segKind k = 0 := (Finset.mem_filter.mp hk).2
              have hne2 : (bp w).segKind k ≠ 2 := by rw [hk0]; decide
              rw [← hnxt]
              by_contra hnj
              exact hne2 ((bp_hkind2_alt (bp w) k).mpr hnj)
            · intro hkj2
              let k := bpPrev (bp w) j
              have hkn2 : (bp w).segKind k ≠ 2 := fun hk2 =>
                ((bp_hkind2_alt (bp w) k).mp hk2) (by rwa [bpNext_bpPrev])
              have hk_ne1 : (bp w).segKind k ≠ 1 := fun hk1 =>
                hno_fin1 (hfin1_iff.mpr ⟨k, hk1, by rw [bpNext_bpPrev]; exact hj⟩)
              have hk0 : (bp w).segKind k = 0 := by
                have hfin := ((bp w).segKind k).2
                have h1 : ((bp w).segKind k).1 ≠ 1 := fun h => hk_ne1 (Fin.ext h)
                have h2 : ((bp w).segKind k).1 ≠ 2 := fun h => hkn2 (Fin.ext h)
                exact Fin.ext (by omega)
              exact ⟨(bp w).segStart k, (bp w).segLen k,
                Finset.mem_image.mpr ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk0⟩,
                  by simp [bpSegTriple, k, bpNext_bpPrev, hj]⟩⟩
          have h0st_iff : (∃ b len, (x, b, len) ∈ bpSegEndpoints (bp w) 0) ↔ (bp w).segKind j ≠ 2 := by
            constructor
            · rintro ⟨b, len, hep⟩
              rcases Finset.mem_image.mp hep with ⟨k, hk, heq⟩
              have hkeq : k = j := (bp w).hstarts_inj ((congrArg Prod.fst heq).trans hj.symm)
              subst hkeq; rw [(Finset.mem_filter.mp hk).2]; decide
            · intro hjn2
              have hj_ne1 : (bp w).segKind j ≠ 1 := fun hj1 =>
                hno_st1 (hst1_iff.mpr ⟨j, hj1, hj⟩)
              have hj0 : (bp w).segKind j = 0 := by
                have hfin := ((bp w).segKind j).2
                have h1 : ((bp w).segKind j).1 ≠ 1 := fun h => hj_ne1 (Fin.ext h)
                have h2 : ((bp w).segKind j).1 ≠ 2 := fun h => hjn2 (Fin.ext h)
                exact Fin.ext (by omega)
              exact ⟨(bp w).segStart (bpNext (bp w) j), (bp w).segLen j,
                Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj0⟩,
                  by simp [bpSegTriple, hj]⟩⟩
          rw [hG2d.1, hG2d.2, hRd.1, hRd.2]
          by_cases hkj2 : (bp w).segKind j = 2
          · simp [h0fin_iff.mpr hkj2, hkj2, h0st_iff]
          · simp [h0fin_iff, hkj2, h0st_iff.mpr hkj2]
        · -- `x` is NOT any `segStart`:
          have hnx_covR : x ∉ R_int w ∪ Finset.univ.image (bp w).segStart := by
            intro hm; rcases Finset.mem_union.mp hm with h1 | h2
            · exact hnxR h1
            · rcases Finset.mem_image.mp h2 with ⟨j, _, hj⟩; exact hst ⟨j, hj⟩
          have hR0o := hout_zero_of_not_mem hRpc hnx_covR
          have hR0i := hin_zero_of_not_mem hRpc hnx_covR
          have hno0f : ¬ ∃ a len, (a, x, len) ∈ bpSegEndpoints (bp w) 0 := by
            rintro ⟨a, len, hep⟩; rcases Finset.mem_image.mp hep with ⟨k, _, heq⟩
            exact hst ⟨bpNext (bp w) k, congrArg (fun t => t.2.1) heq⟩
          have hno0s : ¬ ∃ b len, (x, b, len) ∈ bpSegEndpoints (bp w) 0 := by
            rintro ⟨b, len, hep⟩; rcases Finset.mem_image.mp hep with ⟨k, _, heq⟩
            exact hst ⟨k, congrArg Prod.fst heq⟩
          rw [hG2d.1, hG2d.2, hR0o, hR0i]
          simp [hno0f, hno0s]
      · by_cases hxR : x ∈ R_int w
        · have hxZ : x ∈ Z w := Finset.mem_union_right _ hxR
          have hno_fin1 : ¬ ∃ a len, (a, x, len) ∈ I.intervals1 w := by
            rintro ⟨a, len, hiv⟩
            exact Finset.disjoint_left.mp hZ_disj_Y1 hxZ
              (Finset.mem_union_right _ (I.intervals1_endpoints w _ hiv).2.1)
          have hno_st1 : ¬ ∃ b len, (x, b, len) ∈ I.intervals1 w := by
            rintro ⟨b, len, hiv⟩
            exact Finset.disjoint_left.mp hZ_disj_Y1 hxZ
              (Finset.mem_union_left _ (I.intervals1_endpoints w _ hiv).1)
          simp only [hxZ, hno_fin1, hno_st1, ↓reduceIte, Nat.add_zero]
          have hG20o := hout_zero_of_not_mem hG2pc hxG2
          have hG20i := hin_zero_of_not_mem hG2pc hxG2
          have hRd := hRpc.2.1 x (Finset.mem_union_left _ hxR)
          have hno2f : ¬ ∃ a len, (a, x, len) ∈ bpSegEndpoints (bp w) 2 := by
            rintro ⟨a, len, hep⟩; rcases Finset.mem_image.mp hep with ⟨k, _, heq⟩
            have h : (bp w).segStart (bpNext (bp w) k) = x := congrArg (fun t => t.2.1) heq
            exact hRint_no_start (bpNext (bp w) k) (by rw [h]; exact hxR)
          have hno2s : ¬ ∃ b len, (x, b, len) ∈ bpSegEndpoints (bp w) 2 := by
            rintro ⟨b, len, hep⟩; rcases Finset.mem_image.mp hep with ⟨k, _, heq⟩
            have h : (bp w).segStart k = x := congrArg Prod.fst heq
            exact hRint_no_start k (by rw [h]; exact hxR)
          rw [hG20o, hG20i, hRd.1, hRd.2]
          simp [hno2f, hno2s]
        · -- `x ∉ Z w`:
          have hnxZ : x ∉ Z w := fun h => (Finset.mem_union.mp h).elim hxG2 hxR
          simp only [hnxZ, ↓reduceIte, Nat.zero_add]
          have hG20o := hout_zero_of_not_mem hG2pc hxG2
          have hG20i := hin_zero_of_not_mem hG2pc hxG2
          rw [hG20o, hG20i, Nat.zero_add, Nat.zero_add]
          by_cases hst : ∃ j : Fin (bp w).numSegs, (bp w).segStart j = x
          · rcases hst with ⟨j, hj⟩
            have hRd := hR_out_of_start j hj
            rw [hRd.1, hRd.2]
            have hiff_out : (bp w).segKind j = 2 ↔ ∃ a len, (a, x, len) ∈ I.intervals1 w := by
              rw [hfin1_iff]
              constructor
              · intro hkj2
                let k := bpPrev (bp w) j
                have hkn2 : (bp w).segKind k ≠ 2 := fun hk2 =>
                  ((bp_hkind2_alt (bp w) k).mp hk2) (by rwa [bpNext_bpPrev])
                have hkn0 : (bp w).segKind k ≠ 0 := fun hk0 =>
                  hxG2 (by have := (h0_ends_in_G2 k hk0).2; rwa [bpNext_bpPrev, hj] at this)
                have hk1 : (bp w).segKind k = 1 := by
                  have hfin := ((bp w).segKind k).2
                  have h0 : ((bp w).segKind k).1 ≠ 0 := fun h => hkn0 (Fin.ext h)
                  have h2 : ((bp w).segKind k).1 ≠ 2 := fun h => hkn2 (Fin.ext h)
                  exact Fin.ext (by omega)
                exact ⟨k, hk1, by rw [bpNext_bpPrev]; exact hj⟩
              · rintro ⟨k, hk1, hkx⟩
                have hnxt : bpNext (bp w) k = j := (bp w).hstarts_inj (hkx.trans hj.symm)
                rw [← hnxt]
                by_contra hne
                have hk2 := (bp_hkind2_alt (bp w) k).mpr hne
                rw [hk1] at hk2; exact absurd hk2 (by decide)
            have hiff_in : (bp w).segKind j ≠ 2 ↔ ∃ b_plus len, (x, b_plus, len) ∈ I.intervals1 w := by
              rw [hst1_iff]
              constructor
              · intro hjn2
                have hjn0 : (bp w).segKind j ≠ 0 := fun hj0 =>
                  hxG2 (by have := (h0_ends_in_G2 j hj0).1; rwa [hj] at this)
                have hj1 : (bp w).segKind j = 1 := by
                  have hfin := ((bp w).segKind j).2
                  have h0 : ((bp w).segKind j).1 ≠ 0 := fun h => hjn0 (Fin.ext h)
                  have h2 : ((bp w).segKind j).1 ≠ 2 := fun h => hjn2 (Fin.ext h)
                  exact Fin.ext (by omega)
                exact ⟨j, hj1, hj⟩
              · rintro ⟨k, hk1, hkx⟩
                have hkj : k = j := (bp w).hstarts_inj (hkx.trans hj.symm)
                subst hkj; rw [hk1]; decide
            constructor
            · by_cases h : (bp w).segKind j = 2
              · simp [h, hiff_out.mp h]
              · simp [h, mt hiff_out.mpr h]
            · by_cases h : (bp w).segKind j = 2
              · simp [h, mt hiff_in.mpr (not_not.mpr h)]
              · simp [h, hiff_in.mp h]
          · -- `x ∉ cov_R` and not any `segStart`:
            have hnx_covR : x ∉ R_int w ∪ Finset.univ.image (bp w).segStart := by
              intro hm; rcases Finset.mem_union.mp hm with h1 | h2
              · exact hxR h1
              · rcases Finset.mem_image.mp h2 with ⟨j, _, hj⟩; exact hst ⟨j, hj⟩
            have hno_fin1 : ¬ ∃ a len, (a, x, len) ∈ I.intervals1 w := by
              rw [hfin1_iff]; rintro ⟨k, _, hk⟩; exact hst ⟨bpNext (bp w) k, hk⟩
            have hno_st1 : ¬ ∃ b len, (x, b, len) ∈ I.intervals1 w := by
              rw [hst1_iff]; rintro ⟨k, _, hk⟩; exact hst ⟨k, hk⟩
            rw [hout_zero_of_not_mem hRpc hnx_covR, hin_zero_of_not_mem hRpc hnx_covR]
            simp [hno_fin1, hno_st1]
    -- Now sum `hhub_deg` over `w : Fin h` and combine with partition of `H_rem`:
    intro x
    have hsum_out : G1'.outDeg x + ∑ w : Fin h, ((G2_frag w).outDeg x + (R_paths w).outDeg x) = h := by
      -- Partition `H_rem.outNeighbors x` into `G1'`, `⋃_w G2_frag w`, and `⋃_w R_paths w`:
      let S_H := Finset.univ.filter fun y => H_rem.Adj x y
      let S_1 := Finset.univ.filter fun y => G1'.Adj x y
      let S_2 (w : Fin h) := Finset.univ.filter fun y => (G2_frag w).Adj x y
      let S_R (w : Fin h) := Finset.univ.filter fun y => (R_paths w).Adj x y
      have hpart : S_H = S_1 ∪ Finset.univ.biUnion (fun w => S_2 w ∪ S_R w) := by
        ext y; simp only [S_H, S_1, S_2, S_R, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_union, Finset.mem_biUnion, G1']
        constructor
        · intro hH
          by_cases h2 : ∃ w, (G2_frag w).Adj x y
          · rcases h2 with ⟨w, hw⟩; exact Or.inr ⟨w, Or.inl hw⟩
          · by_cases hR : ∃ w, (R_paths w).Adj x y
            · rcases hR with ⟨w, hw⟩; exact Or.inr ⟨w, Or.inr hw⟩
            · push Not at h2 hR; exact Or.inl ⟨hH, h2, hR⟩
        · rintro (⟨hH, _, _⟩ | ⟨w, h2 | hR⟩)
          · exact hH
          · exact hG2_in_Hrem w x y h2
          · exact hR_in_Hrem w x y hR
      have hdisj_top : Disjoint S_1 (Finset.univ.biUnion fun w => S_2 w ∪ S_R w) := by
        rw [Finset.disjoint_left]; intro y hy1 hy2
        have h1 := (Finset.mem_filter.mp hy1).2
        rcases Finset.mem_biUnion.mp hy2 with ⟨w, _, hw⟩
        rcases Finset.mem_union.mp hw with h2 | hR
        · exact h1.2.1 w (Finset.mem_filter.mp h2).2
        · exact h1.2.2 w (Finset.mem_filter.mp hR).2
      have hdisj_w : ∀ w₁ ∈ (Finset.univ : Finset (Fin h)), ∀ w₂ ∈ Finset.univ, w₁ ≠ w₂ →
          Disjoint (S_2 w₁ ∪ S_R w₁) (S_2 w₂ ∪ S_R w₂) := by
        intro w₁ _ w₂ _ hne
        rw [Finset.disjoint_left]; intro y h1 h2
        rcases Finset.mem_union.mp h1 with h1a | h1b <;> rcases Finset.mem_union.mp h2 with h2a | h2b
        · exact hG2_disj w₁ w₂ x y hne (Finset.mem_filter.mp h1a).2 (Finset.mem_filter.mp h2a).2
        · exact hG2_disj_R w₁ w₂ x y (Finset.mem_filter.mp h1a).2 (Finset.mem_filter.mp h2b).2
        · exact hG2_disj_R w₂ w₁ x y (Finset.mem_filter.mp h2a).2 (Finset.mem_filter.mp h1b).2
        · exact hR_disj w₁ w₂ x y hne (Finset.mem_filter.mp h1b).2 (Finset.mem_filter.mp h2b).2
      have hdisj_2R : ∀ w : Fin h, Disjoint (S_2 w) (S_R w) := fun w => by
        rw [Finset.disjoint_left]; intro y h2 hR
        exact hG2_disj_R w w x y (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp hR).2
      have hSH_card : S_H.card = h := by
        have : S_H.card = H_rem.outDeg x := by unfold Digraph.outDeg; congr 1; ext y; simp [S_H]
        rw [this, (hHrem_reg x).1]
      have hS1_card : S_1.card = G1'.outDeg x := by unfold Digraph.outDeg; congr 1; ext y; simp [S_1]
      have hS2_card : ∀ w, (S_2 w).card = (G2_frag w).outDeg x := fun w => by
        unfold Digraph.outDeg; congr 1
      have hSR_card : ∀ w, (S_R w).card = (R_paths w).outDeg x := fun w => by
        unfold Digraph.outDeg; congr 1
      have hpc := congrArg Finset.card hpart
      rw [hSH_card, Finset.card_union_of_disjoint hdisj_top, Finset.card_biUnion hdisj_w, hS1_card] at hpc
      have hsum_eq : ∑ w : Fin h, (S_2 w ∪ S_R w).card =
          ∑ w : Fin h, ((G2_frag w).outDeg x + (R_paths w).outDeg x) :=
        Finset.sum_congr rfl fun w _ => by rw [Finset.card_union_of_disjoint (hdisj_2R w), hS2_card w, hSR_card w]
      omega
    have hsum_in : G1'.inDeg x + ∑ w : Fin h, ((G2_frag w).inDeg x + (R_paths w).inDeg x) = h := by
      let S_H := Finset.univ.filter fun y => H_rem.Adj y x
      let S_1 := Finset.univ.filter fun y => G1'.Adj y x
      let S_2 (w : Fin h) := Finset.univ.filter fun y => (G2_frag w).Adj y x
      let S_R (w : Fin h) := Finset.univ.filter fun y => (R_paths w).Adj y x
      have hpart : S_H = S_1 ∪ Finset.univ.biUnion (fun w => S_2 w ∪ S_R w) := by
        ext y; simp only [S_H, S_1, S_2, S_R, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_union, Finset.mem_biUnion, G1']
        constructor
        · intro hH
          by_cases h2 : ∃ w, (G2_frag w).Adj y x
          · rcases h2 with ⟨w, hw⟩; exact Or.inr ⟨w, Or.inl hw⟩
          · by_cases hR : ∃ w, (R_paths w).Adj y x
            · rcases hR with ⟨w, hw⟩; exact Or.inr ⟨w, Or.inr hw⟩
            · push Not at h2 hR; exact Or.inl ⟨hH, h2, hR⟩
        · rintro (⟨hH, _, _⟩ | ⟨w, h2 | hR⟩)
          · exact hH
          · exact hG2_in_Hrem w y x h2
          · exact hR_in_Hrem w y x hR
      have hdisj_top : Disjoint S_1 (Finset.univ.biUnion fun w => S_2 w ∪ S_R w) := by
        rw [Finset.disjoint_left]; intro y hy1 hy2
        have h1 := (Finset.mem_filter.mp hy1).2
        rcases Finset.mem_biUnion.mp hy2 with ⟨w, _, hw⟩
        rcases Finset.mem_union.mp hw with h2 | hR
        · exact h1.2.1 w (Finset.mem_filter.mp h2).2
        · exact h1.2.2 w (Finset.mem_filter.mp hR).2
      have hdisj_w : ∀ w₁ ∈ (Finset.univ : Finset (Fin h)), ∀ w₂ ∈ Finset.univ, w₁ ≠ w₂ →
          Disjoint (S_2 w₁ ∪ S_R w₁) (S_2 w₂ ∪ S_R w₂) := by
        intro w₁ _ w₂ _ hne
        rw [Finset.disjoint_left]; intro y h1 h2
        rcases Finset.mem_union.mp h1 with h1a | h1b <;> rcases Finset.mem_union.mp h2 with h2a | h2b
        · exact hG2_disj w₁ w₂ y x hne (Finset.mem_filter.mp h1a).2 (Finset.mem_filter.mp h2a).2
        · exact hG2_disj_R w₁ w₂ y x (Finset.mem_filter.mp h1a).2 (Finset.mem_filter.mp h2b).2
        · exact hG2_disj_R w₂ w₁ y x (Finset.mem_filter.mp h2a).2 (Finset.mem_filter.mp h1b).2
        · exact hR_disj w₁ w₂ y x hne (Finset.mem_filter.mp h1b).2 (Finset.mem_filter.mp h2b).2
      have hdisj_2R : ∀ w : Fin h, Disjoint (S_2 w) (S_R w) := fun w => by
        rw [Finset.disjoint_left]; intro y h2 hR
        exact hG2_disj_R w w y x (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp hR).2
      have hSH_card : S_H.card = h := by
        have : S_H.card = H_rem.inDeg x := by unfold Digraph.inDeg; congr 1; ext y; simp [S_H]
        rw [this, (hHrem_reg x).2]
      have hS1_card : S_1.card = G1'.inDeg x := by unfold Digraph.inDeg; congr 1; ext y; simp [S_1]
      have hS2_card : ∀ w, (S_2 w).card = (G2_frag w).inDeg x := fun w => by
        unfold Digraph.inDeg; congr 1
      have hSR_card : ∀ w, (S_R w).card = (R_paths w).inDeg x := fun w => by
        unfold Digraph.inDeg; congr 1
      have hpc := congrArg Finset.card hpart
      rw [hSH_card, Finset.card_union_of_disjoint hdisj_top, Finset.card_biUnion hdisj_w, hS1_card] at hpc
      have hsum_eq : ∑ w : Fin h, (S_2 w ∪ S_R w).card =
          ∑ w : Fin h, ((G2_frag w).inDeg x + (R_paths w).inDeg x) :=
        Finset.sum_congr rfl fun w _ => by rw [Finset.card_union_of_disjoint (hdisj_2R w), hS2_card w, hSR_card w]
      omega
    have heval_out : ∑ w : Fin h, ((G2_frag w).outDeg x + (R_paths w).outDeg x) =
        (Finset.univ.filter fun w : Fin h => x ∈ Z w).card + I.t1 := by
      calc ∑ w : Fin h, ((G2_frag w).outDeg x + (R_paths w).outDeg x)
          = ∑ w : Fin h, ((if x ∈ Z w then 1 else 0) +
              (if ∃ a len, (a, x, len) ∈ I.intervals1 w then 1 else 0)) :=
            Finset.sum_congr rfl fun w _ => (hhub_deg x w).1
        _ = (∑ w : Fin h, if x ∈ Z w then 1 else 0) +
            (∑ w : Fin h, if ∃ a len, (a, x, len) ∈ I.intervals1 w then 1 else 0) :=
            Finset.sum_add_distrib
        _ = (Finset.univ.filter fun w : Fin h => x ∈ Z w).card +
            (Finset.univ.filter fun w : Fin h => ∃ a len, (a, x, len) ∈ I.intervals1 w).card := by
            rw [← Finset.card_filter, ← Finset.card_filter]
        _ = (Finset.univ.filter fun w : Fin h => x ∈ Z w).card + I.t1 := by
            congr 1; convert I.balanced_ends x
    have heval_in : ∑ w : Fin h, ((G2_frag w).inDeg x + (R_paths w).inDeg x) =
        (Finset.univ.filter fun w : Fin h => x ∈ Z w).card + I.t1 := by
      calc ∑ w : Fin h, ((G2_frag w).inDeg x + (R_paths w).inDeg x)
          = ∑ w : Fin h, ((if x ∈ Z w then 1 else 0) +
              (if ∃ b_plus len, (x, b_plus, len) ∈ I.intervals1 w then 1 else 0)) :=
            Finset.sum_congr rfl fun w _ => (hhub_deg x w).2
        _ = (∑ w : Fin h, if x ∈ Z w then 1 else 0) +
            (∑ w : Fin h, if ∃ b_plus len, (x, b_plus, len) ∈ I.intervals1 w then 1 else 0) :=
            Finset.sum_add_distrib
        _ = (Finset.univ.filter fun w : Fin h => x ∈ Z w).card +
            (Finset.univ.filter fun w : Fin h => ∃ b_plus len, (x, b_plus, len) ∈ I.intervals1 w).card := by
            rw [← Finset.card_filter, ← Finset.card_filter]
        _ = (Finset.univ.filter fun w : Fin h => x ∈ Z w).card + I.t1 := by
            congr 1; convert I.balanced_starts x
    have h1 : G1'.outDeg x + I.t1 + (Finset.univ.filter fun w : Fin h => x ∈ Z w).card = h := by omega
    have h2 : G1'.inDeg x + I.t1 + (Finset.univ.filter fun w : Fin h => x ∈ Z w).card = h := by omega
    exact ⟨by convert h1, by convert h2⟩
  · -- (6) Exact path-length identity `8 * (I.Y1 w).card + (Z w).card + (I.Y1_plus w).card = n`:
    intro w
    have hdisj_G2_Rint : Disjoint (G2_verts w) (R_int w) :=
      Disjoint.mono_right (hR_int_sub w) (hG2_hub w).1
    have hZ_card : (Z w).card = (G2_verts w).card + (R_int w).card :=
      Finset.card_union_of_disjoint hdisj_G2_Rint
    let S0 := Finset.univ.filter fun i : Fin (bp w).numSegs => (bp w).segKind i = 0
    let S1 := Finset.univ.filter fun i : Fin (bp w).numSegs => (bp w).segKind i = 1
    let S2 := Finset.univ.filter fun i : Fin (bp w).numSegs => (bp w).segKind i = 2
    have hG2_card : (G2_verts w).card = ∑ i ∈ S0, ((bp w).segLen i + 1) := by
      have hpc0 := (hG2_hub w).2.2.2.2.1
      have hpos0 : ∀ ep ∈ bpSegEndpoints (bp w) 0, 1 ≤ ep.2.2 := by
        intro ep hep; rcases Finset.mem_image.mp hep with ⟨i, hi, rfl⟩
        exact (bp w).hG2_len_ge i (Finset.mem_filter.mp hi).2
      have hst0 : ∀ ep₁ ∈ bpSegEndpoints (bp w) 0, ∀ ep₂ ∈ bpSegEndpoints (bp w) 0,
          ep₁ ≠ ep₂ → ep₁.1 ≠ ep₂.1 := by
        intro ep₁ h1 ep₂ h2 hne
        rcases Finset.mem_image.mp h1 with ⟨i₁, _, rfl⟩
        rcases Finset.mem_image.mp h2 with ⟨i₂, _, rfl⟩
        intro hs; exact hne (by rw [(bp w).hstarts_inj hs])
      rw [pathCollection_card_eq_sum hpc0 hpos0 hst0]
      unfold bpSegEndpoints
      rw [Finset.sum_image]
      · rfl
      · intro i₁ _ i₂ _ h; exact (bp w).hstarts_inj (congrArg Prod.fst h)
    have hS0_sum : (G2_verts w).card = (∑ i ∈ S0, (bp w).segLen i) + S0.card := by
      rw [hG2_card, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
    have hS2_sum : (R_int w).card + S2.card = ∑ i ∈ S2, (bp w).segLen i := by
      rw [hR_int_card w]
      calc (∑ i ∈ S2, ((bp w).segLen i - 1)) + S2.card
          = (∑ i ∈ S2, ((bp w).segLen i - 1)) + ∑ _i ∈ S2, 1 := by simp
        _ = ∑ i ∈ S2, (((bp w).segLen i - 1) + 1) := Finset.sum_add_distrib.symm
        _ = ∑ i ∈ S2, (bp w).segLen i := Finset.sum_congr rfl fun i hi => by
            have := (bp w).hconn_len_ge i (Finset.mem_filter.mp hi).2; omega
    have hS1_eq : (I.Y1_plus w).card = S1.card ∧ 8 * (I.Y1 w).card = ∑ i ∈ S1, (bp w).segLen i := by
      have hbp1 := (hG2_hub w).2.2.2.1
      have hinj_bp : Set.InjOn (bpSegTriple (bp w)) (S1 : Set (Fin (bp w).numSegs)) :=
        fun i₁ _ i₂ _ h => (bp w).hstarts_inj (congrArg Prod.fst h)
      have hinj_iv : Set.InjOn (fun iv : Fin n × Fin n × ℕ => (iv.1, iv.2.1, 8 * iv.2.2))
          (I.intervals1 w : Set (Fin n × Fin n × ℕ)) := by
        intro a ha b hb h
        by_contra hne
        have hf : a.1 = b.1 := (Prod.mk.inj h).1
        exact (I.intervals1_disj_starts w a (Finset.mem_coe.mp ha) b (Finset.mem_coe.mp hb) hne).1 hf
      constructor
      · rw [← I.intervals1_card w, ← Finset.card_image_of_injOn hinj_iv, ← hbp1]
        exact Finset.card_image_of_injOn hinj_bp
      · rw [← I.intervals1_site_sum w, Finset.mul_sum]
        calc ∑ iv ∈ I.intervals1 w, 8 * iv.2.2
            = ∑ t ∈ (I.intervals1 w).image (fun iv => (iv.1, iv.2.1, 8 * iv.2.2)), t.2.2 :=
              (Finset.sum_image (f := fun t : Fin n × Fin n × ℕ => t.2.2) hinj_iv).symm
          _ = ∑ t ∈ bpSegEndpoints (bp w) 1, t.2.2 := by rw [← hbp1]
          _ = ∑ i ∈ S1, (bp w).segLen i := Finset.sum_image (f := fun t : Fin n × Fin n × ℕ => t.2.2) hinj_bp
    have hcard_alt : S2.card = S0.card + S1.card :=
      blueprint_kind2_card_eq (bp w)
    have htot_split : (∑ i ∈ S0, (bp w).segLen i) + (∑ i ∈ S1, (bp w).segLen i) +
        (∑ i ∈ S2, (bp w).segLen i) = n := by
      have hd01 : Disjoint S0 S1 := by
        rw [Finset.disjoint_left]; intro i h0 h1
        have h0' := (Finset.mem_filter.mp h0).2; have h1' := (Finset.mem_filter.mp h1).2
        rw [h1'] at h0'; exact absurd h0' (by decide)
      have hd012 : Disjoint (S0 ∪ S1) S2 := by
        rw [Finset.disjoint_left]; intro i h01 h2
        have h2' := (Finset.mem_filter.mp h2).2
        rcases Finset.mem_union.mp h01 with h0 | h1
        · have h0' := (Finset.mem_filter.mp h0).2; rw [h2'] at h0'; exact absurd h0' (by decide)
        · have h1' := (Finset.mem_filter.mp h1).2; rw [h2'] at h1'; exact absurd h1' (by decide)
      have huniv : S0 ∪ S1 ∪ S2 = Finset.univ := by
        ext i; simp only [S0, S1, S2, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        have hlt := ((bp w).segKind i).2
        by_cases h0 : ((bp w).segKind i).1 = 0
        · exact Or.inl (Or.inl (Fin.ext h0))
        · by_cases h1 : ((bp w).segKind i).1 = 1
          · exact Or.inl (Or.inr (Fin.ext h1))
          · exact Or.inr (Fin.ext (by omega))
      rw [← Finset.sum_union hd01, ← Finset.sum_union hd012, huniv]
      exact (bp w).htotal_len
    omega

/-- **Step 1 helper:** Extend an `s`-edge linear forest `X ≤ H` inside a `2s`-regular
graph `H` on `Fin n` (`n ≥ 100`, `2s ≥ (1 - ξ) n`, `ξ ≤ 1/25`) to an oriented spanning
cycle `C_dir`, peel `U := H \ C_dir.underlying` (`2(s - 1)`-regular), and orient the
`s` edges of `X` along `C_dir` into a distinguished mark `e₀` and `h = s - 1` marks. -/
private lemma peel_cycle_of_linearForest {n s : ℕ} {ξ : ℝ}
    (hξ_le : ξ ≤ (1 : ℝ) / 25) (hn : 100 ≤ n) (hs2 : 2 ≤ s)
    (H X : SimpleGraph (Fin n))
    (h2s_ge : (1 - ξ) * (n : ℝ) ≤ 2 * (s : ℝ))
    (hreg : ∀ v : Fin n, (H.neighborSet v).ncard = 2 * s)
    (hXle : X ≤ H) (hX : IsLinearForest X) (hXcard : X.edgeSet.ncard = s) :
    ∃ (C_dir : Digraph (Fin n)) (U : SimpleGraph (Fin n))
      (e₀ : Fin n × Fin n) (marks : Fin (s - 1) → Fin n × Fin n),
      C_dir.IsOriented ∧
      C_dir.IsRegular 1 ∧
      C_dir.underlying ≤ H ∧
      (∀ u v, U.Adj u v ↔ H.Adj u v ∧ ¬ C_dir.underlying.Adj u v) ∧
      (∀ v : Fin n, (U.neighborSet v).ncard = 2 * (s - 1)) ∧
      e₀.1 ≠ e₀.2 ∧ C_dir.Adj e₀.1 e₀.2 ∧ X.Adj e₀.1 e₀.2 ∧
      Function.Injective marks ∧
      (∀ m : Fin (s - 1), (marks m).1 ≠ (marks m).2 ∧ C_dir.Adj (marks m).1 (marks m).2 ∧
        X.Adj (marks m).1 (marks m).2 ∧ marks m ≠ e₀) ∧
      (∀ v : Fin n, (Finset.univ.filter fun m : Fin (s - 1) =>
        (marks m).1 = v ∨ (marks m).2 = v).card ≤ 2) := by
  classical
  obtain ⟨L, hL_nd, hL_mem, hL_len, hL_adj, hL_X⟩ :=
    extend_linearForest_to_cycle hξ_le hn H X h2s_ge hreg hXle hX hXcard
  have hL_pos : 0 < L.length := by omega
  let idxOf (v : Fin n) : Fin L.length := ⟨L.idxOf v, List.idxOf_lt_length_iff.mpr (hL_mem v)⟩
  have hL_idxOf : ∀ v : Fin n, L[(idxOf v).1]'(idxOf v).2 = v := fun v => List.getElem_idxOf _
  have hL_get_inj : ∀ i j : Fin L.length, L[i.1]'i.2 = L[j.1]'j.2 → i = j :=
    List.nodup_iff_injective_getElem.mp hL_nd
  let nextIdx (i : Fin L.length) : Fin L.length := ⟨(i.1 + 1) % L.length, Nat.mod_lt _ hL_pos⟩
  let prevIdx (i : Fin L.length) : Fin L.length := ⟨(i.1 + L.length - 1) % L.length, Nat.mod_lt _ hL_pos⟩
  have hnext_prev : ∀ i : Fin L.length, nextIdx (prevIdx i) = i := by
    intro i; apply Fin.ext; dsimp only [nextIdx, prevIdx]
    by_cases hi : i.1 = 0
    · rw [hi, Nat.zero_add, Nat.mod_eq_of_lt (by omega : L.length - 1 < L.length)]
      have : L.length - 1 + 1 = L.length := by omega
      rw [this, Nat.mod_self]
    · have h1 : i.1 + L.length - 1 = (i.1 - 1) + L.length := by omega
      rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : i.1 - 1 < L.length)]
      have h2 : i.1 - 1 + 1 = i.1 := by omega
      rw [h2, Nat.mod_eq_of_lt i.2]
  have hprev_next : ∀ i : Fin L.length, prevIdx (nextIdx i) = i := by
    intro i; apply Fin.ext; dsimp only [nextIdx, prevIdx]
    by_cases hi : i.1 + 1 < L.length
    · rw [Nat.mod_eq_of_lt hi]
      have h1 : i.1 + 1 + L.length - 1 = i.1 + L.length := by omega
      rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt i.2]
    · have h1 : i.1 + 1 = L.length := by omega
      rw [h1, Nat.mod_self, Nat.zero_add, Nat.mod_eq_of_lt (by omega : L.length - 1 < L.length)]
      omega
  have hnext_ne : ∀ i : Fin L.length, nextIdx i ≠ i := by
    intro i h; have := congrArg Fin.val h; dsimp only [nextIdx] at this
    by_cases hi : i.1 + 1 < L.length
    · rw [Nat.mod_eq_of_lt hi] at this; omega
    · have h1 : i.1 + 1 = L.length := by omega
      rw [h1, Nat.mod_self] at this; omega
  have hnext2_ne : ∀ i : Fin L.length, nextIdx (nextIdx i) ≠ i := by
    intro i h; have := congrArg Fin.val h; dsimp only [nextIdx] at this
    by_cases h1 : i.1 + 2 < L.length
    · have h1' : i.1 + 1 < L.length := by omega
      rw [Nat.mod_eq_of_lt h1', Nat.mod_eq_of_lt h1] at this; omega
    · by_cases h2 : i.1 + 1 < L.length
      · have h3 : i.1 + 1 + 1 = L.length := by omega
        rw [Nat.mod_eq_of_lt h2, h3, Nat.mod_self] at this; omega
      · have h3 : i.1 + 1 = L.length := by omega
        rw [h3, Nat.mod_self, Nat.zero_add, Nat.mod_eq_of_lt (by omega : 1 < L.length)] at this; omega
  let succV (v : Fin n) : Fin n := L[(nextIdx (idxOf v)).1]'(nextIdx (idxOf v)).2
  let predV (v : Fin n) : Fin n := L[(prevIdx (idxOf v)).1]'(prevIdx (idxOf v)).2
  have hidx_get : ∀ i : Fin L.length, idxOf (L[i.1]'i.2) = i := fun i =>
    hL_get_inj _ _ (hL_idxOf _)
  have hsucc_pred : ∀ v, succV (predV v) = v := fun v => by
    dsimp only [succV, predV]; rw [hidx_get, hnext_prev, hL_idxOf]
  have hpred_succ : ∀ v, predV (succV v) = v := fun v => by
    dsimp only [succV, predV]; rw [hidx_get, hprev_next, hL_idxOf]
  let C_dir : Digraph (Fin n) := {
    Adj := fun u v => v = succV u
    loopless := fun v h => hnext_ne (idxOf v) (by
      have := hL_get_inj (nextIdx (idxOf v)) (idxOf v) (by rw [hL_idxOf]; exact h.symm)
      exact this)
  }
  have hC_orient : C_dir.IsOriented := by
    intro u v huv hvu
    have h1 : v = succV u := huv
    have h2 : u = succV v := hvu
    rw [h1] at h2
    have hidx : idxOf u = nextIdx (nextIdx (idxOf u)) := by
      conv_lhs => rw [h2]
      dsimp only [succV]; rw [hidx_get, hidx_get]
    exact hnext2_ne (idxOf u) hidx.symm
  have hC_reg : C_dir.IsRegular 1 := by
    intro v
    constructor
    · have hcard : C_dir.outDeg v = (Finset.univ.filter fun w : Fin n => C_dir.Adj v w).card := by
        unfold Digraph.outDeg; congr 1; ext w; simp
      have : (Finset.univ.filter fun w : Fin n => C_dir.Adj v w) = {succV v} := by
        ext w; simp [C_dir]
      rw [hcard, this, Finset.card_singleton]
    · have hcard : C_dir.inDeg v = (Finset.univ.filter fun u : Fin n => C_dir.Adj u v).card := by
        unfold Digraph.inDeg; congr 1; ext u; simp
      have : (Finset.univ.filter fun u : Fin n => C_dir.Adj u v) = {predV v} := by
        ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, C_dir]
        constructor
        · intro h; rw [h, hpred_succ]
        · rintro rfl; exact (hsucc_pred v).symm
      rw [hcard, this, Finset.card_singleton]
  have hC_le_H : C_dir.underlying ≤ H := by
    intro u v huv
    rcases huv with rfl | rfl
    · have h := hL_adj (idxOf u).1 (idxOf u).2
      rw [hL_idxOf u] at h; exact h
    · have h := hL_adj (idxOf v).1 (idxOf v).2
      rw [hL_idxOf v] at h; exact h.symm
  let U : SimpleGraph (Fin n) := {
    Adj := fun u v => H.Adj u v ∧ ¬ C_dir.underlying.Adj u v
    symm := ⟨fun _ _ h => ⟨h.1.symm, fun hc => h.2 hc.symm⟩⟩
    loopless := ⟨fun v h => H.loopless.irrefl v h.1⟩
  }
  have hU_reg : ∀ v : Fin n, (U.neighborSet v).ncard = 2 * (s - 1) := by
    intro v
    have hC_nbr : C_dir.underlying.neighborSet v = ({succV v, predV v} : Finset (Fin n)) := by
      ext w
      simp only [SimpleGraph.mem_neighborSet, Digraph.underlying, C_dir, Finset.coe_insert,
        Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro (rfl | h)
        · exact Or.inl rfl
        · exact Or.inr (by rw [h, hpred_succ])
      · rintro (rfl | rfl)
        · exact Or.inl rfl
        · exact Or.inr (hsucc_pred v).symm
    have hsp_ne : succV v ≠ predV v := fun h => by
      have h1 : nextIdx (idxOf v) = prevIdx (idxOf v) := hL_get_inj _ _ h
      have h2 := congrArg nextIdx h1
      rw [hnext_prev] at h2
      exact hnext2_ne (idxOf v) h2
    have hC_sub : (C_dir.underlying.neighborSet v) ⊆ H.neighborSet v :=
      fun w hw => hC_le_H hw
    have hU_eq : U.neighborSet v = H.neighborSet v \ C_dir.underlying.neighborSet v := by
      ext w; simp [U, SimpleGraph.mem_neighborSet]
    have hH_fin : (H.neighborSet v).Finite := Set.toFinite _
    have hC_ncard : (C_dir.underlying.neighborSet v).ncard = 2 := by
      rw [hC_nbr, Set.ncard_coe_finset, Finset.card_pair hsp_ne]
    rw [hU_eq, Set.ncard_sdiff hC_sub, hreg v, hC_ncard]
    omega
  -- Orient every edge of `X` along `C_dir`:
  have hX_le_C : X ≤ C_dir.underlying := by
    intro u v huv
    rcases hL_X u v huv with ⟨i, hi, ⟨hu, hv⟩ | ⟨hv, hu⟩⟩
    · left; change v = succV u
      have hidx : idxOf u = ⟨i, hi⟩ := by rw [← hu]; exact hidx_get ⟨i, hi⟩
      dsimp only [succV]; rw [hidx]; exact hv.symm
    · right; change u = succV v
      have hidx : idxOf v = ⟨i, hi⟩ := by rw [← hv]; exact hidx_get ⟨i, hi⟩
      dsimp only [succV]; rw [hidx]; exact hu.symm
  let X_arcs : Finset (Fin n × Fin n) := Finset.univ.filter fun e => C_dir.Adj e.1 e.2 ∧ X.Adj e.1 e.2
  have hX_arcs_card : X_arcs.card = s := by
    have himg : X_arcs.image (fun e : Fin n × Fin n => s(e.1, e.2)) = X.edgeFinset := by
      ext e
      induction e using Sym2.ind with
      | _ u v =>
        simp only [Finset.mem_image, X_arcs, Finset.mem_filter, Finset.mem_univ, true_and,
          SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
        constructor
        · rintro ⟨⟨a, b⟩, ⟨_, hab⟩, heq⟩
          rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hab
          · exact hab.symm
        · intro huv
          rcases hX_le_C huv with h1 | h2
          · exact ⟨(u, v), ⟨h1, huv⟩, rfl⟩
          · exact ⟨(v, u), ⟨h2, huv.symm⟩, Sym2.eq_swap⟩
    have hinj : Set.InjOn (fun e : Fin n × Fin n => s(e.1, e.2)) (X_arcs : Set (Fin n × Fin n)) := by
      intro ⟨a₁, b₁⟩ h1 ⟨a₂, b₂⟩ h2 heq
      have hc1 := (Finset.mem_filter.mp h1).2.1
      have hc2 := (Finset.mem_filter.mp h2).2.1
      rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rfl
      · exact absurd hc2 (hC_orient _ _ hc1)
    rw [← Finset.card_image_of_injOn hinj, himg]
    rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset] at hXcard
    exact hXcard
  have hX_ne : X_arcs.Nonempty := Finset.card_pos.mp (by omega)
  rcases hX_ne with ⟨e₀, he₀⟩
  let rem_arcs : Finset (Fin n × Fin n) := X_arcs.erase e₀
  have hrem_card : Fintype.card {e : Fin n × Fin n // e ∈ rem_arcs} = s - 1 := by
    rw [Fintype.card_coe, Finset.card_erase_of_mem he₀, hX_arcs_card]
  let eqRem : Fin (s - 1) ≃ {e : Fin n × Fin n // e ∈ rem_arcs} :=
    (Fintype.equivFinOfCardEq hrem_card).symm
  let marks : Fin (s - 1) → Fin n × Fin n := fun m => (eqRem m).1
  have hmarks_inj : Function.Injective marks := fun a b h => eqRem.injective (Subtype.ext h)
  have he₀_spec := (Finset.mem_filter.mp he₀).2
  refine ⟨C_dir, U, e₀, marks, hC_orient, hC_reg, hC_le_H, fun _ _ => Iff.rfl, hU_reg,
    fun h => C_dir.loopless e₀.1 (by have h1 := he₀_spec.1; rw [← h] at h1; exact h1), he₀_spec.1, he₀_spec.2,
    hmarks_inj, ?_, ?_⟩
  · intro m
    have hm := Finset.mem_erase.mp (eqRem m).2
    have hms := (Finset.mem_filter.mp hm.2).2
    exact ⟨fun h => C_dir.loopless _ (by have h1 := hms.1; rw [← h] at h1; exact h1), hms.1, hms.2, hm.1⟩
  · intro v
    have hsub' : (Finset.univ.filter fun m : Fin (s - 1) => (marks m).1 = v ∨ (marks m).2 = v).image marks ⊆
        {(v, succV v), (predV v, v)} := by
      intro e he
      rcases Finset.mem_image.mp he with ⟨m, hm, rfl⟩
      have hmc : (marks m).2 = succV (marks m).1 :=
        (Finset.mem_filter.mp (Finset.mem_erase.mp (eqRem m).2).2).2.1
      rcases (Finset.mem_filter.mp hm).2 with h1 | h2
      · rw [Finset.mem_insert]; left
        exact Prod.ext h1 (hmc.trans (congrArg succV h1))
      · rw [Finset.mem_insert, Finset.mem_singleton]; right
        have h1' : (marks m).1 = predV v := by rw [← h2, hmc, hpred_succ]
        exact Prod.ext h1' h2
    calc (Finset.univ.filter fun m : Fin (s - 1) => (marks m).1 = v ∨ (marks m).2 = v).card
        = ((Finset.univ.filter fun m : Fin (s - 1) => (marks m).1 = v ∨ (marks m).2 = v).image marks).card :=
          (Finset.card_image_of_injective _ hmarks_inj).symm
      _ ≤ ({(v, succV v), (predV v, v)} : Finset (Fin n × Fin n)).card := Finset.card_le_card hsub'
      _ ≤ 2 := le_trans (Finset.card_insert_le _ _) (by simp)

end Sec6PFLHelpers

/-- **Theorem 6.3 (`thm:PFL`):** Prescribed linear forest rainbow Hamilton
decomposition for sufficiently large almost-complete `2s`-regular graphs. -/
theorem thm_6_3_prescribed_linear_forest_proved
    (hKOT : KOT2010Thm16Hypothesis)
    (hKS : KS2022Hypothesis) :
    ∃ (ξ : ℝ) (n₀ : ℕ), 0 < ξ ∧ ξ ≤ (1 : ℝ) / 25 ∧
      ∀ (s : ℕ) {W : Type} [Fintype W] (H X : SimpleGraph W),
        n₀ ≤ Fintype.card W →
        (1 - ξ) * (Fintype.card W : ℝ) ≤ 2 * (s : ℝ) →
        (∀ v : W, (H.neighborSet v).ncard = 2 * s) →
        X ≤ H → IsLinearForest X → X.edgeSet.ncard = s →
        ∃ D : HamiltonDecomp H s, IsRainbowIn X D := by
  classical
  -- Step 0: Instantiate all external hierarchies and thresholds once:
  obtain ⟨τ₀, hτ₀_pos, hKOT_τ⟩ := hKOT ((14 : ℝ) / 100) (by norm_num) (by norm_num)
  let τ_c : ℝ := min τ₀ ((1 : ℝ) / 100)
  have hτ_c_pos : 0 < τ_c := lt_min hτ₀_pos (by norm_num)
  have hτ_c_le : τ_c ≤ (1 : ℝ) / 100 := min_le_right _ _
  obtain ⟨ν₀, hν₀_pos, hKOT_ν⟩ := hKOT_τ τ_c hτ_c_pos (min_le_left _ _)
  let ν_c : ℝ := min ν₀ (τ_c / 100)
  have hν_c_pos : 0 < ν_c := lt_min hν₀_pos (by positivity)
  have hν_c_le : ν_c ≤ τ_c / 100 := min_le_right _ _
  obtain ⟨n_KOT, hKOT_n⟩ := hKOT_ν ν_c hν_c_pos (min_le_left _ _)
  let ε_max : ℝ := min ((1 : ℝ) / 100) ((τ_c / 2) ^ 2 / 10000)
  have hε_max_pos : 0 < ε_max := lt_min (by norm_num) (by positivity)
  obtain ⟨P, hPε_le, hKS_P⟩ := hKS ε_max hε_max_pos
  have hPε_le1 : P.ε_KS ≤ 1 := le_trans (le_trans hPε_le (min_le_left _ _)) (by norm_num)
  obtain ⟨n₁, hL64⟩ := lem_6_4_regular_typical_orientation_proved P.t_KS (by have := P.ht_ge; omega)
    P.ε_KS P.hε_pos hPε_le1
  let ζ : ℝ := P.ε_KS / (16 * (max P.t_KS 2 : ℕ))
  have hζ_pos : 0 < ζ := by
    have hPε := P.hε_pos
    have hmax : (0 : ℝ) < (max P.t_KS 2 : ℕ) := by exact_mod_cast (by omega : 0 < max P.t_KS 2)
    positivity
  let ξ : ℝ := min (ζ / 2) ((1 : ℝ) / 25)
  have hξ_pos : 0 < ξ := lt_min (by positivity) (by norm_num)
  have hξ_le : ξ ≤ (1 : ℝ) / 25 := min_le_right _ _
  obtain ⟨n_joint, hJoint⟩ :=
    exists_joint_good_ks_outcome (P := P) hτ_c_pos hτ_c_le hν_c_pos hν_c_le hPε_le
  let n₀ : ℕ := max (max (max P.n_KS n₁) (max n_joint (n_KOT + 2)))
    (max (Nat.ceil (4 / ζ) + Nat.ceil (10 / ν_c) + 1000) (Nat.ceil (1000 / P.η_KS) + 1000))
  refine ⟨ξ, n₀, hξ_pos, hξ_le, ?_⟩
  intro s W _ H X hn_ge h2s_ge hreg hXle hX hXcard
  -- Transfer `(H, X)` from `W` to `Fin n` via `eW : W ≃ Fin n`:
  set n := Fintype.card W
  let eW : W ≃ Fin n := Fintype.equivFin W
  let H' : SimpleGraph (Fin n) := H.map eW.toEmbedding
  let X' : SimpleGraph (Fin n) := X.map eW.toEmbedding
  have hX'le : X' ≤ H' := by
    intro u v huv
    rw [SimpleGraph.map_adj] at huv ⊢
    rcases huv with ⟨a, b, hab, rfl, rfl⟩
    exact ⟨a, b, hXle hab, rfl, rfl⟩
  have hreg' : ∀ v : Fin n, (H'.neighborSet v).ncard = 2 * s := by
    intro v
    have hset : H'.neighborSet v = eW '' H.neighborSet (eW.symm v) := by
      ext w
      simp only [SimpleGraph.mem_neighborSet, H', SimpleGraph.map_adj, Set.mem_image]
      constructor
      · rintro ⟨a, b, hab, ha, hb⟩
        refine ⟨b, ?_, hb⟩
        have : eW.symm v = a := by rw [← ha]; exact Equiv.symm_apply_apply eW a
        rwa [this]
      · rintro ⟨b, hb, rfl⟩
        exact ⟨eW.symm v, b, hb, Equiv.apply_symm_apply eW v, rfl⟩
    rw [hset, Set.ncard_image_of_injective _ eW.injective, hreg]
  have hX'_lf : IsLinearForest X' :=
    isLinearForest_of_iso
      { toEquiv := eW
        map_rel_iff' := by
          intro a b; simp only [X', SimpleGraph.map_adj]
          constructor
          · rintro ⟨u, v, huv, hu, hv⟩; rw [← eW.injective hu, ← eW.injective hv]; exact huv
          · intro hab; exact ⟨a, b, hab, rfl, rfl⟩ } hX
  have hX'_card : X'.edgeSet.ncard = s := by
    have hset : X'.edgeSet = (Sym2.map eW) '' X.edgeSet := by
      ext e
      induction e using Sym2.ind with
      | _ u v =>
        simp only [SimpleGraph.mem_edgeSet, X', SimpleGraph.map_adj, Set.mem_image]
        constructor
        · rintro ⟨a, b, hab, rfl, rfl⟩
          exact ⟨s(a, b), hab, rfl⟩
        · rintro ⟨e', he', heq⟩
          induction e' using Sym2.ind with
          | _ a b =>
            change s(eW a, eW b) = s(u, v) at heq
            rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact ⟨a, b, he', rfl, rfl⟩
            · exact ⟨b, a, he'.symm, rfl, rfl⟩
    rw [hset, Set.ncard_image_of_injective _ (Sym2.map.injective eW.injective), hXcard]
  -- Pull back any rainbow Hamilton decomposition on `Fin n` to `W`:
  suffices hFin : ∃ D' : HamiltonDecomp H' s, IsRainbowIn X' D' by
    rcases hFin with ⟨D', hrb'⟩
    exact pullback_rainbow_decomp eW H X D' hrb'
  -- Unpack all numeric threshold bounds on `n`, `s`, `h = s - 1`:
  have hn_PKS : P.n_KS ≤ n := le_trans (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_left _ _)) hn_ge
  have hn_n1 : n₁ ≤ n := le_trans (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_left _ _)) hn_ge
  have hn_joint : n_joint ≤ n := le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_left _ _)) hn_ge
  have hn_KOT : n_KOT + 1 ≤ n := by
    have : n_KOT + 2 ≤ n := le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_left _ _)) hn_ge
    omega
  have hn_1000 : 1000 ≤ n := by
    have h1 : Nat.ceil (1000 / P.η_KS) + 1000 ≤ n :=
      le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn_ge
    omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn_zeta : 4 / ζ ≤ (n : ℝ) := by
    have h1 : Nat.ceil (4 / ζ) + Nat.ceil (10 / ν_c) + 1000 ≤ n :=
      le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn_ge
    have h2 : (Nat.ceil (4 / ζ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : Nat.ceil (4 / ζ) ≤ n)
    linarith [Nat.le_ceil (4 / ζ)]
  have hn_kot_big : (10 : ℝ) / ν_c + 1000 ≤ (n : ℝ) := by
    have h1 : Nat.ceil (4 / ζ) + Nat.ceil (10 / ν_c) + 1000 ≤ n :=
      le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn_ge
    have h2 : (Nat.ceil ((10 : ℝ) / ν_c) : ℝ) + 1000 ≤ (n : ℝ) := by
      exact_mod_cast (by omega : Nat.ceil ((10 : ℝ) / ν_c) + 1000 ≤ n)
    linarith [Nat.le_ceil ((10 : ℝ) / ν_c)]
  have h1000_η : (1000 : ℝ) ≤ P.η_KS * (n : ℝ) := by
    have h1 : Nat.ceil (1000 / P.η_KS) + 1000 ≤ n :=
      le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn_ge
    have h2 : (Nat.ceil (1000 / P.η_KS) : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast (by omega : Nat.ceil (1000 / P.η_KS) ≤ n)
    have h3 : 1000 / P.η_KS ≤ (n : ℝ) := le_trans (Nat.le_ceil _) h2
    have h4 := (div_le_iff₀ P.hη_pos).mp h3
    linarith
  have h2s_le_n : 2 * s < n := by
    have hv : (H'.neighborSet ⟨0, by omega⟩).ncard ≤ n - 1 := by
      have hsub : H'.neighborSet ⟨0, by omega⟩ ⊆ ((Finset.univ.erase ⟨0, by omega⟩ : Finset (Fin n)) : Set (Fin n)) := by
        intro w hw
        simp only [Finset.mem_coe, Finset.mem_erase, Finset.mem_univ, and_true]
        exact fun heq => H'.loopless.irrefl _ (heq ▸ hw)
      have := Set.ncard_le_ncard hsub (Set.toFinite _)
      rw [Set.ncard_coe_finset, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin] at this
      exact this
    rw [hreg' ⟨0, by omega⟩] at hv; omega
  have h2s_r : (24 : ℝ) / 25 * (n : ℝ) ≤ 2 * (s : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_right hξ_le (le_of_lt hn_pos)
    linarith
  have hs_ge2 : 2 ≤ s := by
    have hn1000r : (1000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_1000
    have h2sr : (4 : ℝ) ≤ 2 * (s : ℝ) := by linarith
    have hs2r : (2 : ℝ) ≤ (s : ℝ) := by linarith
    exact_mod_cast hs2r
  let h := s - 1
  have hh_s : h + 1 = s := by omega
  have hh_lo : (45 : ℝ) / 100 * (n : ℝ) ≤ (h : ℝ) := by
    have hn1000r : (1000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_1000
    have hh_r : (h : ℝ) = (s : ℝ) - 1 := by
      dsimp only [h]; rw [Nat.cast_sub (by omega)]; simp
    linarith
  have hh_hi : (h : ℝ) ≤ (50 : ℝ) / 100 * (n : ℝ) := by
    have h2sn : (2 * s : ℝ) ≤ (n : ℝ) := by exact_mod_cast (le_of_lt h2s_le_n)
    have hh_r : (h : ℝ) = (s : ℝ) - 1 := by
      dsimp only [h]; rw [Nat.cast_sub (by omega)]; simp
    linarith
  have h2h_zeta : (1 - ζ) * (n : ℝ) ≤ 2 * (h : ℝ) := by
    have h2le : (2 : ℝ) ≤ (ζ / 2) * (n : ℝ) := by
      have := (div_le_iff₀ hζ_pos).mp hn_zeta
      linarith
    have hξz : ξ ≤ ζ / 2 := min_le_left _ _
    have hmul := mul_le_mul_of_nonneg_right hξz (le_of_lt hn_pos)
    have hh_r : (h : ℝ) = (s : ℝ) - 1 := by
      dsimp only [h]; rw [Nat.cast_sub (by omega)]; simp
    linarith
  -- Step 1: Extend `X'` to `C_dir`, peel `U`, orient `U` via Lemma 6.4 into `Hstar`:
  obtain ⟨C_dir, U, e₀, marks, hC_orient, hC_reg, hC_le_H, hU_iff, hU_reg,
      he₀_ne, he₀_C, he₀_X, hmarks_inj, hmarks_spec, hmarks_deg2⟩ :=
    peel_cycle_of_linearForest hξ_le (by omega) hs_ge2 H' X' h2s_ge hreg' hX'le hX'_lf hX'_card
  obtain ⟨Hstar, hHstar_orient, hHstar_typ⟩ :=
    hL64 h U (by simpa using hn_n1) (by simpa [ζ] using h2h_zeta) hU_reg
  have hHstar_disj_C : ∀ u v, Hstar.Adj u v → ¬ C_dir.Adj u v := fun u v hH hC => by
    have hU : U.Adj u v := by rw [← hHstar_orient.2]; exact Or.inl hH
    exact (hU_iff u v).mp hU |>.2 (Or.inl hC)
  have hHvec_orient : (Digraph.mk (fun u v => Hstar.Adj u v ∨ C_dir.Adj u v)
      (fun v hv => hv.elim (Hstar.loopless v) (C_dir.loopless v))).IsOriented := by
    intro u v h1 h2
    rcases h1 with hH1 | hC1 <;> rcases h2 with hH2 | hC2
    · exact hHstar_orient.1 u v hH1 hH2
    · have hU : U.Adj u v := by rw [← hHstar_orient.2]; exact Or.inl hH1
      exact (hU_iff u v).mp hU |>.2 (Or.inr hC2)
    · have hU : U.Adj v u := by rw [← hHstar_orient.2]; exact Or.inl hH2
      exact (hU_iff v u).mp hU |>.2 (Or.inr hC1)
    · exact hC_orient u v hC1 hC2
  -- Step 2 & 3: Instantiate `hKS_P` and `hJoint` to get a joint good `ω` + conditional Hall `matchMark`:
  obtain ⟨I, p1, p2, pSpoke, μ, hp1_lo, hp1_hi, hp2_pos, hp12_le, hun_le, hpSpoke, hμ_w,
      GoodKS, hGoodKS_prob, hGoodKS_spec⟩ :=
    hKS_P n h Hstar hn_PKS hh_lo hh_hi hHstar_typ
  obtain ⟨ω, hKS_ω, hG1_deg, hG1_exp, ⟨matchMark, hmatch⟩, hunalloc⟩ :=
    hJoint Hstar I p1 p2 pSpoke μ GoodKS marks hn_joint hh_lo hh_hi hHstar_typ
      hp1_lo hp1_hi hp2_pos hp12_le hun_le hpSpoke hμ_w hGoodKS_prob
      (fun m => (hmarks_spec m).1) hmarks_deg2
  obtain ⟨J1_in, G2_frag, G2_verts, bp, _hJ1_sub, hconn, hG2_sub, hG2_disj, hG2_hub_raw,
      hG2_vert_raw, hKS_83⟩ := hGoodKS_spec ω hKS_ω
  -- Build `D_zero` containing `e₀` via KOT arc contraction:
  obtain ⟨σ₀, hσ₀_cyc, hσ₀_nofix, hσ₀_x0, hσ₀_adj⟩ :=
    kot_contract_arc_hamilton_path hτ_c_pos hτ_c_le hν_c_pos hν_c_le hKOT_n hn_KOT hn_kot_big
      (ksG1 Hstar ω) hG1_deg hG1_exp e₀.1 e₀.2 he₀_ne
  let D_zero : Digraph (Fin n) := {
    Adj := fun u v => v = σ₀ u
    loopless := fun v h => hσ₀_nofix v h.symm
  }
  have hD0_reg : D_zero.IsRegular 1 := by
    intro x
    constructor
    · have hcard : D_zero.outDeg x = (Finset.univ.filter fun y => D_zero.Adj x y).card := by
        unfold Digraph.outDeg; congr 1; ext y; simp
      have : (Finset.univ.filter fun y => D_zero.Adj x y) = {σ₀ x} := by ext y; simp [D_zero]
      rw [hcard, this, Finset.card_singleton]
    · have hcard : D_zero.inDeg x = (Finset.univ.filter fun y => D_zero.Adj y x).card := by
        unfold Digraph.inDeg; congr 1; ext y; simp
      have : (Finset.univ.filter fun y => D_zero.Adj y x) = {σ₀.symm x} := by
        ext y; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, D_zero]
        constructor
        · intro h; rw [h, Equiv.symm_apply_apply]
        · rintro rfl; exact (Equiv.apply_symm_apply σ₀ x).symm
      rw [hcard, this, Finset.card_singleton]
  have hD0_sub : ∀ u v, D_zero.Adj u v → Hstar.Adj u v ∨ C_dir.Adj u v := by
    intro u v h0
    have hv : v = σ₀ u := h0
    subst hv
    by_cases hu : u = e₀.1
    · subst hu; rw [hσ₀_x0]; exact Or.inr he₀_C
    · exact Or.inl (hσ₀_adj u hu).1
  have hD0_not_G2 : ∀ w u v, D_zero.Adj u v → ¬ (G2_frag w).Adj u v := by
    intro w u v h0 h2
    have h2' := hG2_sub w u v h2
    have hv : v = σ₀ u := h0
    subst hv
    by_cases hu : u = e₀.1
    · subst hu; rw [hσ₀_x0] at h2'
      exact hHstar_disj_C e₀.1 e₀.2 h2'.1 he₀_C
    · have h1 := (hσ₀_adj u hu).2
      have h2w := h2'.2; omega
  -- Define assigned hub marks `e_w w := marks (matchMark w)`:
  let e_w : Fin h → Fin n × Fin n := fun w => marks (matchMark w)
  have he_w_inj : Function.Injective e_w := fun w₁ w₂ h => matchMark.injective (hmarks_inj h)
  have he_w_in_C : ∀ w, C_dir.Adj (e_w w).1 (e_w w).2 ∧ ¬ D_zero.Adj (e_w w).1 (e_w w).2 := by
    intro w
    have hms := hmarks_spec (matchMark w)
    refine ⟨hms.2.1, fun h0 => ?_⟩
    by_cases hu : (e_w w).1 = e₀.1
    · have hv : (e_w w).2 = e₀.2 := by change (e_w w).2 = σ₀ (e_w w).1 at h0; rw [h0, hu, hσ₀_x0]
      exact hms.2.2.2 (Prod.ext hu hv)
    · have h1 := (hσ₀_adj (e_w w).1 hu).1
      change (e_w w).2 = σ₀ (e_w w).1 at h0
      rw [← h0] at h1
      exact hHstar_disj_C _ _ h1 hms.2.1
  -- Step 4A: Sequentially embed all connector subgraphs `R_w` via `embed_all_hub_connectors`:
  let C0_arcs : Finset (Fin n × Fin n) := Finset.univ.image fun v : Fin n => (v, σ₀ v)
  have hC0_iff : ∀ u v, (u, v) ∈ C0_arcs ↔ D_zero.Adj u v := by
    intro u v
    simp only [C0_arcs, Finset.mem_image, Finset.mem_univ, true_and, Prod.mk.injEq, D_zero]
    constructor
    · rintro ⟨a, rfl, rfl⟩; rfl
    · rintro rfl; exact ⟨u, rfl, rfl⟩
  let cap_load : ℕ := Nat.floor ((1 : ℝ) / 4 * P.η_KS ^ ((9 : ℝ) / 10) * (n : ℝ))
  let M_min : ℕ := Nat.floor (P.c_conn * (n : ℝ))
  let maxEndLoad : ℕ := Nat.floor ((1 : ℝ) / 10 * P.η_KS ^ ((9 : ℝ) / 10) * (n : ℝ))
  let maxHubInt : ℕ := Nat.floor (2 * P.η_KS * (n : ℝ))
  obtain ⟨hη1_le, hη9_le, hη_vs_9, hη_prod⟩ := eta_rpow_bounds P.hη_pos P.hη_small
  have hη1_pos : 0 < P.η_KS ^ ((1 : ℝ) / 10) := Real.rpow_pos_of_pos P.hη_pos _
  have hη9_pos : 0 < P.η_KS ^ ((9 : ℝ) / 10) := Real.rpow_pos_of_pos P.hη_pos _
  have hη9_big : (1000 : ℝ) ≤ P.η_KS ^ ((9 : ℝ) / 10) * (n : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_right hη_vs_9 (le_of_lt hn_pos)
    linarith
  have hη1_big : (1000 : ℝ) ≤ P.η_KS ^ ((1 : ℝ) / 10) * (n : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_right hη9_le (le_of_lt hn_pos)
    linarith
  have hcap_ge_r : (1 : ℝ) / 5 * P.η_KS ^ ((9 : ℝ) / 10) * (n : ℝ) ≤ (cap_load : ℝ) := by
    have hlt := Nat.lt_floor_add_one ((1 : ℝ) / 4 * P.η_KS ^ ((9 : ℝ) / 10) * (n : ℝ))
    linarith
  have hcap_le_r : (cap_load : ℝ) ≤ (1 : ℝ) / 4 * P.η_KS ^ ((9 : ℝ) / 10) * (n : ℝ) :=
    Nat.floor_le (by positivity)
  have hend_le_r : (maxEndLoad : ℝ) ≤ (1 : ℝ) / 10 * P.η_KS ^ ((9 : ℝ) / 10) * (n : ℝ) :=
    Nat.floor_le (by positivity)
  have hhub_le_r : (maxHubInt : ℝ) ≤ 2 * P.η_KS * (n : ℝ) :=
    Nat.floor_le (by have := P.hη_pos; positivity)
  have hcap_pos : 0 < cap_load := by
    have : (1 : ℝ) ≤ (cap_load : ℝ) := by linarith
    have : (0 : ℝ) < (cap_load : ℝ) := by linarith
    exact_mod_cast this
  have hroom : (h * maxHubInt) / cap_load + maxHubInt + 5 +
      (1 + maxEndLoad + cap_load + 2) + (1 + maxEndLoad + cap_load + 2) + 2 < M_min := by
    have hdiv_r : (((h * maxHubInt) / cap_load : ℕ) : ℝ) ≤ 5 * P.η_KS ^ ((1 : ℝ) / 10) * (n : ℝ) := by
      have h1 : (((h * maxHubInt) / cap_load : ℕ) : ℝ) * (cap_load : ℝ) ≤ ((h * maxHubInt : ℕ) : ℝ) := by
        exact_mod_cast Nat.div_mul_le_self (h * maxHubInt) cap_load
      have h2 : ((h * maxHubInt : ℕ) : ℝ) ≤ P.η_KS * (n : ℝ) ^ 2 := by
        rw [Nat.cast_mul]
        calc (h : ℝ) * (maxHubInt : ℝ)
            ≤ ((50 : ℝ) / 100 * (n : ℝ)) * (2 * P.η_KS * (n : ℝ)) :=
              mul_le_mul hh_hi hhub_le_r (Nat.cast_nonneg _) (by positivity)
          _ = P.η_KS * (n : ℝ) ^ 2 := by ring
      have h3 : (5 * P.η_KS ^ ((1 : ℝ) / 10) * (n : ℝ)) * ((1 : ℝ) / 5 * P.η_KS ^ ((9 : ℝ) / 10) * (n : ℝ)) =
          P.η_KS * (n : ℝ) ^ 2 := by
        calc (5 * P.η_KS ^ ((1 : ℝ) / 10) * (n : ℝ)) * ((1 : ℝ) / 5 * P.η_KS ^ ((9 : ℝ) / 10) * (n : ℝ))
            = (P.η_KS ^ ((1 : ℝ) / 10) * P.η_KS ^ ((9 : ℝ) / 10)) * (n : ℝ) ^ 2 := by ring
          _ = P.η_KS * (n : ℝ) ^ 2 := by rw [← hη_prod]
      have h4 : (5 * P.η_KS ^ ((1 : ℝ) / 10) * (n : ℝ)) * ((1 : ℝ) / 5 * P.η_KS ^ ((9 : ℝ) / 10) * (n : ℝ)) ≤
          (5 * P.η_KS ^ ((1 : ℝ) / 10) * (n : ℝ)) * (cap_load : ℝ) :=
        mul_le_mul_of_nonneg_left hcap_ge_r (by positivity)
      have hcap_rpos : (0 : ℝ) < (cap_load : ℝ) := by exact_mod_cast hcap_pos
      exact le_of_mul_le_mul_right (by linarith) hcap_rpos
    have hη9_vs_1 : P.η_KS ^ ((9 : ℝ) / 10) * (n : ℝ) ≤ (1 : ℝ) / 200 * (P.η_KS ^ ((1 : ℝ) / 10) * (n : ℝ)) := by
      have := mul_le_mul_of_nonneg_right hη9_le (le_of_lt hn_pos); linarith
    have hη_vs_1 : P.η_KS * (n : ℝ) ≤ (1 : ℝ) / 200 * (P.η_KS ^ ((1 : ℝ) / 10) * (n : ℝ)) := by
      have := mul_le_mul_of_nonneg_right hη_vs_9 (le_of_lt hn_pos); linarith
    have hM_lo : 10 * P.η_KS ^ ((1 : ℝ) / 10) * (n : ℝ) - 1 < (M_min : ℝ) := by
      have hlt := Nat.lt_floor_add_one (P.c_conn * (n : ℝ))
      have hc := mul_le_mul_of_nonneg_right P.hη_lt_c (le_of_lt hn_pos)
      linarith
    have hstrict : (((h * maxHubInt) / cap_load + maxHubInt + 5 +
        (1 + maxEndLoad + cap_load + 2) + (1 + maxEndLoad + cap_load + 2) + 2 : ℕ) : ℝ) < (M_min : ℝ) := by
      push_cast
      linarith
    exact_mod_cast hstrict
  obtain ⟨R_paths, R_int, hR_sub_raw, hR_mark, hR_disj, hR_int_sub, hR_int_card,
      hR_pc, hR_int_load, hR_arc_load⟩ :=
    embed_all_hub_connectors (ksG1 Hstar ω) C0_arcs (ksSpoke0 I ω) bp e_w
      cap_load M_min maxEndLoad maxHubInt
      (fun x => by
        have hle : (C0_arcs.filter fun e => e.1 = x).card ≤ 1 := by
          have hsub : C0_arcs.filter (fun e => e.1 = x) ⊆ {(x, σ₀ x)} := by
            intro e he; rcases Finset.mem_filter.mp he with ⟨hC, hx⟩
            rcases Finset.mem_image.mp hC with ⟨a, _, rfl⟩
            dsimp only at hx; subst hx; exact Finset.mem_singleton_self _
          exact le_trans (Finset.card_le_card hsub) (by simp)
        exact hle)
      (fun x => by
        have hsub : C0_arcs.filter (fun e => e.2 = x) ⊆ {(σ₀.symm x, x)} := by
          intro e he; rcases Finset.mem_filter.mp he with ⟨hC, hx⟩
          rcases Finset.mem_image.mp hC with ⟨a, _, rfl⟩
          dsimp only at hx
          have ha : a = σ₀.symm x := by rw [← hx, Equiv.symm_apply_apply]
          exact Finset.mem_singleton.mpr (Prod.ext ha hx)
        exact le_trans (Finset.card_le_card hsub) (by simp))
      (fun v v' w hne => by
        have h := hconn v v' w hne
        have h' : (M_min : ℝ) ≤ (((ksSpoke0 I ω w).filter fun u =>
            (ksG1 Hstar ω).Adj v u ∧ (ksG1 Hstar ω).Adj u v').card : ℝ) :=
          le_trans (Nat.floor_le (by have := P.hc_pos; positivity)) h
        have hnat : M_min ≤ ((ksSpoke0 I ω w).filter fun u =>
            (ksG1 Hstar ω).Adj v u ∧ (ksG1 Hstar ω).Adj u v').card := by exact_mod_cast h'
        convert hnat)
      (fun w i => (hG2_hub_raw w).2.2.1 i)
      (fun w => (hmarks_spec (matchMark w)).1)
      he_w_inj
      (fun w hG1 => hHstar_disj_C _ _ hG1.1 (he_w_in_C w).1)
      hmatch
      (fun x => by
        have hcard_eq : (Finset.univ.filter fun w : Fin h => (e_w w).1 = x ∨ (e_w w).2 = x).card =
            (Finset.univ.filter fun m : Fin h => (marks m).1 = x ∨ (marks m).2 = x).card := by
          refine Finset.card_bij (fun w _ => matchMark w) ?_ ?_ ?_
          · intro w hw; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hw).2⟩
          · intro w₁ _ w₂ _ h; exact matchMark.injective h
          · intro m hm
            refine ⟨matchMark.symm m, ?_, Equiv.apply_symm_apply _ _⟩
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [e_w] using (Finset.mem_filter.mp hm).2⟩
        rw [hcard_eq]; exact hmarks_deg2 x)
      (fun x => by
        have hbound := (hG2_vert_raw x).2.2.1
        have hle : ((Finset.univ.filter fun w : Fin h =>
            ∃ i : Fin (bp w).numSegs, (bp w).segKind i = 2 ∧
              ((bp w).segStart i = x ∨ (bp w).segStart (bpNext (bp w) i) = x)).card : ℝ) ≤
            (1 : ℝ) / 10 * P.η_KS ^ ((9 : ℝ) / 10) * (n : ℝ) := by
          have hcard_eq : (Finset.univ.filter fun w : Fin h =>
              ∃ i : Fin (bp w).numSegs, (bp w).segKind i = 2 ∧
                ((bp w).segStart i = x ∨ (bp w).segStart (bpNext (bp w) i) = x)).card =
              (Finset.univ.filter fun w : Fin h =>
                ∃ i : Fin (bp w).numSegs, (bp w).segKind i = 2 ∧
                  let next : Fin (bp w).numSegs :=
                    ⟨(i.1 + 1) % (bp w).numSegs, Nat.mod_lt _ (by have := (bp w).hnum; omega)⟩
                  (bp w).segStart i = x ∨ (bp w).segStart next = x).card := rfl
          rw [hcard_eq]; exact hbound
        exact Nat.le_floor hle)
      (fun w => Nat.le_floor (hG2_hub_raw w).2.2.2.2.2.2)
      hcap_pos hroom
  -- Step 4B: Verify `KSSetting81` and apply KS Lemma 8.3:
  let H_rem : Digraph (Fin n) := {
    Adj := fun u v => (Hstar.Adj u v ∨ C_dir.Adj u v) ∧ ¬ D_zero.Adj u v
    loopless := fun v hv => hv.1.elim (Hstar.loopless v) (C_dir.loopless v)
  }
  let G1' : Digraph (Fin n) := {
    Adj := fun u v => H_rem.Adj u v ∧ (∀ w : Fin h, ¬ (G2_frag w).Adj u v) ∧
      (∀ w : Fin h, ¬ (R_paths w).Adj u v)
    loopless := fun v hv => H_rem.loopless v hv.1
  }
  let Z : Fin h → Finset (Fin n) := fun w => G2_verts w ∪ R_int w
  have hS81 : KSSetting81 P I (ksG1 Hstar ω) J1_in G1' Z :=
    verify_ks_setting81 P I Hstar C_dir D_zero ω J1_in G2_frag G2_verts bp e_w R_paths R_int
      cap_load maxEndLoad h1000_η hHvec_orient hHstar_disj_C hHstar_typ.2.1 hC_reg
      hD0_sub hD0_reg hD0_not_G2 hG2_sub hG2_disj
      (fun w i => (hG2_hub_raw w).2.2.1 i)
      (fun w => ⟨(hG2_hub_raw w).1, (hG2_hub_raw w).2.1, (hG2_hub_raw w).2.2.2.1,
        (hG2_hub_raw w).2.2.2.2.1, (hG2_hub_raw w).2.2.2.2.2.1, (hG2_hub_raw w).2.2.2.2.2.2⟩)
      (fun x => ⟨by convert (hG2_vert_raw x).1, by convert (hG2_vert_raw x).2.1, (hG2_vert_raw x).2.2.2⟩)
      hunalloc he_w_in_C
      (fun w u v huv => by
        rcases hR_sub_raw w u v huv with hmk | ⟨hG1, hnc⟩
        · exact Or.inl hmk
        · exact Or.inr ⟨hG1, fun h0 => hnc ((hC0_iff u v).mpr h0)⟩)
      hR_disj hR_int_sub hR_int_card hR_pc hR_int_load hR_arc_load hcap_le_r hend_le_r
  obtain ⟨G1_part, hG1p_disj, hG1p_iff, hG1p_pc⟩ := hKS_83 G1' Z hS81
  -- Step 4C: Glue each hub `w` via `glue_hub_cycle_of_blueprint` into a directed Hamilton cycle `D_hub w`:
  let D_hub (w : Fin h) : Digraph (Fin n) := {
    Adj := fun u v => (G2_frag w).Adj u v ∨ (G1_part w).Adj u v ∨ (R_paths w).Adj u v
    loopless := fun v hv => hv.elim ((G2_frag w).loopless v)
      (fun hv => hv.elim ((G1_part w).loopless v) ((R_paths w).loopless v))
  }
  have hD_hub_cyc : ∀ w : Fin h, IsHamiltonCycleGraph (D_hub w).underlying := by
    intro w
    have hdisj_G2_Rint : Disjoint (G2_verts w) (R_int w) :=
      Disjoint.mono_right (hR_int_sub w) (hG2_hub_raw w).1
    have hdisj01 : Disjoint (G2_verts w) (Finset.univ \ Z w) := by
      rw [Finset.disjoint_left]; intro x hx1 hx2
      exact (Finset.mem_sdiff.mp hx2).2 (Finset.mem_union_left _ hx1)
    have hdisj12 : Disjoint (Finset.univ \ Z w) (R_int w) := by
      rw [Finset.disjoint_left]; intro x hx1 hx2
      exact (Finset.mem_sdiff.mp hx1).2 (Finset.mem_union_right _ hx2)
    have hD1 : IsDirectedPathCollection (G1_part w) (bpSegEndpoints (bp w) 1) (Finset.univ \ Z w) := by
      have hbp1 : bpSegEndpoints (bp w) 1 = (I.intervals1 w).image (fun iv => (iv.1, iv.2.1, 8 * iv.2.2)) :=
        (hG2_hub_raw w).2.2.2.2.1
      rw [hbp1]; exact hG1p_pc w
    have hkind1_pos : ∀ i : Fin (bp w).numSegs, (bp w).segKind i = 1 → 1 ≤ (bp w).segLen i := by
      intro i hk
      have hmem : bpSegTriple (bp w) i ∈ (I.intervals1 w).image (fun iv => (iv.1, iv.2.1, 8 * iv.2.2)) := by
        rw [← (hG2_hub_raw w).2.2.2.2.1]
        exact Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩, rfl⟩
      rcases Finset.mem_image.mp hmem with ⟨iv, hiv, heq⟩
      have hlen : 8 * iv.2.2 = (bp w).segLen i := congrArg (fun t => t.2.2) heq
      have hpos := (I.intervals1_endpoints w iv hiv).2.2
      omega
    exact (glue_hub_cycle_of_blueprint (by omega) (bp w) (G2_frag w) (G1_part w) (R_paths w)
      (G2_verts w) (Finset.univ \ Z w) (R_int w) hdisj01 hdisj_G2_Rint hdisj12
      (hG2_hub_raw w).2.2.2.2.2.1 hD1 (hR_pc w)
      (fun i hi => (hG2_hub_raw w).2.2.1 i (hR_int_sub w hi)) hkind1_pos).1
  -- Assemble all `s = h + 1` Hamilton cycles into `D' : HamiltonDecomp H' s`:
  let cycDir (j : Fin s) : Digraph (Fin n) :=
    if hj : j.1 = 0 then D_zero else D_hub ⟨j.1 - 1, by omega⟩
  -- Every arc of `H_vec` belongs to a UNIQUE `cycDir j`!
  have hHvec_eq_H' : (Digraph.mk (fun u v => Hstar.Adj u v ∨ C_dir.Adj u v)
      (fun v hv => hv.elim (Hstar.loopless v) (C_dir.loopless v))).underlying = H' := by
    ext u v
    simp only [Digraph.underlying]
    constructor
    · rintro ((hH | hC) | (hH | hC))
      · exact ((hU_iff u v).mp (by rw [← hHstar_orient.2]; exact Or.inl hH)).1
      · exact hC_le_H (Or.inl hC)
      · exact ((hU_iff u v).mp (by rw [← hHstar_orient.2]; exact Or.inr hH)).1
      · exact hC_le_H (Or.inr hC)
    · intro huv
      by_cases hC : C_dir.underlying.Adj u v
      · rcases hC with h1 | h2
        · exact Or.inl (Or.inr h1)
        · exact Or.inr (Or.inr h2)
      · have hU : U.Adj u v := (hU_iff u v).mpr ⟨huv, hC⟩
        rw [← hHstar_orient.2] at hU
        rcases hU with h1 | h2
        · exact Or.inl (Or.inl h1)
        · exact Or.inr (Or.inl h2)
  have hcyc_in_Hvec : ∀ (j : Fin s) (u v : Fin n), (cycDir j).Adj u v →
      Hstar.Adj u v ∨ C_dir.Adj u v := by
    intro j u v huv
    dsimp only [cycDir] at huv
    split_ifs at huv with hj
    · exact hD0_sub u v huv
    · rcases huv with h2 | h1 | hR
      · exact Or.inl (hG2_sub _ u v h2).1
      · exact ((hG1p_iff u v).mpr ⟨_, h1⟩).1.1
      · rcases hR_sub_raw _ u v hR with heq | ⟨hG1, _⟩
        · have h1 : (e_w _).1 = u := congrArg Prod.fst heq.symm
          have h2 : (e_w _).2 = v := congrArg Prod.snd heq.symm
          exact Or.inr (by rw [← h1, ← h2]; exact (he_w_in_C _).1)
        · exact Or.inl hG1.1
  have hcyc_disj_arc : ∀ (j₁ j₂ : Fin s), j₁ ≠ j₂ → ∀ u v, (cycDir j₁).Adj u v → ¬ (cycDir j₂).Adj u v := by
    intro j₁ j₂ hne u v h1 h2
    dsimp only [cycDir] at h1 h2
    split_ifs at h1 h2 with hj1 hj2
    · exact hne (Fin.ext (by omega))
    · rcases h2 with hg2 | hg1 | hR
      · exact hD0_not_G2 _ u v h1 hg2
      · exact ((hG1p_iff u v).mpr ⟨_, hg1⟩).1.2 h1
      · rcases hR_sub_raw _ u v hR with heq | ⟨_, hnc⟩
        · have h1e : (e_w _).1 = u := congrArg Prod.fst heq.symm
          have h2e : (e_w _).2 = v := congrArg Prod.snd heq.symm
          exact (he_w_in_C _).2 (by rwa [h1e, h2e])
        · exact hnc ((hC0_iff u v).mpr h1)
    · rcases h1 with hg2 | hg1 | hR
      · exact hD0_not_G2 _ u v h2 hg2
      · exact ((hG1p_iff u v).mpr ⟨_, hg1⟩).1.2 h2
      · rcases hR_sub_raw _ u v hR with heq | ⟨_, hnc⟩
        · have h1e : (e_w _).1 = u := congrArg Prod.fst heq.symm
          have h2e : (e_w _).2 = v := congrArg Prod.snd heq.symm
          exact (he_w_in_C _).2 (by rwa [h1e, h2e])
        · exact hnc ((hC0_iff u v).mpr h2)
    · have hwne : (⟨j₁.1 - 1, by omega⟩ : Fin h) ≠ ⟨j₂.1 - 1, by omega⟩ := by
        intro heq; apply hne; apply Fin.ext
        have := congrArg Fin.val heq; dsimp only at this; omega
      rcases h1 with h1a | h1b | h1c <;> rcases h2 with h2a | h2b | h2c
      · exact hG2_disj _ _ u v hwne h1a h2a
      · exact ((hG1p_iff u v).mpr ⟨_, h2b⟩).2.1 _ h1a
      · rcases hR_sub_raw _ u v h2c with heq | ⟨hG1, _⟩
        · have h1e : (e_w _).1 = u := congrArg Prod.fst heq.symm
          have h2e : (e_w _).2 = v := congrArg Prod.snd heq.symm
          exact hHstar_disj_C u v (hG2_sub _ u v h1a).1 (by rw [← h1e, ← h2e]; exact (he_w_in_C _).1)
        · have := (hG2_sub _ u v h1a).2; have := hG1.2; omega
      · exact ((hG1p_iff u v).mpr ⟨_, h1b⟩).2.1 _ h2a
      · exact hG1p_disj _ _ u v hwne h1b h2b
      · exact ((hG1p_iff u v).mpr ⟨_, h1b⟩).2.2 _ h2c
      · rcases hR_sub_raw _ u v h1c with heq | ⟨hG1, _⟩
        · have h1e : (e_w _).1 = u := congrArg Prod.fst heq.symm
          have h2e : (e_w _).2 = v := congrArg Prod.snd heq.symm
          exact hHstar_disj_C u v (hG2_sub _ u v h2a).1 (by rw [← h1e, ← h2e]; exact (he_w_in_C _).1)
        · have := (hG2_sub _ u v h2a).2; have := hG1.2; omega
      · exact ((hG1p_iff u v).mpr ⟨_, h2b⟩).2.2 _ h1c
      · exact hR_disj _ _ u v hwne h1c h2c
  let D' : HamiltonDecomp H' s := {
    cycles := fun j => (cycDir j).underlying
    isCycle := fun j => by
      dsimp only [cycDir]
      split_ifs with hj
      · exact hamiltonCycleGraph_of_perm (by omega) σ₀ hσ₀_cyc hσ₀_nofix
      · exact hD_hub_cyc _
    pairwiseDisjoint := by
      intro j₁ j₂ hne
      rw [disjoint_iff]
      ext u v
      simp only [SimpleGraph.inf_adj, SimpleGraph.bot_adj, iff_false, not_and, Digraph.underlying]
      intro h1 h2
      rcases h1 with h1f | h1b <;> rcases h2 with h2f | h2b
      · exact hcyc_disj_arc j₁ j₂ hne u v h1f h2f
      · exact hHvec_orient u v (hcyc_in_Hvec j₁ u v h1f) (hcyc_in_Hvec j₂ v u h2b)
      · exact hHvec_orient v u (hcyc_in_Hvec j₁ v u h1b) (hcyc_in_Hvec j₂ u v h2f)
      · exact hcyc_disj_arc j₁ j₂ hne v u h1b h2b
    iSup_eq := by
      rw [← hHvec_eq_H']
      ext u v
      simp only [SimpleGraph.iSup_adj, Digraph.underlying]
      constructor
      · rintro ⟨j, h | h⟩
        · exact Or.inl (hcyc_in_Hvec j u v h)
        · exact Or.inr (hcyc_in_Hvec j v u h)
      · have hcov_arc : ∀ a b, (Hstar.Adj a b ∨ C_dir.Adj a b) → ∃ j : Fin s, (cycDir j).Adj a b := by
          intro a b hab
          by_cases h0 : D_zero.Adj a b
          · exact ⟨⟨0, by omega⟩, by simp [cycDir, h0]⟩
          · by_cases h2 : ∃ w : Fin h, (G2_frag w).Adj a b
            · rcases h2 with ⟨w, hw⟩
              exact ⟨⟨w.1 + 1, by omega⟩, by simp [cycDir, D_hub, hw]⟩
            · by_cases hR : ∃ w : Fin h, (R_paths w).Adj a b
              · rcases hR with ⟨w, hw⟩
                exact ⟨⟨w.1 + 1, by omega⟩, by simp [cycDir, D_hub, hw]⟩
              · push Not at h2 hR
                rcases (hG1p_iff a b).mp ⟨⟨hab, h0⟩, h2, hR⟩ with ⟨w, hw⟩
                exact ⟨⟨w.1 + 1, by omega⟩, by simp [cycDir, D_hub, hw]⟩
        rintro (hab | hba)
        · rcases hcov_arc u v hab with ⟨j, hj⟩; exact ⟨j, Or.inl hj⟩
        · rcases hcov_arc v u hba with ⟨j, hj⟩; exact ⟨j, Or.inr hj⟩
  }
  refine ⟨D', isRainbowIn_of_exists_each D' hX'le hX'_card ?_⟩
  intro j
  by_cases hj : j.1 = 0
  · refine ⟨s(e₀.1, e₀.2), ?_⟩
    simp only [SimpleGraph.mem_edgeSet, SimpleGraph.inf_adj, D', cycDir, hj, ↓reduceDIte,
      Digraph.underlying, D_zero]
    exact ⟨he₀_X, Or.inl hσ₀_x0.symm⟩
  · let w : Fin h := ⟨j.1 - 1, by omega⟩
    refine ⟨s((e_w w).1, (e_w w).2), ?_⟩
    simp only [SimpleGraph.mem_edgeSet, SimpleGraph.inf_adj, D', cycDir, hj, ↓reduceDIte,
      Digraph.underlying, D_hub]
    exact ⟨(hmarks_spec (matchMark w)).2.2.1, Or.inl (Or.inr (Or.inr (hR_mark w)))⟩

end Bermond
