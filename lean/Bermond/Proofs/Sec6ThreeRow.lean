-- Copyright (C) Dave Goel 2026--now.
-- SPDX-License-Identifier: Apache-2.0
module

public import Bermond.Proofs.Sec6ThreeRowEmbed
public import Bermond.Proofs.Sec6RevLift
public import Mathlib.Tactic.Linarith

/-!
# Section 6.2 (Part 2): Three-Row Cyclic Exchange (`lem_6_2_three_row_exchange`)

Unconditional proof (zero external hypotheses) of Lemma 6.2 (`lem:three-row`):
combines the deterministic embedding `exists_three_row_embedding` from
`Sec6ThreeRowEmbed.lean` with rainbow Hamilton-decomposition path extraction,
the explicit `3`-row cyclic exchange on `C_3 □ H` (merging the `d` dark orbits
of `B` into one `(s + d)`-cycle), and `lem_6_1_reversible_pair_lift_proved` to
decompose `C_m □ H` for every odd `m ≥ 3`.
-/

@[expose] public section

namespace Bermond

/-! ## Elementary Graph-Transport, Spanning-Path, and Cyclic-List Helpers -/

private lemma nodup_of_length_eq_card {α : Type*} [Fintype α] [DecidableEq α]
    (L : List α) (hmem : ∀ x : α, x ∈ L) (hlen : L.length = Fintype.card α) : L.Nodup := by
  have hto : L.toFinset = Finset.univ := by ext x; simp [hmem x]
  have hcard : L.toFinset.card = L.length := by rw [hto, Finset.card_univ, hlen]
  rw [List.card_toFinset] at hcard
  have heq : L.dedup = L := (List.dedup_sublist L).eq_of_length hcard
  rw [← heq]
  exact List.nodup_dedup L

private def transportGraph {α β : Type*} (e : α ≃ β) (G : SimpleGraph α) : SimpleGraph β where
  Adj u v := G.Adj (e.symm u) (e.symm v)
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun u h => G.loopless.irrefl (e.symm u) h⟩

private def transportGraphIso {α β : Type*} (e : α ≃ β) (G : SimpleGraph α) :
    G ≃g transportGraph e G where
  toEquiv := e
  map_rel_iff' := by intro a b; simp [transportGraph]

private lemma isLinearForest_of_iso {α β : Type*} {G : SimpleGraph α} {H : SimpleGraph β}
    (iso : G ≃g H) (hG : IsLinearForest G) : IsLinearForest H := by
  constructor
  · intro v c hc
    exact hG.1 (c.map iso.symm.toHom) (hc.map iso.symm.injective)
  · intro v a b c ha hb hc
    have h1 := hG.2 (iso.symm v) (iso.symm a) (iso.symm b) (iso.symm c)
      (iso.symm.map_rel_iff.mpr ha) (iso.symm.map_rel_iff.mpr hb) (iso.symm.map_rel_iff.mpr hc)
    rcases h1 with h | h | h
    · exact Or.inl (iso.symm.injective h)
    · exact Or.inr (Or.inl (iso.symm.injective h))
    · exact Or.inr (Or.inr (iso.symm.injective h))

private lemma edgeSet_ncard_of_iso {α β : Type*} {G : SimpleGraph α} {H : SimpleGraph β}
    (iso : G ≃g H) : H.edgeSet.ncard = G.edgeSet.ncard := by
  have heq : H.edgeSet = Sym2.map iso '' G.edgeSet := by
    ext e
    induction e using Sym2.ind with
    | _ u v =>
      simp only [SimpleGraph.mem_edgeSet, Set.mem_image]
      constructor
      · intro huv
        refine ⟨s(iso.symm u, iso.symm v), iso.symm.map_rel_iff.mpr huv, ?_⟩
        change s(iso (iso.symm u), iso (iso.symm v)) = s(u, v)
        simp
      · rintro ⟨e', he', hEq⟩
        induction e' using Sym2.ind with
        | _ a b =>
          change s(iso a, iso b) = s(u, v) at hEq
          rw [Sym2.eq_iff] at hEq
          rcases hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact iso.map_rel_iff.mpr he'
          · exact (iso.map_rel_iff.mpr he').symm
  rw [heq, Set.ncard_image_of_injective _ (Sym2.map.injective iso.injective)]

private lemma cycleGraph_adj_iff_val' {n : ℕ} (hn : 3 ≤ n) (a b : Fin n) :
    (SimpleGraph.cycleGraph n).Adj a b ↔
      (a.1 + 1 = b.1 ∨ b.1 + 1 = a.1 ∨
       (a.1 = 0 ∧ b.1 = n - 1) ∨ (a.1 = n - 1 ∧ b.1 = 0)) := by
  obtain ⟨k, hk⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  have hsub : ∀ {m : ℕ} (hm : m = k + 2) (x y : Fin m),
      (SimpleGraph.cycleGraph m).Adj x y ↔
        (x.1 + 1 = y.1 ∨ y.1 + 1 = x.1 ∨
         (x.1 = 0 ∧ y.1 = m - 1) ∨ (x.1 = m - 1 ∧ y.1 = 0)) := by
    intro m hm; subst hm; intro x y
    rw [SimpleGraph.cycleGraph_adj]
    have h1 : (1 : Fin (k + 2)).1 = 1 := by change 1 % (k + 2) = 1; exact Nat.mod_eq_of_lt (by omega)
    have hdiff : ∀ u v : Fin (k + 2), u - v = 1 ↔ (v.1 + 1 = u.1 ∨ (u.1 = 0 ∧ v.1 = k + 1)) := by
      intro u v
      have hu := u.2; have hv := v.2
      constructor
      · intro h
        have hval : (u - v).1 = 1 := (congrArg Fin.val h).trans h1
        rw [Fin.val_sub] at hval
        by_cases huv : v.1 ≤ u.1
        · left
          have : (k + 2 - v.1 + u.1) % (k + 2) = u.1 - v.1 := by
            have heq : k + 2 - v.1 + u.1 = (u.1 - v.1) + (k + 2) := by omega
            rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          omega
        · right
          have : (k + 2 - v.1 + u.1) % (k + 2) = k + 2 - v.1 + u.1 := Nat.mod_eq_of_lt (by omega)
          omega
      · intro h
        apply Fin.ext; rw [Fin.val_sub, h1]
        rcases h with hvu | ⟨hu0, hvk⟩
        · have heq : k + 2 - v.1 + u.1 = 1 + (k + 2) := by omega
          rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        · rw [hu0, hvk]
          have : k + 2 - (k + 1) + 0 = 1 := by omega
          rw [this, Nat.mod_eq_of_lt (by omega)]
    rw [hdiff x y, hdiff y x]
    have hsub1 : k + 2 - 1 = k + 1 := by omega
    rw [hsub1]; tauto
  exact hsub hk a b

/-- Deleting one edge `{u, v}` from a Hamilton cycle yields a spanning path between `u` and `v`. -/
private lemma spanningPath_of_deleteEdge_cycle {V : Type*} [Fintype V]
    {C : SimpleGraph V} (hC : IsHamiltonCycleGraph C) {u v : V} (huv : C.Adj u v) :
    IsSpanningPathBetween (C.deleteEdges {s(u, v)}) u v := by
  set n := Fintype.card V
  obtain ⟨hn3, ⟨e⟩⟩ := hC
  have _ : NeZero n := ⟨by omega⟩
  let a : Fin n := e.symm u
  let b : Fin n := e.symm v
  have hab : (SimpleGraph.cycleGraph n).Adj a b := by
    rw [← e.map_rel_iff]; simpa [a, b] using huv
  have h1 : (1 : Fin n).1 = 1 := by change 1 % n = 1; exact Nat.mod_eq_of_lt (by omega)
  have hsucc_or : b = a + 1 ∨ a = b + 1 := by
    have hval := (cycleGraph_adj_iff_val' hn3 a b).mp hab
    have ha := a.2; have hb := b.2
    rcases hval with h | h | ⟨ha0, hbn⟩ | ⟨han, hb0⟩
    · left; apply Fin.ext; rw [Fin.val_add, h1, h, Nat.mod_eq_of_lt hb]
    · right; apply Fin.ext; rw [Fin.val_add, h1, h, Nat.mod_eq_of_lt ha]
    · right; apply Fin.ext; rw [Fin.val_add, h1, ha0, hbn]
      have : n - 1 + 1 = n := by omega
      rw [this, Nat.mod_self]
    · left; apply Fin.ext; rw [Fin.val_add, h1, han, hb0]
      have : n - 1 + 1 = n := by omega
      rw [this, Nat.mod_self]
  have hlast_fin : (⟨n - 1, by omega⟩ : Fin n) = -1 := by
    apply Fin.ext
    rw [Fin.val_neg, h1]
    have hne1 : n ≠ 1 := by omega
    simp [hne1]
  have hbuild : ∀ (sgn : Bool),
      (if sgn then a - ⟨n - 1, by omega⟩ else a + ⟨n - 1, by omega⟩) = b →
      IsSpanningPathBetween (C.deleteEdges {s(u, v)}) u v := by
    intro sgn hbend
    let shift : Fin n ≃ Fin n :=
      if sgn then (Equiv.neg (Fin n)).trans (Equiv.addLeft a)
      else Equiv.addLeft a
    have hshift_apply : ∀ t : Fin n, shift t = if sgn then a - t else a + t := by
      intro t; cases sgn <;> simp [shift, sub_eq_add_neg]
    let ep : Fin n ≃ V := shift.trans e.toEquiv
    refine ⟨ep, by omega, ?_, ?_, ?_⟩
    · change e (shift ⟨0, by omega⟩) = u
      rw [hshift_apply]
      have h0 : (⟨0, by omega⟩ : Fin n) = 0 := Fin.ext rfl
      rw [h0]; cases sgn <;> simp [a]
    · change e (shift ⟨n - 1, by omega⟩) = v
      rw [hshift_apply, hbend]
      exact e.apply_symm_apply v
    · intro t₁ t₂
      have h1lt := t₁.2; have h2lt := t₂.2
      simp only [SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff]
      change (C.Adj (e (shift t₁)) (e (shift t₂)) ∧ s(e (shift t₁), e (shift t₂)) ≠ s(u, v)) ↔ _
      rw [e.map_rel_iff]
      have hne_iff : s(e (shift t₁), e (shift t₂)) ≠ s(u, v) ↔
          s(shift t₁, shift t₂) ≠ s(a, b) := by
        have hpair : s(u, v) = s(e a, e b) := by simp [a, b]
        rw [hpair, not_iff_not, Sym2.eq_iff, Sym2.eq_iff]
        simp only [e.injective.eq_iff]
      rw [hne_iff]
      have hcyc_shift : ((SimpleGraph.cycleGraph n).Adj (shift t₁) (shift t₂)) ↔
          (SimpleGraph.cycleGraph n).Adj t₁ t₂ := by
        obtain ⟨k, hk⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
        have haux : ∀ {m : ℕ} [NeZero m] (hm : m = k + 2) (x y : Fin m),
            (SimpleGraph.cycleGraph m).Adj x y ↔ x - y = 1 ∨ y - x = 1 := by
          intro m _ hm; subst hm; intro x y; exact SimpleGraph.cycleGraph_adj
        rw [haux hk, haux hk, hshift_apply, hshift_apply]
        cases sgn
        · simp only [Bool.false_eq_true, ↓reduceIte, add_sub_add_left_eq_sub]
        · simp only [↓reduceIte, sub_sub_sub_cancel_left]; exact or_comm
      rw [hcyc_shift, cycleGraph_adj_iff_val' hn3]
      have hforb : s(shift t₁, shift t₂) = s(a, b) ↔
          (t₁.1 = 0 ∧ t₂.1 = n - 1) ∨ (t₁.1 = n - 1 ∧ t₂.1 = 0) := by
        rw [Sym2.eq_iff]
        have h0 : shift ⟨0, by omega⟩ = a := by
          rw [hshift_apply]; have : (⟨0, by omega⟩ : Fin n) = 0 := Fin.ext rfl
          rw [this]; cases sgn <;> simp
        have hl : shift ⟨n - 1, by omega⟩ = b := by rw [hshift_apply]; exact hbend
        rw [← h0, ← hl, shift.injective.eq_iff, shift.injective.eq_iff,
          shift.injective.eq_iff, shift.injective.eq_iff]
        simp only [Fin.ext_iff]
      rw [ne_eq, hforb]
      constructor
      · rintro ⟨h1 | h2 | h3 | h4, hnot⟩
        · exact Or.inl h1
        · exact Or.inr h2
        · exact absurd (Or.inl h3) hnot
        · exact absurd (Or.inr h4) hnot
      · rintro (h1 | h2)
        · exact ⟨Or.inl h1, by omega⟩
        · exact ⟨Or.inr (Or.inl h2), by omega⟩
  rcases hsucc_or with hba | hba
  · apply hbuild true
    simp only [↓reduceIte, hlast_fin, sub_neg_eq_add, hba]
  · apply hbuild false
    simp only [Bool.false_eq_true, ↓reduceIte, hlast_fin, ← sub_eq_add_neg]
    rw [hba, add_sub_cancel_right]

/-- Given a rainbow Hamilton decomposition `(dec, hrb)` of `(G, F)` where the edges of `F`
are indexed bijectively by `i : Fin s ↦ {edgeA i, edgeB i}`, extract `s` pairwise
edge-disjoint spanning paths `P i` pairing `edgeA i` with `edgeB i` and partitioning `G \ F`. -/
private lemma rainbow_to_indexed_paths {V : Type*} [Fintype V] {G F : SimpleGraph V} {s : ℕ}
    (dec : HamiltonDecomp G s) (hrb : IsRainbowIn F dec)
    (edgeA edgeB : Fin s → V)
    (hF_iff : ∀ u v : V, F.Adj u v ↔ ∃ i : Fin s, (u = edgeA i ∧ v = edgeB i) ∨ (u = edgeB i ∧ v = edgeA i))
    (hF_inj : ∀ i j : Fin s, s(edgeA i, edgeB i) = s(edgeA j, edgeB j) → i = j) :
    ∃ P : Fin s → SimpleGraph V,
      (∀ i, IsSpanningPathBetween (P i) (edgeA i) (edgeB i)) ∧
      (∀ i, Disjoint (P i) F) ∧
      (Pairwise fun i j => Disjoint (P i) (P j)) ∧
      F ⊔ (⨆ i, P i) = G := by
  classical
  have hcycle_edge : ∀ c : Fin s, ∃! i : Fin s, (dec.cycles c).Adj (edgeA i) (edgeB i) := by
    intro c
    obtain ⟨e, he, huniq⟩ := hrb.2 c
    induction e using Sym2.ind with
    | _ u v =>
      simp only [SimpleGraph.mem_edgeSet, SimpleGraph.inf_adj] at he
      rcases (hF_iff u v).mp he.1 with ⟨i, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
      · refine ⟨i, he.2, fun j hj => ?_⟩
        have hjF : F.Adj (edgeA j) (edgeB j) := (hF_iff _ _).mpr ⟨j, Or.inl ⟨rfl, rfl⟩⟩
        have hEq := huniq s(edgeA j, edgeB j) (by simp [hjF, hj])
        exact hF_inj j i hEq
      · refine ⟨i, he.2.symm, fun j hj => ?_⟩
        have hjF : F.Adj (edgeA j) (edgeB j) := (hF_iff _ _).mpr ⟨j, Or.inl ⟨rfl, rfl⟩⟩
        have hEq := huniq s(edgeA j, edgeB j) (by simp [hjF, hj])
        exact hF_inj j i (hEq.trans Sym2.eq_swap)
  let cToI : Fin s → Fin s := fun c => Classical.choose (hcycle_edge c)
  have hcToI_adj : ∀ c : Fin s, (dec.cycles c).Adj (edgeA (cToI c)) (edgeB (cToI c)) :=
    fun c => (Classical.choose_spec (hcycle_edge c)).1
  have hcToI_inj : Function.Injective cToI := by
    intro c₁ c₂ hEq
    by_contra hne
    have h1 := hcToI_adj c₁
    have h2 := hcToI_adj c₂
    rw [← hEq] at h2
    have hinf : (dec.cycles c₁ ⊓ dec.cycles c₂).Adj (edgeA (cToI c₁)) (edgeB (cToI c₁)) := ⟨h1, h2⟩
    rw [disjoint_iff.mp (dec.pairwiseDisjoint hne)] at hinf
    exact hinf
  have hcToI_bij : Function.Bijective cToI :=
    ⟨hcToI_inj, Finite.injective_iff_surjective.mp hcToI_inj⟩
  let eCI : Fin s ≃ Fin s := Equiv.ofBijective cToI hcToI_bij
  let π : Fin s ≃ Fin s := eCI.symm
  have hπ_adj : ∀ i : Fin s, (dec.cycles (π i)).Adj (edgeA i) (edgeB i) := by
    intro i
    have h := hcToI_adj (π i)
    have hEq : cToI (π i) = i := eCI.apply_symm_apply i
    rwa [hEq] at h
  have hπ_uniq : ∀ i j : Fin s, (dec.cycles (π i)).Adj (edgeA j) (edgeB j) → j = i := by
    intro i j hj
    have h1 := (Classical.choose_spec (hcycle_edge (π i))).2 j hj
    have h2 : cToI (π i) = i := eCI.apply_symm_apply i
    exact h1.trans h2
  let P : Fin s → SimpleGraph V := fun i => (dec.cycles (π i)).deleteEdges {s(edgeA i, edgeB i)}
  refine ⟨P, ?_, ?_, ?_, ?_⟩
  · intro i
    exact spanningPath_of_deleteEdge_cycle (dec.isCycle (π i)) (hπ_adj i)
  · intro i
    rw [disjoint_iff]
    ext u v
    simp only [SimpleGraph.inf_adj, SimpleGraph.bot_adj, iff_false, not_and, P,
      SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff]
    rintro ⟨hC, hne⟩ hF
    rcases (hF_iff u v).mp hF with ⟨j, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · have hj : j = i := hπ_uniq i j hC
      subst hj; exact hne rfl
    · have hj : j = i := hπ_uniq i j hC.symm
      subst hj; exact hne Sym2.eq_swap
  · intro i j hij
    rw [disjoint_iff]
    ext u v
    simp only [SimpleGraph.inf_adj, SimpleGraph.bot_adj, iff_false, not_and]
    intro h1 h2
    have h1' : (dec.cycles (π i)).Adj u v := (SimpleGraph.deleteEdges_adj ..).mp h1 |>.1
    have h2' : (dec.cycles (π j)).Adj u v := (SimpleGraph.deleteEdges_adj ..).mp h2 |>.1
    have hne : π i ≠ π j := fun h => hij (π.injective h)
    have hinf : (dec.cycles (π i) ⊓ dec.cycles (π j)).Adj u v := ⟨h1', h2'⟩
    rw [disjoint_iff.mp (dec.pairwiseDisjoint hne)] at hinf
    exact hinf
  · ext u v
    simp only [SimpleGraph.sup_adj, SimpleGraph.iSup_adj, P, SimpleGraph.deleteEdges_adj,
      Set.mem_singleton_iff]
    constructor
    · rintro (hF | ⟨i, hC, _⟩)
      · exact hrb.1 hF
      · exact (hamiltonDecomp_adj_iff dec u v).mpr ⟨π i, hC⟩
    · intro hG
      by_cases hF : F.Adj u v
      · exact Or.inl hF
      · right
        rcases (hamiltonDecomp_adj_iff dec u v).mp hG with ⟨c, hc⟩
        refine ⟨eCI c, ?_, ?_⟩
        · simpa [π] using hc
        · intro heq
          rw [Sym2.eq_iff] at heq
          exact hF ((hF_iff u v).mpr ⟨eCI c, heq⟩)

/-! ## Concrete `sigmaLbl` / `sigmaDLbl` Evaluation Helpers -/

private lemma sigmaLbl_of_lt {s d : ℕ} (hd : 1 ≤ d) (hds : d ≤ s) (i : Fin s) (h1 : i.1 + 1 < d) :
    sigmaLbl hd hds i = lblE ⟨i.1, by omega⟩ := by
  change (if hi : i.1 + 1 < d then lblE ⟨i.1, by omega⟩
    else if hi2 : i.1 + 1 < s then lblL ⟨i.1 + 1, hi2⟩ else lblE ⟨d - 1, by omega⟩) = _
  simp only [h1, ↓reduceDIte]

private lemma sigmaLbl_of_mid {s d : ℕ} (hd : 1 ≤ d) (hds : d ≤ s) (i : Fin s)
    (h1 : ¬ (i.1 + 1 < d)) (h2 : i.1 + 1 < s) :
    sigmaLbl hd hds i = lblL ⟨i.1 + 1, h2⟩ := by
  change (if hi : i.1 + 1 < d then lblE ⟨i.1, by omega⟩
    else if hi2 : i.1 + 1 < s then lblL ⟨i.1 + 1, hi2⟩ else lblE ⟨d - 1, by omega⟩) = _
  simp only [h1, h2, ↓reduceDIte]

private lemma sigmaLbl_of_last {s d : ℕ} (hd : 1 ≤ d) (hds : d ≤ s) (i : Fin s)
    (h1 : ¬ (i.1 + 1 < d)) (h2 : ¬ (i.1 + 1 < s)) :
    sigmaLbl hd hds i = lblE ⟨d - 1, by omega⟩ := by
  change (if hi : i.1 + 1 < d then lblE ⟨i.1, by omega⟩
    else if hi2 : i.1 + 1 < s then lblL ⟨i.1 + 1, hi2⟩ else lblE ⟨d - 1, by omega⟩) = _
  simp only [h1, h2, ↓reduceDIte]

private lemma sigmaLbl_lastIdx {s d : ℕ} (hd : 1 ≤ d) (hds : d ≤ s) (j : Fin d) :
    sigmaLbl hd hds (lastIdx hds j) = lblE j := by
  have hj := j.2
  by_cases c : j.1 + 1 < d
  · have hlast : lastIdx hds j = ⟨j.1, by omega⟩ := by unfold lastIdx; simp only [c, ↓reduceIte]
    rw [hlast, sigmaLbl_of_lt hd hds _ c]
  · have hlast : lastIdx hds j = ⟨s - 1, by omega⟩ := by unfold lastIdx; simp only [c, ↓reduceIte]
    rw [hlast, sigmaLbl_of_last hd hds _ (by change ¬ (s - 1 + 1 < d); omega) (by change ¬ (s - 1 + 1 < s); omega)]
    exact congrArg lblE (Fin.ext (by change d - 1 = j.1; omega))

private lemma sigmaDLbl_lastIdx {s d : ℕ} (hd : 1 ≤ d) (hds : d ≤ s) (j : Fin d) :
    sigmaDLbl hd hds (lastIdx hds j) = lblE (shiftE hd j) := by
  have hj := j.2
  by_cases c : j.1 + 1 < d
  · have hlast : lastIdx hds j = ⟨j.1, by omega⟩ := by unfold lastIdx; simp only [c, ↓reduceIte]
    rw [hlast]; unfold sigmaDLbl; simp only [c, ↓reduceDIte]
  · have hlast : lastIdx hds j = ⟨s - 1, by omega⟩ := by unfold lastIdx; simp only [c, ↓reduceIte]
    rw [hlast]; unfold sigmaDLbl
    have c1 : ¬ (s - 1 + 1 < d) := by omega
    have c2 : ¬ (s - 1 + 1 < s) := by omega
    simp only [c1, c2, ↓reduceDIte]
    exact congrArg (fun k => lblE (shiftE hd k)) (Fin.ext (by change d - 1 = j.1; omega))

private lemma threeRow_sigma_image_eq {s d : ℕ} (hd : 1 ≤ d) (hds : d ≤ s) :
    ∀ x : ThreeRowLabel s d,
      (∃ i : Fin s, sigmaDLbl hd hds i = x) ↔ (∃ i : Fin s, sigmaLbl hd hds i = x) := by
  intro x
  have hsh_surj := (shiftE_bijective hd).2
  constructor
  · rintro ⟨i, rfl⟩
    unfold sigmaDLbl
    by_cases h1 : i.1 + 1 < d
    · simp only [h1, ↓reduceDIte]
      exact ⟨lastIdx hds (shiftE hd ⟨i.1, by omega⟩), sigmaLbl_lastIdx hd hds _⟩
    · by_cases h2 : i.1 + 1 < s
      · simp only [h1, h2, ↓reduceDIte]
        exact ⟨i, sigmaLbl_of_mid hd hds i h1 h2⟩
      · simp only [h1, h2, ↓reduceDIte]
        exact ⟨lastIdx hds (shiftE hd ⟨d - 1, by omega⟩), sigmaLbl_lastIdx hd hds _⟩
  · rintro ⟨i, rfl⟩
    by_cases h1 : i.1 + 1 < d
    · rw [sigmaLbl_of_lt hd hds i h1]
      obtain ⟨j, hj⟩ := hsh_surj ⟨i.1, by omega⟩
      exact ⟨lastIdx hds j, (sigmaDLbl_lastIdx hd hds j).trans (congrArg lblE hj)⟩
    · by_cases h2 : i.1 + 1 < s
      · rw [sigmaLbl_of_mid hd hds i h1 h2]
        refine ⟨i, ?_⟩
        unfold sigmaDLbl; simp only [h1, h2, ↓reduceDIte]
      · rw [sigmaLbl_of_last hd hds i h1 h2]
        obtain ⟨j, hj⟩ := hsh_surj ⟨d - 1, by omega⟩
        exact ⟨lastIdx hds j, (sigmaDLbl_lastIdx hd hds j).trans (congrArg lblE hj)⟩

private lemma matchingGraphOf_neighborSet_ncard {s d : ℕ}
    (f : Fin s → ThreeRowLabel s d)
    (hf_inj : Function.Injective f) (hf_ne : ∀ i k, f i ≠ lblH k)
    (u : ThreeRowLabel s d) :
    ((matchingGraphOf f).neighborSet u).ncard =
      if (∃ i, u = lblH i) ∨ (∃ i, u = f i) then 1 else 0 := by
  classical
  split_ifs with h
  · rcases h with ⟨i, rfl⟩ | ⟨i, rfl⟩
    · have heq : (matchingGraphOf f).neighborSet (lblH i) = {f i} := by
        ext v; simp only [SimpleGraph.mem_neighborSet, matchingGraphOf, Set.mem_singleton_iff]
        constructor
        · rintro ⟨_, k, ⟨h1, rfl⟩ | ⟨h1, rfl⟩⟩
          · rw [lblH_injective h1]
          · exact absurd h1.symm (hf_ne k i)
        · rintro rfl; exact ⟨(hf_ne i i).symm, i, Or.inl ⟨rfl, rfl⟩⟩
      rw [heq, Set.ncard_singleton]
    · have heq : (matchingGraphOf f).neighborSet (f i) = {lblH i} := by
        ext v; simp only [SimpleGraph.mem_neighborSet, matchingGraphOf, Set.mem_singleton_iff]
        constructor
        · rintro ⟨_, k, ⟨h1, rfl⟩ | ⟨h1, rfl⟩⟩
          · exact absurd h1 (hf_ne i k)
          · rw [hf_inj h1]
        · rintro rfl; exact ⟨hf_ne i i, i, Or.inr ⟨rfl, rfl⟩⟩
      rw [heq, Set.ncard_singleton]
  · have heq : (matchingGraphOf f).neighborSet u = ∅ := by
      ext v; simp only [SimpleGraph.mem_neighborSet, matchingGraphOf, Set.mem_empty_iff_false, iff_false]
      rintro ⟨_, k, ⟨rfl, _⟩ | ⟨rfl, _⟩⟩
      · exact h (Or.inl ⟨k, rfl⟩)
      · exact h (Or.inr ⟨k, rfl⟩)
    rw [heq, Set.ncard_empty]

/-! ## Modular `3`-Row Cycle Definitions & Hamiltonicity Proofs -/

private lemma cycleGraph3_adj_iff (r₁ r₂ : Fin 3) :
    (SimpleGraph.cycleGraph 3).Adj r₁ r₂ ↔ r₁ ≠ r₂ := by
  rw [cycleGraph_adj_iff_val' (le_refl 3)]
  have h1 := r₁.2; have h2 := r₂.2
  constructor
  · intro h heq; subst heq; omega
  · intro hne
    have : r₁.1 ≠ r₂.1 := fun h => hne (Fin.ext h)
    omega

private def StepAdj3 {β : Type*} (R : β → β → Prop) (L : List β) : Prop :=
  ∀ (i : ℕ) (h : i + 1 < L.length), R (L[i]'(by omega)) (L[i + 1]'h)

private lemma stepAdj3_append {β : Type*} {R : β → β → Prop} {l₁ l₂ : List β}
    (h1 : StepAdj3 R l₁) (h2 : StepAdj3 R l₂)
    (hjoin : ∀ (hne1 : l₁ ≠ []) (hne2 : l₂ ≠ []), R (l₁.getLast hne1) (l₂.head hne2)) :
    StepAdj3 R (l₁ ++ l₂) := by
  intro i hi
  rw [List.length_append] at hi
  by_cases hlt : i + 1 < l₁.length
  · rw [List.getElem_append_left (by omega), List.getElem_append_left hlt]
    exact h1 i hlt
  · by_cases heq : i + 1 = l₁.length
    · have hne1 : l₁ ≠ [] := by intro h; subst h; simp at heq
      have hne2 : l₂ ≠ [] := by intro h; subst h; simp at hi; omega
      have hL : (l₁ ++ l₂)[i]'(by rw [List.length_append]; omega) = l₁.getLast hne1 := by
        rw [List.getElem_append_left (by omega), List.getLast_eq_getElem]; congr 1; omega
      have hR : (l₁ ++ l₂)[i + 1]'(by rw [List.length_append]; omega) = l₂.head hne2 := by
        rw [List.getElem_append_right (by omega), List.head_eq_getElem]; congr 1; omega
      rw [hL, hR]; exact hjoin hne1 hne2
    · rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
      have hstep := h2 (i - l₁.length) (by omega)
      convert hstep using 2; omega

private lemma stepAdj3_cyclic {β : Type*} {R : β → β → Prop} {L : List β}
    (hne : L ≠ []) (hstep : StepAdj3 R L)
    (hwrap : R (L.getLast hne) (L.head hne)) :
    ∀ i : Fin L.length,
      haveI : NeZero L.length := ⟨List.length_pos_iff.mpr hne |>.ne'⟩
      R (L.get i) (L.get (i + 1)) := by
  intro i
  have hpos : 0 < L.length := List.length_pos_iff.mpr hne
  have _ : NeZero L.length := ⟨Nat.pos_iff_ne_zero.mp hpos⟩
  by_cases hlt : i.1 + 1 < L.length
  · have h1 : (1 : Fin L.length).1 = 1 := by change 1 % L.length = 1; exact Nat.mod_eq_of_lt (by omega)
    have hsucc : (i + 1).1 = i.1 + 1 := by rw [Fin.val_add, h1, Nat.mod_eq_of_lt hlt]
    have hg1 : L.get i = L[i.1]'i.2 := rfl
    have hg2 : L.get (i + 1) = L[i.1 + 1]'hlt := by simp [List.get_eq_getElem, hsucc]
    rw [hg1, hg2]; exact hstep i.1 hlt
  · have hi_last : i.1 = L.length - 1 := by omega
    have hsucc0 : (i + 1).1 = 0 := by
      by_cases hL1 : L.length = 1
      · have hlt1 : (i + 1).1 < 1 := Nat.lt_of_lt_of_eq (i + 1).2 hL1
        exact Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hlt1)
      · have h1 : (1 : Fin L.length).1 = 1 := by change 1 % L.length = 1; exact Nat.mod_eq_of_lt (by omega)
        rw [Fin.val_add, h1]
        have : i.1 + 1 = L.length := by omega
        rw [this, Nat.mod_self]
    have hg1 : L.get i = L.getLast hne := by
      rw [List.get_eq_getElem, List.getLast_eq_getElem]; congr 1
    have hg2 : L.get (i + 1) = L.head hne := by
      rw [List.get_eq_getElem, List.head_eq_getElem]; congr 1
    rw [hg1, hg2]; exact hwrap

private lemma spanningPath_deg {V : Type*} [Fintype V] [DecidableEq V]
    {P : SimpleGraph V} {u v : V}
    (hP : IsSpanningPathBetween P u v) (w : V) :
    (P.neighborSet w).ncard = if w = u ∨ w = v then 1 else 2 := by
  set n := Fintype.card V
  obtain ⟨ep, hn2, h0, hlast, hadj⟩ := hP
  let k : Fin n := ep.symm w
  have hk_eq : ep k = w := ep.apply_symm_apply w
  have hk_lt := k.2
  have hnc : (P.neighborSet w).ncard =
      ({t : Fin n | t.1 + 1 = k.1 ∨ k.1 + 1 = t.1} : Set (Fin n)).ncard := by
    have himg : P.neighborSet w = ep '' {t : Fin n | t.1 + 1 = k.1 ∨ k.1 + 1 = t.1} := by
      ext z
      simp only [SimpleGraph.mem_neighborSet, Set.mem_image]
      constructor
      · intro hzw
        refine ⟨ep.symm z, ?_, ep.apply_symm_apply z⟩
        rw [← hk_eq, ← ep.apply_symm_apply z] at hzw
        exact (hadj k (ep.symm z)).mp hzw |>.symm
      · rintro ⟨t, ht, rfl⟩
        rw [← hk_eq, hadj]
        exact ht.symm
    rw [himg, Set.ncard_image_of_injective _ ep.injective]
  rw [hnc]
  have hu_iff : w = u ↔ k.1 = 0 := by
    rw [← hk_eq, ← h0, ep.injective.eq_iff, Fin.ext_iff]
  have hv_iff : w = v ↔ k.1 = n - 1 := by
    rw [← hk_eq, ← hlast, ep.injective.eq_iff, Fin.ext_iff]
  simp only [hu_iff, hv_iff]
  by_cases h0k : k.1 = 0
  · have hset : ({t : Fin n | t.1 + 1 = k.1 ∨ k.1 + 1 = t.1} : Set (Fin n)) = {⟨1, by omega⟩} := by
      ext t; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, Fin.ext_iff]; omega
    rw [hset, Set.ncard_singleton]
    simp only [h0k, true_or, ↓reduceIte]
  · by_cases hlk : k.1 = n - 1
    · have hset : ({t : Fin n | t.1 + 1 = k.1 ∨ k.1 + 1 = t.1} : Set (Fin n)) = {⟨n - 2, by omega⟩} := by
        ext t; have ht := t.2; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, Fin.ext_iff]; omega
      rw [hset, Set.ncard_singleton]
      simp only [hlk, or_true, ↓reduceIte]
    · have hset : ({t : Fin n | t.1 + 1 = k.1 ∨ k.1 + 1 = t.1} : Set (Fin n)) =
          {⟨k.1 - 1, by omega⟩, ⟨k.1 + 1, by omega⟩} := by
        ext t; have ht := t.2; simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, Fin.ext_iff]; omega
      rw [hset, Set.ncard_pair (by intro h; have := congrArg Fin.val h; simp at this)]
      simp only [h0k, hlk, or_self, ↓reduceIte]

/-- Light cycle `i` on `Fin 3 × V` built from three spanning paths `P₀, P₁, P₂` and portals `u₀, u₁, u₂`. -/
private def threeRowLightCycle {V : Type*} (P₀ P₁ P₂ : SimpleGraph V) (u₀ u₁ u₂ : V) :
    SimpleGraph (Fin 3 × V) where
  Adj a b :=
    (a.1 = b.1 ∧
      ((a.1.1 = 0 ∧ P₀.Adj a.2 b.2) ∨
       (a.1.1 = 1 ∧ P₁.Adj a.2 b.2) ∨
       (a.1.1 = 2 ∧ P₂.Adj a.2 b.2))) ∨
    (a.2 = b.2 ∧
      (((a.1.1 = 2 ∧ b.1.1 = 0) ∨ (a.1.1 = 0 ∧ b.1.1 = 2)) ∧ a.2 = u₀ ∨
       ((a.1.1 = 0 ∧ b.1.1 = 1) ∨ (a.1.1 = 1 ∧ b.1.1 = 0)) ∧ a.2 = u₁ ∨
       ((a.1.1 = 1 ∧ b.1.1 = 2) ∨ (a.1.1 = 2 ∧ b.1.1 = 1)) ∧ a.2 = u₂))
  symm := ⟨fun a b h => by
    rcases h with ⟨hr, hH⟩ | ⟨hv, hV⟩
    · left; refine ⟨hr.symm, ?_⟩
      rw [← hr]; rcases hH with ⟨h0, hp⟩ | ⟨h1, hp⟩ | ⟨h2, hp⟩
      · exact Or.inl ⟨h0, hp.symm⟩
      · exact Or.inr (Or.inl ⟨h1, hp.symm⟩)
      · exact Or.inr (Or.inr ⟨h2, hp.symm⟩)
    · right; refine ⟨hv.symm, ?_⟩
      rw [← hv]; tauto⟩
  loopless := ⟨fun a h => by
    rcases h with ⟨_, ⟨_, hp⟩ | ⟨_, hp⟩ | ⟨_, hp⟩⟩ | ⟨_, hV⟩
    · exact P₀.loopless.irrefl a.2 hp
    · exact P₁.loopless.irrefl a.2 hp
    · exact P₂.loopless.irrefl a.2 hp
    · omega⟩

private lemma threeRowLightCycle_isHamilton {V : Type*} [Fintype V] [DecidableEq V]
    {P₀ P₁ P₂ : SimpleGraph V} {u₀ u₁ u₂ : V}
    (hP₀ : IsSpanningPathBetween P₀ u₀ u₁)
    (hP₁ : IsSpanningPathBetween P₁ u₁ u₂)
    (hP₂ : IsSpanningPathBetween P₂ u₂ u₀) :
    IsHamiltonCycleGraph (threeRowLightCycle P₀ P₁ P₂ u₀ u₁ u₂) := by
  let C := threeRowLightCycle P₀ P₁ P₂ u₀ u₁ u₂
  obtain ⟨ep0, hn0, h0_start, h0_end, h0_adj⟩ := hP₀
  obtain ⟨ep1, _, h1_start, h1_end, h1_adj⟩ := hP₁
  obtain ⟨ep2, _, h2_start, h2_end, h2_adj⟩ := hP₂
  have hcard3V : 3 ≤ Fintype.card (Fin 3 × V) := by
    simp only [Fintype.card_prod, Fintype.card_fin]; omega
  have hdeg2 : ∀ a : Fin 3 × V, (C.neighborSet a).ncard = 2 := by
    rintro ⟨r, w⟩
    have hr_lt := r.2
    have hsplit : ∀ (P : SimpleGraph V) (u v : V) (rPrev rNext : Fin 3),
        rPrev ≠ r → rNext ≠ r → IsSpanningPathBetween P u v →
        (∀ x : Fin 3 × V, C.Adj (r, w) x ↔
          (x.1 = r ∧ P.Adj w x.2) ∨ (x = (rPrev, w) ∧ w = u) ∨ (x = (rNext, w) ∧ w = v)) →
        (C.neighborSet (r, w)).ncard = 2 := by
      intro P u v rPrev rNext hpr hnr hP hiff
      let horiz : Set (Fin 3 × V) := (fun z => (r, z)) '' P.neighborSet w
      let vert : Set (Fin 3 × V) :=
        {x : Fin 3 × V | (x = (rPrev, w) ∧ w = u) ∨ (x = (rNext, w) ∧ w = v)}
      have hunion : C.neighborSet (r, w) = horiz ∪ vert := by
        ext ⟨r', z⟩
        simp only [SimpleGraph.mem_neighborSet, hiff, Set.mem_union, horiz, vert,
          Set.mem_image, Set.mem_ofPred_eq, Prod.mk.injEq]
        constructor
        · rintro (⟨rfl, hPz⟩ | h1 | h2)
          · exact Or.inl ⟨z, hPz, rfl, rfl⟩
          · exact Or.inr (Or.inl h1)
          · exact Or.inr (Or.inr h2)
        · rintro (⟨z', hz', rfl, rfl⟩ | h1 | h2)
          · exact Or.inl ⟨rfl, hz'⟩
          · exact Or.inr (Or.inl h1)
          · exact Or.inr (Or.inr h2)
      have hdisj : Disjoint horiz vert := by
        rw [Set.disjoint_left]
        rintro _ ⟨_, _, rfl⟩ (⟨h, _⟩ | ⟨h, _⟩)
        · exact hpr (Prod.mk.inj h).1.symm
        · exact hnr (Prod.mk.inj h).1.symm
      have hH_nc : horiz.ncard = if w = u ∨ w = v then 1 else 2 := by
        rw [Set.ncard_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2)]
        exact spanningPath_deg hP w
      have hu_ne_v : u ≠ v := by
        obtain ⟨ep, hn2, h0, hl, _⟩ := hP
        intro heq; rw [← h0, ← hl] at heq
        have := congrArg Fin.val (ep.injective heq); simp at this; omega
      have hV_nc : vert.ncard = if w = u ∨ w = v then 1 else 0 := by
        by_cases hwu : w = u
        · subst hwu
          simp only [true_or, ↓reduceIte]
          have hset : vert = {(rPrev, w)} := by
            ext x; simp [vert, hu_ne_v]
          rw [hset, Set.ncard_singleton]
        · by_cases hwv : w = v
          · subst hwv
            simp only [or_true, ↓reduceIte]
            have hset : vert = {(rNext, w)} := by
              ext x; simp [vert, hwu]
            rw [hset, Set.ncard_singleton]
          · simp only [hwu, hwv, or_self, ↓reduceIte]
            have hset : vert = ∅ := by ext x; simp [vert, hwu, hwv]
            rw [hset, Set.ncard_empty]
      rw [hunion, Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _), hH_nc, hV_nc]
      split_ifs <;> omega
    by_cases hr0 : r.1 = 0
    · apply hsplit P₀ u₀ u₁ ⟨2, by omega⟩ ⟨1, by omega⟩
        (by intro h; have := congrArg Fin.val h; simp at this; omega)
        (by intro h; have := congrArg Fin.val h; simp at this; omega)
        ⟨ep0, hn0, h0_start, h0_end, h0_adj⟩
      rintro ⟨r', z⟩; have hr'_lt := r'.2
      simp only [C, threeRowLightCycle, Prod.mk.injEq, Fin.ext_iff]
      constructor
      · rintro (⟨hrr, hH⟩ | ⟨hwz, hV⟩)
        · left; refine ⟨hrr.symm, ?_⟩
          rcases hH with ⟨_, h⟩ | ⟨h1, _⟩ | ⟨h2, _⟩
          · exact h
          · omega
          · omega
        · rcases hV with ⟨hc, hu⟩ | ⟨hc, hv⟩ | ⟨hc, _⟩
          · exact Or.inr (Or.inl ⟨⟨by omega, hwz.symm⟩, hu⟩)
          · exact Or.inr (Or.inr ⟨⟨by omega, hwz.symm⟩, hv⟩)
          · omega
      · rintro (⟨hrr, hP⟩ | ⟨⟨hr2, hwz⟩, hu⟩ | ⟨⟨hr1, hwz⟩, hv⟩)
        · exact Or.inl ⟨hrr.symm, Or.inl ⟨hr0, hP⟩⟩
        · exact Or.inr ⟨hwz.symm, Or.inl ⟨Or.inr ⟨hr0, hr2⟩, hu⟩⟩
        · exact Or.inr ⟨hwz.symm, Or.inr (Or.inl ⟨Or.inl ⟨hr0, hr1⟩, hv⟩)⟩
    · by_cases hr1 : r.1 = 1
      · apply hsplit P₁ u₁ u₂ ⟨0, by omega⟩ ⟨2, by omega⟩
          (by intro h; have := congrArg Fin.val h; simp at this; omega)
          (by intro h; have := congrArg Fin.val h; simp at this; omega)
          ⟨ep1, hn0, h1_start, h1_end, h1_adj⟩
        rintro ⟨r', z⟩; have hr'_lt := r'.2
        simp only [C, threeRowLightCycle, Prod.mk.injEq, Fin.ext_iff]
        constructor
        · rintro (⟨hrr, hH⟩ | ⟨hwz, hV⟩)
          · left; refine ⟨hrr.symm, ?_⟩
            rcases hH with ⟨h0, _⟩ | ⟨_, h⟩ | ⟨h2, _⟩
            · omega
            · exact h
            · omega
          · rcases hV with ⟨hc, _⟩ | ⟨hc, hu⟩ | ⟨hc, hv⟩
            · omega
            · exact Or.inr (Or.inl ⟨⟨by omega, hwz.symm⟩, hu⟩)
            · exact Or.inr (Or.inr ⟨⟨by omega, hwz.symm⟩, hv⟩)
        · rintro (⟨hrr, hP⟩ | ⟨⟨hr0', hwz⟩, hu⟩ | ⟨⟨hr2, hwz⟩, hv⟩)
          · exact Or.inl ⟨hrr.symm, Or.inr (Or.inl ⟨hr1, hP⟩)⟩
          · exact Or.inr ⟨hwz.symm, Or.inr (Or.inl ⟨Or.inr ⟨hr1, hr0'⟩, hu⟩)⟩
          · exact Or.inr ⟨hwz.symm, Or.inr (Or.inr ⟨Or.inl ⟨hr1, hr2⟩, hv⟩)⟩
      · have hr2 : r.1 = 2 := by omega
        apply hsplit P₂ u₂ u₀ ⟨1, by omega⟩ ⟨0, by omega⟩
          (by intro h; have := congrArg Fin.val h; simp at this; omega)
          (by intro h; have := congrArg Fin.val h; simp at this; omega)
          ⟨ep2, hn0, h2_start, h2_end, h2_adj⟩
        rintro ⟨r', z⟩; have hr'_lt := r'.2
        simp only [C, threeRowLightCycle, Prod.mk.injEq, Fin.ext_iff]
        constructor
        · rintro (⟨hrr, hH⟩ | ⟨hwz, hV⟩)
          · left; refine ⟨hrr.symm, ?_⟩
            rcases hH with ⟨h0, _⟩ | ⟨h1, _⟩ | ⟨_, h⟩
            · omega
            · omega
            · exact h
          · rcases hV with ⟨hc, hv⟩ | ⟨hc, _⟩ | ⟨hc, hu⟩
            · exact Or.inr (Or.inr ⟨⟨by omega, hwz.symm⟩, hv⟩)
            · omega
            · exact Or.inr (Or.inl ⟨⟨by omega, hwz.symm⟩, hu⟩)
        · rintro (⟨hrr, hP⟩ | ⟨⟨hr1', hwz⟩, hu⟩ | ⟨⟨hr0', hwz⟩, hv⟩)
          · exact Or.inl ⟨hrr.symm, Or.inr (Or.inr ⟨hr2, hP⟩)⟩
          · exact Or.inr ⟨hwz.symm, Or.inr (Or.inr ⟨Or.inr ⟨hr2, hr1'⟩, hu⟩)⟩
          · exact Or.inr ⟨hwz.symm, Or.inl ⟨Or.inl ⟨hr2, hr0'⟩, hv⟩⟩
  let L0 : List (Fin 3 × V) := (List.finRange (Fintype.card V)).map fun t => (⟨0, by omega⟩, ep0 t)
  let L1 : List (Fin 3 × V) := (List.finRange (Fintype.card V)).map fun t => (⟨1, by omega⟩, ep1 t)
  let L2 : List (Fin 3 × V) := (List.finRange (Fintype.card V)).map fun t => (⟨2, by omega⟩, ep2 t)
  let L : List (Fin 3 × V) := L0 ++ L1 ++ L2
  have hL0_ne : L0 ≠ [] := by intro h; have := congrArg List.length h; simp [L0] at this; omega
  have hL1_ne : L1 ≠ [] := by intro h; have := congrArg List.length h; simp [L1] at this; omega
  have hL2_ne : L2 ≠ [] := by intro h; have := congrArg List.length h; simp [L2] at this; omega
  have hL_ne : L ≠ [] := List.append_ne_nil_of_right_ne_nil _ hL2_ne
  have hL_len : L.length = Fintype.card (Fin 3 × V) := by
    simp [L, L0, L1, L2, Fintype.card_prod, Fintype.card_fin]; omega
  have hL_mem : ∀ p : Fin 3 × V, p ∈ L := by
    rintro ⟨r, w⟩; have hr := r.2
    by_cases h0 : r.1 = 0
    · have hr' : r = ⟨0, by omega⟩ := Fin.ext h0; rw [hr']
      exact List.mem_append_left _ (List.mem_append_left _
        (List.mem_map.mpr ⟨ep0.symm w, List.mem_finRange _, by simp⟩))
    · by_cases h1 : r.1 = 1
      · have hr' : r = ⟨1, by omega⟩ := Fin.ext h1; rw [hr']
        exact List.mem_append_left _ (List.mem_append_right _
          (List.mem_map.mpr ⟨ep1.symm w, List.mem_finRange _, by simp⟩))
      · have hr' : r = ⟨2, by omega⟩ := Fin.ext (by change r.1 = 2; omega); rw [hr']
        exact List.mem_append_right _
          (List.mem_map.mpr ⟨ep2.symm w, List.mem_finRange _, by simp⟩)
  have hstep0 : StepAdj3 C.Adj L0 := by
    intro k hk
    have hk' : k + 1 < Fintype.card V := by simpa [L0] using hk
    have h1 : L0[k]'(by omega) = (⟨0, by omega⟩, ep0 ⟨k, by omega⟩) := by simp [L0]
    have h2 : L0[k + 1]'hk = (⟨0, by omega⟩, ep0 ⟨k + 1, hk'⟩) := by simp [L0]
    rw [h1, h2]
    exact Or.inl ⟨rfl, Or.inl ⟨rfl, (h0_adj ⟨k, by omega⟩ ⟨k + 1, hk'⟩).mpr (Or.inl rfl)⟩⟩
  have hstep1 : StepAdj3 C.Adj L1 := by
    intro k hk
    have hk' : k + 1 < Fintype.card V := by simpa [L1] using hk
    have h1 : L1[k]'(by omega) = (⟨1, by omega⟩, ep1 ⟨k, by omega⟩) := by simp [L1]
    have h2 : L1[k + 1]'hk = (⟨1, by omega⟩, ep1 ⟨k + 1, hk'⟩) := by simp [L1]
    rw [h1, h2]
    exact Or.inl ⟨rfl, Or.inr (Or.inl ⟨rfl, (h1_adj ⟨k, by omega⟩ ⟨k + 1, hk'⟩).mpr (Or.inl rfl)⟩)⟩
  have hstep2 : StepAdj3 C.Adj L2 := by
    intro k hk
    have hk' : k + 1 < Fintype.card V := by simpa [L2] using hk
    have h1 : L2[k]'(by omega) = (⟨2, by omega⟩, ep2 ⟨k, by omega⟩) := by simp [L2]
    have h2 : L2[k + 1]'hk = (⟨2, by omega⟩, ep2 ⟨k + 1, hk'⟩) := by simp [L2]
    rw [h1, h2]
    exact Or.inl ⟨rfl, Or.inr (Or.inr ⟨rfl, (h2_adj ⟨k, by omega⟩ ⟨k + 1, hk'⟩).mpr (Or.inl rfl)⟩)⟩
  have hhead0 : L0.head hL0_ne = (⟨0, by omega⟩, u₀) := by rw [List.head_eq_getElem]; simp [L0, h0_start]
  have hlast0 : L0.getLast hL0_ne = (⟨0, by omega⟩, u₁) := by rw [List.getLast_eq_getElem]; simp [L0, h0_end]
  have hhead1 : L1.head hL1_ne = (⟨1, by omega⟩, u₁) := by rw [List.head_eq_getElem]; simp [L1, h1_start]
  have hlast1 : L1.getLast hL1_ne = (⟨1, by omega⟩, u₂) := by rw [List.getLast_eq_getElem]; simp [L1, h1_end]
  have hhead2 : L2.head hL2_ne = (⟨2, by omega⟩, u₂) := by rw [List.head_eq_getElem]; simp [L2, h2_start]
  have hlast2 : L2.getLast hL2_ne = (⟨2, by omega⟩, u₀) := by rw [List.getLast_eq_getElem]; simp [L2, h2_end]
  have hL_step : StepAdj3 C.Adj L := by
    apply stepAdj3_append
    · apply stepAdj3_append hstep0 hstep1
      intro _ _
      rw [hlast0, hhead1]
      exact Or.inr ⟨rfl, Or.inr (Or.inl ⟨Or.inl ⟨rfl, rfl⟩, rfl⟩)⟩
    · exact hstep2
    · intro _ _
      rw [List.getLast_append_of_ne_nil _ hL1_ne, hlast1, hhead2]
      exact Or.inr ⟨rfl, Or.inr (Or.inr ⟨Or.inl ⟨rfl, rfl⟩, rfl⟩)⟩
  have hL_wrap : C.Adj (L.getLast hL_ne) (L.head hL_ne) := by
    have hne01 : L0 ++ L1 ≠ [] := List.append_ne_nil_of_left_ne_nil hL0_ne _
    rw [show L.getLast hL_ne = L2.getLast hL2_ne from List.getLast_append_of_ne_nil _ hL2_ne,
        show L.head hL_ne = (L0 ++ L1).head hne01 from List.head_append_of_ne_nil hne01,
        List.head_append_of_ne_nil hL0_ne, hlast2, hhead0]
    exact Or.inr ⟨rfl, Or.inl ⟨Or.inl ⟨rfl, rfl⟩, rfl⟩⟩
  exact isHamiltonCycleGraph_of_list_deg2 L hcard3V hdeg2
    (nodup_of_length_eq_card L hL_mem hL_len) hL_mem
    (stepAdj3_cyclic hL_ne hL_step hL_wrap)

/-- Dark cycle on `Fin 3 × V` built from `D₀, D₁, D` transported along `φ : ThreeRowLabel s d ≃ V`. -/
private def threeRowDarkCycle {V : Type*} {s d : ℕ} (hd : 1 ≤ d) (hds : d ≤ s)
    (φ : ThreeRowLabel s d ≃ V) : SimpleGraph (Fin 3 × V) where
  Adj a b :=
    (a.1 = b.1 ∧
      ((a.1.1 = 0 ∧ (transportGraph φ (D0Lbl s d)).Adj a.2 b.2) ∨
       (a.1.1 = 1 ∧ (transportGraph φ (D1Lbl hd hds)).Adj a.2 b.2) ∨
       (a.1.1 = 2 ∧ (transportGraph φ (DLbl hd hds)).Adj a.2 b.2))) ∨
    (a.2 = b.2 ∧
      (((a.1.1 = 2 ∧ b.1.1 = 0) ∨ (a.1.1 = 0 ∧ b.1.1 = 2)) ∧ (∀ i : Fin s, a.2 ≠ φ (lblH i)) ∨
       ((a.1.1 = 0 ∧ b.1.1 = 1) ∨ (a.1.1 = 1 ∧ b.1.1 = 0)) ∧ (∀ i : Fin s, a.2 ≠ φ (lblL i)) ∨
       ((a.1.1 = 1 ∧ b.1.1 = 2) ∨ (a.1.1 = 2 ∧ b.1.1 = 1)) ∧ (∀ i : Fin s, a.2 ≠ φ (sigmaLbl hd hds i))))
  symm := ⟨fun a b h => by
    rcases h with ⟨hr, hH⟩ | ⟨hv, hV⟩
    · left; refine ⟨hr.symm, ?_⟩
      rw [← hr]; rcases hH with ⟨h0, hp⟩ | ⟨h1, hp⟩ | ⟨h2, hp⟩
      · exact Or.inl ⟨h0, hp.symm⟩
      · exact Or.inr (Or.inl ⟨h1, hp.symm⟩)
      · exact Or.inr (Or.inr ⟨h2, hp.symm⟩)
    · right; refine ⟨hv.symm, ?_⟩
      rw [← hv]; tauto⟩
  loopless := ⟨fun a h => by
    rcases h with ⟨_, ⟨_, hp⟩ | ⟨_, hp⟩ | ⟨_, hp⟩⟩ | ⟨_, hV⟩
    · exact (transportGraph φ (D0Lbl s d)).loopless.irrefl a.2 hp
    · exact (transportGraph φ (D1Lbl hd hds)).loopless.irrefl a.2 hp
    · exact (transportGraph φ (DLbl hd hds)).loopless.irrefl a.2 hp
    · omega⟩

private lemma transport_D0_adj_iff {V : Type*} {s d : ℕ} (φ : ThreeRowLabel s d ≃ V) (u v : V) :
    (transportGraph φ (D0Lbl s d)).Adj u v ↔
      ∃ i : Fin s, (u = φ (lblH i) ∧ v = φ (lblL i)) ∨ (u = φ (lblL i) ∧ v = φ (lblH i)) := by
  simp only [transportGraph, D0Lbl, harvestedGraph]
  constructor
  · rintro ⟨_, ⟨huS, hv⟩ | ⟨hvS, hu⟩⟩
    · rcases Finset.mem_image.mp huS with ⟨i, _, hi⟩
      refine ⟨i, Or.inl ⟨((congrArg φ hi).trans (φ.apply_symm_apply u)).symm, ?_⟩⟩
      have hv' : φ.symm v = lblL i := by rw [hv, ← hi]; rfl
      exact (φ.apply_symm_apply v).symm.trans (congrArg φ hv')
    · rcases Finset.mem_image.mp hvS with ⟨i, _, hi⟩
      refine ⟨i, Or.inr ⟨?_, ((congrArg φ hi).trans (φ.apply_symm_apply v)).symm⟩⟩
      have hu' : φ.symm u = lblL i := by rw [hu, ← hi]; rfl
      exact (φ.apply_symm_apply u).symm.trans (congrArg φ hu')
  · rintro ⟨i, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact ⟨by simp [lblH, lblL], Or.inl ⟨by simp [S0Lbl], by simp [F0Lbl, lblH, lblL]⟩⟩
    · exact ⟨by simp [lblH, lblL], Or.inr ⟨by simp [S0Lbl], by simp [F0Lbl, lblH, lblL]⟩⟩

private lemma transport_D1_adj_iff {V : Type*} {s d : ℕ} (hd : 1 ≤ d) (hds : d ≤ s)
    (φ : ThreeRowLabel s d ≃ V) (u v : V) :
    (transportGraph φ (D1Lbl hd hds)).Adj u v ↔
      ∃ i : Fin s, (u = φ (lblL i) ∧ v = φ (sigmaLbl hd hds i)) ∨
                   (u = φ (sigmaLbl hd hds i) ∧ v = φ (lblL i)) := by
  simp only [transportGraph, D1Lbl, harvestedGraph]
  constructor
  · rintro ⟨_, ⟨huS, hv⟩ | ⟨hvS, hu⟩⟩
    · rcases Finset.mem_image.mp huS with ⟨i, _, hi⟩
      refine ⟨i, Or.inl ⟨((congrArg φ hi).trans (φ.apply_symm_apply u)).symm, ?_⟩⟩
      have hv' : φ.symm v = sigmaLbl hd hds i := by rw [hv, ← hi]; rfl
      exact (φ.apply_symm_apply v).symm.trans (congrArg φ hv')
    · rcases Finset.mem_image.mp hvS with ⟨i, _, hi⟩
      refine ⟨i, Or.inr ⟨?_, ((congrArg φ hi).trans (φ.apply_symm_apply v)).symm⟩⟩
      have hu' : φ.symm u = sigmaLbl hd hds i := by rw [hu, ← hi]; rfl
      exact (φ.apply_symm_apply u).symm.trans (congrArg φ hu')
  · rintro ⟨i, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · have hne : lblL i ≠ BLbl hd hds (lblL i) :=
        ((BLbl_isPureRow hd hds).1 (lblL i) (Finset.mem_image_of_mem _ (Finset.mem_univ i))).symm
      exact ⟨by simpa [sigmaLbl] using hne, Or.inl ⟨by simp [S1Lbl], by simp [sigmaLbl]⟩⟩
    · have hne : BLbl hd hds (lblL i) ≠ lblL i :=
        (BLbl_isPureRow hd hds).1 (lblL i) (Finset.mem_image_of_mem _ (Finset.mem_univ i))
      exact ⟨by simpa [sigmaLbl] using hne, Or.inr ⟨by simp [S1Lbl], by simp [sigmaLbl]⟩⟩

private lemma transport_D_adj_iff {V : Type*} {s d : ℕ} (hd : 1 ≤ d) (hds : d ≤ s)
    (φ : ThreeRowLabel s d ≃ V) (u v : V) :
    (transportGraph φ (DLbl hd hds)).Adj u v ↔
      ∃ i : Fin s, (u = φ (lblH i) ∧ v = φ (sigmaDLbl hd hds i)) ∨
                   (u = φ (sigmaDLbl hd hds i) ∧ v = φ (lblH i)) := by
  simp only [transportGraph, DLbl, matchingGraphOf]
  constructor
  · rintro ⟨_, i, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
    · exact ⟨i, Or.inl ⟨(φ.apply_symm_apply u).symm.trans (congrArg φ h1),
        (φ.apply_symm_apply v).symm.trans (congrArg φ h2)⟩⟩
    · exact ⟨i, Or.inr ⟨(φ.apply_symm_apply u).symm.trans (congrArg φ h1),
        (φ.apply_symm_apply v).symm.trans (congrArg φ h2)⟩⟩
  · rintro ⟨i, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact ⟨by simpa using (sigmaDLbl_ne_lblH hd hds i i).symm, i, Or.inl ⟨by simp, by simp⟩⟩
    · exact ⟨by simpa using sigmaDLbl_ne_lblH hd hds i i, i, Or.inr ⟨by simp, by simp⟩⟩

private lemma lblL_ne_sigmaLbl_of_lt_d {s d : ℕ} (hd : 1 ≤ d) (hds : d ≤ s)
    (i : Fin s) (hid : i.1 < d) (k : Fin s) : lblL i ≠ sigmaLbl hd hds k := by
  intro h
  by_cases c1 : k.1 + 1 < d
  · rw [sigmaLbl_of_lt hd hds k c1] at h; cases h
  · by_cases c2 : k.1 + 1 < s
    · rw [sigmaLbl_of_mid hd hds k c1 c2] at h
      have := congrArg Fin.val (lblL_injective h); simp at this; omega
    · rw [sigmaLbl_of_last hd hds k c1 c2] at h; cases h

private lemma threeRowDarkCycle_deg2 {V : Type*} [Fintype V] [DecidableEq V]
    {s d : ℕ} (hd : 1 ≤ d) (hds : d ≤ s) (φ : ThreeRowLabel s d ≃ V)
    (a : Fin 3 × V) : ((threeRowDarkCycle hd hds φ).neighborSet a).ncard = 2 := by
  rcases a with ⟨r, w⟩
  obtain ⟨x, rfl⟩ : ∃ x, w = φ x := ⟨φ.symm w, (φ.apply_symm_apply w).symm⟩
  have hr_lt := r.2
  have hpair_card : ∀ (r' : Fin 3) (p₁ p₂ : Fin 3 × V), p₁ ≠ p₂ →
      (∀ q : Fin 3 × V, (threeRowDarkCycle hd hds φ).Adj (r', φ x) q ↔ q = p₁ ∨ q = p₂) →
      ((threeRowDarkCycle hd hds φ).neighborSet (r', φ x)).ncard = 2 := by
    intro r' p₁ p₂ hne hiff
    have hset : (threeRowDarkCycle hd hds φ).neighborSet (r', φ x) = {p₁, p₂} := by
      ext q; simp only [SimpleGraph.mem_neighborSet, hiff, Set.mem_insert_iff, Set.mem_singleton_iff]
    rw [hset, Set.ncard_pair hne]
  by_cases hr0 : r.1 = 0
  · have hr_eq : r = ⟨0, by omega⟩ := Fin.ext hr0; rw [hr_eq]
    rcases x with i | (i | j)
    · apply hpair_card _ (⟨0, by omega⟩, φ (lblL i)) (⟨1, by omega⟩, φ (lblH i))
        (by intro h; have := congrArg (fun p => p.1.1) h; simp at this)
      rintro ⟨r', z⟩; have hr'_lt := r'.2
      simp only [threeRowDarkCycle, Prod.mk.injEq, Fin.ext_iff]
      constructor
      · rintro (⟨hrr, hH⟩ | ⟨hz, hV⟩)
        · rcases hH with ⟨_, hD0⟩ | ⟨h1, _⟩ | ⟨h2, _⟩
          · rcases (transport_D0_adj_iff φ _ _).mp hD0 with ⟨k, ⟨h1, h2⟩ | ⟨h1, _⟩⟩
            · have hk := lblH_injective (φ.injective h1); subst hk; exact Or.inl ⟨hrr.symm, h2⟩
            · have := φ.injective h1; cases this
          · omega
          · omega
        · rcases hV with ⟨_, hnotH⟩ | ⟨_, _⟩ | ⟨_, _⟩
          · exact absurd rfl (hnotH i)
          · exact Or.inr ⟨by omega, hz.symm⟩
          · omega
      · rintro (⟨hr', rfl⟩ | ⟨hr', rfl⟩)
        · exact Or.inl ⟨hr'.symm, Or.inl ⟨trivial, (transport_D0_adj_iff φ _ _).mpr ⟨i, Or.inl ⟨rfl, rfl⟩⟩⟩⟩
        · exact Or.inr ⟨rfl, Or.inr (Or.inl ⟨Or.inl ⟨trivial, hr'⟩, fun k h => by have := φ.injective h; cases this⟩)⟩
    · apply hpair_card _ (⟨0, by omega⟩, φ (lblH i)) (⟨2, by omega⟩, φ (lblL i))
        (by intro h; have := congrArg (fun p => p.1.1) h; simp at this)
      rintro ⟨r', z⟩; have hr'_lt := r'.2
      simp only [threeRowDarkCycle, Prod.mk.injEq, Fin.ext_iff]
      constructor
      · rintro (⟨hrr, hH⟩ | ⟨hz, hV⟩)
        · rcases hH with ⟨_, hD0⟩ | ⟨h1, _⟩ | ⟨h2, _⟩
          · rcases (transport_D0_adj_iff φ _ _).mp hD0 with ⟨k, ⟨h1, _⟩ | ⟨h1, h2⟩⟩
            · have := φ.injective h1; cases this
            · have hk := lblL_injective (φ.injective h1); subst hk; exact Or.inl ⟨hrr.symm, h2⟩
          · omega
          · omega
        · rcases hV with ⟨_, _⟩ | ⟨_, hnotL⟩ | ⟨_, _⟩
          · exact Or.inr ⟨by omega, hz.symm⟩
          · exact absurd rfl (hnotL i)
          · omega
      · rintro (⟨hr', rfl⟩ | ⟨hr', rfl⟩)
        · exact Or.inl ⟨hr'.symm, Or.inl ⟨trivial, (transport_D0_adj_iff φ _ _).mpr ⟨i, Or.inr ⟨rfl, rfl⟩⟩⟩⟩
        · exact Or.inr ⟨rfl, Or.inl ⟨Or.inr ⟨trivial, hr'⟩, fun k h => by have := φ.injective h; cases this⟩⟩
    · apply hpair_card _ (⟨2, by omega⟩, φ (lblE j)) (⟨1, by omega⟩, φ (lblE j))
        (by intro h; have := congrArg (fun p => p.1.1) h; simp at this)
      rintro ⟨r', z⟩; have hr'_lt := r'.2
      simp only [threeRowDarkCycle, Prod.mk.injEq, Fin.ext_iff]
      constructor
      · rintro (⟨_, hH⟩ | ⟨hz, hV⟩)
        · rcases hH with ⟨_, hD0⟩ | ⟨h1, _⟩ | ⟨h2, _⟩
          · rcases (transport_D0_adj_iff φ _ _).mp hD0 with ⟨k, ⟨h1, _⟩ | ⟨h1, _⟩⟩ <;>
            · have := φ.injective h1; cases this
          · omega
          · omega
        · rcases hV with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩
          · exact Or.inl ⟨by omega, hz.symm⟩
          · exact Or.inr ⟨by omega, hz.symm⟩
          · omega
      · rintro (⟨hr', rfl⟩ | ⟨hr', rfl⟩)
        · exact Or.inr ⟨rfl, Or.inl ⟨Or.inr ⟨trivial, hr'⟩, fun k h => by have := φ.injective h; cases this⟩⟩
        · exact Or.inr ⟨rfl, Or.inr (Or.inl ⟨Or.inl ⟨trivial, hr'⟩, fun k h => by have := φ.injective h; cases this⟩)⟩
  · by_cases hr1 : r.1 = 1
    · have hr_eq : r = ⟨1, by omega⟩ := Fin.ext hr1; rw [hr_eq]
      rcases x with i | (i | j)
      · apply hpair_card _ (⟨0, by omega⟩, φ (lblH i)) (⟨2, by omega⟩, φ (lblH i))
          (by intro h; have := congrArg (fun p => p.1.1) h; simp at this)
        rintro ⟨r', z⟩; have hr'_lt := r'.2
        simp only [threeRowDarkCycle, Prod.mk.injEq, Fin.ext_iff]
        constructor
        · rintro (⟨_, hH⟩ | ⟨hz, hV⟩)
          · rcases hH with ⟨h0, _⟩ | ⟨_, hD1⟩ | ⟨h2, _⟩
            · omega
            · rcases (transport_D1_adj_iff hd hds φ _ _).mp hD1 with ⟨k, ⟨h1, _⟩ | ⟨h1, _⟩⟩
              · have := φ.injective h1; cases this
              · exact absurd (φ.injective h1).symm (sigmaLbl_ne_lblH hd hds k i)
            · omega
          · rcases hV with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩
            · omega
            · exact Or.inl ⟨by omega, hz.symm⟩
            · exact Or.inr ⟨by omega, hz.symm⟩
        · rintro (⟨hr', rfl⟩ | ⟨hr', rfl⟩)
          · exact Or.inr ⟨rfl, Or.inr (Or.inl ⟨Or.inr ⟨trivial, hr'⟩, fun k h => by have := φ.injective h; cases this⟩)⟩
          · exact Or.inr ⟨rfl, Or.inr (Or.inr ⟨Or.inl ⟨trivial, hr'⟩, fun k h => sigmaLbl_ne_lblH hd hds k i (φ.injective h).symm⟩)⟩
      · by_cases hid : i.1 < d
        · have hnot_sig : ∀ k : Fin s, φ (lblL i) ≠ φ (sigmaLbl hd hds k) :=
            fun k h => lblL_ne_sigmaLbl_of_lt_d hd hds i hid k (φ.injective h)
          apply hpair_card _ (⟨1, by omega⟩, φ (sigmaLbl hd hds i)) (⟨2, by omega⟩, φ (lblL i))
            (by intro h; have := congrArg (fun p => p.1.1) h; simp at this)
          rintro ⟨r', z⟩; have hr'_lt := r'.2
          simp only [threeRowDarkCycle, Prod.mk.injEq, Fin.ext_iff]
          constructor
          · rintro (⟨hrr, hH⟩ | ⟨hz, hV⟩)
            · rcases hH with ⟨h0, _⟩ | ⟨_, hD1⟩ | ⟨h2, _⟩
              · omega
              · rcases (transport_D1_adj_iff hd hds φ _ _).mp hD1 with ⟨k, ⟨h1, h2⟩ | ⟨h1, _⟩⟩
                · have hk := lblL_injective (φ.injective h1); subst hk; exact Or.inl ⟨hrr.symm, h2⟩
                · exact absurd h1 (hnot_sig k)
              · omega
            · rcases hV with ⟨_, _⟩ | ⟨_, hnotL⟩ | ⟨_, _⟩
              · omega
              · exact absurd rfl (hnotL i)
              · exact Or.inr ⟨by omega, hz.symm⟩
          · rintro (⟨hr', rfl⟩ | ⟨hr', rfl⟩)
            · exact Or.inl ⟨hr'.symm, Or.inr (Or.inl ⟨trivial, (transport_D1_adj_iff hd hds φ _ _).mpr ⟨i, Or.inl ⟨rfl, rfl⟩⟩⟩)⟩
            · exact Or.inr ⟨rfl, Or.inr (Or.inr ⟨Or.inl ⟨trivial, hr'⟩, hnot_sig⟩)⟩
        · have hi_lt := i.2
          let iprev : Fin s := ⟨i.1 - 1, by omega⟩
          have hsig_prev : sigmaLbl hd hds iprev = lblL i := by
            rw [sigmaLbl_of_mid hd hds iprev (by change ¬ (i.1 - 1 + 1 < d); omega) (by change i.1 - 1 + 1 < s; omega)]
            exact congrArg lblL (Fin.ext (by change i.1 - 1 + 1 = i.1; omega))
          have hne_nbr : φ (sigmaLbl hd hds i) ≠ φ (lblL iprev) := by
            intro h; have hk := φ.injective h
            by_cases c2 : i.1 + 1 < s
            · rw [sigmaLbl_of_mid hd hds i (by omega) c2] at hk
              have := congrArg Fin.val (lblL_injective hk); simp [iprev] at this; omega
            · rw [sigmaLbl_of_last hd hds i (by omega) c2] at hk; cases hk
          apply hpair_card _ (⟨1, by omega⟩, φ (sigmaLbl hd hds i)) (⟨1, by omega⟩, φ (lblL iprev))
            (by intro h; exact hne_nbr (Prod.mk.inj h).2)
          rintro ⟨r', z⟩; have hr'_lt := r'.2
          simp only [threeRowDarkCycle, Prod.mk.injEq, Fin.ext_iff]
          constructor
          · rintro (⟨hrr, hH⟩ | ⟨_, hV⟩)
            · rcases hH with ⟨h0, _⟩ | ⟨_, hD1⟩ | ⟨h2, _⟩
              · omega
              · rcases (transport_D1_adj_iff hd hds φ _ _).mp hD1 with ⟨k, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
                · have hk := lblL_injective (φ.injective h1); subst hk; exact Or.inl ⟨hrr.symm, h2⟩
                · have hk : k = iprev := sigmaLbl_injective hd hds ((φ.injective h1).symm.trans hsig_prev.symm)
                  subst hk; exact Or.inr ⟨hrr.symm, h2⟩
              · omega
            · rcases hV with ⟨_, _⟩ | ⟨_, hnotL⟩ | ⟨_, hnotS⟩
              · omega
              · exact absurd rfl (hnotL i)
              · exact absurd (congrArg φ hsig_prev.symm) (hnotS iprev)
          · rintro (⟨hr', rfl⟩ | ⟨hr', rfl⟩)
            · exact Or.inl ⟨hr'.symm, Or.inr (Or.inl ⟨trivial, (transport_D1_adj_iff hd hds φ _ _).mpr ⟨i, Or.inl ⟨rfl, rfl⟩⟩⟩)⟩
            · exact Or.inl ⟨hr'.symm, Or.inr (Or.inl ⟨trivial, (transport_D1_adj_iff hd hds φ _ _).mpr ⟨iprev, Or.inr ⟨congrArg φ hsig_prev.symm, rfl⟩⟩⟩)⟩
      · have hsig_j := sigmaLbl_lastIdx hd hds j
        apply hpair_card _ (⟨0, by omega⟩, φ (lblE j)) (⟨1, by omega⟩, φ (lblL (lastIdx hds j)))
          (by intro h; have := congrArg (fun p => p.1.1) h; simp at this)
        rintro ⟨r', z⟩; have hr'_lt := r'.2
        simp only [threeRowDarkCycle, Prod.mk.injEq, Fin.ext_iff]
        constructor
        · rintro (⟨hrr, hH⟩ | ⟨hz, hV⟩)
          · rcases hH with ⟨h0, _⟩ | ⟨_, hD1⟩ | ⟨h2, _⟩
            · omega
            · rcases (transport_D1_adj_iff hd hds φ _ _).mp hD1 with ⟨k, ⟨h1, _⟩ | ⟨h1, h2⟩⟩
              · have := φ.injective h1; cases this
              · have hk : k = lastIdx hds j :=
                  sigmaLbl_injective hd hds ((φ.injective h1).symm.trans hsig_j.symm)
                subst hk; exact Or.inr ⟨hrr.symm, h2⟩
            · omega
          · rcases hV with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, hnotS⟩
            · omega
            · exact Or.inl ⟨by omega, hz.symm⟩
            · exact absurd (congrArg φ hsig_j.symm) (hnotS (lastIdx hds j))
        · rintro (⟨hr', rfl⟩ | ⟨hr', rfl⟩)
          · exact Or.inr ⟨rfl, Or.inr (Or.inl ⟨Or.inr ⟨trivial, hr'⟩, fun k h => by have := φ.injective h; cases this⟩)⟩
          · exact Or.inl ⟨hr'.symm, Or.inr (Or.inl ⟨trivial, (transport_D1_adj_iff hd hds φ _ _).mpr ⟨lastIdx hds j, Or.inr ⟨congrArg φ hsig_j.symm, rfl⟩⟩⟩)⟩
    · have hr_eq : r = ⟨2, by omega⟩ := Fin.ext (by change r.1 = 2; omega); rw [hr_eq]
      rcases x with i | (i | j)
      · apply hpair_card _ (⟨1, by omega⟩, φ (lblH i)) (⟨2, by omega⟩, φ (sigmaDLbl hd hds i))
          (by intro h; have := congrArg (fun p => p.1.1) h; simp at this)
        rintro ⟨r', z⟩; have hr'_lt := r'.2
        simp only [threeRowDarkCycle, Prod.mk.injEq, Fin.ext_iff]
        constructor
        · rintro (⟨hrr, hH⟩ | ⟨hz, hV⟩)
          · rcases hH with ⟨h0, _⟩ | ⟨h1, _⟩ | ⟨_, hD⟩
            · omega
            · omega
            · rcases (transport_D_adj_iff hd hds φ _ _).mp hD with ⟨k, ⟨h1, h2⟩ | ⟨h1, _⟩⟩
              · have hk := lblH_injective (φ.injective h1); subst hk; exact Or.inr ⟨hrr.symm, h2⟩
              · exact absurd (φ.injective h1).symm (sigmaDLbl_ne_lblH hd hds k i)
          · rcases hV with ⟨_, hnotH⟩ | ⟨_, _⟩ | ⟨_, _⟩
            · exact absurd rfl (hnotH i)
            · omega
            · exact Or.inl ⟨by omega, hz.symm⟩
        · rintro (⟨hr', rfl⟩ | ⟨hr', rfl⟩)
          · exact Or.inr ⟨rfl, Or.inr (Or.inr ⟨Or.inr ⟨trivial, hr'⟩, fun k h => sigmaLbl_ne_lblH hd hds k i (φ.injective h).symm⟩)⟩
          · exact Or.inl ⟨hr'.symm, Or.inr (Or.inr ⟨trivial, (transport_D_adj_iff hd hds φ _ _).mpr ⟨i, Or.inl ⟨rfl, rfl⟩⟩⟩)⟩
      · by_cases hid : i.1 < d
        · have hnot_sig : ∀ k : Fin s, φ (lblL i) ≠ φ (sigmaLbl hd hds k) :=
            fun k h => lblL_ne_sigmaLbl_of_lt_d hd hds i hid k (φ.injective h)
          have hnot_sigD : ∀ k : Fin s, φ (lblL i) ≠ φ (sigmaDLbl hd hds k) := by
            intro k h
            obtain ⟨k', hk'⟩ := (threeRow_sigma_image_eq hd hds (lblL i)).mp ⟨k, (φ.injective h).symm⟩
            exact hnot_sig k' (congrArg φ hk'.symm)
          apply hpair_card _ (⟨1, by omega⟩, φ (lblL i)) (⟨0, by omega⟩, φ (lblL i))
            (by intro h; have := congrArg (fun p => p.1.1) h; simp at this)
          rintro ⟨r', z⟩; have hr'_lt := r'.2
          simp only [threeRowDarkCycle, Prod.mk.injEq, Fin.ext_iff]
          constructor
          · rintro (⟨_, hH⟩ | ⟨hz, hV⟩)
            · rcases hH with ⟨h0, _⟩ | ⟨h1, _⟩ | ⟨_, hD⟩
              · omega
              · omega
              · rcases (transport_D_adj_iff hd hds φ _ _).mp hD with ⟨k, ⟨h1, _⟩ | ⟨h1, _⟩⟩
                · have := φ.injective h1; cases this
                · exact absurd h1 (hnot_sigD k)
            · rcases hV with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩
              · exact Or.inr ⟨by omega, hz.symm⟩
              · omega
              · exact Or.inl ⟨by omega, hz.symm⟩
          · rintro (⟨hr', rfl⟩ | ⟨hr', rfl⟩)
            · exact Or.inr ⟨rfl, Or.inr (Or.inr ⟨Or.inr ⟨trivial, hr'⟩, hnot_sig⟩)⟩
            · exact Or.inr ⟨rfl, Or.inl ⟨Or.inl ⟨trivial, hr'⟩, fun k h => by have := φ.injective h; cases this⟩⟩
        · have hi_lt := i.2
          let iprev : Fin s := ⟨i.1 - 1, by omega⟩
          have hsig_prev : sigmaLbl hd hds iprev = lblL i := by
            rw [sigmaLbl_of_mid hd hds iprev (by change ¬ (i.1 - 1 + 1 < d); omega) (by change i.1 - 1 + 1 < s; omega)]
            exact congrArg lblL (Fin.ext (by change i.1 - 1 + 1 = i.1; omega))
          have hsigD_prev : sigmaDLbl hd hds iprev = lblL i := by
            unfold sigmaDLbl iprev
            have c1 : ¬ (i.1 - 1 + 1 < d) := by omega
            have c2 : i.1 - 1 + 1 < s := by omega
            simp only [c1, c2, ↓reduceDIte]
            exact congrArg lblL (Fin.ext (by change i.1 - 1 + 1 = i.1; omega))
          apply hpair_card _ (⟨2, by omega⟩, φ (lblH iprev)) (⟨0, by omega⟩, φ (lblL i))
            (by intro h; have := congrArg (fun p => p.1.1) h; simp at this)
          rintro ⟨r', z⟩; have hr'_lt := r'.2
          simp only [threeRowDarkCycle, Prod.mk.injEq, Fin.ext_iff]
          constructor
          · rintro (⟨hrr, hH⟩ | ⟨hz, hV⟩)
            · rcases hH with ⟨h0, _⟩ | ⟨h1, _⟩ | ⟨_, hD⟩
              · omega
              · omega
              · rcases (transport_D_adj_iff hd hds φ _ _).mp hD with ⟨k, ⟨h1, _⟩ | ⟨h1, h2⟩⟩
                · have := φ.injective h1; cases this
                · have hk : k = iprev := sigmaDLbl_injective hd hds ((φ.injective h1).symm.trans hsigD_prev.symm)
                  subst hk; exact Or.inl ⟨hrr.symm, h2⟩
            · rcases hV with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, hnotS⟩
              · exact Or.inr ⟨by omega, hz.symm⟩
              · omega
              · exact absurd (congrArg φ hsig_prev.symm) (hnotS iprev)
          · rintro (⟨hr', rfl⟩ | ⟨hr', rfl⟩)
            · exact Or.inl ⟨hr'.symm, Or.inr (Or.inr ⟨trivial, (transport_D_adj_iff hd hds φ _ _).mpr ⟨iprev, Or.inr ⟨congrArg φ hsigD_prev.symm, rfl⟩⟩⟩)⟩
            · exact Or.inr ⟨rfl, Or.inl ⟨Or.inl ⟨trivial, hr'⟩, fun k h => by have := φ.injective h; cases this⟩⟩
      · obtain ⟨j₀, hj₀⟩ := (shiftE_bijective hd).2 j
        have hsigD_j0 : sigmaDLbl hd hds (lastIdx hds j₀) = lblE j :=
          (sigmaDLbl_lastIdx hd hds j₀).trans (congrArg lblE hj₀)
        have hsig_j := sigmaLbl_lastIdx hd hds j
        apply hpair_card _ (⟨2, by omega⟩, φ (lblH (lastIdx hds j₀))) (⟨0, by omega⟩, φ (lblE j))
          (by intro h; have := congrArg (fun p => p.1.1) h; simp at this)
        rintro ⟨r', z⟩; have hr'_lt := r'.2
        simp only [threeRowDarkCycle, Prod.mk.injEq, Fin.ext_iff]
        constructor
        · rintro (⟨hrr, hH⟩ | ⟨hz, hV⟩)
          · rcases hH with ⟨h0, _⟩ | ⟨h1, _⟩ | ⟨_, hD⟩
            · omega
            · omega
            · rcases (transport_D_adj_iff hd hds φ _ _).mp hD with ⟨k, ⟨h1, _⟩ | ⟨h1, h2⟩⟩
              · have := φ.injective h1; cases this
              · have hk : k = lastIdx hds j₀ :=
                  sigmaDLbl_injective hd hds ((φ.injective h1).symm.trans hsigD_j0.symm)
                subst hk; exact Or.inl ⟨hrr.symm, h2⟩
          · rcases hV with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, hnotS⟩
            · exact Or.inr ⟨by omega, hz.symm⟩
            · omega
            · exact absurd (congrArg φ hsig_j.symm) (hnotS (lastIdx hds j))
        · rintro (⟨hr', rfl⟩ | ⟨hr', rfl⟩)
          · exact Or.inl ⟨hr'.symm, Or.inr (Or.inr ⟨trivial, (transport_D_adj_iff hd hds φ _ _).mpr ⟨lastIdx hds j₀, Or.inr ⟨congrArg φ hsigD_j0.symm, rfl⟩⟩⟩)⟩
          · exact Or.inr ⟨rfl, Or.inl ⟨Or.inl ⟨trivial, hr'⟩, fun k h => by have := φ.injective h; cases this⟩⟩

private lemma threeRowDarkCycle_isHamilton {V : Type*} [Fintype V] [DecidableEq V]
    {s d : ℕ} (hd : 1 ≤ d) (hds : d ≤ s) (hn : Fintype.card V = 2 * s + d)
    (φ : ThreeRowLabel s d ≃ V) :
    IsHamiltonCycleGraph (threeRowDarkCycle hd hds φ) := by
  let dark := threeRowDarkCycle hd hds φ
  have hcard3V : 3 ≤ Fintype.card (Fin 3 × V) := by
    simp only [Fintype.card_prod, Fintype.card_fin, hn]; omega
  let strandL (i : Fin s) : List (Fin 3 × V) :=
    [(⟨0, by omega⟩, φ (lblL i)),
     (⟨0, by omega⟩, φ (lblH i)),
     (⟨1, by omega⟩, φ (lblH i)),
     (⟨2, by omega⟩, φ (lblH i)),
     (⟨2, by omega⟩, φ (sigmaDLbl hd hds i))]
  let strandEshort (j : Fin (d - 1)) : List (Fin 3 × V) :=
    [(⟨0, by omega⟩, φ (lblE ⟨j.1, by omega⟩)),
     (⟨1, by omega⟩, φ (lblE ⟨j.1, by omega⟩)),
     (⟨1, by omega⟩, φ (lblL ⟨j.1, by omega⟩)),
     (⟨2, by omega⟩, φ (lblL ⟨j.1, by omega⟩))]
  let tailRow1 : List (Fin 3 × V) :=
    (List.range (s - (d - 1))).reverse.map fun t =>
      (⟨1, by omega⟩, φ (lblL ⟨min (s - 1) (d - 1 + t), by omega⟩))
  let strandElast : List (Fin 3 × V) :=
    [(⟨0, by omega⟩, φ (lblE ⟨d - 1, by omega⟩)),
     (⟨1, by omega⟩, φ (lblE ⟨d - 1, by omega⟩))] ++
    tailRow1 ++
    [(⟨2, by omega⟩, φ (lblL ⟨d - 1, by omega⟩))]
  let prefList : List (Fin 3 × V) :=
    (List.finRange (d - 1)).flatMap fun j => strandEshort j ++ strandL ⟨j.1, by omega⟩
  let sufList : List (Fin 3 × V) :=
    (List.range (s - (d - 1))).flatMap fun t => strandL ⟨min (s - 1) (d - 1 + t), by omega⟩
  let darkList : List (Fin 3 × V) := prefList ++ strandElast ++ sufList
  have hadj_20 : ∀ x : ThreeRowLabel s d, (∀ k : Fin s, x ≠ lblH k) →
      dark.Adj (⟨2, by omega⟩, φ x) (⟨0, by omega⟩, φ x) := fun x hx =>
    Or.inr ⟨rfl, Or.inl ⟨Or.inl ⟨rfl, rfl⟩, fun k h => hx k (φ.injective h)⟩⟩
  have hadj_01 : ∀ x : ThreeRowLabel s d, (∀ k : Fin s, x ≠ lblL k) →
      dark.Adj (⟨0, by omega⟩, φ x) (⟨1, by omega⟩, φ x) := fun x hx =>
    Or.inr ⟨rfl, Or.inr (Or.inl ⟨Or.inl ⟨rfl, rfl⟩, fun k h => hx k (φ.injective h)⟩)⟩
  have hadj_12 : ∀ x : ThreeRowLabel s d, (∀ k : Fin s, x ≠ sigmaLbl hd hds k) →
      dark.Adj (⟨1, by omega⟩, φ x) (⟨2, by omega⟩, φ x) := fun x hx =>
    Or.inr ⟨rfl, Or.inr (Or.inr ⟨Or.inl ⟨rfl, rfl⟩, fun k h => hx k (φ.injective h)⟩)⟩
  have hD_edge : ∀ i : Fin s, (transportGraph φ (DLbl hd hds)).Adj (φ (lblH i)) (φ (sigmaDLbl hd hds i)) :=
    fun i => (transport_D_adj_iff hd hds φ _ _).mpr ⟨i, Or.inl ⟨rfl, rfl⟩⟩
  have hlen_pref : prefList.length = 9 * (d - 1) := by
    have h1 : ∀ j : Fin (d - 1), (strandEshort j ++ strandL ⟨j.1, by omega⟩).length = 9 := fun _ => rfl
    simp [prefList, List.length_flatMap, h1, Nat.mul_comm]
  have hlen_tail : tailRow1.length = s - (d - 1) := by simp [tailRow1]
  have hlen_elast : strandElast.length = s - (d - 1) + 3 := by
    simp [strandElast, hlen_tail]
  have hlen_suf : sufList.length = 5 * (s - (d - 1)) := by
    have h1 : ∀ t : ℕ, (strandL ⟨min (s - 1) (d - 1 + t), by omega⟩).length = 5 := fun _ => rfl
    simp [sufList, List.length_flatMap, h1, Nat.mul_comm]
  have hdark_len : darkList.length = Fintype.card (Fin 3 × V) := by
    simp only [darkList, List.length_append, hlen_pref, hlen_elast, hlen_suf,
      Fintype.card_prod, Fintype.card_fin, hn]
    omega
  have hmem_strandL : ∀ i : Fin s, ∀ p ∈ strandL i, p ∈ darkList := by
    intro i p hp; have hi := i.2
    by_cases hid : i.1 < d - 1
    · apply List.mem_append_left; apply List.mem_append_left
      exact List.mem_flatMap.mpr ⟨⟨i.1, hid⟩, List.mem_finRange _, List.mem_append_right _ hp⟩
    · apply List.mem_append_right
      refine List.mem_flatMap.mpr ⟨i.1 - (d - 1), List.mem_range.mpr (by omega), ?_⟩
      have heq : (⟨min (s - 1) (d - 1 + (i.1 - (d - 1))), by omega⟩ : Fin s) = i :=
        Fin.ext (by simp; omega)
      rwa [heq]
  have hdark_mem : ∀ p : Fin 3 × V, p ∈ darkList := by
    rintro ⟨r, v⟩
    obtain ⟨x, rfl⟩ : ∃ x, v = φ x := ⟨φ.symm v, (φ.apply_symm_apply v).symm⟩
    have hr := r.2
    by_cases hr0 : r.1 = 0
    · have hr' : r = ⟨0, by omega⟩ := Fin.ext hr0; rw [hr']
      rcases x with i | (i | j)
      · exact hmem_strandL i _ (by simp [strandL, lblH])
      · exact hmem_strandL i _ (by simp [strandL, lblL])
      · have hj := j.2
        by_cases hj' : j.1 < d - 1
        · apply List.mem_append_left; apply List.mem_append_left
          exact List.mem_flatMap.mpr ⟨⟨j.1, hj'⟩, List.mem_finRange _,
            List.mem_append_left _ (by simp [strandEshort, lblE])⟩
        · have hjeq : j = ⟨d - 1, by omega⟩ := Fin.ext (by simp; omega)
          rw [hjeq]; apply List.mem_append_left; apply List.mem_append_right; simp [strandElast, lblE]
    · by_cases hr1 : r.1 = 1
      · have hr' : r = ⟨1, by omega⟩ := Fin.ext hr1; rw [hr']
        rcases x with i | (i | j)
        · exact hmem_strandL i _ (by simp [strandL, lblH])
        · have hi := i.2
          by_cases hi' : i.1 < d - 1
          · apply List.mem_append_left; apply List.mem_append_left
            exact List.mem_flatMap.mpr ⟨⟨i.1, hi'⟩, List.mem_finRange _,
              List.mem_append_left _ (by simp [strandEshort, lblL])⟩
          · apply List.mem_append_left; apply List.mem_append_right
            apply List.mem_append_left; apply List.mem_append_right
            refine List.mem_map.mpr ⟨i.1 - (d - 1), List.mem_reverse.mpr (List.mem_range.mpr (by omega)), ?_⟩
            have heq : (⟨min (s - 1) (d - 1 + (i.1 - (d - 1))), by omega⟩ : Fin s) = i :=
              Fin.ext (by simp; omega)
            rw [heq]; rfl
        · have hj := j.2
          by_cases hj' : j.1 < d - 1
          · apply List.mem_append_left; apply List.mem_append_left
            exact List.mem_flatMap.mpr ⟨⟨j.1, hj'⟩, List.mem_finRange _,
              List.mem_append_left _ (by simp [strandEshort, lblE])⟩
          · have hjeq : j = ⟨d - 1, by omega⟩ := Fin.ext (by simp; omega)
            rw [hjeq]; apply List.mem_append_left; apply List.mem_append_right; simp [strandElast, lblE]
      · have hr' : r = ⟨2, by omega⟩ := Fin.ext (by change r.1 = 2; omega); rw [hr']
        rcases x with i | (i | j)
        · exact hmem_strandL i _ (by simp [strandL, lblH])
        · have hi := i.2
          by_cases hi' : i.1 < d - 1
          · apply List.mem_append_left; apply List.mem_append_left
            exact List.mem_flatMap.mpr ⟨⟨i.1, hi'⟩, List.mem_finRange _,
              List.mem_append_left _ (by simp [strandEshort, lblL])⟩
          · by_cases hi_eq : i.1 = d - 1
            · have hieq : i = ⟨d - 1, by omega⟩ := Fin.ext hi_eq
              rw [hieq]; apply List.mem_append_left; apply List.mem_append_right; simp [strandElast, lblL]
            · let iprev : Fin s := ⟨i.1 - 1, by omega⟩
              have hsig : sigmaDLbl hd hds iprev = lblL i := by
                unfold sigmaDLbl iprev
                have c1 : ¬ (i.1 - 1 + 1 < d) := by omega
                have c2 : i.1 - 1 + 1 < s := by omega
                simp only [c1, c2, ↓reduceDIte]
                exact congrArg lblL (Fin.ext (by change i.1 - 1 + 1 = i.1; omega))
              change (⟨2, by omega⟩, φ (lblL i)) ∈ darkList
              rw [← hsig]; exact hmem_strandL iprev _ (by simp [strandL])
        · obtain ⟨j₀, hj₀⟩ := (shiftE_bijective hd).2 j
          have hsigD : sigmaDLbl hd hds (lastIdx hds j₀) = lblE j :=
            (sigmaDLbl_lastIdx hd hds j₀).trans (congrArg lblE hj₀)
          change (⟨2, by omega⟩, φ (lblE j)) ∈ darkList
          rw [← hsigD]; exact hmem_strandL (lastIdx hds j₀) _ (by simp [strandL])
  have hstep_strandL : ∀ i : Fin s, StepAdj3 dark.Adj (strandL i) := by
    intro i k hk
    simp only [strandL, List.length_cons, List.length_nil] at hk
    rcases k with _ | _ | _ | _ | _
    · exact Or.inl ⟨rfl, Or.inl ⟨rfl, (transport_D0_adj_iff φ _ _).mpr ⟨i, Or.inr ⟨rfl, rfl⟩⟩⟩⟩
    · exact hadj_01 (lblH i) (fun _ h => by cases h)
    · exact hadj_12 (lblH i) (fun k h => sigmaLbl_ne_lblH hd hds k i h.symm)
    · exact Or.inl ⟨rfl, Or.inr (Or.inr ⟨rfl, hD_edge i⟩)⟩
    · omega
  have hstep_short : ∀ j : Fin (d - 1), StepAdj3 dark.Adj (strandEshort j) := by
    intro j k hk
    simp only [strandEshort, List.length_cons, List.length_nil] at hk
    have hj := j.2
    rcases k with _ | _ | _ | _
    · exact hadj_01 (lblE ⟨j.1, by omega⟩) (fun _ h => by cases h)
    · have hsig := sigmaLbl_of_lt hd hds ⟨j.1, by omega⟩ (by change j.1 + 1 < d; omega)
      exact Or.inl ⟨rfl, Or.inr (Or.inl ⟨rfl,
        (transport_D1_adj_iff hd hds φ _ _).mpr ⟨⟨j.1, by omega⟩, Or.inr ⟨congrArg φ hsig.symm, rfl⟩⟩⟩)⟩
    · exact hadj_12 (lblL ⟨j.1, by omega⟩) (lblL_ne_sigmaLbl_of_lt_d hd hds ⟨j.1, by omega⟩ (by change j.1 < d; omega))
    · omega
  have hfinRange_append : ∀ n : ℕ,
      List.finRange (n + 1) = (List.finRange n).map Fin.castSucc ++ [Fin.last n] := by
    intro n
    apply List.ext_getElem
    · simp
    · intro k h1 h2
      by_cases hkn : k < n
      · rw [List.getElem_append_left (by simp [hkn])]; simp
      · have hkeq : k = n := by simp at h1; omega
        subst hkeq
        rw [List.getElem_append_right (by simp)]; simp; exact Fin.ext rfl
  have hstep_pref : StepAdj3 dark.Adj prefList := by
    have hgen : ∀ (m : ℕ) (hm : m ≤ d - 1),
        let P := (List.finRange m).flatMap fun j =>
          strandEshort ⟨j.1, by omega⟩ ++ strandL ⟨j.1, by omega⟩
        StepAdj3 dark.Adj P ∧
        (∀ (hpos : 0 < m) (hne : P ≠ []),
          P.head hne = (⟨0, by omega⟩, φ (lblE ⟨0, by omega⟩)) ∧
          P.getLast hne = (⟨2, by omega⟩, φ (lblE ⟨m, by omega⟩))) := by
      intro m
      induction m with
      | zero => intro _; exact ⟨fun _ h => by simp at h, fun hpos => by omega⟩
      | succ m ih =>
        intro hm
        obtain ⟨hP_step, hP_ends⟩ := ih (by omega)
        have hfin_split : List.finRange (m + 1) = (List.finRange m).map Fin.castSucc ++ [Fin.last m] :=
          hfinRange_append m
        let block : List (Fin 3 × V) := strandEshort ⟨m, by omega⟩ ++ strandL ⟨m, by omega⟩
        have hblk_ne : block ≠ [] := List.append_ne_nil_of_left_ne_nil (by simp [strandEshort]) _
        have hblk_head : block.head hblk_ne = (⟨0, by omega⟩, φ (lblE ⟨m, by omega⟩)) := by
          simp [block, strandEshort]
        have hblk_last : block.getLast hblk_ne = (⟨2, by omega⟩, φ (lblE ⟨m + 1, by omega⟩)) := by
          have hneL : strandL ⟨m, by omega⟩ ≠ [] := by simp [strandL]
          have hsig : sigmaDLbl hd hds ⟨m, by omega⟩ = lblE ⟨m + 1, by omega⟩ := by
            unfold sigmaDLbl shiftE
            have hlt : m + 1 < d := by omega
            simp only [hlt, ↓reduceDIte]
            exact congrArg lblE (Fin.ext (Nat.mod_eq_of_lt hlt))
          simp [block, strandL, hsig]
        have hblk_step : StepAdj3 dark.Adj block := by
          apply stepAdj3_append (hstep_short ⟨m, by omega⟩) (hstep_strandL ⟨m, by omega⟩)
          intro _ _
          simp only [strandEshort, strandL, List.getLast_cons_cons, List.getLast_singleton, List.head_cons]
          exact hadj_20 (lblL ⟨m, by omega⟩) (fun _ h => by cases h)
        have heq_cat : ((List.finRange (m + 1)).flatMap fun j =>
            strandEshort ⟨j.1, by omega⟩ ++ strandL ⟨j.1, by omega⟩) =
            ((List.finRange m).flatMap fun j =>
              strandEshort ⟨j.1, by omega⟩ ++ strandL ⟨j.1, by omega⟩) ++ block := by
          rw [hfin_split, List.flatMap_append, List.flatMap_map, List.flatMap_singleton]; rfl
        rw [heq_cat]
        refine ⟨?_, ?_⟩
        · apply stepAdj3_append hP_step hblk_step
          intro hneP _
          have hpos : 0 < m := by
            by_contra h0; push Not at h0
            have hm0 : m = 0 := by omega
            subst hm0; simp at hneP
          rw [(hP_ends hpos hneP).2, hblk_head]
          exact hadj_20 (lblE ⟨m, by omega⟩) (fun _ h => by cases h)
        · intro _ hne
          constructor
          · by_cases hm0 : m = 0
            · subst hm0; simp [hblk_head]
            · have hneP : ((List.finRange m).flatMap fun j =>
                  strandEshort ⟨j.1, by omega⟩ ++ strandL ⟨j.1, by omega⟩) ≠ [] := by
                intro hemp
                have hmem : (⟨0, by omega⟩, φ (lblE ⟨0, by omega⟩)) ∈
                    (List.finRange m).flatMap (fun j => strandEshort ⟨j.1, by omega⟩ ++ strandL ⟨j.1, by omega⟩) :=
                  List.mem_flatMap.mpr ⟨⟨0, by omega⟩, List.mem_finRange _, by simp [strandEshort]⟩
                rw [hemp] at hmem; exact List.not_mem_nil hmem
              rw [List.head_append_of_ne_nil hneP, (hP_ends (by omega) hneP).1]
          · rw [List.getLast_append_of_ne_nil _ hblk_ne, hblk_last]
    exact (hgen (d - 1) (le_refl _)).1
  have hstep_elast : StepAdj3 dark.Adj strandElast := by
    have htail_ne : tailRow1 ≠ [] := by
      intro h; have := congrArg List.length h; simp [tailRow1] at this; omega
    have htail_step : StepAdj3 dark.Adj tailRow1 := by
      intro k hk
      have hk' : k + 1 < s - (d - 1) := by simpa [tailRow1] using hk
      have hlen_r : (List.range (s - (d - 1))).length = s - (d - 1) := List.length_range
      have hg1 : tailRow1[k]'(by omega) = (⟨1, by omega⟩, φ (lblL ⟨s - 1 - k, by omega⟩)) := by
        simp only [tailRow1, List.getElem_map, List.getElem_reverse, List.getElem_range, hlen_r]
        congr 2; congr 1; apply Fin.ext; simp; omega
      have hg2 : tailRow1[k + 1]'hk = (⟨1, by omega⟩, φ (lblL ⟨s - 1 - (k + 1), by omega⟩)) := by
        simp only [tailRow1, List.getElem_map, List.getElem_reverse, List.getElem_range, hlen_r]
        congr 2; congr 1; apply Fin.ext; simp; omega
      rw [hg1, hg2]
      let idx : Fin s := ⟨s - 1 - (k + 1), by omega⟩
      have hsig : sigmaLbl hd hds idx = lblL ⟨s - 1 - k, by omega⟩ := by
        rw [sigmaLbl_of_mid hd hds idx (by change ¬ (s - 1 - (k + 1) + 1 < d); omega)
          (by change s - 1 - (k + 1) + 1 < s; omega)]
        exact congrArg lblL (Fin.ext (by change s - 1 - (k + 1) + 1 = s - 1 - k; omega))
      exact Or.inl ⟨rfl, Or.inr (Or.inl ⟨rfl,
        (transport_D1_adj_iff hd hds φ _ _).mpr ⟨idx, Or.inr ⟨congrArg φ hsig.symm, rfl⟩⟩⟩)⟩
    have htail_head : tailRow1.head htail_ne = (⟨1, by omega⟩, φ (lblL ⟨s - 1, by omega⟩)) := by
      rw [List.head_eq_getElem]
      simp only [tailRow1, List.getElem_map, List.getElem_reverse, List.length_range, List.getElem_range]
      exact Prod.ext rfl (congrArg (fun k => φ (lblL k)) (Fin.ext (by simp; omega)))
    have htail_last : tailRow1.getLast htail_ne = (⟨1, by omega⟩, φ (lblL ⟨d - 1, by omega⟩)) := by
      rw [List.getLast_eq_getElem]
      simp only [tailRow1, List.length_map, List.length_reverse, List.length_range,
        List.getElem_map, List.getElem_reverse, List.getElem_range]
      exact Prod.ext rfl (congrArg (fun k => φ (lblL k)) (Fin.ext (by simp; omega)))
    apply stepAdj3_append
    · apply stepAdj3_append
      · intro k hk
        simp only [List.length_cons, List.length_nil] at hk
        have hk0 : k = 0 := by omega
        subst hk0
        exact hadj_01 (lblE ⟨d - 1, by omega⟩) (fun _ h => by cases h)
      · exact htail_step
      · intro _ _
        simp only [List.getLast_cons_cons, List.getLast_singleton, htail_head]
        have hsig := sigmaLbl_of_last hd hds ⟨s - 1, by omega⟩
          (by change ¬ (s - 1 + 1 < d); omega) (by change ¬ (s - 1 + 1 < s); omega)
        exact Or.inl ⟨rfl, Or.inr (Or.inl ⟨rfl,
          (transport_D1_adj_iff hd hds φ _ _).mpr ⟨⟨s - 1, by omega⟩, Or.inr ⟨congrArg φ hsig.symm, rfl⟩⟩⟩)⟩
    · intro _ h; simp at h
    · intro _ _
      rw [List.getLast_append_of_ne_nil _ htail_ne, htail_last, List.head_singleton]
      exact hadj_12 (lblL ⟨d - 1, by omega⟩) (lblL_ne_sigmaLbl_of_lt_d hd hds ⟨d - 1, by omega⟩ (by change d - 1 < d; omega))
  have hstep_suf_all :
      StepAdj3 dark.Adj sufList ∧
      ∃ hneS : sufList ≠ [],
        sufList.head hneS = (⟨0, by omega⟩, φ (lblL ⟨d - 1, by omega⟩)) ∧
        sufList.getLast hneS = (⟨2, by omega⟩, φ (lblE ⟨0, by omega⟩)) := by
    have hgen : ∀ (m : ℕ) (hm : 1 ≤ m) (hmd : m ≤ s - (d - 1)),
        let S := (List.range m).flatMap fun t => strandL ⟨min (s - 1) (d - 1 + t), by omega⟩
        StepAdj3 dark.Adj S ∧
        ∃ hneS : S ≠ [],
          S.head hneS = (⟨0, by omega⟩, φ (lblL ⟨d - 1, by omega⟩)) ∧
          S.getLast hneS = (⟨2, by omega⟩, φ (sigmaDLbl hd hds ⟨d - 1 + (m - 1), by omega⟩)) := by
      intro m
      induction m with
      | zero => intro hm; omega
      | succ m ih =>
        intro _ hmd
        by_cases hm0 : m = 0
        · subst hm0
          have hS : ((List.range 1).flatMap fun t => strandL ⟨min (s - 1) (d - 1 + t), by omega⟩) =
              strandL ⟨d - 1, by omega⟩ := by
            simp only [List.range_one, List.flatMap_singleton]
            congr 1; apply Fin.ext; simp; omega
          rw [hS]
          exact ⟨hstep_strandL _, by simp [strandL], rfl, by simp [strandL]⟩
        · obtain ⟨hprev_step, hneP, hprev_head, hprev_last⟩ := ih (by omega) (by omega)
          have hcat : ((List.range (m + 1)).flatMap fun t => strandL ⟨min (s - 1) (d - 1 + t), by omega⟩) =
              ((List.range m).flatMap fun t => strandL ⟨min (s - 1) (d - 1 + t), by omega⟩) ++
              strandL ⟨d - 1 + m, by omega⟩ := by
            rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
            congr 2; apply Fin.ext; simp; omega
          rw [hcat]
          have hneB : strandL ⟨d - 1 + m, by omega⟩ ≠ [] := by simp [strandL]
          refine ⟨?_, List.append_ne_nil_of_right_ne_nil _ hneB, ?_, ?_⟩
          · apply stepAdj3_append hprev_step (hstep_strandL _)
            intro _ _
            rw [hprev_last]
            have hsig : sigmaDLbl hd hds ⟨d - 1 + (m - 1), by omega⟩ = lblL ⟨d - 1 + m, by omega⟩ := by
              unfold sigmaDLbl
              have c1 : ¬ (d - 1 + (m - 1) + 1 < d) := by omega
              have c2 : d - 1 + (m - 1) + 1 < s := by omega
              simp only [c1, c2, ↓reduceDIte]
              exact congrArg lblL (Fin.ext (by simp; omega))
            rw [hsig]; simp only [strandL, List.head_cons]
            exact hadj_20 (lblL ⟨d - 1 + m, by omega⟩) (fun _ h => by cases h)
          · rw [List.head_append_of_ne_nil hneP, hprev_head]
          · rw [List.getLast_append_of_ne_nil _ hneB]; simp [strandL]
    obtain ⟨hstep, hneS, hhd, hlst⟩ := hgen (s - (d - 1)) (by omega) (le_refl _)
    have hidx : (⟨d - 1 + (s - (d - 1) - 1), by omega⟩ : Fin s) = ⟨s - 1, by omega⟩ :=
      Fin.ext (by simp; omega)
    have hsig_end : sigmaDLbl hd hds ⟨s - 1, by omega⟩ = lblE ⟨0, by omega⟩ := by
      unfold sigmaDLbl shiftE
      have c1 : ¬ (s - 1 + 1 < d) := by omega
      have c2 : ¬ (s - 1 + 1 < s) := by omega
      simp only [c1, c2, ↓reduceDIte]
      have heq : (d - 1 + 1) % d = 0 := by
        have h1 : d - 1 + 1 = d := by omega
        rw [h1, Nat.mod_self]
      exact congrArg lblE (Fin.ext heq)
    rw [hidx, hsig_end] at hlst
    exact ⟨hstep, hneS, hhd, hlst⟩
  obtain ⟨hstep_suf, hne_suf, hhead_suf, hlast_suf⟩ := hstep_suf_all
  have hne_elast : strandElast ≠ [] := by simp [strandElast]
  have hhead_elast : strandElast.head hne_elast = (⟨0, by omega⟩, φ (lblE ⟨d - 1, by omega⟩)) := by
    simp [strandElast]
  have hlast_elast : strandElast.getLast hne_elast = (⟨2, by omega⟩, φ (lblL ⟨d - 1, by omega⟩)) := by
    simp [strandElast]
  have hne_dark : darkList ≠ [] := List.append_ne_nil_of_right_ne_nil _ hne_suf
  have hstep_dark : StepAdj3 dark.Adj darkList := by
    apply stepAdj3_append
    · apply stepAdj3_append hstep_pref hstep_elast
      intro hneP _
      have hd2 : 2 ≤ d := by
        by_contra h1; push Not at h1
        have hd1 : d - 1 = 0 := by omega
        exact hneP (by simp [prefList, hd1])
      have hpref_last : prefList.getLast hneP = (⟨2, by omega⟩, φ (lblE ⟨d - 1, by omega⟩)) := by
        have hfin_split : List.finRange (d - 1) =
            (List.finRange (d - 2)).map (fun x => ⟨x.1, by omega⟩) ++ [⟨d - 2, by omega⟩] := by
          have h2 : ∀ {a b : ℕ} (h : a = b + 1), List.finRange a =
              (List.finRange b).map (fun x => ⟨x.1, by omega⟩) ++ [⟨b, by omega⟩] := by
            intro a b hab; subst hab; exact hfinRange_append b
          exact h2 (by omega)
        have hne_last : strandEshort ⟨d - 2, by omega⟩ ++ strandL ⟨d - 2, by omega⟩ ≠ [] :=
          List.append_ne_nil_of_left_ne_nil (by simp [strandEshort]) _
        have hneL : strandL ⟨d - 2, by omega⟩ ≠ [] := by simp [strandL]
        have hsig : sigmaDLbl hd hds ⟨d - 2, by omega⟩ = lblE ⟨d - 1, by omega⟩ := by
          unfold sigmaDLbl shiftE
          have hlt : d - 2 + 1 < d := by omega
          simp only [hlt, ↓reduceDIte]
          have hmod : (d - 2 + 1) % d = d - 1 := by rw [Nat.mod_eq_of_lt hlt]; omega
          exact congrArg lblE (Fin.ext hmod)
        have hPeq : prefList =
            ((List.finRange (d - 2)).flatMap fun j => strandEshort ⟨j.1, by omega⟩ ++ strandL ⟨j.1, by omega⟩) ++
            (strandEshort ⟨d - 2, by omega⟩ ++ strandL ⟨d - 2, by omega⟩) := by
          unfold prefList; rw [hfin_split, List.flatMap_append, List.flatMap_map, List.flatMap_singleton]
        have hget : prefList.getLast hneP =
            (strandEshort ⟨d - 2, by omega⟩ ++ strandL ⟨d - 2, by omega⟩).getLast hne_last := by
          have haux : ∀ {l₁ l₂ : List (Fin 3 × V)} (hl : l₁ = l₂) (h1 : l₁ ≠ []) (h2 : l₂ ≠ []),
              l₁.getLast h1 = l₂.getLast h2 := by intro _ _ hl; subst hl; intro _ _; rfl
          exact (haux hPeq hneP (List.append_ne_nil_of_right_ne_nil _ hne_last)).trans
            (List.getLast_append_of_ne_nil _ hne_last)
        rw [hget, List.getLast_append_of_ne_nil _ hneL]
        simp [strandL, hsig]
      rw [hpref_last, hhead_elast]
      exact hadj_20 (lblE ⟨d - 1, by omega⟩) (fun _ h => by cases h)
    · exact hstep_suf
    · intro _ _
      rw [List.getLast_append_of_ne_nil _ hne_elast, hlast_elast, hhead_suf]
      exact hadj_20 (lblL ⟨d - 1, by omega⟩) (fun _ h => by cases h)
  have hwrap_dark : dark.Adj (darkList.getLast hne_dark) (darkList.head hne_dark) := by
    have hlast_eq : darkList.getLast hne_dark = (⟨2, by omega⟩, φ (lblE ⟨0, by omega⟩)) := by
      rw [show darkList.getLast hne_dark = sufList.getLast hne_suf from List.getLast_append_of_ne_nil _ hne_suf,
        hlast_suf]
    have hhead_eq : darkList.head hne_dark = (⟨0, by omega⟩, φ (lblE ⟨0, by omega⟩)) := by
      have hnePE : prefList ++ strandElast ≠ [] := List.append_ne_nil_of_right_ne_nil _ hne_elast
      rw [show darkList.head hne_dark = (prefList ++ strandElast).head hnePE from
        List.head_append_of_ne_nil hnePE]
      by_cases hd1 : d = 1
      · have hemp : prefList = [] := by simp [prefList, hd1]
        have h0 : (⟨d - 1, by omega⟩ : Fin d) = ⟨0, by omega⟩ := Fin.ext (by simp; omega)
        simp [hemp, hhead_elast, h0]
      · have hneP : prefList ≠ [] := by
          intro hemp
          have hmem : (⟨0, by omega⟩, φ (lblE ⟨0, by omega⟩)) ∈ prefList :=
            List.mem_flatMap.mpr ⟨⟨0, by omega⟩, List.mem_finRange _, by simp [strandEshort]⟩
          rw [hemp] at hmem; exact List.not_mem_nil hmem
        rw [List.head_append_of_ne_nil hneP]
        have hfin_cons : List.finRange (d - 1) =
            ⟨0, by omega⟩ :: (List.finRange (d - 2)).map (fun x => ⟨x.1 + 1, by omega⟩) := by
          have h1 : ∀ {a b : ℕ} (h : a = b + 1),
              List.finRange a = ⟨0, by omega⟩ :: (List.finRange b).map (fun x => ⟨x.1 + 1, by omega⟩) := by
            intro a b hab; subst hab; exact List.finRange_succ
          exact h1 (by omega)
        have hPeq : prefList =
            (strandEshort ⟨0, by omega⟩ ++ strandL ⟨0, by omega⟩) ++
            ((List.finRange (d - 2)).flatMap fun j => strandEshort ⟨j.1 + 1, by omega⟩ ++ strandL ⟨j.1 + 1, by omega⟩) := by
          unfold prefList; rw [hfin_cons, List.flatMap_cons, List.flatMap_map]
        have hne0 : strandEshort ⟨0, by omega⟩ ++ strandL ⟨0, by omega⟩ ≠ [] :=
          List.append_ne_nil_of_left_ne_nil (by simp [strandEshort]) _
        have hhd0 : prefList.head hneP = (strandEshort ⟨0, by omega⟩ ++ strandL ⟨0, by omega⟩).head hne0 := by
          have haux : ∀ {l₁ l₂ : List (Fin 3 × V)} (hl : l₁ = l₂) (h1 : l₁ ≠ []) (h2 : l₂ ≠ []),
              l₁.head h1 = l₂.head h2 := by intro _ _ hl; subst hl; intro _ _; rfl
          exact (haux hPeq hneP (List.append_ne_nil_of_left_ne_nil hne0 _)).trans
            (List.head_append_of_ne_nil hne0)
        rw [hhd0]; simp [strandEshort]
    rw [hlast_eq, hhead_eq]
    exact hadj_20 (lblE ⟨0, by omega⟩) (fun _ h => by cases h)
  exact isHamiltonCycleGraph_of_list_deg2 darkList hcard3V (threeRowDarkCycle_deg2 hd hds φ)
    (nodup_of_length_eq_card darkList hdark_mem hdark_len) hdark_mem
    (stepAdj3_cyclic hne_dark hstep_dark hwrap_dark)

/-! ## Proof of `lem_6_2_three_row_exchange` -/

/-- Proof of Lemma 6.2 (`lem:three-row`): three-row cyclic exchange and auxiliary host `H'`
for every deficit `1 ≤ d < n / 25`. -/
theorem lem_6_2_three_row_exchange_proved {V : Type} [Fintype V] [DecidableEq V]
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
  classical
  have hds : d ≤ s := by omega
  have hs_pos : 1 ≤ s := by omega
  obtain ⟨φ, hφ_phys, hφ_comp⟩ := exists_three_row_embedding H hn hd_pos hd_small hreg
  let D₀ : SimpleGraph V := transportGraph φ (D0Lbl s d)
  let D₁ : SimpleGraph V := transportGraph φ (D1Lbl hd_pos hds)
  let X : SimpleGraph V := transportGraph φ (XLbl hd_pos hds)
  let D : SimpleGraph V := transportGraph φ (DLbl hd_pos hds)
  let H' : SimpleGraph V :=
    if hd1 : d = 1 then H
    else {
      Adj := fun u v => (H.Adj u v ∧ ¬ D.Adj u v) ∨ X.Adj u v
      symm := ⟨fun _ _ h => h.elim (fun ⟨h1, h2⟩ => Or.inl ⟨h1.symm, fun hd' => h2 hd'.symm⟩)
        (fun hX => Or.inr hX.symm)⟩
      loopless := ⟨fun u h => h.elim (fun ⟨hH, _⟩ => H.loopless.irrefl u hH)
        (fun hX => X.loopless.irrefl u hX)⟩
    }
  have hD₀_le : D₀ ≤ H := fun u v huv => by
    have h1 := hφ_phys (φ.symm u) (φ.symm v) (Or.inl (Or.inl huv))
    simpa using h1
  have hD₁_le : D₁ ≤ H := fun u v huv => by
    have h1 := hφ_phys (φ.symm u) (φ.symm v) (Or.inl (Or.inr huv))
    simpa using h1
  have hD_le : D ≤ H := fun u v huv => by
    have h1 := hφ_phys (φ.symm u) (φ.symm v) (Or.inr huv)
    simpa using h1
  have hDX_eq_of_d1 : d = 1 → D = X := by
    intro hd1; subst hd1
    ext u v
    simp only [D, X, transportGraph, DLbl, XLbl, matchingGraphOf,
      sigmaDLbl_eq_sigmaLbl_of_d_eq_one hds]
  have hX_le_H' : X ≤ H' := by
    intro u v hX
    unfold H'
    by_cases hd1 : d = 1
    · simp only [hd1, ↓reduceDIte]
      rw [← hDX_eq_of_d1 hd1] at hX
      exact hD_le hX
    · simp only [hd1, ↓reduceDIte]
      exact Or.inr hX
  have hX_disj_HminusD : ∀ u v : V, X.Adj u v → ¬ (H.Adj u v ∧ ¬ D.Adj u v) := by
    rintro u v hX ⟨hH, hnotD⟩
    by_cases hd1 : d = 1
    · rw [hDX_eq_of_d1 hd1] at hnotD; exact hnotD hX
    · have hd2 : 2 ≤ d := by omega
      have hcheck : ∀ (i : Fin s) (a b : V),
          φ.symm a = lblH i → φ.symm b = sigmaLbl hd_pos hds i →
          H.Adj a b → ¬ D.Adj a b → False := by
        intro i a b ha hb hHab hnotDab
        have ha_eq : a = φ (lblH i) := (φ.apply_symm_apply a).symm.trans (congrArg φ ha)
        have hb_eq : b = φ (sigmaLbl hd_pos hds i) := (φ.apply_symm_apply b).symm.trans (congrArg φ hb)
        by_cases hc1 : i.1 + 1 < d
        · have hlast_eq : lastIdx hds ⟨i.1, by omega⟩ = i := by
            unfold lastIdx; simp only [hc1, ↓reduceIte]
          have hHab' : H.Adj (φ (lblH (lastIdx hds ⟨i.1, by omega⟩))) (φ (lblE ⟨i.1, by omega⟩)) := by
            rw [hlast_eq, ← sigmaLbl_of_lt hd_pos hds i hc1, ← ha_eq, ← hb_eq]; exact hHab
          exact hφ_comp hd2 ⟨i.1, by omega⟩ hHab'
        · by_cases hc2 : i.1 + 1 < s
          · have hsig_eq : sigmaDLbl hd_pos hds i = sigmaLbl hd_pos hds i := by
              rw [sigmaLbl_of_mid hd_pos hds i hc1 hc2]; unfold sigmaDLbl; simp only [hc1, hc2, ↓reduceDIte]
            exact hnotDab ((transport_D_adj_iff hd_pos hds φ a b).mpr ⟨i, Or.inl ⟨ha_eq, by rw [hsig_eq]; exact hb_eq⟩⟩)
          · have hi_last : lastIdx hds ⟨d - 1, by omega⟩ = i := by
              unfold lastIdx
              have hnot : ¬ (d - 1 + 1 < d) := by omega
              simp only [hnot, ↓reduceIte]
              apply Fin.ext; change s - 1 = i.1; have := i.2; omega
            have hHab' : H.Adj (φ (lblH (lastIdx hds ⟨d - 1, by omega⟩))) (φ (lblE ⟨d - 1, by omega⟩)) := by
              rw [hi_last, ← sigmaLbl_of_last hd_pos hds i hc1 hc2, ← ha_eq, ← hb_eq]; exact hHab
            exact hφ_comp hd2 ⟨d - 1, by omega⟩ hHab'
      rcases hX.2 with ⟨i, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
      · exact hcheck i u v h1 h2 hH hnotD
      · exact hcheck i v u h2 h1 hH.symm (fun h => hnotD h.symm)
  have hH'_minus_X : ∀ u v : V, (H'.Adj u v ∧ ¬ X.Adj u v) ↔ (H.Adj u v ∧ ¬ D.Adj u v) := by
    intro u v
    by_cases hd1 : d = 1
    · have hH'eq : H' = H := by unfold H'; simp only [hd1, ↓reduceDIte]
      rw [hH'eq, hDX_eq_of_d1 hd1]
    · have hH'adj : H'.Adj u v ↔ (H.Adj u v ∧ ¬ D.Adj u v) ∨ X.Adj u v := by
        unfold H'; simp only [hd1, ↓reduceDIte]
      rw [hH'adj]
      constructor
      · rintro ⟨h1 | h2, hnotX⟩
        · exact h1
        · exact absurd h2 hnotX
      · intro h1
        exact ⟨Or.inl h1, fun hX => hX_disj_HminusD u v hX h1⟩
  have hH'_reg : ∀ v : V, (H'.neighborSet v).ncard = 2 * s := by
    intro v
    have hHdeg : (H.neighborSet v).ncard = 2 * s := by
      have h1 : (H.neighborFinset v).card = 2 * s := hreg v
      have h2 : (H.neighborSet v).ncard = (H.neighborFinset v).card := by
        rw [Set.ncard_eq_toFinset_card']
        congr 1
      omega
    by_cases hd1 : d = 1
    · have hH'eq : H' = H := by unfold H'; simp only [hd1, ↓reduceDIte]
      rw [hH'eq]; exact hHdeg
    · have hD_sub : D.neighborSet v ⊆ H.neighborSet v := fun w hw => hD_le hw
      have hH'_union : H'.neighborSet v = (H.neighborSet v \ D.neighborSet v) ∪ X.neighborSet v := by
        ext w; simp only [SimpleGraph.mem_neighborSet, Set.mem_union, Set.mem_sdiff]
        unfold H'; simp only [hd1, ↓reduceDIte]
      have hdisj_v : Disjoint (H.neighborSet v \ D.neighborSet v) (X.neighborSet v) := by
        rw [Set.disjoint_left]
        intro w hw1 hw2
        exact hX_disj_HminusD v w hw2 hw1
      have hDX_deg : (D.neighborSet v).ncard = (X.neighborSet v).ncard := by
        have h1 : (D.neighborSet v).ncard = ((DLbl hd_pos hds).neighborSet (φ.symm v)).ncard := by
          have himg : D.neighborSet v = φ '' ((DLbl hd_pos hds).neighborSet (φ.symm v)) := by
            ext w; simp only [D, transportGraph, SimpleGraph.mem_neighborSet, Set.mem_image]
            exact ⟨fun h => ⟨φ.symm w, h, φ.apply_symm_apply w⟩, fun ⟨z, hz, hzw⟩ => by rw [← hzw, φ.symm_apply_apply]; exact hz⟩
          rw [himg, Set.ncard_image_of_injective _ φ.injective]
        have h2 : (X.neighborSet v).ncard = ((XLbl hd_pos hds).neighborSet (φ.symm v)).ncard := by
          have himg : X.neighborSet v = φ '' ((XLbl hd_pos hds).neighborSet (φ.symm v)) := by
            ext w; simp only [X, transportGraph, SimpleGraph.mem_neighborSet, Set.mem_image]
            exact ⟨fun h => ⟨φ.symm w, h, φ.apply_symm_apply w⟩, fun ⟨z, hz, hzw⟩ => by rw [← hzw, φ.symm_apply_apply]; exact hz⟩
          rw [himg, Set.ncard_image_of_injective _ φ.injective]
        rw [h1, h2, DLbl, XLbl,
          matchingGraphOf_neighborSet_ncard _ (sigmaDLbl_injective hd_pos hds) (sigmaDLbl_ne_lblH hd_pos hds),
          matchingGraphOf_neighborSet_ncard _ (sigmaLbl_injective hd_pos hds) (sigmaLbl_ne_lblH hd_pos hds)]
        have heq_iff : (∃ i, φ.symm v = sigmaDLbl hd_pos hds i) ↔ (∃ i, φ.symm v = sigmaLbl hd_pos hds i) := by
          simpa only [eq_comm] using threeRow_sigma_image_eq hd_pos hds (φ.symm v)
        simp only [heq_iff]
      rw [hH'_union, Set.ncard_union_eq hdisj_v (Set.toFinite _) (Set.toFinite _),
        Set.ncard_sdiff hD_sub (Set.toFinite _), hDX_deg]
      have hle : (X.neighborSet v).ncard ≤ (H.neighborSet v).ncard := by
        rw [← hDX_deg]; exact Set.ncard_le_ncard hD_sub (Set.toFinite _)
      omega
  have hD₀_harv := claim_6_harvested_linear_forest_proved (S0Lbl s d) (F0Lbl s d) (F0Lbl_isPureRow s d)
  have hD₁_harv := claim_6_harvested_linear_forest_proved (S1Lbl s d) (BLbl hd_pos hds) (BLbl_isPureRow hd_pos hds)
  have hX_prop := matchingGraphOf_isLinearForest_and_ncard (sigmaLbl hd_pos hds)
    (sigmaLbl_injective hd_pos hds) (sigmaLbl_ne_lblH hd_pos hds)
  have hD₀_lf : IsLinearForest D₀ := isLinearForest_of_iso (transportGraphIso φ (D0Lbl s d)) hD₀_harv.2.2.1
  have hD₀_nc : D₀.edgeSet.ncard = s := by
    calc D₀.edgeSet.ncard = (D0Lbl s d).edgeSet.ncard := edgeSet_ncard_of_iso (transportGraphIso φ (D0Lbl s d))
      _ = s := by rw [D0Lbl, hD₀_harv.2.2.2, S0Lbl_card]
  have hD₁_lf : IsLinearForest D₁ := isLinearForest_of_iso (transportGraphIso φ (D1Lbl hd_pos hds)) hD₁_harv.2.2.1
  have hD₁_nc : D₁.edgeSet.ncard = s := by
    calc D₁.edgeSet.ncard = (D1Lbl hd_pos hds).edgeSet.ncard := edgeSet_ncard_of_iso (transportGraphIso φ (D1Lbl hd_pos hds))
      _ = s := by rw [D1Lbl, hD₁_harv.2.2.2, S1Lbl_card]
  have hX_lf : IsLinearForest X := isLinearForest_of_iso (transportGraphIso φ (XLbl hd_pos hds)) hX_prop.1
  have hX_nc : X.edgeSet.ncard = s := by
    calc X.edgeSet.ncard = (XLbl hd_pos hds).edgeSet.ncard := edgeSet_ncard_of_iso (transportGraphIso φ (XLbl hd_pos hds))
      _ = s := hX_prop.2
  refine ⟨D₀, D₁, X, H', hD₀_le, hD₁_le, hX_le_H', hH'_reg,
    fun hd1 => by unfold H'; simp only [hd1, ↓reduceDIte],
    hD₀_lf, hD₀_nc, hD₁_lf, hD₁_nc, hX_lf, hX_nc, ?_⟩
  rintro ⟨dec₀, hrb₀⟩ ⟨dec₁, hrb₁⟩ ⟨dec₂, hrb₂⟩
  have hX_edge_iff : ∀ u v : V, X.Adj u v ↔
      ∃ i : Fin s, (u = φ (sigmaLbl hd_pos hds i) ∧ v = φ (lblH i)) ∨
                   (u = φ (lblH i) ∧ v = φ (sigmaLbl hd_pos hds i)) := by
    intro u v
    simp only [X, transportGraph, XLbl, matchingGraphOf]
    constructor
    · rintro ⟨_, i, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
      · exact ⟨i, Or.inr ⟨(φ.apply_symm_apply u).symm.trans (congrArg φ h1),
          (φ.apply_symm_apply v).symm.trans (congrArg φ h2)⟩⟩
      · exact ⟨i, Or.inl ⟨(φ.apply_symm_apply u).symm.trans (congrArg φ h1),
          (φ.apply_symm_apply v).symm.trans (congrArg φ h2)⟩⟩
    · rintro ⟨i, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
      · exact ⟨by simpa using sigmaLbl_ne_lblH hd_pos hds i i, i, Or.inr ⟨by simp, by simp⟩⟩
      · exact ⟨by simpa using (sigmaLbl_ne_lblH hd_pos hds i i).symm, i, Or.inl ⟨by simp, by simp⟩⟩
  obtain ⟨P₀, hP₀_path, hP₀_disjF, hP₀_pdisj, hP₀_sup⟩ :=
    rainbow_to_indexed_paths dec₀ hrb₀ (fun i => φ (lblH i)) (fun i => φ (lblL i))
      (transport_D0_adj_iff φ)
      (fun i j h => by
        rw [Sym2.eq_iff] at h
        rcases h with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact lblH_injective (φ.injective h1)
        · have := φ.injective h1; cases this)
  obtain ⟨P₁, hP₁_path, hP₁_disjF, hP₁_pdisj, hP₁_sup⟩ :=
    rainbow_to_indexed_paths dec₁ hrb₁ (fun i => φ (lblL i)) (fun i => φ (sigmaLbl hd_pos hds i))
      (transport_D1_adj_iff hd_pos hds φ)
      (fun i j h => by
        rw [Sym2.eq_iff] at h
        rcases h with ⟨h1, _⟩ | ⟨h1, h2⟩
        · exact lblL_injective (φ.injective h1)
        · exfalso
          have h1' : lblL i = BLbl hd_pos hds (lblL j) := φ.injective h1
          have h2' : BLbl hd_pos hds (lblL i) = lblL j := φ.injective h2
          have hor := hD₁_harv.2.1
          have ha1 : (harvestedDigraph (S1Lbl s d) (BLbl hd_pos hds)).Adj (lblL j) (lblL i) :=
            ⟨fun heq => ((BLbl_isPureRow hd_pos hds).1 (lblL j) (Finset.mem_image_of_mem _ (Finset.mem_univ j)))
              (h1'.symm.trans heq.symm), Finset.mem_image_of_mem _ (Finset.mem_univ j), h1'⟩
          have ha2 : (harvestedDigraph (S1Lbl s d) (BLbl hd_pos hds)).Adj (lblL i) (lblL j) :=
            ⟨fun heq => ((BLbl_isPureRow hd_pos hds).1 (lblL i) (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
              (h2'.trans heq.symm), Finset.mem_image_of_mem _ (Finset.mem_univ i), h2'.symm⟩
          exact hor (lblL j) (lblL i) ha1 ha2)
  obtain ⟨P₂, hP₂_path, hP₂_disjX, hP₂_pdisj, hP₂_sup⟩ :=
    rainbow_to_indexed_paths dec₂ hrb₂ (fun i => φ (sigmaLbl hd_pos hds i)) (fun i => φ (lblH i))
      hX_edge_iff
      (fun i j h => by
        rw [Sym2.eq_iff] at h
        rcases h with ⟨_, h2⟩ | ⟨h1, _⟩
        · exact lblH_injective (φ.injective h2)
        · exact absurd (φ.injective h1) (sigmaLbl_ne_lblH hd_pos hds i j))
  have hP₂_disjD : ∀ i, Disjoint (P₂ i) D := by
    intro i; rw [disjoint_iff]; ext u v
    simp only [SimpleGraph.inf_adj, SimpleGraph.bot_adj, iff_false, not_and]
    intro hP hD
    have hH' : H'.Adj u v := by rw [← hP₂_sup]; exact Or.inr ((SimpleGraph.iSup_adj ..).mpr ⟨i, hP⟩)
    have hnotX : ¬ X.Adj u v := fun hX => by
      have hinf : (P₂ i ⊓ X).Adj u v := ⟨hP, hX⟩
      rw [disjoint_iff.mp (hP₂_disjX i)] at hinf; exact hinf
    exact ((hH'_minus_X u v).mp ⟨hH', hnotX⟩).2 hD
  have hP₂_supH : D ⊔ (⨆ i, P₂ i) = H := by
    ext u v
    simp only [SimpleGraph.sup_adj, SimpleGraph.iSup_adj]
    constructor
    · rintro (hD | ⟨i, hP⟩)
      · exact hD_le hD
      · have hH' : H'.Adj u v := by rw [← hP₂_sup]; exact Or.inr ((SimpleGraph.iSup_adj ..).mpr ⟨i, hP⟩)
        have hnotX : ¬ X.Adj u v := fun hX => by
          have hinf : (P₂ i ⊓ X).Adj u v := ⟨hP, hX⟩
          rw [disjoint_iff.mp (hP₂_disjX i)] at hinf; exact hinf
        exact ((hH'_minus_X u v).mp ⟨hH', hnotX⟩).1
    · intro hH
      by_cases hD : D.Adj u v
      · exact Or.inl hD
      · right
        have ⟨hH', hnotX⟩ := (hH'_minus_X u v).mpr ⟨hH, hD⟩
        rw [← hP₂_sup] at hH'
        rcases hH' with hX | hsup
        · exact absurd hX hnotX
        · exact (SimpleGraph.iSup_adj ..).mp hsup
  let lightC (i : Fin s) : SimpleGraph (Fin 3 × V) :=
    threeRowLightCycle (P₀ i) (P₁ i) (P₂ i) (φ (lblH i)) (φ (lblL i)) (φ (sigmaLbl hd_pos hds i))
  let darkC : SimpleGraph (Fin 3 × V) := threeRowDarkCycle hd_pos hds φ
  let cycles3 : Fin (s + 1) → SimpleGraph (Fin 3 × V) := Fin.lastCases darkC lightC
  have hcycles3_disj : Pairwise fun c₁ c₂ => Disjoint (cycles3 c₁) (cycles3 c₂) := by
    have hlight_disj : ∀ i₁ i₂ : Fin s, i₁ ≠ i₂ → Disjoint (lightC i₁) (lightC i₂) := by
      intro i₁ i₂ hne; rw [disjoint_iff]; ext ⟨r₁, u⟩ ⟨r₂, v⟩
      simp only [SimpleGraph.inf_adj, SimpleGraph.bot_adj, iff_false, not_and, lightC, threeRowLightCycle]
      rintro (⟨rfl, hH1⟩ | ⟨rfl, hV1⟩) (⟨_, hH2⟩ | ⟨_, hV2⟩)
      · rcases hH1 with ⟨h0, p1⟩ | ⟨h1, p1⟩ | ⟨h2, p1⟩ <;>
        rcases hH2 with ⟨h0', p2⟩ | ⟨h1', p2⟩ | ⟨h2', p2⟩ <;> try omega
        · have hinf : (P₀ i₁ ⊓ P₀ i₂).Adj u v := ⟨p1, p2⟩
          rw [disjoint_iff.mp (hP₀_pdisj hne)] at hinf; exact hinf
        · have hinf : (P₁ i₁ ⊓ P₁ i₂).Adj u v := ⟨p1, p2⟩
          rw [disjoint_iff.mp (hP₁_pdisj hne)] at hinf; exact hinf
        · have hinf : (P₂ i₁ ⊓ P₂ i₂).Adj u v := ⟨p1, p2⟩
          rw [disjoint_iff.mp (hP₂_pdisj hne)] at hinf; exact hinf
      · omega
      · omega
      · rcases hV1 with ⟨c1, hu1⟩ | ⟨c1, hu1⟩ | ⟨c1, hu1⟩ <;>
        rcases hV2 with ⟨c2, hu2⟩ | ⟨c2, hu2⟩ | ⟨c2, hu2⟩ <;> try omega
        · exact hne (lblH_injective (φ.injective (hu1.symm.trans hu2)))
        · exact hne (lblL_injective (φ.injective (hu1.symm.trans hu2)))
        · exact hne (sigmaLbl_injective hd_pos hds (φ.injective (hu1.symm.trans hu2)))
    have hld_disj : ∀ i : Fin s, Disjoint (lightC i) darkC := by
      intro i; rw [disjoint_iff]; ext ⟨r₁, u⟩ ⟨r₂, v⟩
      simp only [SimpleGraph.inf_adj, SimpleGraph.bot_adj, iff_false, not_and,
        lightC, darkC, threeRowLightCycle, threeRowDarkCycle]
      rintro (⟨rfl, hH1⟩ | ⟨rfl, hV1⟩) (⟨_, hH2⟩ | ⟨_, hV2⟩)
      · rcases hH1 with ⟨h0, p1⟩ | ⟨h1, p1⟩ | ⟨h2, p1⟩ <;>
        rcases hH2 with ⟨h0', p2⟩ | ⟨h1', p2⟩ | ⟨h2', p2⟩ <;> try omega
        · have hinf : (P₀ i ⊓ D₀).Adj u v := ⟨p1, p2⟩
          rw [disjoint_iff.mp (hP₀_disjF i)] at hinf; exact hinf
        · have hinf : (P₁ i ⊓ D₁).Adj u v := ⟨p1, p2⟩
          rw [disjoint_iff.mp (hP₁_disjF i)] at hinf; exact hinf
        · have hinf : (P₂ i ⊓ D).Adj u v := ⟨p1, p2⟩
          rw [disjoint_iff.mp (hP₂_disjD i)] at hinf; exact hinf
      · omega
      · omega
      · rcases hV1 with ⟨c1, hu1⟩ | ⟨c1, hu1⟩ | ⟨c1, hu1⟩ <;>
        rcases hV2 with ⟨c2, hnot⟩ | ⟨c2, hnot⟩ | ⟨c2, hnot⟩ <;> try omega
        · exact hnot i hu1
        · exact hnot i hu1
        · exact hnot i hu1
    intro c₁ c₂ hne
    cases c₁ using Fin.lastCases with
    | last =>
      cases c₂ using Fin.lastCases with
      | last => exact absurd rfl hne
      | cast i₂ => simp only [cycles3, Fin.lastCases_last, Fin.lastCases_castSucc]; exact (hld_disj i₂).symm
    | cast i₁ =>
      cases c₂ using Fin.lastCases with
      | last => simp only [cycles3, Fin.lastCases_last, Fin.lastCases_castSucc]; exact hld_disj i₁
      | cast i₂ => simp only [cycles3, Fin.lastCases_castSucc]; exact hlight_disj i₁ i₂ (fun h => hne (congrArg Fin.castSucc h))
  have hcycles3_sup : (⨆ c, cycles3 c) = SimpleGraph.cycleGraph 3 □ H := by
    ext ⟨r₁, u⟩ ⟨r₂, v⟩
    simp only [SimpleGraph.iSup_adj, SimpleGraph.boxProd_adj, cycleGraph3_adj_iff]
    constructor
    · rintro ⟨c, hc⟩
      cases c using Fin.lastCases with
      | last =>
        simp only [cycles3, Fin.lastCases_last, darkC, threeRowDarkCycle] at hc
        rcases hc with ⟨rfl, ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩⟩ | ⟨rfl, hV⟩
        · exact Or.inr ⟨hD₀_le h, rfl⟩
        · exact Or.inr ⟨hD₁_le h, rfl⟩
        · exact Or.inr ⟨hD_le h, rfl⟩
        · exact Or.inl ⟨by intro heq; subst heq; omega, rfl⟩
      | cast i =>
        simp only [cycles3, Fin.lastCases_castSucc, lightC, threeRowLightCycle] at hc
        rcases hc with ⟨rfl, ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩⟩ | ⟨rfl, hV⟩
        · exact Or.inr ⟨by rw [← hP₀_sup]; exact Or.inr ((SimpleGraph.iSup_adj ..).mpr ⟨i, h⟩), rfl⟩
        · exact Or.inr ⟨by rw [← hP₁_sup]; exact Or.inr ((SimpleGraph.iSup_adj ..).mpr ⟨i, h⟩), rfl⟩
        · exact Or.inr ⟨by rw [← hP₂_supH]; exact Or.inr ((SimpleGraph.iSup_adj ..).mpr ⟨i, h⟩), rfl⟩
        · exact Or.inl ⟨by intro heq; subst heq; omega, rfl⟩
    · rintro (⟨hne, rfl⟩ | ⟨hH, rfl⟩)
      · have hr1 := r₁.2; have hr2 := r₂.2
        have hne_val : r₁.1 ≠ r₂.1 := fun h => hne (Fin.ext h)
        by_cases h20 : (r₁.1 = 2 ∧ r₂.1 = 0) ∨ (r₁.1 = 0 ∧ r₂.1 = 2)
        · by_cases hex : ∃ i : Fin s, u = φ (lblH i)
          · rcases hex with ⟨i, hi⟩
            exact ⟨i.castSucc, by simp only [cycles3, Fin.lastCases_castSucc]; exact Or.inr ⟨rfl, Or.inl ⟨h20, hi⟩⟩⟩
          · push Not at hex
            exact ⟨Fin.last s, by simp only [cycles3, Fin.lastCases_last]; exact Or.inr ⟨rfl, Or.inl ⟨h20, hex⟩⟩⟩
        · by_cases h01 : (r₁.1 = 0 ∧ r₂.1 = 1) ∨ (r₁.1 = 1 ∧ r₂.1 = 0)
          · by_cases hex : ∃ i : Fin s, u = φ (lblL i)
            · rcases hex with ⟨i, hi⟩
              exact ⟨i.castSucc, by simp only [cycles3, Fin.lastCases_castSucc]; exact Or.inr ⟨rfl, Or.inr (Or.inl ⟨h01, hi⟩)⟩⟩
            · push Not at hex
              exact ⟨Fin.last s, by simp only [cycles3, Fin.lastCases_last]; exact Or.inr ⟨rfl, Or.inr (Or.inl ⟨h01, hex⟩)⟩⟩
          · have h12 : (r₁.1 = 1 ∧ r₂.1 = 2) ∨ (r₁.1 = 2 ∧ r₂.1 = 1) := by omega
            by_cases hex : ∃ i : Fin s, u = φ (sigmaLbl hd_pos hds i)
            · rcases hex with ⟨i, hi⟩
              exact ⟨i.castSucc, by simp only [cycles3, Fin.lastCases_castSucc]; exact Or.inr ⟨rfl, Or.inr (Or.inr ⟨h12, hi⟩)⟩⟩
            · push Not at hex
              exact ⟨Fin.last s, by simp only [cycles3, Fin.lastCases_last]; exact Or.inr ⟨rfl, Or.inr (Or.inr ⟨h12, hex⟩)⟩⟩
      · have hr1 := r₁.2
        by_cases h0 : r₁.1 = 0
        · rw [← hP₀_sup] at hH
          rcases hH with hD0 | hsup
          · exact ⟨Fin.last s, by simp only [cycles3, Fin.lastCases_last]; exact Or.inl ⟨rfl, Or.inl ⟨h0, hD0⟩⟩⟩
          · rcases (SimpleGraph.iSup_adj ..).mp hsup with ⟨i, hi⟩
            exact ⟨i.castSucc, by simp only [cycles3, Fin.lastCases_castSucc]; exact Or.inl ⟨rfl, Or.inl ⟨h0, hi⟩⟩⟩
        · by_cases h1 : r₁.1 = 1
          · rw [← hP₁_sup] at hH
            rcases hH with hD1 | hsup
            · exact ⟨Fin.last s, by simp only [cycles3, Fin.lastCases_last]; exact Or.inl ⟨rfl, Or.inr (Or.inl ⟨h1, hD1⟩)⟩⟩
            · rcases (SimpleGraph.iSup_adj ..).mp hsup with ⟨i, hi⟩
              exact ⟨i.castSucc, by simp only [cycles3, Fin.lastCases_castSucc]; exact Or.inl ⟨rfl, Or.inr (Or.inl ⟨h1, hi⟩)⟩⟩
          · have h2 : r₁.1 = 2 := by omega
            rw [← hP₂_supH] at hH
            rcases hH with hD2 | hsup
            · exact ⟨Fin.last s, by simp only [cycles3, Fin.lastCases_last]; exact Or.inl ⟨rfl, Or.inr (Or.inr ⟨h2, hD2⟩)⟩⟩
            · rcases (SimpleGraph.iSup_adj ..).mp hsup with ⟨i, hi⟩
              exact ⟨i.castSucc, by simp only [cycles3, Fin.lastCases_castSucc]; exact Or.inl ⟨rfl, Or.inr (Or.inr ⟨h2, hi⟩)⟩⟩
  let S₀V : Finset V := (S0Lbl s d).map φ.toEmbedding
  let F₀V : Equiv.Perm V := φ.symm.trans ((F0Lbl s d).trans φ)
  have hharvV : harvestedGraph S₀V F₀V = D₀ := by
    ext u v
    simp only [harvestedGraph, D₀, transportGraph, D0Lbl, S₀V, F₀V, Finset.mem_map,
      Equiv.toEmbedding_apply, Equiv.trans_apply]
    constructor
    · rintro ⟨hne, ⟨⟨x, hx, rfl⟩, rfl⟩ | ⟨⟨x, hx, rfl⟩, rfl⟩⟩
      · exact ⟨fun h => hne (by simpa using congrArg φ h), Or.inl ⟨by simpa using hx, by simp⟩⟩
      · exact ⟨fun h => hne (by simpa using congrArg φ h), Or.inr ⟨by simpa using hx, by simp⟩⟩
    · rintro ⟨hne, ⟨hx, hv⟩ | ⟨hx, hu⟩⟩
      · exact ⟨fun h => hne (congrArg φ.symm h), Or.inl ⟨⟨φ.symm u, hx, φ.apply_symm_apply u⟩, by rw [← hv, φ.apply_symm_apply]⟩⟩
      · exact ⟨fun h => hne (congrArg φ.symm h), Or.inr ⟨⟨φ.symm v, hx, φ.apply_symm_apply v⟩, by rw [← hu, φ.apply_symm_apply]⟩⟩
  have hS₀V_card : S₀V.card = s := by rw [Finset.card_map, S0Lbl_card]
  let hlightEq : Fin s ≃ {x // x ∈ S₀V} :=
    { toFun := fun i => ⟨φ (lblH i), Finset.mem_map.mpr ⟨lblH i, Finset.mem_image_of_mem _ (Finset.mem_univ i), rfl⟩⟩
      invFun := fun x =>
        match φ.symm x.1 with
        | Sum.inl i => i
        | _ => ⟨0, by omega⟩
      left_inv := fun i => by simp [lblH]
      right_inv := fun ⟨v, hv⟩ => by
        rcases Finset.mem_map.mp hv with ⟨x, hx, rfl⟩
        rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
        simp [lblH] }
  have hF₀V_pure : IsPureRowPermutation S₀V F₀V := by
    have h0 := F0Lbl_isPureRow s d
    constructor
    · intro x hx
      rcases Finset.mem_map.mp hx with ⟨a, ha, rfl⟩
      simp only [F₀V, Equiv.trans_apply]
      intro h; exact h0.1 a ha (by simpa using φ.injective h)
    · intro x hx
      have hx' : F0Lbl s d (φ.symm x) ≠ φ.symm x := by
        intro h; apply hx; simp only [F₀V, Equiv.trans_apply, h, φ.apply_symm_apply]
      obtain ⟨y, ⟨hy_not, ⟨z, hz⟩⟩, huniq⟩ := h0.2 (φ.symm x) hx'
      have hpow_conj : ∀ (t : ℤ) (w : V), (F₀V ^ t) w = φ ((F0Lbl s d ^ t) (φ.symm w)) := by
        intro t w
        induction t using Int.induction_on with
        | zero => simp
        | succ n ih =>
          have h1 : (n : ℤ) + 1 = 1 + (n : ℤ) := by omega
          rw [h1, zpow_add, Equiv.Perm.mul_apply, zpow_one, ih, zpow_add, Equiv.Perm.mul_apply, zpow_one]
          simp [F₀V]
        | pred n ih =>
          have h1 : -(n : ℤ) - 1 = (-1 : ℤ) + -(n : ℤ) := by omega
          rw [h1, zpow_add, zpow_neg_one, Equiv.Perm.mul_apply, ih, zpow_add, zpow_neg_one, Equiv.Perm.mul_apply]
          apply F₀V.injective
          have hL : F₀V (F₀V⁻¹ (φ ((F0Lbl s d ^ (-(n : ℤ))) (φ.symm w)))) =
              φ ((F0Lbl s d ^ (-(n : ℤ))) (φ.symm w)) := F₀V.apply_symm_apply _
          have hR : F₀V (φ ((F0Lbl s d)⁻¹ ((F0Lbl s d ^ (-(n : ℤ))) (φ.symm w)))) =
              φ ((F0Lbl s d ^ (-(n : ℤ))) (φ.symm w)) := by
            simp only [F₀V, Equiv.trans_apply, Equiv.symm_apply_apply]
            exact congrArg φ ((F0Lbl s d).apply_symm_apply _)
          exact hL.trans hR.symm
      refine ⟨φ y, ⟨fun hm => by
        rcases Finset.mem_map.mp hm with ⟨a, ha, hEq⟩
        exact hy_not (φ.injective hEq ▸ ha), ⟨z, by rw [hpow_conj, hz]⟩⟩, ?_⟩
      rintro w ⟨hw_not, ⟨t, ht⟩⟩
      rw [hpow_conj] at ht
      have hwy : φ.symm w = y := huniq (φ.symm w)
        ⟨fun hm => hw_not (Finset.mem_map.mpr ⟨φ.symm w, hm, φ.apply_symm_apply w⟩),
         ⟨t, by rw [← φ.symm_apply_apply ((F0Lbl s d ^ t) (φ.symm x)), ht]⟩⟩
      rw [← hwy, φ.apply_symm_apply]
  let hrow3 : PureRow0ProductDecomp 3 s (le_refl 3) H S₀V F₀V := {
    hcardS := hS₀V_card
    row0 := {
      validPerm := hF₀V_pure
      harvested_le := hharvV ▸ hD₀_le
      paths := fun x => P₀ (hlightEq.symm x)
      isPath := fun x => by
        have hx := hP₀_path (hlightEq.symm x)
        have h1 : φ (lblH (hlightEq.symm x)) = x.1 :=
          congrArg Subtype.val (hlightEq.apply_symm_apply x)
        have h2 : φ (lblL (hlightEq.symm x)) = F₀V x.1 := by
          rw [← h1]; simp [F₀V, F0Lbl, lblH, lblL]
        rwa [h1, h2] at hx
      disjoint_harvested := fun x => hharvV ▸ hP₀_disjF (hlightEq.symm x)
      pairwiseDisjoint := fun x y hxy => hP₀_pdisj (fun h => hxy (hlightEq.symm.injective h))
      partition_eq := by
        rw [hharvV, ← hP₀_sup]
        congr 1; ext u v
        simp only [SimpleGraph.iSup_adj]
        exact ⟨fun ⟨x, hx⟩ => ⟨hlightEq.symm x, hx⟩, fun ⟨i, hi⟩ => ⟨hlightEq i, by simpa using hi⟩⟩
    }
    decomp := {
      cycles := cycles3
      isCycle := fun c => by
        cases c using Fin.lastCases with
        | last => simp only [cycles3, Fin.lastCases_last]; exact threeRowDarkCycle_isHamilton hd_pos hds hn φ
        | cast i => simp only [cycles3, Fin.lastCases_castSucc]; exact threeRowLightCycle_isHamilton (hP₀_path i) (hP₁_path i) (hP₂_path i)
      pairwiseDisjoint := hcycles3_disj
      iSup_eq := hcycles3_sup
    }
    lightEquiv := hlightEq
    row0_light_horiz := fun i u v => by
      simp only [cycles3, Fin.lastCases_castSucc, Equiv.symm_apply_apply]
      constructor
      · rintro (⟨_, ⟨_, h⟩ | ⟨h1, _⟩ | ⟨h2, _⟩⟩ | ⟨_, hV⟩)
        · exact h
        · simp at h1
        · simp at h2
        · simp at hV
      · intro h; exact Or.inl ⟨rfl, Or.inl ⟨rfl, h⟩⟩
    row0_dark_horiz := fun u v => by
      rw [hharvV]
      simp only [cycles3, Fin.lastCases_last]
      constructor
      · rintro (⟨_, ⟨_, h⟩ | ⟨h1, _⟩ | ⟨h2, _⟩⟩ | ⟨_, hV⟩)
        · exact h
        · simp at h1
        · simp at h2
        · simp at hV
      · intro h; exact Or.inl ⟨rfl, Or.inl ⟨rfl, h⟩⟩
    cut_in_light := fun i u => by
      simp only [cycles3, Fin.lastCases_castSucc]
      constructor
      · rintro (⟨h, _⟩ | ⟨_, ⟨_, hu⟩ | ⟨hc, _⟩ | ⟨hc, _⟩⟩)
        · have := congrArg Fin.val h; simp at this
        · exact hu
        · simp at hc
        · simp at hc
      · intro hu; exact Or.inr ⟨rfl, Or.inl ⟨Or.inl ⟨rfl, rfl⟩, hu⟩⟩
    cut_out_light := fun i u => by
      simp only [cycles3, Fin.lastCases_castSucc]
      have hF0i : F₀V (hlightEq i).1 = φ (lblL i) := by
        simp [hlightEq, F₀V, F0Lbl, lblH, lblL]
      rw [hF0i]
      constructor
      · rintro (⟨h, _⟩ | ⟨_, ⟨hc, _⟩ | ⟨_, hu⟩ | ⟨hc, _⟩⟩)
        · have := congrArg Fin.val h; simp at this
        · simp at hc
        · exact hu
        · simp at hc
      · intro hu; exact Or.inr ⟨rfl, Or.inr (Or.inl ⟨Or.inl ⟨rfl, rfl⟩, hu⟩)⟩
  }
  intro m hm_odd hm3
  obtain ⟨k, hk⟩ := hm_odd
  have heq : 3 + 2 * (k - 1) = m := by omega
  rw [← heq]
  exact lem_6_1_reversible_pair_lift_proved 3 s ⟨1, rfl⟩ (le_refl 3) H S₀V F₀V hrow3 (k - 1)

end Bermond
