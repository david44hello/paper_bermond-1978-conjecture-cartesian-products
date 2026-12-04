-- Copyright (C) Dave Goel 2026--now.
-- SPDX-License-Identifier: Apache-2.0
module

public import Bermond.Defs.NearComplete
public import Bermond.Proofs.Sec1Prelims
public import Mathlib.Data.List.Nodup
public import Mathlib.GroupTheory.Perm.Cycle.Basic
public import Mathlib.Tactic.Linarith

/-!
# Section 6.1: Harvested Linear Forest and Reversible Pair Lift

Unconditional proofs (zero external hypotheses) of:
- `claim_6_harvested_linear_forest_proved` (`claim_6_harvested_linear_forest`)
- `lem_6_1_reversible_pair_lift_proved` (`lem_6_1_reversible_pair_lift`)

Also provides the reusable `isHamiltonCycleGraph_of_list` helper constructing an
explicit `IsHamiltonCycleGraph` from a nodup spanning vertex list with exact
cyclic adjacency.
-/

@[expose] public section

namespace Bermond

/-! ## General Helper: Hamilton Cycle Graph from a Cyclic Vertex List -/

/-- If `L : List V` is a nodup list containing every vertex of `V` (`3 ≤ |V|`)
such that a simple graph `C` has edges precisely between consecutive cyclic
entries of `L`, then `IsHamiltonCycleGraph C`. -/
theorem isHamiltonCycleGraph_of_list {V : Type*} [Fintype V] [DecidableEq V]
    {C : SimpleGraph V} (L : List V)
    (hcard : 3 ≤ Fintype.card V)
    (hnodup : L.Nodup)
    (hmem : ∀ v : V, v ∈ L)
    (hadj : ∀ (i j : Fin L.length),
      C.Adj (L.get i) (L.get j) ↔
        (SimpleGraph.cycleGraph L.length).Adj i j) :
    IsHamiltonCycleGraph C := by
  have hlen : L.length = Fintype.card V := by
    have hto : L.toFinset = Finset.univ := by
      ext v; simp [hmem v]
    rw [← List.toFinset_card_of_nodup hnodup, hto, Finset.card_univ]
  have hget_inj : Function.Injective L.get := List.nodup_iff_injective_get.mp hnodup
  have hget_surj : Function.Surjective L.get := by
    intro v
    obtain ⟨i, hi, hget⟩ := List.mem_iff_getElem.mp (hmem v)
    exact ⟨⟨i, hi⟩, hget⟩
  let eL : Fin L.length ≃ V := Equiv.ofBijective L.get ⟨hget_inj, hget_surj⟩
  let eC : Fin (Fintype.card V) ≃ Fin L.length := finCongr hlen.symm
  refine ⟨hcard, ⟨{
    toEquiv := eC.trans eL
    map_rel_iff' := by
      intro a b
      change C.Adj (L.get (eC a)) (L.get (eC b)) ↔ (SimpleGraph.cycleGraph (Fintype.card V)).Adj a b
      rw [hadj (eC a) (eC b)]
      have hiso : ∀ {n₁ n₂ : ℕ} (h : n₁ = n₂) (x y : Fin n₁),
          (SimpleGraph.cycleGraph n₂).Adj (finCongr h x) (finCongr h y) ↔
          (SimpleGraph.cycleGraph n₁).Adj x y := by
        intro n₁ n₂ h; subst h; intro x y; rfl
      exact hiso hlen.symm a b
  }⟩⟩

/-- If `C` is a `2`-regular graph on `V` (`3 ≤ |V|`) and `L` is a nodup spanning
list of `V` where every consecutive cyclic pair `(L[i], L[i + 1])` is adjacent
in `C`, then `IsHamiltonCycleGraph C` (no need to prove the converse direction
of adjacency by hand!). -/
theorem isHamiltonCycleGraph_of_list_deg2 {V : Type*} [Fintype V] [DecidableEq V]
    {C : SimpleGraph V} (L : List V)
    (hcard : 3 ≤ Fintype.card V)
    (hdeg2 : ∀ v : V, (C.neighborSet v).ncard = 2)
    (hnodup : L.Nodup)
    (hmem : ∀ v : V, v ∈ L)
    (hstep : ∀ i : Fin L.length,
      haveI : NeZero L.length := ⟨by
        have hlen : L.length = Fintype.card V := by
          have hto : L.toFinset = Finset.univ := by ext v; simp [hmem v]
          rw [← List.toFinset_card_of_nodup hnodup, hto, Finset.card_univ]
        omega⟩
      C.Adj (L.get i) (L.get (i + 1))) :
    IsHamiltonCycleGraph C := by
  have hlen : L.length = Fintype.card V := by
    have hto : L.toFinset = Finset.univ := by ext v; simp [hmem v]
    rw [← List.toFinset_card_of_nodup hnodup, hto, Finset.card_univ]
  have hlen3 : 3 ≤ L.length := by omega
  let _ : NeZero L.length := ⟨by omega⟩
  have hget_inj : Function.Injective L.get := List.nodup_iff_injective_get.mp hnodup
  -- First show `cycleGraph L.length` maps into `C`:
  have hfwd : ∀ i j : Fin L.length,
      (SimpleGraph.cycleGraph L.length).Adj i j → C.Adj (L.get i) (L.get j) := by
    intro i j hij
    obtain ⟨k, hk⟩ : ∃ k, L.length = k + 2 := ⟨L.length - 2, by omega⟩
    have hdiff : i - j = 1 ∨ j - i = 1 := by
      have hsub : ∀ {m : ℕ} [NeZero m] (hm : m = k + 2) (a b : Fin m),
          (SimpleGraph.cycleGraph m).Adj a b → a - b = 1 ∨ b - a = 1 := by
        intro m _ hm; subst hm; intro a b h; exact SimpleGraph.cycleGraph_adj.mp h
      exact hsub hk i j hij
    rcases hdiff with h1 | h2
    · have hi : i = j + 1 := by
        have := congrArg (fun x => x + j) h1
        simpa [sub_add_cancel, add_comm] using this
      rw [hi]
      exact (hstep j).symm
    · have hj : j = i + 1 := by
        have := congrArg (fun x => x + i) h2
        simpa [sub_add_cancel, add_comm] using this
      rw [hj]
      exact hstep i
  -- Since both `cycleGraph` and `C` have neighborSet cardinality 2, equality holds!
  refine isHamiltonCycleGraph_of_list L hcard hnodup hmem ?_
  intro i j
  constructor
  · intro hadjC
    -- The `2` cycleGraph-neighbors of `i` map injectively into `C.neighborSet (L.get i)`,
    -- which also has cardinality `2`, so they exhaust `C.neighborSet (L.get i)`!
    let S₁ : Set V := L.get '' (SimpleGraph.cycleGraph L.length).neighborSet i
    let S₂ : Set V := C.neighborSet (L.get i)
    have hsub : S₁ ⊆ S₂ := by
      rintro _ ⟨u, hu, rfl⟩
      exact hfwd i u hu
    have hcard1 : S₁.ncard = 2 := by
      rw [Set.ncard_image_of_injective _ hget_inj]
      exact cycleGraph_neighborSet_ncard hlen3 i
    have hcard2 : S₂.ncard = 2 := hdeg2 (L.get i)
    have heq : S₁ = S₂ := Set.eq_of_subset_of_ncard_le hsub (by omega) (Set.toFinite S₂)
    have hmemS1 : L.get j ∈ S₁ := by rw [heq]; exact hadjC
    rcases hmemS1 with ⟨u, hu, huj⟩
    exact hget_inj huj ▸ hu
  · exact hfwd i j

/-! ## Proof of `claim_6_harvested_linear_forest` -/

private theorem harvestedDigraph_transGen_pow {V : Type*} [Fintype V]
    (S : Finset V) (F : Equiv.Perm V) {u v : V}
    (h : Relation.TransGen (harvestedDigraph S F).Adj u v) :
    ∃ k : ℕ, 1 ≤ k ∧ (F ^ k) u = v ∧ ∀ j : ℕ, j < k → (F ^ j) u ∈ S := by
  induction h with
  | single huv =>
    rcases huv with ⟨_, huS, rfl⟩
    refine ⟨1, le_refl 1, by simp, fun j hj => ?_⟩
    have hj0 : j = 0 := by omega
    subst hj0
    simpa using huS
  | tail _ hbc ih =>
    rcases ih with ⟨k, hk, hpow, hall⟩
    rcases hbc with ⟨_, hbS, rfl⟩
    refine ⟨k + 1, by omega, ?_, fun j hj => ?_⟩
    · rw [pow_succ', Equiv.Perm.mul_apply, hpow]
    · by_cases hjk : j < k
      · exact hall j hjk
      · have heq : j = k := by omega
        subst heq
        rwa [hpow]

private theorem pow_zpow_mod_of_pow_eq {V : Type*} (F : Equiv.Perm V) {v : V} {k : ℕ}
    (hk : 1 ≤ k) (hpow : (F ^ k) v = v) :
    ∀ z : ℤ, (F ^ z) v = (F ^ (z.natMod k)) v := by
  have hmul : ∀ m : ℕ, (F ^ (k * m)) v = v := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.mul_succ, pow_add, Equiv.Perm.mul_apply, hpow, ih]
  intro z
  have hk_pos : (0 : ℤ) < (k : ℤ) := by exact_mod_cast (by omega : 0 < k)
  have hmod_eq : z = (k : ℤ) * (z / (k : ℤ)) + ((z.natMod k : ℕ) : ℤ) := by
    have h1 : (z % (k : ℤ)) = ((z.natMod k : ℕ) : ℤ) := by
      rw [Int.natMod]
      have hnn : 0 ≤ z % (k : ℤ) := Int.emod_nonneg z (ne_of_gt hk_pos)
      exact (Int.toNat_of_nonneg hnn).symm
    rw [← h1]
    have hdiv := Int.emod_add_mul_ediv z (k : ℤ)
    linarith
  have hzm : ∀ q : ℤ, (F ^ ((k : ℤ) * q)) v = v := by
    intro q
    induction q using Int.induction_on with
    | zero => simp
    | succ n ih =>
      have : (k : ℤ) * ((n : ℤ) + 1) = (k : ℤ) * (n : ℤ) + (k : ℤ) := by ring
      rw [this, zpow_add, Equiv.Perm.mul_apply, zpow_natCast, hpow, ih]
    | pred n ih =>
      have : (k : ℤ) * (-(n : ℤ) - 1) = (k : ℤ) * (-(n : ℤ)) - (k : ℤ) := by ring
      rw [this, zpow_sub, Equiv.Perm.mul_apply]
      have hinv : ((F ^ (k : ℤ))⁻¹ : Equiv.Perm V) v = v := by
        rw [zpow_natCast]
        have h' := congrArg (fun u => ((F ^ k)⁻¹ : Equiv.Perm V) u) hpow
        simpa using h'.symm
      rw [hinv, ih]
  conv_lhs => rw [hmod_eq, add_comm, zpow_add, Equiv.Perm.mul_apply, hzm, zpow_natCast]

/-- Proof of `claim_6_harvested_linear_forest`. -/
theorem claim_6_harvested_linear_forest_proved {V : Type} [Fintype V] [DecidableEq V]
    (S : Finset V) (F : Equiv.Perm V) (hF : IsPureRowPermutation S F) :
    (∀ v : V, ¬ Relation.TransGen (harvestedDigraph S F).Adj v v) ∧
    (harvestedDigraph S F).IsOriented ∧
    IsLinearForest (harvestedGraph S F) ∧
    (harvestedGraph S F).edgeSet.ncard = S.card := by
  have hacyc_dir : ∀ v : V, ¬ Relation.TransGen (harvestedDigraph S F).Adj v v := by
    intro v hcyc
    obtain ⟨k, hk, hpow, hall⟩ := harvestedDigraph_transGen_pow S F hcyc
    have hvS : v ∈ S := by simpa using hall 0 (by omega)
    have hFv : F v ≠ v := hF.1 v hvS
    obtain ⟨y, ⟨hy_notS, hsame⟩, _⟩ := hF.2 v hFv
    rcases hsame with ⟨z, rfl⟩
    rw [pow_zpow_mod_of_pow_eq F hk hpow z] at hy_notS
    have hlt : z.natMod k < k := by
      have hk_pos : (0 : ℤ) < (k : ℤ) := by exact_mod_cast (by omega : 0 < k)
      have h1 : z % (k : ℤ) < (k : ℤ) := Int.emod_lt_of_pos z hk_pos
      have h2 : 0 ≤ z % (k : ℤ) := Int.emod_nonneg z (ne_of_gt hk_pos)
      rw [Int.natMod]
      omega
    exact hy_notS (hall (z.natMod k) hlt)
  have horient : (harvestedDigraph S F).IsOriented := by
    intro u v huv hvu
    exact hacyc_dir u (Relation.TransGen.tail (Relation.TransGen.single huv) hvu)
  have hdeg2 : ∀ v a b c : V,
      (harvestedGraph S F).Adj v a →
      (harvestedGraph S F).Adj v b →
      (harvestedGraph S F).Adj v c →
      a = b ∨ a = c ∨ b = c := by
    have hnbr : ∀ v w : V, (harvestedGraph S F).Adj v w → w = F v ∨ w = F.symm v := by
      intro v w h
      rcases h.2 with ⟨_, rfl⟩ | ⟨_, hEq⟩
      · exact Or.inl rfl
      · right; exact F.eq_symm_apply.mpr hEq.symm
    intro v a b c ha hb hc
    rcases hnbr v a ha with rfl | rfl <;>
    rcases hnbr v b hb with rfl | rfl <;>
    rcases hnbr v c hc with rfl | rfl <;>
    tauto
  have hacyc_undir : (harvestedGraph S F).IsAcyclic := by
    intro v c hc
    have hstep_dir : ∀ {a b : V}, (harvestedGraph S F).Adj a b →
        (harvestedDigraph S F).Adj a b ∨ (harvestedDigraph S F).Adj b a := by
      intro a b ⟨hne, h⟩
      rcases h with ⟨haS, rfl⟩ | ⟨hbS, rfl⟩
      · exact Or.inl ⟨hne, haS, rfl⟩
      · exact Or.inr ⟨hne.symm, hbS, rfl⟩
    have hout_uniq : ∀ {a b₁ b₂ : V},
        (harvestedDigraph S F).Adj a b₁ → (harvestedDigraph S F).Adj a b₂ → b₁ = b₂ := by
      intro a b₁ b₂ h1 h2; rw [h1.2.2, h2.2.2]
    have hin_uniq : ∀ {a₁ a₂ b : V},
        (harvestedDigraph S F).Adj a₁ b → (harvestedDigraph S F).Adj a₂ b → a₁ = a₂ := by
      intro a₁ a₂ b h1 h2; exact F.injective (h1.2.2.symm.trans h2.2.2)
    have hfwd : ∀ {a b d : V} (hab : (harvestedGraph S F).Adj a b)
        (w : (harvestedGraph S F).Walk b d),
        (SimpleGraph.Walk.cons hab w).IsTrail →
        (harvestedDigraph S F).Adj a b →
        Relation.TransGen (harvestedDigraph S F).Adj a d := by
      intro a b d hab w
      induction w generalizing a with
      | nil => intro _ hf; exact Relation.TransGen.single hf
      | @cons b e d hbe w' ih =>
        intro htr hf1
        have hne_ae : a ≠ e := by
          intro heq
          subst heq
          have hnodup := htr.edges_nodup
          simp only [SimpleGraph.Walk.edges_cons, List.nodup_cons, List.mem_cons] at hnodup
          exact hnodup.1 (Or.inl Sym2.eq_swap)
        have hf2 : (harvestedDigraph S F).Adj b e := by
          rcases hstep_dir hbe with hf2 | hb2
          · exact hf2
          · exact absurd (hin_uniq hf1 hb2) hne_ae
        exact Relation.TransGen.head hf1 (ih hbe htr.of_cons hf2)
    have hbwd : ∀ {a b d : V} (hab : (harvestedGraph S F).Adj a b)
        (w : (harvestedGraph S F).Walk b d),
        (SimpleGraph.Walk.cons hab w).IsTrail →
        (harvestedDigraph S F).Adj b a →
        Relation.TransGen (harvestedDigraph S F).Adj d a := by
      intro a b d hab w
      induction w generalizing a with
      | nil => intro _ hb; exact Relation.TransGen.single hb
      | @cons b e d hbe w' ih =>
        intro htr hb1
        have hne_ae : a ≠ e := by
          intro heq
          subst heq
          have hnodup := htr.edges_nodup
          simp only [SimpleGraph.Walk.edges_cons, List.nodup_cons, List.mem_cons] at hnodup
          exact hnodup.1 (Or.inl Sym2.eq_swap)
        have hb2 : (harvestedDigraph S F).Adj e b := by
          rcases hstep_dir hbe with hf2 | hb2
          · exact absurd (hout_uniq hb1 hf2) hne_ae
          · exact hb2
        exact Relation.TransGen.tail (ih hbe htr.of_cons hb2) hb1
    cases c with
    | nil => exact hc.ne_nil rfl
    | @cons _ b _ hvb w' =>
      rcases hstep_dir hvb with hf | hb
      · exact hacyc_dir v (hfwd hvb w' hc.isTrail hf)
      · exact hacyc_dir v (hbwd hvb w' hc.isTrail hb)
  refine ⟨hacyc_dir, horient, ⟨hacyc_undir, hdeg2⟩, ?_⟩
  let f : {x // x ∈ S} → Sym2 V := fun x => s(x.1, F x.1)
  have hf_inj : Function.Injective f := by
    intro x y hxy
    rw [Sym2.eq_iff] at hxy
    rcases hxy with ⟨h1, _⟩ | ⟨h1, h2⟩
    · exact Subtype.ext h1
    · exfalso
      have hdx : (harvestedDigraph S F).Adj x.1 y.1 :=
        ⟨fun heq => hF.1 x.1 x.2 (h2.trans heq.symm), x.2, h2.symm⟩
      have hdy : (harvestedDigraph S F).Adj y.1 x.1 :=
        ⟨fun heq => hF.1 y.1 y.2 (h1.symm.trans heq.symm), y.2, h1⟩
      exact horient x.1 y.1 hdx hdy
  have hrange : (harvestedGraph S F).edgeSet = Set.range f := by
    ext e
    induction e using Sym2.ind with
    | _ u v =>
      simp only [SimpleGraph.mem_edgeSet, harvestedGraph, Set.mem_range]
      constructor
      · rintro ⟨_, ⟨huS, rfl⟩ | ⟨hvS, rfl⟩⟩
        · exact ⟨⟨u, huS⟩, rfl⟩
        · exact ⟨⟨v, hvS⟩, Sym2.eq_swap⟩
      · rintro ⟨⟨x, hxS⟩, hEq⟩
        rw [Sym2.eq_iff] at hEq
        rcases hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨(hF.1 x hxS).symm, Or.inl ⟨hxS, rfl⟩⟩
        · exact ⟨hF.1 x hxS, Or.inr ⟨hxS, rfl⟩⟩
  rw [hrange, Set.ncard_range_of_injective hf_inj, Nat.card_eq_fintype_card, Fintype.card_coe]

end Bermond
