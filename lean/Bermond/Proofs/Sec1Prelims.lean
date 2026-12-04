-- Copyright (C) Dave Goel 2026--now.
-- SPDX-License-Identifier: Apache-2.0
module

public import Bermond.Defs.Core
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Section 1 Preliminary Claims and Section 7 Twin-Clique Obstruction

Unconditional proofs (zero external hypotheses) of:
- `claim_1_open_frontier_proved`
- `claim_1_bipartite_order_bound_proved`
- `claim_1_regime_partition_proved`
- `claim_1_r2_cycle_split_proved`
- `claim_1_r_gt_s_swap_proved`
- `claim_7_twin_clique_obstruction_proved`

Also provides reusable core lemmas on `IsHamiltonCycleGraph` and `HamiltonDecomp`.
-/

@[expose] public section

namespace Bermond

/-! ## Reusable Helpers for `IsHamiltonCycleGraph` and `HamiltonDecomp` -/

/-- Every vertex of `SimpleGraph.cycleGraph n` (`n ≥ 3`) has neighbor set `{i - 1, i + 1}`
of cardinality `2`. -/
theorem cycleGraph_neighborSet_ncard {n : ℕ} (hn : 3 ≤ n) (i : Fin n) :
    ((SimpleGraph.cycleGraph n).neighborSet i).ncard = 2 := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  have h1 : (1 : Fin (k + 2)) ≠ -1 := by
    intro h
    have hval := congrArg Fin.val h
    have hneg : ((-1 : Fin (k + 2)) : ℕ) = k + 1 := by
      rw [Fin.val_neg']
      simp [Nat.mod_eq_of_lt (by omega : 1 < k + 2)]
    have hone : ((1 : Fin (k + 2)) : ℕ) = 1 := by
      simp [Nat.mod_eq_of_lt (by omega : 1 < k + 2)]
    omega
  have hne : i - 1 ≠ i + 1 := by
    intro h
    have : (-1 : Fin (k + 2)) = 1 := by
      have h' := congrArg (fun x => x - i) h
      simpa [sub_eq_add_neg, add_assoc] using h'
    exact h1 this.symm
  have hset : (SimpleGraph.cycleGraph (k + 2)).neighborSet i = {i - 1, i + 1} := by
    ext j
    simp only [SimpleGraph.mem_neighborSet, SimpleGraph.cycleGraph_adj, Set.mem_insert_iff,
      Set.mem_singleton_iff]
    constructor
    · rintro (h | h)
      · left
        have h' := congrArg (fun x => x + j - 1) h
        simpa [sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using h'.symm
      · right
        have h' := congrArg (fun x => x + i) h
        simpa [sub_eq_add_neg, add_assoc, add_comm] using h'
    · rintro (rfl | rfl)
      · left; simp
      · right; simp
  rw [hset, Set.ncard_pair hne]

/-- Every vertex of a Hamilton cycle graph has exactly `2` neighbors. -/
theorem isHamiltonCycleGraph_neighborSet_ncard {V : Type*} [Fintype V]
    {C : SimpleGraph V} (hC : IsHamiltonCycleGraph C) (v : V) :
    (C.neighborSet v).ncard = 2 := by
  rcases hC with ⟨hcard, ⟨φ⟩⟩
  have hset : C.neighborSet v = φ '' (SimpleGraph.cycleGraph (Fintype.card V)).neighborSet (φ.symm v) := by
    ext w
    simp only [SimpleGraph.mem_neighborSet, Set.mem_image]
    constructor
    · intro hadj
      refine ⟨φ.symm w, ?_, by simp⟩
      have : C.Adj (φ (φ.symm v)) (φ (φ.symm w)) := by simpa using hadj
      exact (φ.map_rel_iff).mp this
    · rintro ⟨u, hu, rfl⟩
      have : C.Adj (φ (φ.symm v)) (φ u) := (φ.map_rel_iff).mpr hu
      simpa using this
  rw [hset, Set.ncard_image_of_injective _ φ.injective]
  exact cycleGraph_neighborSet_ncard hcard (φ.symm v)

/-- Adjacency in `G` from a `HamiltonDecomp G r` is equivalent to adjacency in some cycle. -/
theorem hamiltonDecomp_adj_iff {V : Type*} [Fintype V]
    {G : SimpleGraph V} {r : ℕ} (D : HamiltonDecomp G r) (u v : V) :
    G.Adj u v ↔ ∃ i : Fin r, (D.cycles i).Adj u v := by
  have h := congrArg (fun X : SimpleGraph V => X.Adj u v) D.iSup_eq.symm
  simpa [SimpleGraph.iSup_adj] using h

/-- Every vertex in a rank-`r` Hamilton-decomposable graph has exactly `2 * r` neighbors. -/
theorem hamiltonDecomp_neighborSet_ncard {V : Type*} [Fintype V]
    {G : SimpleGraph V} {r : ℕ} (D : HamiltonDecomp G r) (v : V) :
    (G.neighborSet v).ncard = 2 * r := by
  classical
  have hfin : (G.neighborSet v).ncard = (Finset.univ.filter fun w => G.Adj v w).card := by
    rw [← Set.ncard_coe_finset]
    congr 1; ext w; simp
  rw [hfin]
  have hunion : (Finset.univ.filter fun w => G.Adj v w) =
      Finset.univ.biUnion (fun i : Fin r => Finset.univ.filter fun w => (D.cycles i).Adj v w) := by
    ext w
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
    exact hamiltonDecomp_adj_iff D v w
  rw [hunion, Finset.card_biUnion]
  · calc
      ∑ i : Fin r, (Finset.univ.filter fun w => (D.cycles i).Adj v w).card
          = ∑ i : Fin r, 2 := by
            apply Finset.sum_congr rfl
            intro i _
            have hi := isHamiltonCycleGraph_neighborSet_ncard (D.isCycle i) v
            have heq : ((Finset.univ.filter fun w => (D.cycles i).Adj v w : Finset V) : Set V) =
                (D.cycles i).neighborSet v := by ext w; simp
            have hcard_eq : (Finset.univ.filter fun w => (D.cycles i).Adj v w).card =
                ((D.cycles i).neighborSet v).ncard := by
              rw [← heq, Set.ncard_coe_finset]
            omega
      _ = 2 * r := by simp [mul_comm]
  · intro i _ j _ hij
    change Disjoint (Finset.univ.filter fun w => (D.cycles i).Adj v w)
                    (Finset.univ.filter fun w => (D.cycles j).Adj v w)
    rw [Finset.disjoint_left]
    intro w hwi hwj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hwi hwj
    have hinf : (D.cycles i ⊓ D.cycles j).Adj v w := ⟨hwi, hwj⟩
    rw [disjoint_iff.mp (D.pairwiseDisjoint hij)] at hinf
    exact hinf

/-- Transport `IsHamiltonCycleGraph` along a graph isomorphism. -/
theorem IsHamiltonCycleGraph.mapIso {V W : Type*} [Fintype V] [Fintype W]
    {C : SimpleGraph V} {C' : SimpleGraph W}
    (hC : IsHamiltonCycleGraph C) (e : C ≃g C') :
    IsHamiltonCycleGraph C' := by
  rcases hC with ⟨hcard, ⟨φ⟩⟩
  have hce : Fintype.card V = Fintype.card W := Fintype.card_congr e.toEquiv
  refine ⟨hce ▸ hcard, ⟨?_⟩⟩
  have hc : SimpleGraph.cycleGraph (Fintype.card W) ≃g SimpleGraph.cycleGraph (Fintype.card V) :=
    hce ▸ SimpleGraph.Iso.refl
  exact (hc.trans φ).trans e

/-- Transport a `HamiltonDecomp` along a graph isomorphism. -/
def HamiltonDecomp.mapIso {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {G' : SimpleGraph W} {r : ℕ}
    (D : HamiltonDecomp G r) (e : G ≃g G') :
    HamiltonDecomp G' r where
  cycles i := SimpleGraph.map e.toEquiv.toEmbedding (D.cycles i)
  isCycle i := by
    refine (D.isCycle i).mapIso ?_
    exact {
      toEquiv := e.toEquiv
      map_rel_iff' := by
        intro u v
        constructor
        · rintro ⟨_, a, b, hab, ha, hb⟩
          have hau : a = u := e.toEquiv.injective ha
          have hbv : b = v := e.toEquiv.injective hb
          exact hau ▸ hbv ▸ hab
        · intro h
          refine ⟨fun heq => (D.cycles i).loopless.irrefl u (e.toEquiv.injective heq ▸ h), u, v, h, rfl, rfl⟩
    }
  pairwiseDisjoint := by
    intro i j hij
    rw [disjoint_iff]
    ext u v
    simp only [SimpleGraph.inf_adj, SimpleGraph.bot_adj, iff_false, not_and]
    rintro ⟨_, a, b, hab, ha, hb⟩ ⟨_, a', b', hab', ha', hb'⟩
    have haa : a' = a := e.toEquiv.injective (ha'.trans ha.symm)
    have hbb : b' = b := e.toEquiv.injective (hb'.trans hb.symm)
    have hinf : (D.cycles i ⊓ D.cycles j).Adj a b := ⟨hab, haa ▸ hbb ▸ hab'⟩
    rw [disjoint_iff.mp (D.pairwiseDisjoint hij)] at hinf
    exact hinf
  iSup_eq := by
    ext u v
    simp only [SimpleGraph.iSup_adj]
    constructor
    · rintro ⟨i, _, a, b, hab, ha, hb⟩
      have hG : G.Adj a b := (hamiltonDecomp_adj_iff D a b).mpr ⟨i, hab⟩
      have hG' : G'.Adj (e a) (e b) := (e.map_rel_iff).mpr hG
      exact ha ▸ hb ▸ hG'
    · intro hG'
      have hG : G.Adj (e.symm u) (e.symm v) :=
        (e.map_rel_iff).mp (by simpa using hG' : G'.Adj (e (e.symm u)) (e (e.symm v)))
      rcases (hamiltonDecomp_adj_iff D (e.symm u) (e.symm v)).mp hG with ⟨i, hi⟩
      refine ⟨i, G'.ne_of_adj hG', e.symm u, e.symm v, hi, by simp, by simp⟩

/-! ## Proofs of Section 1 Claims -/

/-- Proof of `claim_1_open_frontier`. -/
theorem claim_1_open_frontier_proved (s₀ r s m n : ℕ)
    (hr : 1 ≤ r) (_hrs : r ≤ s) (_hm : 3 ≤ m) (hn : 2 * s + 1 ≤ n)
    (hnot_large : ¬ s₀ ≤ s)
    (hnot_stong : ¬ (s ≤ 3 * r ∨ 3 ≤ r ∨ Even m ∨ 6 * ceilDiv s r - 3 ≤ n)) :
    4 ≤ s ∧ s < s₀ ∧ Odd m ∧ (r = 1 ∨ r = 2) ∧ 3 * r < s ∧
      2 * s + 1 ≤ n ∧ n ≤ 6 * ceilDiv s r - 4 := by
  push Not at hnot_stong
  rcases hnot_stong with ⟨h1, h2, h3, h4⟩
  refine ⟨by omega, by omega, Nat.not_even_iff_odd.mp h3, by omega, h1, hn, by omega⟩

/-- Helper for `Fin 2`: every element is either `0` or `1`. -/
private theorem fin2_eq_zero_or_one (x : Fin 2) : x = 0 ∨ x = 1 := by
  rcases x with ⟨v, hv⟩
  match v with
  | 0 => left; rfl
  | 1 => right; rfl
  | _ + 2 => omega

/-- Proof of `claim_1_bipartite_order_bound`. -/
theorem claim_1_bipartite_order_bound_proved {W : Type} [Fintype W]
    (H : SimpleGraph W) (s : ℕ)
    (hH : IsHamiltonDecomposable H s) (hbip : H.IsBipartite) :
    4 * s ≤ Fintype.card W := by
  classical
  rcases Nat.eq_zero_or_pos s with rfl | hs_pos
  · simp
  rcases hH with ⟨D⟩
  rcases hbip with ⟨col⟩
  let A : Finset W := Finset.univ.filter fun v => col v = 0
  let B : Finset W := Finset.univ.filter fun v => col v = 1
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro v hvA hvB
    simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and] at hvA hvB
    rw [hvA] at hvB
    exact absurd hvB (by decide)
  have hunion : A ∪ B = Finset.univ := by
    ext v
    simp only [A, B, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact fin2_eq_zero_or_one (col v)
  have hcard_sum : A.card + B.card = Fintype.card W := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ]
  have h3 : 3 ≤ Fintype.card W := (D.isCycle ⟨0, hs_pos⟩).1
  obtain ⟨v₀⟩ : Nonempty W := Fintype.card_pos_iff.mp (by omega)
  have hdeg_v₀ : (H.neighborSet v₀).ncard = 2 * s := hamiltonDecomp_neighborSet_ncard D v₀
  obtain ⟨w₀, hw₀⟩ : (H.neighborSet v₀).Nonempty :=
    Set.nonempty_of_ncard_ne_zero (by omega)
  have hcol_ne : col v₀ ≠ col w₀ := col.valid hw₀
  have hA_ne : A.Nonempty := by
    rcases fin2_eq_zero_or_one (col v₀) with h0 | h1
    · exact ⟨v₀, by simp [A, h0]⟩
    · rcases fin2_eq_zero_or_one (col w₀) with hw0 | hw1
      · exact ⟨w₀, by simp [A, hw0]⟩
      · exact absurd (h1.trans hw1.symm) hcol_ne
  have hB_ne : B.Nonempty := by
    rcases fin2_eq_zero_or_one (col v₀) with h0 | h1
    · rcases fin2_eq_zero_or_one (col w₀) with hw0 | hw1
      · exact absurd (h0.trans hw0.symm) hcol_ne
      · exact ⟨w₀, by simp [B, hw1]⟩
    · exact ⟨v₀, by simp [B, h1]⟩
  obtain ⟨a₀, ha₀⟩ := hA_ne
  obtain ⟨b₀, hb₀⟩ := hB_ne
  have ha₀_col : col a₀ = 0 := (Finset.mem_filter.mp ha₀).2
  have hb₀_col : col b₀ = 1 := (Finset.mem_filter.mp hb₀).2
  have hsubB : (Finset.univ.filter fun w => H.Adj a₀ w) ⊆ B := by
    intro w hw
    have hadj : H.Adj a₀ w := (Finset.mem_filter.mp hw).2
    have hne : col a₀ ≠ col w := col.valid hadj
    simp only [B, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases fin2_eq_zero_or_one (col w) with h0 | h1
    · exact absurd (ha₀_col.trans h0.symm) hne
    · exact h1
  have hsubA : (Finset.univ.filter fun w => H.Adj b₀ w) ⊆ A := by
    intro w hw
    have hadj : H.Adj b₀ w := (Finset.mem_filter.mp hw).2
    have hne : col b₀ ≠ col w := col.valid hadj
    simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases fin2_eq_zero_or_one (col w) with h0 | h1
    · exact h0
    · exact absurd (hb₀_col.trans h1.symm) hne
  have hdeg_a₀ : (Finset.univ.filter fun w => H.Adj a₀ w).card = 2 * s := by
    have h := hamiltonDecomp_neighborSet_ncard D a₀
    rw [← Set.ncard_coe_finset]
    have heq : ((Finset.univ.filter fun w => H.Adj a₀ w : Finset W) : Set W) = H.neighborSet a₀ := by
      ext w; simp
    rw [heq]; exact h
  have hdeg_b₀ : (Finset.univ.filter fun w => H.Adj b₀ w).card = 2 * s := by
    have h := hamiltonDecomp_neighborSet_ncard D b₀
    rw [← Set.ncard_coe_finset]
    have heq : ((Finset.univ.filter fun w => H.Adj b₀ w : Finset W) : Set W) = H.neighborSet b₀ := by
      ext w; simp
    rw [heq]; exact h
  have hleB : 2 * s ≤ B.card := hdeg_a₀ ▸ Finset.card_le_card hsubB
  have hleA : 2 * s ≤ A.card := hdeg_b₀ ▸ Finset.card_le_card hsubA
  omega

/-- Proof of `claim_1_regime_partition`. -/
theorem claim_1_regime_partition_proved (ξ : ℝ) (hξ_pos : 0 < ξ) (hξ_le : ξ ≤ (1 : ℝ) / 25)
    (n s : ℕ) (hn : 2 * s + 1 ≤ n) :
    let η₀ : ℝ := 2 * ξ / (1 - ξ)
    0 < η₀ ∧
    ((2 + η₀) * (s : ℝ) ≤ (n : ℝ) ∨
      (1 ≤ n - 2 * s ∧ ((n - 2 * s : ℕ) : ℝ) < ξ * (n : ℝ) ∧
        (48 : ℝ) / 100 * (n : ℝ) < (s : ℝ))) := by
  dsimp only
  have h1mξ : 0 < 1 - ξ := by linarith
  have h1mξ_ne : 1 - ξ ≠ 0 := ne_of_gt h1mξ
  have hη_pos : 0 < 2 * ξ / (1 - ξ) := div_pos (by linarith) h1mξ
  refine ⟨hη_pos, ?_⟩
  by_cases hge : (2 + 2 * ξ / (1 - ξ)) * (s : ℝ) ≤ (n : ℝ)
  · exact Or.inl hge
  · right
    push Not at hge
    have h2plus : 2 + 2 * ξ / (1 - ξ) = 2 / (1 - ξ) := by
      rw [eq_div_iff h1mξ_ne]
      have hdiv : 2 * ξ / (1 - ξ) * (1 - ξ) = 2 * ξ := div_mul_cancel₀ _ h1mξ_ne
      linarith
    rw [h2plus] at hge
    have hmul : (n : ℝ) * (1 - ξ) < 2 * (s : ℝ) := by
      have h' : (n : ℝ) < 2 * (s : ℝ) / (1 - ξ) := by
        simpa [div_mul_eq_mul_div] using hge
      exact (lt_div_iff₀ h1mξ).mp h'
    have hsub_cast : ((n - 2 * s : ℕ) : ℝ) = (n : ℝ) - 2 * (s : ℝ) := by
      rw [Nat.cast_sub (by omega)]
      push_cast
      rfl
    refine ⟨by omega, ?_, ?_⟩
    · rw [hsub_cast]; linarith
    · have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
      nlinarith

/-- Proof of `claim_1_r2_cycle_split`. -/
theorem claim_1_r2_cycle_split_proved {V W : Type} [Fintype V] [Fintype W]
    (G : SimpleGraph V) (H : SimpleGraph W) (s : ℕ)
    (hs : 2 ≤ s) (hn : 2 * s + 1 ≤ Fintype.card W)
    (hG : IsHamiltonDecomposable G 2) (hH : IsHamiltonDecomposable H s) :
    let q₁ := s / 2
    let q₂ := (s + 1) / 2
    (3 : ℝ) * (q₁ : ℝ) < (Fintype.card W : ℝ) ∧
    (3 : ℝ) * (q₂ : ℝ) < (Fintype.card W : ℝ) ∧
    ∃ (G₁ G₂ : SimpleGraph V) (H₁ H₂ : SimpleGraph W),
      IsHamiltonDecomposable G₁ 1 ∧ IsHamiltonDecomposable G₂ 1 ∧
      IsHamiltonDecomposable H₁ q₁ ∧ IsHamiltonDecomposable H₂ q₂ ∧
      Disjoint (G₁ □ H₁) (G₂ □ H₂) ∧
      (G₁ □ H₁) ⊔ (G₂ □ H₂) = G □ H := by
  dsimp only
  have hq₁_lt : 3 * (s / 2) < Fintype.card W := by omega
  have hq₂_lt : 3 * ((s + 1) / 2) < Fintype.card W := by omega
  refine ⟨by exact_mod_cast hq₁_lt, by exact_mod_cast hq₂_lt, ?_⟩
  rcases hG with ⟨dG⟩
  rcases hH with ⟨dH⟩
  let G₁ : SimpleGraph V := dG.cycles ⟨0, by omega⟩
  let G₂ : SimpleGraph V := dG.cycles ⟨1, by omega⟩
  let H₁ : SimpleGraph W := ⨆ i : Fin (s / 2), dH.cycles ⟨i.1, by omega⟩
  let H₂ : SimpleGraph W := ⨆ i : Fin ((s + 1) / 2), dH.cycles ⟨s / 2 + i.1, by omega⟩
  refine ⟨G₁, G₂, H₁, H₂, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨{
      cycles := fun _ => G₁
      isCycle := fun _ => dG.isCycle ⟨0, by omega⟩
      pairwiseDisjoint := fun i j hij => absurd (Subsingleton.elim i j) hij
      iSup_eq := by ext u v; simp
    }⟩
  · refine ⟨{
      cycles := fun _ => G₂
      isCycle := fun _ => dG.isCycle ⟨1, by omega⟩
      pairwiseDisjoint := fun i j hij => absurd (Subsingleton.elim i j) hij
      iSup_eq := by ext u v; simp
    }⟩
  · refine ⟨{
      cycles := fun i => dH.cycles ⟨i.1, by omega⟩
      isCycle := fun i => dH.isCycle ⟨i.1, by omega⟩
      pairwiseDisjoint := fun i j hij =>
        dH.pairwiseDisjoint (by intro h; apply hij; exact Fin.ext (by simpa using congrArg Fin.val h))
      iSup_eq := rfl
    }⟩
  · refine ⟨{
      cycles := fun i => dH.cycles ⟨s / 2 + i.1, by omega⟩
      isCycle := fun i => dH.isCycle ⟨s / 2 + i.1, by omega⟩
      pairwiseDisjoint := fun i j hij =>
        dH.pairwiseDisjoint (by intro h; apply hij; exact Fin.ext (by
          have hv := congrArg Fin.val h; dsimp at hv; omega))
      iSup_eq := rfl
    }⟩
  · rw [disjoint_iff]
    ext x y
    simp only [SimpleGraph.inf_adj, SimpleGraph.boxProd_adj, SimpleGraph.bot_adj, iff_false, not_and]
    rintro (⟨hg1, heq2⟩ | ⟨hh1, heq1⟩) (⟨hg2, heq2'⟩ | ⟨hh2, heq1'⟩)
    · have hinf : (G₁ ⊓ G₂).Adj x.1 y.1 := ⟨hg1, hg2⟩
      have h01 : (⟨0, by omega⟩ : Fin 2) ≠ ⟨1, by omega⟩ := by
        intro h; have := congrArg Fin.val h; dsimp at this; omega
      rw [disjoint_iff.mp (dG.pairwiseDisjoint h01)] at hinf
      exact hinf
    · exact G₁.loopless.irrefl x.1 (heq1' ▸ hg1)
    · exact H₁.loopless.irrefl x.2 (heq2' ▸ hh1)
    · rcases SimpleGraph.iSup_adj.mp hh1 with ⟨i, hi⟩
      rcases SimpleGraph.iSup_adj.mp hh2 with ⟨j, hj⟩
      have hne : (⟨i.1, by omega⟩ : Fin s) ≠ ⟨s / 2 + j.1, by omega⟩ := by
        intro h; have hv := congrArg Fin.val h; dsimp at hv; omega
      have hinf : (dH.cycles ⟨i.1, by omega⟩ ⊓ dH.cycles ⟨s / 2 + j.1, by omega⟩).Adj x.2 y.2 := ⟨hi, hj⟩
      rw [disjoint_iff.mp (dH.pairwiseDisjoint hne)] at hinf
      exact hinf
  · ext x y
    simp only [SimpleGraph.sup_adj, SimpleGraph.boxProd_adj]
    have hG_eq : G.Adj x.1 y.1 ↔ G₁.Adj x.1 y.1 ∨ G₂.Adj x.1 y.1 := by
      rw [hamiltonDecomp_adj_iff dG x.1 y.1]
      constructor
      · rintro ⟨i, hi⟩
        rcases fin2_eq_zero_or_one i with rfl | rfl
        · exact Or.inl hi
        · exact Or.inr hi
      · rintro (h | h)
        · exact ⟨⟨0, by omega⟩, h⟩
        · exact ⟨⟨1, by omega⟩, h⟩
    have hH_eq : H.Adj x.2 y.2 ↔ H₁.Adj x.2 y.2 ∨ H₂.Adj x.2 y.2 := by
      rw [hamiltonDecomp_adj_iff dH x.2 y.2]
      constructor
      · rintro ⟨i, hi⟩
        by_cases hlt : i.1 < s / 2
        · left; exact SimpleGraph.iSup_adj.mpr ⟨⟨i.1, hlt⟩, hi⟩
        · right
          refine SimpleGraph.iSup_adj.mpr ⟨⟨i.1 - s / 2, by omega⟩, ?_⟩
          have heq : (⟨s / 2 + (i.1 - s / 2), by omega⟩ : Fin s) = i := Fin.ext (by dsimp; omega)
          rwa [heq]
      · rintro (h | h)
        · rcases SimpleGraph.iSup_adj.mp h with ⟨i, hi⟩
          exact ⟨⟨i.1, by omega⟩, hi⟩
        · rcases SimpleGraph.iSup_adj.mp h with ⟨i, hi⟩
          exact ⟨⟨s / 2 + i.1, by omega⟩, hi⟩
    rw [hG_eq, hH_eq]
    tauto

/-- Graph isomorphism `G □ H ≃g H □ G`. -/
def boxProdCommIso {V W : Type*} (G : SimpleGraph V) (H : SimpleGraph W) :
    (G □ H) ≃g (H □ G) where
  toEquiv := Equiv.prodComm V W
  map_rel_iff' := by
    intro a b
    simp [SimpleGraph.boxProd_adj, or_comm]

/-- Proof of `claim_1_r_gt_s_swap`. -/
theorem claim_1_r_gt_s_swap_proved {V W : Type} [Fintype V] [Fintype W]
    (G : SimpleGraph V) (H : SimpleGraph W) (r s : ℕ) :
    IsHamiltonDecomposable (G □ H) (r + s) ↔ IsHamiltonDecomposable (H □ G) (s + r) := by
  constructor
  · rintro ⟨D⟩
    have D' := D.mapIso (boxProdCommIso G H)
    refine ⟨{
      cycles := fun i => D'.cycles (finCongr (Nat.add_comm s r) i)
      isCycle := fun i => D'.isCycle _
      pairwiseDisjoint := fun i j hij => D'.pairwiseDisjoint (by intro h; exact hij ((finCongr (Nat.add_comm s r)).injective h))
      iSup_eq := by
        ext u v
        rw [SimpleGraph.iSup_adj, hamiltonDecomp_adj_iff D' u v]
        exact ⟨fun ⟨i, hi⟩ => ⟨_, hi⟩, fun ⟨j, hj⟩ => ⟨(finCongr (Nat.add_comm s r)).symm j, by simpa using hj⟩⟩
    }⟩
  · rintro ⟨D⟩
    have D' := D.mapIso (boxProdCommIso H G)
    refine ⟨{
      cycles := fun i => D'.cycles (finCongr (Nat.add_comm r s) i)
      isCycle := fun i => D'.isCycle _
      pairwiseDisjoint := fun i j hij => D'.pairwiseDisjoint (by intro h; exact hij ((finCongr (Nat.add_comm r s)).injective h))
      iSup_eq := by
        ext u v
        rw [SimpleGraph.iSup_adj, hamiltonDecomp_adj_iff D' u v]
        exact ⟨fun ⟨i, hi⟩ => ⟨_, hi⟩, fun ⟨j, hj⟩ => ⟨(finCongr (Nat.add_comm r s)).symm j, by simpa using hj⟩⟩
    }⟩

/-! ## Proof of Section 7 Twin-Clique Counterexample -/

/-- Auxiliary graph for `claim_7_twin_clique_obstruction`: two cliques of size `2s + 1`
on `Fin (4s + 2)`, each missing one edge (`{0, 1}` and `{2s + 1, 2s + 2}`), joined by
the two-edge matching `{0, 2s + 1}` and `{1, 2s + 2}`. -/
def twinCliqueGraph (s : ℕ) : SimpleGraph (Fin (4 * s + 2)) where
  Adj u v :=
    u ≠ v ∧
    ((u.1 < 2 * s + 1 ∧ v.1 < 2 * s + 1 ∧ ¬ ((u.1 = 0 ∧ v.1 = 1) ∨ (u.1 = 1 ∧ v.1 = 0))) ∨
     (2 * s + 1 ≤ u.1 ∧ 2 * s + 1 ≤ v.1 ∧
        ¬ ((u.1 = 2 * s + 1 ∧ v.1 = 2 * s + 2) ∨ (u.1 = 2 * s + 2 ∧ v.1 = 2 * s + 1))) ∨
     (u.1 = 0 ∧ v.1 = 2 * s + 1) ∨ (u.1 = 2 * s + 1 ∧ v.1 = 0) ∨
     (u.1 = 1 ∧ v.1 = 2 * s + 2) ∨ (u.1 = 2 * s + 2 ∧ v.1 = 1))
  symm := ⟨fun u v ⟨hne, h⟩ => by
    refine ⟨hne.symm, ?_⟩
    rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨h2, h1, fun hc => h3 (hc.elim (fun x => Or.inr ⟨x.2, x.1⟩) (fun x => Or.inl ⟨x.2, x.1⟩))⟩
    · exact Or.inr (Or.inl ⟨h2, h1, fun hc => h3 (hc.elim (fun x => Or.inr ⟨x.2, x.1⟩) (fun x => Or.inl ⟨x.2, x.1⟩))⟩)
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h2, h1⟩)))
    · exact Or.inr (Or.inr (Or.inl ⟨h2, h1⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h2, h1⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h2, h1⟩))))⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- Helper: in `SimpleGraph.cycleGraph n` (`n ≥ 3`), every `i` is adjacent to `i + 1`. -/
private theorem cycleGraph_adj_succ {n : ℕ} [NeZero n] (hn : 3 ≤ n) (i : Fin n) :
    (SimpleGraph.cycleGraph n).Adj i (i + 1) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  rw [SimpleGraph.cycleGraph_adj]
  right; simp

/-- Helper: adding `1` repeatedly `k` times to `i₀ : Fin N` (`N ≥ 1`) reaches any `j : Fin N`. -/
private theorem fin_add_one_iter_surj {N : ℕ} [NeZero N] (i₀ j : Fin N) :
    ∃ k : ℕ, (fun x : Fin N => x + 1)^[k] i₀ = j := by
  have hiter : ∀ k : ℕ, (fun x : Fin N => x + 1)^[k] i₀ = i₀ + Fin.ofNat N k := by
    intro k
    induction k with
    | zero => simp [Fin.ofNat]
    | succ k ih =>
      rw [Function.iterate_succ_apply', ih, add_assoc]
      congr 1
      apply Fin.ext
      simp [Fin.ofNat, Fin.val_add, Nat.add_mod]
  refine ⟨(j - i₀).1, ?_⟩
  rw [hiter]
  have hof : Fin.ofNat N (j - i₀).1 = j - i₀ := by
    apply Fin.ext
    simp [Fin.ofNat, Nat.mod_eq_of_lt (j - i₀).2]
  rw [hof, add_sub_cancel]

/-- Any Hamilton cycle on `V` (`|V| ≥ 3`) that meets both a predicate `P` and its
complement uses at least `2` undirected edges crossing between `P` and `¬ P`. -/
theorem hamiltonCycle_crosses_cut_at_least_two {V : Type*} [Fintype V] [DecidableEq V]
    {C : SimpleGraph V} (hC : IsHamiltonCycleGraph C) (P : V → Prop) [DecidablePred P]
    (hP : ∃ u : V, P u) (hnP : ∃ v : V, ¬ P v) :
    ∃ e₁ e₂ : Sym2 V,
      e₁ ≠ e₂ ∧ e₁ ∈ C.edgeSet ∧ e₂ ∈ C.edgeSet ∧
      (∃ u v : V, e₁ = s(u, v) ∧ P u ∧ ¬ P v) ∧
      (∃ u v : V, e₂ = s(u, v) ∧ P u ∧ ¬ P v) := by
  rcases hC with ⟨hcard, ⟨φ⟩⟩
  let _ : NeZero (Fintype.card V) := ⟨by omega⟩
  obtain ⟨u₀, hu₀⟩ := hP
  obtain ⟨v₀, hv₀⟩ := hnP
  let N := Fintype.card V
  let f : Fin N → Bool := fun i => decide (P (φ i))
  have hf_true : ∃ i : Fin N, f i = true := ⟨φ.symm u₀, by simp [f, hu₀]⟩
  have hf_false : ∃ i : Fin N, f i = false := ⟨φ.symm v₀, by simp [f, hv₀]⟩
  have hstep1 : ∃ i₁ : Fin N, f i₁ = true ∧ f (i₁ + 1) = false := by
    by_contra hall
    push Not at hall
    obtain ⟨i₀, hi₀⟩ := hf_true
    have hconst : ∀ k : ℕ, f ((fun x : Fin N => x + 1)^[k] i₀) = true := by
      intro k
      induction k with
      | zero => simpa using hi₀
      | succ k ih =>
        rw [Function.iterate_succ_apply']
        have hstep := hall ((fun x : Fin N => x + 1)^[k] i₀) ih
        cases h : f ((fun x : Fin N => x + 1)^[k] i₀ + 1)
        · exact absurd h hstep
        · rfl
    obtain ⟨j, hj⟩ := hf_false
    obtain ⟨k, hk⟩ := fin_add_one_iter_surj i₀ j
    have hj' := hconst k
    rw [hk, hj] at hj'
    exact absurd hj' (by decide)
  have hstep2 : ∃ i₂ : Fin N, f i₂ = false ∧ f (i₂ + 1) = true := by
    by_contra hall
    push Not at hall
    obtain ⟨i₀, hi₀⟩ := hf_false
    have hconst : ∀ k : ℕ, f ((fun x : Fin N => x + 1)^[k] i₀) = false := by
      intro k
      induction k with
      | zero => simpa using hi₀
      | succ k ih =>
        rw [Function.iterate_succ_apply']
        have hstep := hall ((fun x : Fin N => x + 1)^[k] i₀) ih
        cases h : f ((fun x : Fin N => x + 1)^[k] i₀ + 1)
        · rfl
        · exact absurd h hstep
    obtain ⟨j, hj⟩ := hf_true
    obtain ⟨k, hk⟩ := fin_add_one_iter_surj i₀ j
    have hj' := hconst k
    rw [hk, hj] at hj'
    exact absurd hj' (by decide)
  obtain ⟨i₁, hi₁_t, hi₁_f⟩ := hstep1
  obtain ⟨i₂, hi₂_f, hi₂_t⟩ := hstep2
  have he₁ : s(φ i₁, φ (i₁ + 1)) ∈ C.edgeSet :=
    (φ.map_rel_iff).mpr (cycleGraph_adj_succ hcard i₁)
  have he₂ : s(φ (i₂ + 1), φ i₂) ∈ C.edgeSet :=
    ((φ.map_rel_iff).mpr (cycleGraph_adj_succ hcard i₂)).symm
  have hne : s(φ i₁, φ (i₁ + 1)) ≠ s(φ (i₂ + 1), φ i₂) := by
    intro heq
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have h1' := φ.injective h1
      have h2' := φ.injective h2
      have hsum : (i₂ + 1) + 1 = i₂ := by rwa [← h1']
      have hsub := congrArg (fun x => x - i₂) hsum
      have h11 : (1 : Fin N) + 1 = 0 := by simpa [add_assoc] using hsub
      have hval := congrArg Fin.val h11
      have hlt : 2 < N := by omega
      have h1lt : 1 < N := by omega
      have h1val : ((1 : Fin N) : ℕ) = 1 := by
        change 1 % N = 1
        exact Nat.mod_eq_of_lt h1lt
      have hadd : ((1 : Fin N) + 1).1 = 2 := by
        rw [Fin.val_add, h1val, Nat.mod_eq_of_lt hlt]
      rw [hadd] at hval
      simp at hval
    · have h1' := φ.injective h1
      rw [h1'] at hi₁_t
      rw [hi₂_f] at hi₁_t
      exact absurd hi₁_t (by decide)
  refine ⟨s(φ i₁, φ (i₁ + 1)), s(φ (i₂ + 1), φ i₂), hne, he₁, he₂, ?_, ?_⟩
  · exact ⟨φ i₁, φ (i₁ + 1), rfl, of_decide_eq_true hi₁_t, of_decide_eq_false hi₁_f⟩
  · exact ⟨φ (i₂ + 1), φ i₂, rfl, of_decide_eq_true hi₂_t, of_decide_eq_false hi₂_f⟩

/-- Proof of `claim_7_twin_clique_obstruction`. -/
theorem claim_7_twin_clique_obstruction_proved (s : ℕ) (hs : 2 ≤ s) :
    ∃ H : SimpleGraph (Fin (4 * s + 2)),
      H.Connected ∧
      (∀ v : Fin (4 * s + 2), (H.neighborSet v).ncard = 2 * s) ∧
      ¬ IsHamiltonDecomposable H s := by
  classical
  refine ⟨twinCliqueGraph s, ?_, ?_, ?_⟩
  · -- Connected:
    let hubL : Fin (4 * s + 2) := ⟨2, by omega⟩
    let hubR : Fin (4 * s + 2) := ⟨2 * s + 3, by omega⟩
    let v0 : Fin (4 * s + 2) := ⟨0, by omega⟩
    let vR0 : Fin (4 * s + 2) := ⟨2 * s + 1, by omega⟩
    have hL : ∀ u : Fin (4 * s + 2), u.1 < 2 * s + 1 → (twinCliqueGraph s).Reachable u hubL := by
      intro u hu
      by_cases heq : u = hubL
      · subst heq; exact SimpleGraph.Reachable.refl _
      · refine SimpleGraph.Adj.reachable ⟨heq, Or.inl ⟨hu, by dsimp [hubL]; omega, ?_⟩⟩
        dsimp [hubL]; omega
    have hR : ∀ u : Fin (4 * s + 2), 2 * s + 1 ≤ u.1 → (twinCliqueGraph s).Reachable u hubR := by
      intro u hu
      by_cases heq : u = hubR
      · subst heq; exact SimpleGraph.Reachable.refl _
      · refine SimpleGraph.Adj.reachable ⟨heq, Or.inr (Or.inl ⟨hu, by dsimp [hubR]; omega, ?_⟩)⟩
        dsimp [hubR]; omega
    have hbridge : (twinCliqueGraph s).Reachable hubL hubR := by
      have h1 : (twinCliqueGraph s).Reachable hubL v0 := (hL v0 (by dsimp [v0]; omega)).symm
      have h2 : (twinCliqueGraph s).Reachable v0 vR0 :=
        SimpleGraph.Adj.reachable ⟨by intro h; have := congrArg Fin.val h; dsimp [v0, vR0] at this; omega,
          Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩
      have h3 : (twinCliqueGraph s).Reachable vR0 hubR := hR vR0 (by dsimp [vR0]; omega)
      exact (h1.trans h2).trans h3
    refine ⟨fun u v => ?_⟩
    by_cases hu : u.1 < 2 * s + 1 <;> by_cases hv : v.1 < 2 * s + 1
    · exact (hL u hu).trans (hL v hv).symm
    · exact ((hL u hu).trans hbridge).trans (hR v (by omega)).symm
    · exact ((hR u (by omega)).trans hbridge.symm).trans (hL v hv).symm
    · exact (hR u (by omega)).trans (hR v (by omega)).symm
  · -- Every vertex has degree `2 * s`:
    intro v
    have hfin : ((twinCliqueGraph s).neighborSet v).ncard =
        (Finset.univ.filter fun w => (twinCliqueGraph s).Adj v w).card := by
      rw [← Set.ncard_coe_finset]
      congr 1; ext w; simp
    rw [hfin]
    let L : Finset (Fin (4 * s + 2)) := Finset.univ.filter fun w => w.1 < 2 * s + 1
    let R : Finset (Fin (4 * s + 2)) := Finset.univ.filter fun w => 2 * s + 1 ≤ w.1
    have hL_card : L.card = 2 * s + 1 := by
      let embL : Fin (2 * s + 1) ↪ Fin (4 * s + 2) :=
        ⟨fun i => ⟨i.1, by omega⟩, by intro a b h; exact Fin.ext (by simpa using congrArg Fin.val h)⟩
      have hbij : L = (Finset.univ : Finset (Fin (2 * s + 1))).map embL := by
        ext x
        simp only [L, embL, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
        exact ⟨fun hx => ⟨⟨x.1, hx⟩, Fin.ext rfl⟩, fun ⟨i, hi⟩ => by rw [← hi]; exact i.2⟩
      rw [hbij, Finset.card_map, Finset.card_univ, Fintype.card_fin]
    have hR_card : R.card = 2 * s + 1 := by
      let embR : Fin (2 * s + 1) ↪ Fin (4 * s + 2) :=
        ⟨fun i : Fin (2 * s + 1) => ⟨2 * s + 1 + i.1, by omega⟩, by
          intro a b h
          have hv : 2 * s + 1 + a.1 = 2 * s + 1 + b.1 := congrArg Fin.val h
          exact Fin.ext (by omega)⟩
      have hbij : R = (Finset.univ : Finset (Fin (2 * s + 1))).map embR := by
        ext x
        simp only [R, embR, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
        constructor
        · intro hx
          refine ⟨⟨x.1 - (2 * s + 1), by omega⟩, Fin.ext ?_⟩
          change 2 * s + 1 + (x.1 - (2 * s + 1)) = x.1
          omega
        · rintro ⟨i, hi⟩
          have hv : 2 * s + 1 + i.1 = x.1 := congrArg Fin.val hi
          omega
      rw [hbij, Finset.card_map, Finset.card_univ, Fintype.card_fin]
    rcases v with ⟨vn, hvn⟩
    by_cases hvL : vn < 2 * s + 1
    · by_cases hv0 : vn = 0
      · have heq : (Finset.univ.filter fun w => (twinCliqueGraph s).Adj ⟨vn, hvn⟩ w) =
            insert ⟨2 * s + 1, by omega⟩ ((L.erase ⟨vn, hvn⟩).erase ⟨1, by omega⟩) := by
          ext ⟨wn, hwn⟩
          simp only [L, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Finset.mem_erase, twinCliqueGraph, ne_eq, Fin.ext_iff]
          omega
        rw [heq, Finset.card_insert_of_notMem, Finset.card_erase_of_mem, Finset.card_erase_of_mem, hL_card]
        · omega
        · simp only [L, Finset.mem_filter, Finset.mem_univ, true_and]; exact hvL
        · simp only [L, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and, ne_eq, Fin.ext_iff]; omega
        · simp only [L, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and, ne_eq, Fin.ext_iff]; omega
      · by_cases hv1 : vn = 1
        · have heq : (Finset.univ.filter fun w => (twinCliqueGraph s).Adj ⟨vn, hvn⟩ w) =
              insert ⟨2 * s + 2, by omega⟩ ((L.erase ⟨vn, hvn⟩).erase ⟨0, by omega⟩) := by
            ext ⟨wn, hwn⟩
            simp only [L, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
              Finset.mem_erase, twinCliqueGraph, ne_eq, Fin.ext_iff]
            omega
          rw [heq, Finset.card_insert_of_notMem, Finset.card_erase_of_mem, Finset.card_erase_of_mem, hL_card]
          · omega
          · simp only [L, Finset.mem_filter, Finset.mem_univ, true_and]; exact hvL
          · simp only [L, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and, ne_eq, Fin.ext_iff]; omega
          · simp only [L, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and, ne_eq, Fin.ext_iff]; omega
        · have heq : (Finset.univ.filter fun w => (twinCliqueGraph s).Adj ⟨vn, hvn⟩ w) = L.erase ⟨vn, hvn⟩ := by
            ext ⟨wn, hwn⟩
            simp only [L, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase,
              twinCliqueGraph, ne_eq, Fin.ext_iff]
            omega
          rw [heq, Finset.card_erase_of_mem, hL_card]
          · omega
          · simp only [L, Finset.mem_filter, Finset.mem_univ, true_and]; exact hvL
    · by_cases hv0 : vn = 2 * s + 1
      · have heq : (Finset.univ.filter fun w => (twinCliqueGraph s).Adj ⟨vn, hvn⟩ w) =
            insert ⟨0, by omega⟩ ((R.erase ⟨vn, hvn⟩).erase ⟨2 * s + 2, by omega⟩) := by
          ext ⟨wn, hwn⟩
          simp only [R, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Finset.mem_erase, twinCliqueGraph, ne_eq, Fin.ext_iff]
          omega
        rw [heq, Finset.card_insert_of_notMem, Finset.card_erase_of_mem, Finset.card_erase_of_mem, hR_card]
        · omega
        · simp only [R, Finset.mem_filter, Finset.mem_univ, true_and]; omega
        · simp only [R, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and, ne_eq, Fin.ext_iff]; omega
        · simp only [R, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and, ne_eq, Fin.ext_iff]; omega
      · by_cases hv1 : vn = 2 * s + 2
        · have heq : (Finset.univ.filter fun w => (twinCliqueGraph s).Adj ⟨vn, hvn⟩ w) =
              insert ⟨1, by omega⟩ ((R.erase ⟨vn, hvn⟩).erase ⟨2 * s + 1, by omega⟩) := by
            ext ⟨wn, hwn⟩
            simp only [R, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
              Finset.mem_erase, twinCliqueGraph, ne_eq, Fin.ext_iff]
            omega
          rw [heq, Finset.card_insert_of_notMem, Finset.card_erase_of_mem, Finset.card_erase_of_mem, hR_card]
          · omega
          · simp only [R, Finset.mem_filter, Finset.mem_univ, true_and]; omega
          · simp only [R, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and, ne_eq, Fin.ext_iff]; omega
          · simp only [R, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and, ne_eq, Fin.ext_iff]; omega
        · have heq : (Finset.univ.filter fun w => (twinCliqueGraph s).Adj ⟨vn, hvn⟩ w) = R.erase ⟨vn, hvn⟩ := by
            ext ⟨wn, hwn⟩
            simp only [R, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase,
              twinCliqueGraph, ne_eq, Fin.ext_iff]
            omega
          rw [heq, Finset.card_erase_of_mem, hR_card]
          · omega
          · simp only [R, Finset.mem_filter, Finset.mem_univ, true_and]; omega
  · -- Not Hamilton-decomposable:
    rintro ⟨D⟩
    let P : Fin (4 * s + 2) → Prop := fun u => u.1 < 2 * s + 1
    have hP : ∃ u, P u := ⟨⟨0, by omega⟩, by dsimp [P]; omega⟩
    have hnP : ∃ v, ¬ P v := ⟨⟨2 * s + 1, by omega⟩, by dsimp [P]; omega⟩
    let c0 := D.cycles ⟨0, by omega⟩
    let c1 := D.cycles ⟨1, by omega⟩
    obtain ⟨e₁, e₂, he12, he1_c0, he2_c0, ⟨u₁, v₁, rfl, hu₁, hv₁⟩, ⟨u₂, v₂, rfl, hu₂, hv₂⟩⟩ :=
      hamiltonCycle_crosses_cut_at_least_two (D.isCycle ⟨0, by omega⟩) P hP hnP
    obtain ⟨e₃, e₄, _he34, he3_c1, _he4_c1, ⟨u₃, v₃, rfl, hu₃, hv₃⟩, _⟩ :=
      hamiltonCycle_crosses_cut_at_least_two (D.isCycle ⟨1, by omega⟩) P hP hnP
    let b0 : Sym2 (Fin (4 * s + 2)) := s(⟨0, by omega⟩, ⟨2 * s + 1, by omega⟩)
    let b1 : Sym2 (Fin (4 * s + 2)) := s(⟨1, by omega⟩, ⟨2 * s + 2, by omega⟩)
    have hcut_only : ∀ (i : Fin s) (u v : Fin (4 * s + 2)),
        s(u, v) ∈ (D.cycles i).edgeSet → P u → ¬ P v → s(u, v) = b0 ∨ s(u, v) = b1 := by
      intro i u v huv hu hv
      have hH_adj : (twinCliqueGraph s).Adj u v :=
        (hamiltonDecomp_adj_iff D u v).mpr ⟨i, huv⟩
      rcases hH_adj with ⟨_, hcases⟩
      dsimp [P] at hu hv
      rcases hcases with ⟨_, hv', _⟩ | ⟨hu', _, _⟩ | ⟨h1, h2⟩ | ⟨h1, _⟩ | ⟨h1, h2⟩ | ⟨h1, _⟩
      · omega
      · omega
      · left; exact congrArg₂ (fun x y => s(x, y)) (Fin.ext h1) (Fin.ext h2)
      · omega
      · right; exact congrArg₂ (fun x y => s(x, y)) (Fin.ext h1) (Fin.ext h2)
      · omega
    have h01_disj : ∀ e : Sym2 (Fin (4 * s + 2)), e ∈ c0.edgeSet → e ∉ c1.edgeSet := by
      intro e he0 he1
      induction e using Sym2.ind with
      | _ a b =>
        have hinf : (c0 ⊓ c1).Adj a b := ⟨he0, he1⟩
        have hne : (⟨0, by omega⟩ : Fin s) ≠ ⟨1, by omega⟩ := by
          intro h; have := congrArg Fin.val h; dsimp at this; omega
        rw [disjoint_iff.mp (D.pairwiseDisjoint hne)] at hinf
        exact hinf
    have h1 := hcut_only ⟨0, by omega⟩ u₁ v₁ he1_c0 hu₁ hv₁
    have h2 := hcut_only ⟨0, by omega⟩ u₂ v₂ he2_c0 hu₂ hv₂
    have h3 := hcut_only ⟨1, by omega⟩ u₃ v₃ he3_c1 hu₃ hv₃
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
    · exact he12 (h1.trans h2.symm)
    · rcases h3 with h3 | h3
      · exact h01_disj b0 (h1 ▸ he1_c0) (h3 ▸ he3_c1)
      · exact h01_disj b1 (h2 ▸ he2_c0) (h3 ▸ he3_c1)
    · rcases h3 with h3 | h3
      · exact h01_disj b0 (h2 ▸ he2_c0) (h3 ▸ he3_c1)
      · exact h01_disj b1 (h1 ▸ he1_c0) (h3 ▸ he3_c1)
    · exact he12 (h1.trans h2.symm)

end Bermond
