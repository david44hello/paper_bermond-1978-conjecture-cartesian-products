-- Copyright (C) Dave Goel 2026--now.
-- SPDX-License-Identifier: Apache-2.0
module

public import Bermond.Proofs.AssemblyTop
public import Bermond.Proofs.Sec2SlabLift
public import Bermond.Proofs.Sec3LockSeeds
public import Bermond.Proofs.Sec3StageOne
public import Bermond.Proofs.Sec4Contraction
public import Bermond.Proofs.Sec4PortFlowProb
public import Bermond.Proofs.Sec4Absorber
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Fixed-Slack Cycle-Factor Assembly and Main Theorems (1.2, 1.3, 1.1)

Completes the formalization of the fixed-slack cycle-factor theorem (`r = 1`,
`Odd m`, `3 ≤ m`, `(2 + η) s ≤ n ≤ 6 s - 4`) by wiring together:
- Section 3 (`lem_3_2_even_s_lock_seeds_proved`, `thm_3_1_stage1_matching_proved`),
- Section 4 (`lem_4_1_port_flow_proved`, `lem_4_2_acyclic_absorber_proved`,
  `claim_4_even_s_contraction_proved`, `odd_components_and_acyclic_of_functional_digraph`),
- Section 2 (`thm_2_3_slab_lift_proved`),
- Top-level reductions (`AssemblyTop.lean`),

yielding complete proofs of `thm_1_2_fixed_slack_proved`,
`cor_1_3_bipartite_large_rank_proved`, and `thm_1_1_bermond_large_rank_proved`.
-/

@[expose] public section

namespace Bermond

section WorkingColHelpers

open scoped Classical

private lemma cycleGraph_adj_iff_add {n : ℕ} [NeZero n] (hn : 3 ≤ n) (a b : Fin n) :
    (SimpleGraph.cycleGraph n).Adj a b ↔ a = b + 1 ∨ b = a + 1 := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  rw [SimpleGraph.cycleGraph_adj, sub_eq_iff_eq_add, sub_eq_iff_eq_add,
    add_comm (1 : Fin (k + 2)), add_comm (1 : Fin (k + 2))]

private lemma fin_one_val {n : ℕ} [NeZero n] (hn : 2 ≤ n) : (1 : Fin n).1 = 1 :=
  Nat.mod_eq_of_lt (show (1 : ℕ) < n by omega)

private lemma fin_add_one_val {n : ℕ} [NeZero n] (hn : 2 ≤ n) (i : Fin n) (hlt : i.1 + 1 < n) :
    (i + 1 : Fin n).1 = i.1 + 1 := by
  rw [Fin.val_add, fin_one_val hn]
  exact Nat.mod_eq_of_lt hlt

private lemma fin_add_one_no_two_cycle {n : ℕ} [NeZero n] (hn : 3 ≤ n) {a b : Fin n}
    (h1 : a = b + 1) (h2 : b = a + 1) : False := by
  have hv1 : a.1 = (b.1 + 1) % n := by rw [h1, Fin.val_add, fin_one_val (by omega)]
  have hv2 : b.1 = (a.1 + 1) % n := by rw [h2, Fin.val_add, fin_one_val (by omega)]
  have ha := a.2; have hb := b.2
  by_cases hbn : b.1 + 1 < n
  · rw [Nat.mod_eq_of_lt hbn] at hv1
    by_cases han : a.1 + 1 < n
    · rw [Nat.mod_eq_of_lt han] at hv2; omega
    · have : a.1 + 1 = n := by omega
      rw [this, Nat.mod_self] at hv2; omega
  · have : b.1 + 1 = n := by omega
    rw [this, Nat.mod_self] at hv1
    rw [hv1, zero_add, Nat.mod_eq_of_lt (by omega : 1 < n)] at hv2; omega

private lemma exists_of_prob_pos {Ω : Type*} [Fintype Ω] (μ : FinProb Ω) {E : Ω → Prop}
    (h : 0 < μ.prob E) : ∃ ω : Ω, E ω := by
  by_contra hnone; push Not at hnone
  have h0 : μ.prob E = 0 := by
    unfold FinProb.prob; rw [Finset.filter_eq_empty_iff.mpr (fun ω _ => hnone ω)]; simp
  linarith

/-- Equivalence between `Fin (n - 4)` and working columns `{x : Fin n // 4 ≤ x.1}`
whose underlying projection is definitionally `workingColEquiv n`. -/
def workingColEquivSub (n : ℕ) : Fin (n - 4) ≃ {x : Fin n // 4 ≤ x.1} where
  toFun i := ⟨workingColEquiv n i, by simp [workingColEquiv]⟩
  invFun x := ⟨x.1.1 - 4, by omega⟩
  left_inv i := by ext; simp [workingColEquiv]
  right_inv x := by ext; simp [workingColEquiv]; have := x.2; omega

lemma workingColEquiv_inj (n : ℕ) : Function.Injective (workingColEquiv n) := by
  intro i j h
  have := congrArg Fin.val h
  simp only [workingColEquiv] at this
  exact Fin.ext (by omega)

/-- Unlift a vertex in `Fin n` to `Fin (n - 4)` (exact inverse on `workingCols n`). -/
def unliftWorkingCol {n : ℕ} (hn : 5 ≤ n) (x : Fin n) : Fin (n - 4) :=
  if h : 4 ≤ x.1 then ⟨x.1 - 4, by omega⟩ else ⟨0, by omega⟩

lemma workingColEquiv_unlift {n : ℕ} (hn : 5 ≤ n) {x : Fin n} (hx : x ∈ workingCols n) :
    workingColEquiv n (unliftWorkingCol hn x) = x := by
  have hx4 : 4 ≤ x.1 := (Finset.mem_filter.mp hx).2
  ext; simp only [unliftWorkingCol, hx4, ↓reduceDIte, workingColEquiv]; omega

lemma exists_preimage_liftWorkingMatching {n : ℕ} (hn : 5 ≤ n)
    (M_W : Finset (Sym2 (Fin n)))
    (hW : ∀ e ∈ M_W, ∀ v ∈ e, v ∈ workingCols n) :
    ∃ M : Finset (Sym2 (Fin (n - 4))), liftWorkingMatching M = M_W := by
  refine ⟨M_W.image (Sym2.map (unliftWorkingCol hn)), ?_⟩
  unfold liftWorkingMatching
  rw [Finset.image_image]
  ext e
  simp only [Finset.mem_image, Function.comp_apply]
  constructor
  · rintro ⟨e', he', rfl⟩
    have hmap : Sym2.map (workingColEquiv n) (Sym2.map (unliftWorkingCol hn) e') = e' := by
      induction e' using Sym2.ind with
      | _ u v =>
        change s(workingColEquiv n (unliftWorkingCol hn u), workingColEquiv n (unliftWorkingCol hn v)) = s(u, v)
        rw [workingColEquiv_unlift hn (hW _ he' u (Sym2.mem_mk_left u v)),
            workingColEquiv_unlift hn (hW _ he' v (Sym2.mem_mk_right u v))]
    rwa [hmap]
  · intro he
    refine ⟨e, he, ?_⟩
    induction e using Sym2.ind with
    | _ u v =>
      change s(workingColEquiv n (unliftWorkingCol hn u), workingColEquiv n (unliftWorkingCol hn v)) = s(u, v)
      rw [workingColEquiv_unlift hn (hW _ he u (Sym2.mem_mk_left u v)),
          workingColEquiv_unlift hn (hW _ he v (Sym2.mem_mk_right u v))]

lemma matching_card_and_verts {α : Type*} [DecidableEq α] {M : Finset (Sym2 α)}
    (hM : IsMatching M) :
    (matchingVerts M).card = 2 * M.card := by
  unfold matchingVerts
  rw [Finset.card_biUnion]
  · have h2 : ∀ e ∈ M, (Sym2.toFinset e).card = 2 := by
      intro e he
      have hnd := hM.1 e he
      induction e using Sym2.ind with
      | _ u v =>
        have huv : u ≠ v := fun h => hnd (by subst h; exact Sym2.mk_isDiag_iff.mpr rfl)
        simp [Sym2.toFinset_mk_eq, Finset.card_pair huv]
    rw [Finset.sum_congr rfl h2, Finset.sum_const, smul_eq_mul, mul_comm]
  · intro e₁ h1 e₂ h2 hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    exact hM.2 e₁ h1 e₂ h2 hne v (Sym2.mem_toFinset.mp hv1) (Sym2.mem_toFinset.mp hv2)

lemma rainbow_card_eq_sum {n s : ℕ} {H : SimpleGraph (Fin n)} (D : HamiltonDecomp H s)
    {C_colors : Finset (Fin s)} {k : Fin s → ℕ} {W : Finset (Fin n)}
    {M : Finset (Sym2 (Fin n))} (hM : IsRainbowMatching D.cycles C_colors k W M) :
    M.card = ∑ j ∈ C_colors, k j := by
  classical
  have hpart : M = C_colors.biUnion (fun j => M.filter fun e => e ∈ (D.cycles j).edgeSet) := by
    ext e
    simp only [Finset.mem_biUnion, Finset.mem_filter]
    constructor
    · intro he
      rcases hM.2.2.1 e he with ⟨j, hjC, hjE⟩
      exact ⟨j, hjC, he, hjE⟩
    · rintro ⟨_, _, he, _⟩; exact he
  have hdisj : (C_colors : Set (Fin s)).PairwiseDisjoint
      (fun j => M.filter fun e => e ∈ (D.cycles j).edgeSet) := by
    intro j₁ _ j₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro e h1 h2
    have he1 := (Finset.mem_filter.mp h1).2
    have he2 := (Finset.mem_filter.mp h2).2
    induction e using Sym2.ind with
    | _ u v =>
      exact (D.pairwiseDisjoint hne).le_bot
        (show (D.cycles j₁ ⊓ D.cycles j₂).Adj u v from ⟨he1, he2⟩)
  rw [hpart, Finset.card_biUnion hdisj]
  refine Finset.sum_congr rfl fun j hj => ?_
  rcases hM.2.2.2 j hj with ⟨S, hS, hSc⟩
  have hEq : M.filter (fun e => e ∈ (D.cycles j).edgeSet) = S := by
    ext e; rw [Finset.mem_filter, hS]
  rw [hEq, hSc]

lemma liftWorkingMatching_card {n : ℕ} (M : Finset (Sym2 (Fin (n - 4)))) :
    (liftWorkingMatching M).card = M.card := by
  unfold liftWorkingMatching
  exact Finset.card_image_of_injective M (Sym2.map.injective (workingColEquiv_inj n))

lemma disjoint_of_liftWorkingMatching_disjoint {n : ℕ}
    {M₁ M₂ : Finset (Sym2 (Fin (n - 4)))}
    (h : Disjoint (liftWorkingMatching M₁) (liftWorkingMatching M₂)) :
    Disjoint M₁ M₂ := by
  rw [Finset.disjoint_left] at h ⊢
  intro e h1 h2
  exact h (Finset.mem_image_of_mem _ h1) (Finset.mem_image_of_mem _ h2)

/-- Every Hamilton cycle `H_j` (`j ≠ 0`) has at least `n / 2` non-perimeter edges inside `W`
outside `F_forb` whenever `D.cycles 0 = cycleGraph n` and `2 * (9 + C_forb) ≤ n`. -/
lemma nonperim_cycle_lower_bound {n s : ℕ} [NeZero n] (hn : 5 ≤ n)
    {H : SimpleGraph (Fin n)} (D : HamiltonDecomp H s) (hs : 2 ≤ s)
    (hH1 : D.cycles ⟨0, by omega⟩ = SimpleGraph.cycleGraph n)
    {j : Fin s} (hj0 : j ≠ ⟨0, by omega⟩)
    {F_forb : Finset (Sym2 (Fin n))} {C_forb : ℕ}
    (hforb : forbCountInColor (D.cycles j) F_forb ≤ C_forb)
    (hn_big : 2 * (9 + C_forb) ≤ n) :
    ∃ E_np : Finset (Sym2 (Fin n)),
      (∀ e ∈ E_np, e ∈ (D.cycles j).edgeSet ∧ e ∉ F_forb ∧
        (∀ v ∈ e, 4 ≤ v.1) ∧
        ¬ @IsPerimeterEdge n (n - 4) ⟨by omega⟩ (fun i => (workingColEquivSub n i).1) e) ∧
      ((1 : ℝ) / 2) * (n : ℝ) ≤ (E_np.card : ℝ) := by
  classical
  have _ : NeZero (n - 4) := ⟨by omega⟩
  rcases (D.isCycle j).2 with ⟨φ₀⟩
  have φ : SimpleGraph.cycleGraph n ≃g D.cycles j := by rw [Fintype.card_fin] at φ₀; exact φ₀
  -- Enumerate all `n` edges of `D.cycles j` via `t ↦ s(φ t, φ (t + 1))`:
  let edgeJ (t : Fin n) : Sym2 (Fin n) := s(φ t, φ (t + 1))
  have hedgeJ_mem : ∀ t : Fin n, edgeJ t ∈ (D.cycles j).edgeSet := fun t => by
    change (D.cycles j).Adj (φ t) (φ (t + 1))
    rw [φ.map_rel_iff, cycleGraph_adj_iff_add (by omega)]
    exact Or.inr rfl
  have hedgeJ_inj : Function.Injective edgeJ := by
    intro t₁ t₂ h
    have h1 : (φ t₁ = φ t₂ ∧ φ (t₁ + 1) = φ (t₂ + 1)) ∨ (φ t₁ = φ (t₂ + 1) ∧ φ (t₁ + 1) = φ t₂) :=
      Sym2.eq_iff.mp h
    rcases h1 with ⟨ha, _⟩ | ⟨ha, hb⟩
    · exact φ.injective ha
    · have ht1 : t₁ = t₂ + 1 := φ.injective ha
      have ht2 : t₂ = t₁ + 1 := (φ.injective hb).symm
      exact (fin_add_one_no_two_cycle (by omega) ht1 ht2).elim
  let allE : Finset (Sym2 (Fin n)) := Finset.univ.image edgeJ
  have hallE_card : allE.card = n := by
    rw [Finset.card_image_of_injective _ hedgeJ_inj, Finset.card_univ, Fintype.card_fin]
  -- Bad edges in `allE`:
  -- (1) Touching `{0, 1, 2, 3}`: at most `8` (at most `2` per vertex `v < 4` since `φ` is a bijection!).
  let BadLow : Finset (Sym2 (Fin n)) := allE.filter fun e => ∃ v ∈ e, v.1 < 4
  have hBadLow_le : BadLow.card ≤ 8 := by
    have hsub : BadLow ⊆ (Finset.univ.filter fun v : Fin n => v.1 < 4).biUnion
        (fun v => {edgeJ (φ.symm v), edgeJ (φ.symm v - 1)}) := by
      intro e he
      rcases Finset.mem_filter.mp he with ⟨heA, v, hve, hv4⟩
      rcases Finset.mem_image.mp heA with ⟨t, _, rfl⟩
      refine Finset.mem_biUnion.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv4⟩, ?_⟩
      rcases Sym2.mem_iff.mp hve with rfl | rfl
      · simp
      · simp [add_sub_cancel_right]
    have h4 : (Finset.univ.filter fun v : Fin n => v.1 < 4).card = 4 := by
      have himg : (Finset.univ.filter fun v : Fin n => v.1 < 4) =
          (Finset.univ : Finset (Fin 4)).image (fun i => ⟨i.1, by omega⟩) := by
        ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        constructor
        · intro hv; exact ⟨⟨v.1, hv⟩, Fin.ext rfl⟩
        · rintro ⟨i, rfl⟩; exact i.2
      rw [himg, Finset.card_image_of_injective]
      · simp
      · intro a b h; exact Fin.ext (by simpa using congrArg Fin.val h)
    calc BadLow.card ≤ _ := Finset.card_le_card hsub
      _ ≤ ∑ v ∈ Finset.univ.filter (fun v : Fin n => v.1 < 4),
            ({edgeJ (φ.symm v), edgeJ (φ.symm v - 1)} : Finset _).card := Finset.card_biUnion_le
      _ ≤ ∑ _v ∈ Finset.univ.filter (fun v : Fin n => v.1 < 4), 2 :=
            Finset.sum_le_sum fun _ _ => Finset.card_le_two
      _ = 8 := by rw [Finset.sum_const, h4]; norm_num
  -- (2) Perimeter edges of `workingColEquiv n`: at most `1` (only the wrap-around `s(n - 1, 4)` can lie in `D.cycles j`!).
  let _ : NeZero (n - 4) := ⟨by omega⟩
  let wrapE : Sym2 (Fin n) :=
    s(workingColEquiv n ⟨n - 5, by omega⟩, workingColEquiv n ⟨0, by omega⟩)
  have hperim_wrap : ∀ e ∈ allE,
      IsPerimeterEdge (fun i : Fin (n - 4) => (workingColEquivSub n i).1) e → e = wrapE := by
    intro e he ⟨i, hi⟩
    have hi_W : e = s(workingColEquiv n i, workingColEquiv n (i + 1)) := hi
    have heJ : e ∈ (D.cycles j).edgeSet := by
      rcases Finset.mem_image.mp he with ⟨t, _, rfl⟩; exact hedgeJ_mem t
    by_cases hlast : i.1 + 1 < n - 4
    · exfalso
      have hsucc : workingColEquiv n (i + 1) = workingColEquiv n i + 1 := by
        have hval1 : (i + 1 : Fin (n - 4)).1 = i.1 + 1 := fin_add_one_val (by omega) i hlast
        have hval2 : (workingColEquiv n i + 1 : Fin n).1 = (workingColEquiv n i).1 + 1 :=
          fin_add_one_val (by omega) (workingColEquiv n i) (by simp only [workingColEquiv]; omega)
        ext; rw [hval2]; simp only [workingColEquiv, hval1]
      have hadj0 : (D.cycles ⟨0, by omega⟩).Adj (workingColEquiv n i) (workingColEquiv n (i + 1)) := by
        rw [hH1, hsucc, cycleGraph_adj_iff_add (by omega)]; exact Or.inr rfl
      have hadjj : (D.cycles j).Adj (workingColEquiv n i) (workingColEquiv n (i + 1)) := by
        change s(workingColEquiv n i, workingColEquiv n (i + 1)) ∈ (D.cycles j).edgeSet
        rw [← hi_W]; exact heJ
      exact (D.pairwiseDisjoint hj0).le_bot
        (show (D.cycles j ⊓ D.cycles ⟨0, by omega⟩).Adj _ _ from ⟨hadjj, hadj0⟩)
    · have hi_lt : i.1 < n - 4 := i.2
      have hi_eq : i = ⟨n - 5, by omega⟩ := Fin.ext (show i.1 = n - 5 by omega)
      have hi1_eq : i + 1 = ⟨0, by omega⟩ := by
        ext
        change (i + 1 : Fin (n - 4)).1 = 0
        rw [Fin.val_add, hi_eq]
        by_cases h5 : n = 5
        · subst h5; simp
        · rw [fin_one_val (by omega)]
          have : n - 5 + 1 = n - 4 := by omega
          rw [this, Nat.mod_self]
      change e = s(workingColEquiv n ⟨n - 5, by omega⟩, workingColEquiv n ⟨0, by omega⟩)
      rw [hi_W, hi1_eq]
      exact congrArg (fun x => s(workingColEquiv n x, workingColEquiv n ⟨0, by omega⟩)) hi_eq
  -- (3) Forbidden edges in `allE`: at most `C_forb`.
  let BadForb : Finset (Sym2 (Fin n)) := allE.filter fun e => e ∈ F_forb
  have hBadForb_le : BadForb.card ≤ C_forb := by
    have hsub : BadForb ⊆ F_forb.filter (fun e => e ∈ (D.cycles j).edgeSet) := by
      intro e he
      rcases Finset.mem_filter.mp he with ⟨heA, heF⟩
      rcases Finset.mem_image.mp heA with ⟨t, _, rfl⟩
      exact Finset.mem_filter.mpr ⟨heF, hedgeJ_mem t⟩
    exact le_trans (Finset.card_le_card hsub) (by simpa [forbCountInColor] using hforb)
  let E_np := allE \ (BadLow ∪ BadForb ∪ {wrapE})
  refine ⟨E_np, ?_, ?_⟩
  · intro e he
    rcases Finset.mem_sdiff.mp he with ⟨heA, hnb⟩
    simp only [Finset.mem_union, Finset.mem_singleton, not_or] at hnb
    rcases Finset.mem_image.mp heA with ⟨t, _, rfl⟩
    refine ⟨hedgeJ_mem t, ?_, ?_, ?_⟩
    · intro hF; exact hnb.1.2 (Finset.mem_filter.mpr ⟨heA, hF⟩)
    · intro v hv; by_contra hlt; push Not at hlt
      exact hnb.1.1 (Finset.mem_filter.mpr ⟨heA, v, hv, hlt⟩)
    · intro hp; exact hnb.2 (hperim_wrap _ heA hp)
  · have hbad_card : (BadLow ∪ BadForb ∪ {wrapE}).card ≤ 9 + C_forb := by
      have h1 := Finset.card_union_le (BadLow ∪ BadForb) {wrapE}
      have h2 := Finset.card_union_le BadLow BadForb
      simp only [Finset.card_singleton] at h1
      omega
    have hEnp_ge : n - (9 + C_forb) ≤ E_np.card := by
      have h1 := Finset.le_card_sdiff (BadLow ∪ BadForb ∪ {wrapE}) allE
      dsimp only [E_np]; omega
    have hnat : n ≤ 2 * E_np.card := by omega
    have hreal : (n : ℝ) ≤ 2 * (E_np.card : ℝ) := by exact_mod_cast hnat
    linarith

lemma forb_matching_bounds {n s : ℕ} {H : SimpleGraph (Fin n)} (D : HamiltonDecomp H s)
    {C_colors : Finset (Fin s)} {k : Fin s → ℕ} {W : Finset (Fin n)}
    {M : Finset (Sym2 (Fin n))} (hM : IsRainbowMatching D.cycles C_colors k W M)
    (hk2 : ∀ j ∈ C_colors, k j ≤ 2) :
    (∀ j ∈ C_colors, forbCountInColor (D.cycles j) M ≤ 2) ∧ maxDegOfEdges M 1 := by
  classical
  constructor
  · intro j hj
    rcases hM.2.2.2 j hj with ⟨S, hS, hSc⟩
    have hEq : M.filter (fun e => e ∈ (D.cycles j).edgeSet) = S := by
      ext e; rw [Finset.mem_filter, hS]
    change (M.filter fun e => e ∈ (D.cycles j).edgeSet).card ≤ 2
    rw [hEq, hSc]; exact hk2 j hj
  · intro v
    refine Finset.card_le_one.mpr ?_
    intro e₁ h1 e₂ h2
    rcases Finset.mem_filter.mp h1 with ⟨he1M, hv1⟩
    rcases Finset.mem_filter.mp h2 with ⟨he2M, hv2⟩
    by_contra hne
    exact hM.1.2 e₁ he1M e₂ he2M hne v hv1 hv2

/-- Re-index the color part `{c // c ∈ C'}` of a `Tripartite3Graph` along `eC : Fin k' ≃ {c // c ∈ C'}`. -/
def reindexTripartite {k' : ℕ} {C' : Type*} [DecidableEq C'] {B : Type*} [DecidableEq B]
    (eC : Fin k' ≃ C') (Hstar : Tripartite3Graph (Fin k') C' B) :
    Tripartite3Graph (Fin k') (Fin k') B where
  edges := Hstar.edges.image fun t => (t.1, eC.symm t.2.1, t.2.2)

lemma reindexTripartite_mem {k' : ℕ} {C' : Type*} [DecidableEq C'] {B : Type*} [DecidableEq B]
    (eC : Fin k' ≃ C') (Hstar : Tripartite3Graph (Fin k') C' B) (a c : Fin k') (b : B) :
    (a, c, b) ∈ (reindexTripartite eC Hstar).edges ↔ (a, eC c, b) ∈ Hstar.edges := by
  simp only [reindexTripartite, Finset.mem_image]
  constructor
  · rintro ⟨⟨a', c', b'⟩, hm, h⟩
    rcases Prod.mk.inj h with ⟨rfl, h2⟩
    rcases Prod.mk.inj h2 with ⟨hc, rfl⟩
    have : c' = eC c := by rw [← hc, Equiv.apply_symm_apply]
    rwa [← this]
  · intro hm; exact ⟨(a, eC c, b), hm, by simp⟩

lemma reindexTripartite_props {k' : ℕ} {C' : Type*} [DecidableEq C'] {B : Type*} [DecidableEq B]
    (eC : Fin k' ≃ C') (Hstar : Tripartite3Graph (Fin k') C' B) :
    let H' := reindexTripartite eC Hstar
    (∀ a, H'.degA a = Hstar.degA a) ∧
    (∀ c, H'.degC c = Hstar.degC (eC c)) ∧
    (∀ b, H'.degB b = Hstar.degB b) ∧
    (Hstar.CodegLe 2 → H'.CodegLe 2) ∧
    (∀ a₀ β : Fin k',
      (H'.edges.filter fun t =>
        t.1 ≠ a₀ ∧ t.2.1 ≠ β ∧
        ∃ y₁ y₂ : B, t.2.2 ≠ y₁ ∧ t.2.2 ≠ y₂ ∧ y₁ ≠ y₂ ∧
          (a₀, t.2.1, y₁) ∈ H'.edges ∧ (t.1, β, y₂) ∈ H'.edges).card =
      (Hstar.edges.filter fun t =>
        t.1 ≠ a₀ ∧ t.2.1 ≠ eC β ∧
        ∃ y₁ y₂ : B, t.2.2 ≠ y₁ ∧ t.2.2 ≠ y₂ ∧ y₁ ≠ y₂ ∧
          (a₀, t.2.1, y₁) ∈ Hstar.edges ∧ (t.1, eC β, y₂) ∈ Hstar.edges).card) := by
  classical
  dsimp only
  let fwd : Fin k' × C' × B → Fin k' × Fin k' × B := fun t => (t.1, eC.symm t.2.1, t.2.2)
  have hfwd_inj : Function.Injective fwd := by
    rintro ⟨a₁, c₁, b₁⟩ ⟨a₂, c₂, b₂⟩ h
    rcases Prod.mk.inj h with ⟨rfl, h2⟩
    rcases Prod.mk.inj h2 with ⟨hc, rfl⟩
    exact Prod.ext rfl (Prod.ext (eC.symm.injective hc) rfl)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro a
    unfold Tripartite3Graph.degA
    have heq : (reindexTripartite eC Hstar).edges.filter (fun t => t.1 = a) =
        (Hstar.edges.filter fun t => t.1 = a).image fwd := by
      ext ⟨a', c', b'⟩
      simp only [Finset.mem_filter, reindexTripartite_mem, Finset.mem_image, fwd]
      constructor
      · rintro ⟨hm, rfl⟩; exact ⟨(a', eC c', b'), ⟨hm, rfl⟩, by simp⟩
      · rintro ⟨⟨a₁, c₁, b₁⟩, ⟨hm, rfl⟩, h⟩
        rcases Prod.mk.inj h with ⟨rfl, h2⟩; rcases Prod.mk.inj h2 with ⟨rfl, rfl⟩
        exact ⟨by simpa using hm, rfl⟩
    rw [heq, Finset.card_image_of_injective _ hfwd_inj]
  · intro c
    unfold Tripartite3Graph.degC
    have heq : (reindexTripartite eC Hstar).edges.filter (fun t => t.2.1 = c) =
        (Hstar.edges.filter fun t => t.2.1 = eC c).image fwd := by
      ext ⟨a', c', b'⟩
      simp only [Finset.mem_filter, reindexTripartite_mem, Finset.mem_image, fwd]
      constructor
      · rintro ⟨hm, rfl⟩; exact ⟨(a', eC c', b'), ⟨hm, rfl⟩, by simp⟩
      · rintro ⟨⟨a₁, c₁, b₁⟩, ⟨hm, hc1⟩, h⟩
        rcases Prod.mk.inj h with ⟨rfl, h2⟩; rcases Prod.mk.inj h2 with ⟨rfl, rfl⟩
        exact ⟨by simpa using hm, by rw [hc1, Equiv.symm_apply_apply]⟩
    rw [heq, Finset.card_image_of_injective _ hfwd_inj]
  · intro b
    unfold Tripartite3Graph.degB
    have heq : (reindexTripartite eC Hstar).edges.filter (fun t => t.2.2 = b) =
        (Hstar.edges.filter fun t => t.2.2 = b).image fwd := by
      ext ⟨a', c', b'⟩
      simp only [Finset.mem_filter, reindexTripartite_mem, Finset.mem_image, fwd]
      constructor
      · rintro ⟨hm, rfl⟩; exact ⟨(a', eC c', b'), ⟨hm, rfl⟩, by simp⟩
      · rintro ⟨⟨a₁, c₁, b₁⟩, ⟨hm, rfl⟩, h⟩
        rcases Prod.mk.inj h with ⟨rfl, h2⟩; rcases Prod.mk.inj h2 with ⟨rfl, rfl⟩
        exact ⟨by simpa using hm, rfl⟩
    rw [heq, Finset.card_image_of_injective _ hfwd_inj]
  · intro hcod
    refine ⟨fun a c => ?_, fun a b => ?_, fun c b => ?_⟩
    · have heq : (reindexTripartite eC Hstar).edges.filter (fun t => t.1 = a ∧ t.2.1 = c) =
          (Hstar.edges.filter fun t => t.1 = a ∧ t.2.1 = eC c).image fwd := by
        ext ⟨a', c', b'⟩
        simp only [Finset.mem_filter, reindexTripartite_mem, Finset.mem_image, fwd]
        constructor
        · rintro ⟨hm, rfl, rfl⟩; exact ⟨(a', eC c', b'), ⟨hm, rfl, rfl⟩, by simp⟩
        · rintro ⟨⟨a₁, c₁, b₁⟩, ⟨hm, rfl, hc1⟩, h⟩
          rcases Prod.mk.inj h with ⟨rfl, h2⟩; rcases Prod.mk.inj h2 with ⟨rfl, rfl⟩
          exact ⟨by simpa using hm, rfl, by rw [hc1, Equiv.symm_apply_apply]⟩
      rw [heq, Finset.card_image_of_injective _ hfwd_inj]; exact hcod.1 a (eC c)
    · have heq : (reindexTripartite eC Hstar).edges.filter (fun t => t.1 = a ∧ t.2.2 = b) =
          (Hstar.edges.filter fun t => t.1 = a ∧ t.2.2 = b).image fwd := by
        ext ⟨a', c', b'⟩
        simp only [Finset.mem_filter, reindexTripartite_mem, Finset.mem_image, fwd]
        constructor
        · rintro ⟨hm, rfl, rfl⟩; exact ⟨(a', eC c', b'), ⟨hm, rfl, rfl⟩, by simp⟩
        · rintro ⟨⟨a₁, c₁, b₁⟩, ⟨hm, rfl, rfl⟩, h⟩
          rcases Prod.mk.inj h with ⟨rfl, h2⟩; rcases Prod.mk.inj h2 with ⟨rfl, rfl⟩
          exact ⟨by simpa using hm, rfl, rfl⟩
      rw [heq, Finset.card_image_of_injective _ hfwd_inj]; exact hcod.2.1 a b
    · have heq : (reindexTripartite eC Hstar).edges.filter (fun t => t.2.1 = c ∧ t.2.2 = b) =
          (Hstar.edges.filter fun t => t.2.1 = eC c ∧ t.2.2 = b).image fwd := by
        ext ⟨a', c', b'⟩
        simp only [Finset.mem_filter, reindexTripartite_mem, Finset.mem_image, fwd]
        constructor
        · rintro ⟨hm, rfl, rfl⟩; exact ⟨(a', eC c', b'), ⟨hm, rfl, rfl⟩, by simp⟩
        · rintro ⟨⟨a₁, c₁, b₁⟩, ⟨hm, hc1, rfl⟩, h⟩
          rcases Prod.mk.inj h with ⟨rfl, h2⟩; rcases Prod.mk.inj h2 with ⟨rfl, rfl⟩
          exact ⟨by simpa using hm, by rw [hc1, Equiv.symm_apply_apply], rfl⟩
      rw [heq, Finset.card_image_of_injective _ hfwd_inj]; exact hcod.2.2 (eC c) b
  · intro a₀ β
    have heq :
        ((reindexTripartite eC Hstar).edges.filter fun t =>
          t.1 ≠ a₀ ∧ t.2.1 ≠ β ∧
          ∃ y₁ y₂ : B, t.2.2 ≠ y₁ ∧ t.2.2 ≠ y₂ ∧ y₁ ≠ y₂ ∧
            (a₀, t.2.1, y₁) ∈ (reindexTripartite eC Hstar).edges ∧
            (t.1, β, y₂) ∈ (reindexTripartite eC Hstar).edges) =
        (Hstar.edges.filter fun t =>
          t.1 ≠ a₀ ∧ t.2.1 ≠ eC β ∧
          ∃ y₁ y₂ : B, t.2.2 ≠ y₁ ∧ t.2.2 ≠ y₂ ∧ y₁ ≠ y₂ ∧
            (a₀, t.2.1, y₁) ∈ Hstar.edges ∧ (t.1, eC β, y₂) ∈ Hstar.edges).image fwd := by
      ext ⟨a', c', b'⟩
      simp only [Finset.mem_filter, reindexTripartite_mem, Finset.mem_image, fwd]
      constructor
      · rintro ⟨hm, ha, hc, y₁, y₂, h1, h2, h3, hm1, hm2⟩
        refine ⟨(a', eC c', b'), ⟨hm, ha, fun h => hc (eC.injective h), y₁, y₂, h1, h2, h3, hm1, hm2⟩, by simp⟩
      · rintro ⟨⟨a₁, c₁, b₁⟩, ⟨hm, ha, hc, y₁, y₂, h1, h2, h3, hm1, hm2⟩, h⟩
        rcases Prod.mk.inj h with ⟨rfl, h2'⟩; rcases Prod.mk.inj h2' with ⟨rfl, rfl⟩
        refine ⟨by simpa using hm, ha, fun h' => hc (by rw [← h', Equiv.apply_symm_apply]),
          y₁, y₂, h1, h2, h3, by simpa using hm1, hm2⟩
    rw [heq, Finset.card_image_of_injective _ hfwd_inj]

/-- Rotate a cycle isomorphism `φ : cycleGraph n ≃g C` by offset `start : ℕ`. -/
def rotateCycleIso {n : ℕ} [NeZero n] (hn : 3 ≤ n) {C : SimpleGraph (Fin n)}
    (φ : SimpleGraph.cycleGraph n ≃g C) (start : ℕ) :
    SimpleGraph.cycleGraph n ≃g C where
  toEquiv := (Equiv.addRight (⟨start % n, Nat.mod_lt _ (NeZero.pos n)⟩ : Fin n)).trans φ.toEquiv
  map_rel_iff' := by
    intro a b
    simp only [Equiv.trans_apply, Equiv.coe_addRight, RelIso.coe_fn_toEquiv, φ.map_rel_iff,
      cycleGraph_adj_iff_add hn]
    set c : Fin n := ⟨start % n, Nat.mod_lt _ (NeZero.pos n)⟩
    constructor <;> rintro (h | h)
    · left; rw [add_right_comm b c 1] at h; exact add_right_cancel h
    · right; rw [add_right_comm a c 1] at h; exact add_right_cancel h
    · left; rw [h, add_right_comm]
    · right; rw [h, add_right_comm]

lemma rotateCycleIso_apply {n : ℕ} [NeZero n] (hn : 3 ≤ n) {C : SimpleGraph (Fin n)}
    (φ : SimpleGraph.cycleGraph n ≃g C) (start t : ℕ) (ht : t < n) :
    rotateCycleIso hn φ start ⟨t, ht⟩ = φ ⟨(start + t) % n, Nat.mod_lt _ (NeZero.pos n)⟩ := by
  simp only [rotateCycleIso, RelIso.coe_fn_mk, Equiv.trans_apply, Equiv.coe_addRight,
    RelIso.coe_fn_toEquiv]
  congr 1
  ext
  simp [Fin.val_add, Nat.add_comm]

lemma rotateCycleIso_apply_succ {n : ℕ} [NeZero n] (hn : 3 ≤ n) {C : SimpleGraph (Fin n)}
    (φ : SimpleGraph.cycleGraph n ≃g C) (start t : ℕ) (ht : t < n) :
    rotateCycleIso hn φ start (⟨t, ht⟩ + 1) = φ ⟨(start + t + 1) % n, Nat.mod_lt _ (NeZero.pos n)⟩ := by
  simp only [rotateCycleIso, RelIso.coe_fn_mk, Equiv.trans_apply, Equiv.coe_addRight,
    RelIso.coe_fn_toEquiv]
  congr 1
  ext
  have h1 : (1 : Fin n).1 = 1 := fin_one_val (by omega)
  simp only [Fin.val_add, h1, Nat.mod_add_mod, Nat.add_mod_mod]
  congr 1; omega

/-- Every edge of `C` is `s(φ₂ k, φ₂ (k + 1))` for some `k : Fin n`. -/
lemma cycle_edge_eq_step {n : ℕ} [NeZero n] (hn : 3 ≤ n) {C : SimpleGraph (Fin n)}
    (φ₂ : SimpleGraph.cycleGraph n ≃g C) {e : Sym2 (Fin n)} (he : e ∈ C.edgeSet) :
    ∃ k : Fin n, e = s(φ₂ k, φ₂ (k + 1)) := by
  induction e using Sym2.ind with
  | _ u v =>
    have hadj : (SimpleGraph.cycleGraph n).Adj (φ₂.symm u) (φ₂.symm v) :=
      φ₂.symm.map_rel_iff.mpr he
    rcases (cycleGraph_adj_iff_add hn _ _).mp hadj with h | h
    · refine ⟨φ₂.symm v, ?_⟩
      have hu : u = φ₂ (φ₂.symm v + 1) := by rw [← h]; simp
      rw [hu]; simp [Sym2.eq_swap]
    · refine ⟨φ₂.symm u, ?_⟩
      have hv : v = φ₂ (φ₂.symm u + 1) := by rw [← h]; simp
      rw [hv]; simp

end WorkingColHelpers

section OddSEvenPathForest

/-- **Odd-`s` even-path-forest bridge:**
Unpacking a size-`k'` acyclic rainbow matching `M'_A` over a port-split of `M_od`
(enumerated by `pairs : Fin k' → Fin n × Fin n`) yields an even-path forest `M_A ∪ M_od`. -/
lemma odd_s_isEvenPathForest {n k' : ℕ}
    (M_od : Finset (Sym2 (Fin n)))
    (pairs : Fin k' → Fin n × Fin n)
    (hpairs_ne : ∀ i, (pairs i).1 ≠ (pairs i).2)
    (hpairs_disj : ∀ i j, i ≠ j →
      (pairs i).1 ≠ (pairs j).1 ∧ (pairs i).1 ≠ (pairs j).2 ∧
      (pairs i).2 ≠ (pairs j).1 ∧ (pairs i).2 ≠ (pairs j).2)
    (hMod_eq : ∀ e, e ∈ M_od ↔ ∃ i : Fin k', e = s((pairs i).1, (pairs i).2))
    (U_W : Finset (Fin n))
    (hU_disj : ∀ i, (pairs i).1 ∉ U_W ∧ (pairs i).2 ∉ U_W)
    (σ_split : Fin k' → Bool)
    (M'_A : Finset (Fin k' × Fin k' × Fin n))
    (hM'_card : M'_A.card = k')
    (hM'_inj : ∀ t₁ ∈ M'_A, ∀ t₂ ∈ M'_A, t₁ ≠ t₂ → t₁.1 ≠ t₂.1 ∧ t₁.2.1 ≠ t₂.2.1 ∧ t₁.2.2 ≠ t₂.2.2)
    (hM'_dst : ∀ t ∈ M'_A, t.2.2 ∈ U_W ∨ ∃ j : Fin k', j ≠ t.1 ∧ t.2.2 = splitB pairs σ_split j)
    (hM'_acyc : Tripartite3Graph.IsAcyclicUnion (splitB pairs σ_split) M'_A) :
    IsEvenPathForest (M'_A.image fun t => s(splitA pairs σ_split t.1, t.2.2)) M_od := by
  classical
  let A_v := splitA pairs σ_split
  let B_v := splitB pairs σ_split
  let M_A : Finset (Sym2 (Fin n)) := M'_A.image fun t => s(A_v t.1, t.2.2)
  have hAB_ne : ∀ i j : Fin k', A_v i ≠ B_v j := by
    intro i j
    dsimp only [A_v, B_v, splitA, splitB]
    by_cases hij : i = j
    · subst hij; cases σ_split i
      · exact (hpairs_ne i).symm
      · exact hpairs_ne i
    · have hd := hpairs_disj i j hij
      cases σ_split i <;> cases σ_split j <;> simp only [↓reduceIte, Bool.false_eq_true]
      · exact hd.2.2.1
      · exact hd.2.2.2
      · exact hd.1
      · exact hd.2.1
  have hA_inj : Function.Injective A_v := by
    intro i j h
    by_contra hne
    have hd := hpairs_disj i j hne
    dsimp only [A_v, splitA] at h
    cases hi : σ_split i <;> cases hj : σ_split j <;> simp only [hi, hj, ↓reduceIte, Bool.false_eq_true] at h
    · exact hd.2.2.2 h
    · exact hd.2.2.1 h
    · exact hd.2.1 h
    · exact hd.1 h
  have hB_inj : Function.Injective B_v := by
    intro i j h
    by_contra hne
    have hd := hpairs_disj i j hne
    dsimp only [B_v, splitB] at h
    cases hi : σ_split i <;> cases hj : σ_split j <;> simp only [hi, hj, ↓reduceIte, Bool.false_eq_true] at h
    · exact hd.1 h
    · exact hd.2.1 h
    · exact hd.2.2.1 h
    · exact hd.2.2.2 h
  have hAU_disj : ∀ i, A_v i ∉ U_W := fun i => by
    dsimp only [A_v, splitA]; cases σ_split i
    · exact (hU_disj i).2
    · exact (hU_disj i).1
  have hdst_not_A : ∀ t ∈ M'_A, ∀ j : Fin k', t.2.2 ≠ A_v j := by
    intro t ht j heq
    rcases hM'_dst t ht with hU | ⟨i, _, hi⟩
    · exact hAU_disj j (heq ▸ hU)
    · exact hAB_ne j i (heq.symm.trans hi)
  have hpair_eq : ∀ i : Fin k', s((pairs i).1, (pairs i).2) = s(A_v i, B_v i) := fun i => by
    dsimp only [A_v, B_v, splitA, splitB]; cases σ_split i <;> simp [Sym2.eq_swap]
  have hdisj : Disjoint M_A M_od := by
    rw [Finset.disjoint_left]
    intro e h1 h2
    rcases Finset.mem_image.mp h1 with ⟨t, ht, rfl⟩
    rcases (hMod_eq _).mp h2 with ⟨i, hi⟩
    rw [hpair_eq i] at hi
    rcases Sym2.eq_iff.mp hi with ⟨hA, hB⟩ | ⟨hAB, _⟩
    · have hit : t.1 = i := hA_inj hA
      subst hit
      rcases hM'_dst t ht with hU | ⟨j, hji, hjB⟩
      · exact (hU_disj t.1).1 (by
          dsimp only [B_v, splitB] at hB; cases hσ : σ_split t.1
          · rw [hσ] at hB; simp at hB; exact hB ▸ hU
          · exfalso; rw [hσ] at hB; simp at hB; exact (hU_disj t.1).2 (hB ▸ hU))
      · exact hji (hB_inj (hjB.symm.trans hB))
    · exact hAB_ne t.1 i hAB
  have hMod_match : IsMatching M_od := by
    refine ⟨fun e he => ?_, fun e₁ h1 e₂ h2 hne v hv1 hv2 => ?_⟩
    · rcases (hMod_eq e).mp he with ⟨i, rfl⟩
      rw [Sym2.mk_isDiag_iff]; exact hpairs_ne i
    · rcases (hMod_eq e₁).mp h1 with ⟨i, rfl⟩
      rcases (hMod_eq e₂).mp h2 with ⟨j, rfl⟩
      have hij : i ≠ j := fun h => hne (by subst h; rfl)
      have hd := hpairs_disj i j hij
      rcases Sym2.mem_iff.mp hv1 with rfl | rfl <;> rcases Sym2.mem_iff.mp hv2 with h | h
      · exact hd.1 h
      · exact hd.2.1 h
      · exact hd.2.2.1 h
      · exact hd.2.2.2 h
  have hMA_match : IsMatching M_A := by
    refine ⟨fun e he => ?_, fun e₁ h1 e₂ h2 hne v hv1 hv2 => ?_⟩
    · rcases Finset.mem_image.mp he with ⟨t, ht, rfl⟩
      rw [Sym2.mk_isDiag_iff]; exact (hdst_not_A t ht t.1).symm
    · rcases Finset.mem_image.mp h1 with ⟨t₁, ht1, rfl⟩
      rcases Finset.mem_image.mp h2 with ⟨t₂, ht2, rfl⟩
      have htne : t₁ ≠ t₂ := fun h => hne (by subst h; rfl)
      have hi := hM'_inj t₁ ht1 t₂ ht2 htne
      rcases Sym2.mem_iff.mp hv1 with rfl | rfl <;> rcases Sym2.mem_iff.mp hv2 with h | h
      · exact hi.1 (hA_inj h)
      · exact hdst_not_A t₂ ht2 t₁.1 h.symm
      · exact hdst_not_A t₁ ht1 t₂.1 h
      · exact hi.2.2 h
  -- Surjectivity of `t ↦ t.1` on `M'_A`:
  have hex_A : ∀ i : Fin k', ∃ t ∈ M'_A, t.1 = i := by
    have hinj : Set.InjOn (Prod.fst : Fin k' × Fin k' × Fin n → Fin k') (M'_A : Set (Fin k' × Fin k' × Fin n)) :=
      fun t₁ h1 t₂ h2 heq => by by_contra hne; exact (hM'_inj t₁ (Finset.mem_coe.mp h1) t₂ (Finset.mem_coe.mp h2) hne).1 heq
    have hcard : (M'_A.image Prod.fst).card = k' := by
      rw [Finset.card_image_of_injOn hinj, hM'_card]
    have huniv : M'_A.image Prod.fst = Finset.univ :=
      Finset.eq_univ_of_card _ (by rw [hcard, Fintype.card_fin])
    intro i
    have hi : i ∈ M'_A.image Prod.fst := huniv ▸ Finset.mem_univ i
    exact Finset.mem_image.mp hi
  -- Define functional alternating digraph `Dig` on `Fin n`:
  let Dig : Digraph (Fin n) :=
    { Adj := fun u v =>
        (∃ i : Fin k', u = B_v i ∧ v = A_v i) ∨
        (∃ t ∈ M'_A, u = A_v t.1 ∧ v = t.2.2)
      loopless := by
        intro u h
        rcases h with ⟨i, h1, h2⟩ | ⟨t, ht, h1, h2⟩
        · exact hAB_ne i i (h2.symm.trans h1)
        · exact hdst_not_A t ht t.1 (h2.symm.trans h1) }
  have hUnd : Dig.underlying = graphOfEdges (M_A ∪ M_od) := by
    ext u v
    simp only [Digraph.underlying, graphOfEdges, Dig, Finset.mem_union]
    constructor
    · rintro ((⟨i, rfl, rfl⟩ | ⟨t, ht, rfl, rfl⟩) | (⟨i, rfl, rfl⟩ | ⟨t, ht, rfl, rfl⟩))
      · exact ⟨(hAB_ne i i).symm, Or.inr ((hMod_eq _).mpr ⟨i, by rw [hpair_eq i, Sym2.eq_swap]⟩)⟩
      · exact ⟨(hdst_not_A t ht t.1).symm, Or.inl (Finset.mem_image_of_mem _ ht)⟩
      · exact ⟨hAB_ne i i, Or.inr ((hMod_eq _).mpr ⟨i, by rw [hpair_eq i]⟩)⟩
      · exact ⟨hdst_not_A t ht t.1, Or.inl (by rw [Sym2.eq_swap]; exact Finset.mem_image_of_mem _ ht)⟩
    · rintro ⟨_, hMA | hMod⟩
      · rcases Finset.mem_image.mp hMA with ⟨t, ht, heq⟩
        rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inl (Or.inr ⟨t, ht, rfl, rfl⟩)
        · exact Or.inr (Or.inr ⟨t, ht, rfl, rfl⟩)
      · rcases (hMod_eq _).mp hMod with ⟨i, heq⟩
        rw [hpair_eq i] at heq
        rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inr (Or.inl ⟨i, rfl, rfl⟩)
        · exact Or.inl (Or.inl ⟨i, rfl, rfl⟩)
  have hOut : ∀ u v₁ v₂, Dig.Adj u v₁ → Dig.Adj u v₂ → v₁ = v₂ := by
    intro u v₁ v₂ h1 h2
    rcases h1 with ⟨i₁, rfl, rfl⟩ | ⟨t₁, ht1, rfl, rfl⟩ <;>
    rcases h2 with ⟨i₂, hB, rfl⟩ | ⟨t₂, ht2, hA, rfl⟩
    · rw [hB_inj hB]
    · exact absurd hA.symm (hAB_ne t₂.1 i₁)
    · exact absurd hB (hAB_ne t₁.1 i₂)
    · have hi : t₁.1 = t₂.1 := hA_inj hA
      have ht : t₁ = t₂ := by by_contra hne; exact (hM'_inj t₁ ht1 t₂ ht2 hne).1 hi
      rw [ht]
  have hIn : ∀ u₁ u₂ v, Dig.Adj u₁ v → Dig.Adj u₂ v → u₁ = u₂ := by
    intro u₁ u₂ v h1 h2
    rcases h1 with ⟨i₁, rfl, rfl⟩ | ⟨t₁, ht1, rfl, rfl⟩ <;>
    rcases h2 with ⟨i₂, rfl, hA⟩ | ⟨t₂, ht2, rfl, hdst⟩
    · rw [hA_inj hA]
    · exact absurd hdst.symm (hdst_not_A t₂ ht2 i₁)
    · exact absurd hA (hdst_not_A t₁ ht1 i₂)
    · have ht : t₁ = t₂ := by by_contra hne; exact (hM'_inj t₁ ht1 t₂ ht2 hne).2.2 hdst
      rw [ht]
  -- Lift `Dig` to `directedUnionGraph B_v M'_A` to get acyclicity:
  let toSum : Fin n → Fin k' ⊕ Fin n := fun x =>
    if h : ∃ i : Fin k', A_v i = x then Sum.inl (Classical.choose h) else Sum.inr x
  have htoSum_A : ∀ i : Fin k', toSum (A_v i) = Sum.inl i := fun i => by
    have hex : ∃ j : Fin k', A_v j = A_v i := ⟨i, rfl⟩
    simp only [toSum, hex, ↓reduceDIte]
    exact congrArg Sum.inl (hA_inj (Classical.choose_spec hex))
  have htoSum_notA : ∀ x : Fin n, (∀ i : Fin k', A_v i ≠ x) → toSum x = Sum.inr x := fun x hx => by
    have hnex : ¬ ∃ i : Fin k', A_v i = x := fun ⟨i, hi⟩ => hx i hi
    simp only [toSum, hnex, ↓reduceDIte]
  have hDig_lift : ∀ u v, Dig.Adj u v →
      (Tripartite3Graph.directedUnionGraph B_v M'_A).Adj (toSum u) (toSum v) := by
    intro u v huv
    rcases huv with ⟨i, rfl, rfl⟩ | ⟨t, ht, rfl, rfl⟩
    · rw [htoSum_notA (B_v i) (fun j => hAB_ne j i), htoSum_A i]
      exact rfl
    · rw [htoSum_A t.1, htoSum_notA t.2.2 (fun j => (hdst_not_A t ht j).symm)]
      exact ⟨t.2.1, ht⟩
  have hAcyc : ∀ v, ¬ Relation.TransGen Dig.Adj v v := by
    intro v htr
    have htr' : Relation.TransGen (Tripartite3Graph.directedUnionGraph B_v M'_A).Adj (toSum v) (toSum v) :=
      htr.lift toSum hDig_lift
    exact hM'_acyc (toSum v) htr'
  let parity : Fin n → Bool := fun x => decide (∃ i : Fin k', A_v i = x)
  have hflip : ∀ u v, Dig.Adj u v → parity u ≠ parity v := by
    intro u v huv
    rcases huv with ⟨i, rfl, rfl⟩ | ⟨t, ht, rfl, rfl⟩
    · have hp1 : parity (B_v i) = false := by
        simp only [parity, decide_eq_false_iff_not]; rintro ⟨j, hj⟩; exact hAB_ne j i hj
      have hp2 : parity (A_v i) = true := by
        simp only [parity, decide_eq_true_eq]; exact ⟨i, rfl⟩
      rw [hp1, hp2]; decide
    · have hp1 : parity (A_v t.1) = true := by
        simp only [parity, decide_eq_true_eq]; exact ⟨t.1, rfl⟩
      have hp2 : parity t.2.2 = false := by
        simp only [parity, decide_eq_false_iff_not]; rintro ⟨j, hj⟩; exact hdst_not_A t ht j hj.symm
      rw [hp1, hp2]; decide
  have htrue_in : ∀ v, parity v = true → ∃ u, Dig.Adj u v := by
    intro v hv
    rcases (decide_eq_true_eq.mp hv) with ⟨i, rfl⟩
    exact ⟨B_v i, Or.inl ⟨i, rfl, rfl⟩⟩
  have htrue_out : ∀ v, parity v = true → ∃ w, Dig.Adj v w := by
    intro v hv
    rcases (decide_eq_true_eq.mp hv) with ⟨i, rfl⟩
    rcases hex_A i with ⟨t, ht, hti⟩
    subst hti
    exact ⟨t.2.2, Or.inr ⟨t, ht, rfl, rfl⟩⟩
  have ⟨hG_acyc, hG_odd⟩ := odd_components_and_acyclic_of_functional_digraph
    Dig (graphOfEdges (M_A ∪ M_od)) hUnd hAcyc hOut hIn parity hflip htrue_in htrue_out
  exact ⟨hdisj, hMA_match, hMod_match, hG_acyc, hG_odd⟩

end OddSEvenPathForest

section CycleFactorFixedSlack

/-- Enumerate a matching `M_W` of size `r` into pairwise disjoint ordered pairs `pairs : Fin r → Fin n × Fin n`. -/
private lemma enumerate_matching_pairs {n r : ℕ}
    {M_W : Finset (Sym2 (Fin n))} (hM : IsMatching M_W) (hcard : M_W.card = r) :
    ∃ pairs : Fin r → Fin n × Fin n,
      (∀ i, (pairs i).1 ≠ (pairs i).2) ∧
      (∀ i j, i ≠ j →
        (pairs i).1 ≠ (pairs j).1 ∧ (pairs i).1 ≠ (pairs j).2 ∧
        (pairs i).2 ≠ (pairs j).1 ∧ (pairs i).2 ≠ (pairs j).2) ∧
      (∀ e, e ∈ M_W ↔ ∃ i : Fin r, e = s((pairs i).1, (pairs i).2)) := by
  classical
  let eM : Fin r ≃ M_W := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe]; exact hcard)).symm
  have hex : ∀ i : Fin r, ∃ p : Fin n × Fin n, p.1 ≠ p.2 ∧ (eM i).1 = s(p.1, p.2) := by
    intro i
    have hnd := hM.1 (eM i).1 (eM i).2
    induction h : (eM i).1 using Sym2.ind with
    | _ u v =>
      rw [h, Sym2.mk_isDiag_iff] at hnd
      exact ⟨(u, v), hnd, rfl⟩
  let pairs : Fin r → Fin n × Fin n := fun i => Classical.choose (hex i)
  have hp_spec : ∀ i : Fin r, (pairs i).1 ≠ (pairs i).2 ∧ (eM i).1 = s((pairs i).1, (pairs i).2) :=
    fun i => Classical.choose_spec (hex i)
  refine ⟨pairs, fun i => (hp_spec i).1, ?_, ?_⟩
  · intro i j hij
    have hne : (eM i).1 ≠ (eM j).1 := fun h => hij (eM.injective (Subtype.ext h))
    have hd := hM.2 _ (eM i).2 _ (eM j).2 hne
    rw [(hp_spec i).2, (hp_spec j).2] at hd
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro h; exact hd (pairs i).1 (Sym2.mem_mk_left _ _) (h ▸ Sym2.mem_mk_left _ _)
    · intro h; exact hd (pairs i).1 (Sym2.mem_mk_left _ _) (h ▸ Sym2.mem_mk_right _ _)
    · intro h; exact hd (pairs i).2 (Sym2.mem_mk_right _ _) (h ▸ Sym2.mem_mk_left _ _)
    · intro h; exact hd (pairs i).2 (Sym2.mem_mk_right _ _) (h ▸ Sym2.mem_mk_right _ _)
  · intro e
    constructor
    · intro he
      refine ⟨eM.symm ⟨e, he⟩, ?_⟩
      have := (hp_spec (eM.symm ⟨e, he⟩)).2
      simpa using this
    · rintro ⟨i, rfl⟩
      rw [← (hp_spec i).2]; exact (eM i).2

set_option maxHeartbeats 600000 in
/-- Even-`s` pre-lock contraction helper (`Case 1`: `v₂ ∉ V(M_od)` and `Case 2`: `v₂ ∈ V(M_od)`). -/
private lemma even_s_contraction_pack {n s C_forb : ℕ} (hs4 : 4 ≤ s) (hn5 : 5 ≤ n)
    {H' : SimpleGraph (Fin n)} (D : HamiltonDecomp H' s)
    (C_colors : Finset (Fin s)) (k : Fin s → ℕ)
    (hk_rest : ∀ j : Fin s, j ≠ ⟨1, by omega⟩ → k j = 1)
    (M_od_W : Finset (Sym2 (Fin n)))
    (hMod_rb' : IsRainbowMatching D.cycles C_colors k (workingCols n) M_od_W)
    (hMod_W_card : M_od_W.card = s)
    (f₁ f₂ a₂₁ : Sym2 (Fin n)) (v₀ v₁ v₂ : Fin n) (P₀ : Finset (Sym2 (Fin n)))
    (hf1_eq : f₁ = s(v₀, v₁)) (ha21_eq : a₂₁ = s(v₁, v₂))
    (hv2_ne_v0 : v₂ ≠ v₀) (hv0_ne_v1 : v₀ ≠ v₁) (hv1_ne_v2 : v₁ ≠ v₂)
    (hf1_in_Mod : f₁ ∈ M_od_W) (_hf2_in_Mod : f₂ ∈ M_od_W)
    (hdisj_a21_f2 : Disjoint (Sym2.toFinset a₂₁) (Sym2.toFinset f₂))
    (hv0_W : v₀ ∈ workingCols n)
    (hP0_card : P₀.card + 1 ≤ C_forb) (hf1_in_P0 : f₁ ∈ P₀)
    (hMod_H2_eq : ∀ e, e ∈ ({f₁, f₂} : Finset (Sym2 (Fin n))) ↔ e ∈ M_od_W ∧ e ∈ (D.cycles ⟨1, by omega⟩).edgeSet) :
    let F : Finset (Fin n) := workingCols n \ matchingVerts M_od_W
    ∃ (pairs : Fin (s - 1) → Fin n × Fin n) (U_W : Finset (Fin n)) (F_forb : Finset (Sym2 (Fin n))),
      (∀ i, (pairs i).1 ≠ (pairs i).2) ∧
      (∀ i j, i ≠ j →
        (pairs i).1 ≠ (pairs j).1 ∧ (pairs i).1 ≠ (pairs j).2 ∧
        (pairs i).2 ≠ (pairs j).1 ∧ (pairs i).2 ≠ (pairs j).2) ∧
      (∀ i, (pairs i).1 ∈ workingCols n ∧ (pairs i).2 ∈ workingCols n) ∧
      U_W ⊆ workingCols n ∧
      (∀ i, (pairs i).1 ∉ U_W ∧ (pairs i).2 ∉ U_W) ∧
      symmDiffCard U_W F ≤ 4 ∧
      (Finset.univ \ (U_W ∪ Finset.univ.biUnion fun i => {(pairs i).1, (pairs i).2})).card ≤ 10 ∧
      F_forb.card ≤ C_forb ∧ P₀ ⊆ F_forb ∧
      (∀ j ∈ C_colors,
        letI := Classical.decPred fun i : Fin (s - 1) => (D.cycles j).Adj (pairs i).1 (pairs i).2
        (Finset.univ.filter fun i : Fin (s - 1) => (D.cycles j).Adj (pairs i).1 (pairs i).2).card ≤ 2) ∧
      (∀ i, v₁ ≠ (pairs i).1 ∧ v₁ ≠ (pairs i).2 ∧ v₂ ≠ (pairs i).1 ∧ v₂ ≠ (pairs i).2) ∧
      (∀ i b, b ≠ (pairs i).2 → b ≠ (pairs i).1 →
        s((pairs i).1, b) ∉ F_forb → s((pairs i).1, b) ∉ M_od_W) ∧
      (∀ i b, b ≠ (pairs i).2 → b ≠ (pairs i).1 →
        s((pairs i).2, b) ∉ F_forb → s((pairs i).2, b) ∉ M_od_W) ∧
      ((v₂ ∉ matchingVerts M_od_W ∧
          (∀ e, e ∈ M_od_W.erase f₁ ↔ ∃ i, e = s((pairs i).1, (pairs i).2)) ∧
          v₀ ∈ U_W ∧ v₁ ∉ U_W ∧ v₂ ∉ U_W) ∨
        (∃ (a_j : Fin n) (f_j : Sym2 (Fin n)) (i₀ : Fin (s - 1)),
          f_j = s(a_j, v₂) ∧ f_j ∈ M_od_W ∧ f_j ≠ f₁ ∧ f_j ≠ f₂ ∧
          pairs i₀ = (v₀, a_j) ∧
          (∀ e, e ∈ (M_od_W.erase f₁).erase f_j ↔ ∃ i ≠ i₀, e = s((pairs i).1, (pairs i).2)) ∧
          v₀ ∉ U_W ∧ v₁ ∉ U_W ∧ v₂ ∉ U_W ∧ a_j ∉ U_W)) := by
  classical
  dsimp only
  set F : Finset (Fin n) := workingCols n \ matchingVerts M_od_W
  by_cases hv2M : v₂ ∈ matchingVerts M_od_W
  · -- Case 2: `v₂ ∈ f_j ∈ M_od_W`!
    rcases Finset.mem_biUnion.mp hv2M with ⟨f_j, hfj_mem, hv2_fj⟩
    have hv2_fj' : v₂ ∈ f_j := Sym2.mem_toFinset.mp hv2_fj
    have hfj_ne_f1 : f_j ≠ f₁ := by
      intro h; subst h; rw [hf1_eq] at hv2_fj'
      rcases Sym2.mem_iff.mp hv2_fj' with h1 | h1
      · exact hv2_ne_v0 h1
      · exact hv1_ne_v2 h1.symm
    have hfj_ne_f2 : f_j ≠ f₂ := by
      intro h; rw [h] at hv2_fj
      exact Finset.disjoint_left.mp hdisj_a21_f2
        (Sym2.mem_toFinset.mpr (by rw [ha21_eq]; exact Sym2.mem_mk_right _ _))
        hv2_fj
    have hex_aj : ∃ a_j : Fin n, a_j ≠ v₂ ∧ f_j = s(a_j, v₂) := by
      have hnd := hMod_rb'.1.1 f_j hfj_mem
      induction hf : f_j using Sym2.ind with
      | _ x y =>
        rw [hf] at hv2_fj' hnd; rw [Sym2.mk_isDiag_iff] at hnd
        rcases Sym2.mem_iff.mp hv2_fj' with rfl | rfl
        · exact ⟨y, Ne.symm hnd, by rw [Sym2.eq_swap]⟩
        · exact ⟨x, hnd, rfl⟩
    rcases hex_aj with ⟨a_j, haj_ne_v2, hfj_eq⟩
    have hv0_ne_aj : v₀ ≠ a_j := fun h =>
      hMod_rb'.1.2 f₁ hf1_in_Mod f_j hfj_mem hfj_ne_f1.symm v₀
        (by rw [hf1_eq]; exact Sym2.mem_mk_left _ _)
        (by rw [hfj_eq, ← h]; exact Sym2.mem_mk_left _ _)
    let M_rem := (M_od_W.erase f₁).erase f_j
    have hMrem_match : IsMatching M_rem :=
      ⟨fun e he => hMod_rb'.1.1 e (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase he)),
       fun e₁ h1 e₂ h2 => hMod_rb'.1.2 e₁ (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h1))
         e₂ (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h2))⟩
    have hMrem_card : M_rem.card = s - 2 := by
      have hfj_in1 : f_j ∈ M_od_W.erase f₁ := Finset.mem_erase.mpr ⟨hfj_ne_f1, hfj_mem⟩
      rw [Finset.card_erase_of_mem hfj_in1, Finset.card_erase_of_mem hf1_in_Mod, hMod_W_card]; omega
    obtain ⟨p_rem, hp_rem_ne, hp_rem_disj, hp_rem_eq⟩ := enumerate_matching_pairs hMrem_match hMrem_card
    let i₀ : Fin (s - 1) := ⟨0, by omega⟩
    let pairs : Fin (s - 1) → Fin n × Fin n := fun i =>
      if h : i.1 = 0 then (v₀, a_j) else p_rem ⟨i.1 - 1, by omega⟩
    have hp_i0 : pairs i₀ = (v₀, a_j) := by simp [pairs, i₀]
    have hp_ne_i0 : ∀ i : Fin (s - 1), i ≠ i₀ →
        ∃ j : Fin (s - 2), pairs i = p_rem j := by
      intro i hi
      have h0 : i.1 ≠ 0 := fun h => hi (Fin.ext h)
      exact ⟨⟨i.1 - 1, by omega⟩, by simp [pairs, h0]⟩
    have hrem_disj_v0aj : ∀ j : Fin (s - 2),
        (p_rem j).1 ≠ v₀ ∧ (p_rem j).2 ≠ v₀ ∧ (p_rem j).1 ≠ a_j ∧ (p_rem j).2 ≠ a_j ∧
        (p_rem j).1 ≠ v₁ ∧ (p_rem j).2 ≠ v₁ ∧ (p_rem j).1 ≠ v₂ ∧ (p_rem j).2 ≠ v₂ := by
      intro j
      have he_rem : s((p_rem j).1, (p_rem j).2) ∈ M_rem := (hp_rem_eq _).mpr ⟨j, rfl⟩
      have he_mod : s((p_rem j).1, (p_rem j).2) ∈ M_od_W :=
        Finset.mem_of_mem_erase (Finset.mem_of_mem_erase he_rem)
      have hne_f1 : s((p_rem j).1, (p_rem j).2) ≠ f₁ :=
        (Finset.mem_erase.mp (Finset.mem_of_mem_erase he_rem)).1
      have hne_fj : s((p_rem j).1, (p_rem j).2) ≠ f_j := (Finset.mem_erase.mp he_rem).1
      have hd1 := hMod_rb'.1.2 _ he_mod _ hf1_in_Mod hne_f1
      have hdj := hMod_rb'.1.2 _ he_mod _ hfj_mem hne_fj
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro h; exact hd1 v₀ (h ▸ Sym2.mem_mk_left _ _) (by rw [hf1_eq]; exact Sym2.mem_mk_left _ _)
      · intro h; exact hd1 v₀ (h ▸ Sym2.mem_mk_right _ _) (by rw [hf1_eq]; exact Sym2.mem_mk_left _ _)
      · intro h; exact hdj a_j (h ▸ Sym2.mem_mk_left _ _) (by rw [hfj_eq]; exact Sym2.mem_mk_left _ _)
      · intro h; exact hdj a_j (h ▸ Sym2.mem_mk_right _ _) (by rw [hfj_eq]; exact Sym2.mem_mk_left _ _)
      · intro h; exact hd1 v₁ (h ▸ Sym2.mem_mk_left _ _) (by rw [hf1_eq]; exact Sym2.mem_mk_right _ _)
      · intro h; exact hd1 v₁ (h ▸ Sym2.mem_mk_right _ _) (by rw [hf1_eq]; exact Sym2.mem_mk_right _ _)
      · intro h; exact hdj v₂ (h ▸ Sym2.mem_mk_left _ _) (by rw [hfj_eq]; exact Sym2.mem_mk_right _ _)
      · intro h; exact hdj v₂ (h ▸ Sym2.mem_mk_right _ _) (by rw [hfj_eq]; exact Sym2.mem_mk_right _ _)
    have hp_disj : ∀ i₁ i₂, i₁ ≠ i₂ →
        (pairs i₁).1 ≠ (pairs i₂).1 ∧ (pairs i₁).1 ≠ (pairs i₂).2 ∧
        (pairs i₁).2 ≠ (pairs i₂).1 ∧ (pairs i₁).2 ≠ (pairs i₂).2 := by
      intro i₁ i₂ hne
      by_cases h1 : i₁.1 = 0 <;> by_cases h2 : i₂.1 = 0
      · exact absurd (Fin.ext (h1.trans h2.symm)) hne
      · simp only [pairs, h1, h2, ↓reduceDIte]
        have hd := hrem_disj_v0aj ⟨i₂.1 - 1, by omega⟩
        exact ⟨hd.1.symm, hd.2.1.symm, hd.2.2.1.symm, hd.2.2.2.1.symm⟩
      · simp only [pairs, h1, h2, ↓reduceDIte]
        have hd := hrem_disj_v0aj ⟨i₁.1 - 1, by omega⟩
        exact ⟨hd.1, hd.2.2.1, hd.2.1, hd.2.2.2.1⟩
      · simp only [pairs, h1, h2, ↓reduceDIte]
        exact hp_rem_disj ⟨i₁.1 - 1, by omega⟩ ⟨i₂.1 - 1, by omega⟩ (fun h => hne (Fin.ext (by
          have := congrArg Fin.val h; simp at this; omega)))
    have hp_W : ∀ i, (pairs i).1 ∈ workingCols n ∧ (pairs i).2 ∈ workingCols n := by
      intro i; by_cases h0 : i.1 = 0
      · simp only [pairs, h0, ↓reduceDIte]
        exact ⟨hv0_W, hMod_rb'.2.1 f_j hfj_mem a_j (by rw [hfj_eq]; exact Sym2.mem_mk_left _ _)⟩
      · simp only [pairs, h0, ↓reduceDIte]
        have he : s((p_rem ⟨i.1 - 1, by omega⟩).1, (p_rem ⟨i.1 - 1, by omega⟩).2) ∈ M_od_W :=
          Finset.mem_of_mem_erase (Finset.mem_of_mem_erase ((hp_rem_eq _).mpr ⟨_, rfl⟩))
        exact ⟨hMod_rb'.2.1 _ he _ (Sym2.mem_mk_left _ _), hMod_rb'.2.1 _ he _ (Sym2.mem_mk_right _ _)⟩
    have hp_in_VMod : ∀ i, (pairs i).1 ∈ matchingVerts M_od_W ∧ (pairs i).2 ∈ matchingVerts M_od_W := by
      intro i; by_cases h0 : i.1 = 0
      · simp only [pairs, h0, ↓reduceDIte]
        exact ⟨Finset.mem_biUnion.mpr ⟨f₁, hf1_in_Mod, Sym2.mem_toFinset.mpr (by rw [hf1_eq]; exact Sym2.mem_mk_left _ _)⟩,
               Finset.mem_biUnion.mpr ⟨f_j, hfj_mem, Sym2.mem_toFinset.mpr (by rw [hfj_eq]; exact Sym2.mem_mk_left _ _)⟩⟩
      · simp only [pairs, h0, ↓reduceDIte]
        have he : s((p_rem ⟨i.1 - 1, by omega⟩).1, (p_rem ⟨i.1 - 1, by omega⟩).2) ∈ M_od_W :=
          Finset.mem_of_mem_erase (Finset.mem_of_mem_erase ((hp_rem_eq _).mpr ⟨_, rfl⟩))
        exact ⟨Finset.mem_biUnion.mpr ⟨_, he, Sym2.mem_toFinset.mpr (Sym2.mem_mk_left _ _)⟩,
               Finset.mem_biUnion.mpr ⟨_, he, Sym2.mem_toFinset.mpr (Sym2.mem_mk_right _ _)⟩⟩
    let F_forb : Finset (Sym2 (Fin n)) := insert f_j P₀
    have hP0_sub_forb : P₀ ⊆ F_forb := Finset.subset_insert _ _
    have hf1_in_forb : f₁ ∈ F_forb := hP0_sub_forb hf1_in_P0
    have hfj_in_forb : f_j ∈ F_forb := Finset.mem_insert_self _ _
    have hnot_Mod_of_forb : ∀ i b, b ≠ (pairs i).2 → b ≠ (pairs i).1 →
        s((pairs i).1, b) ∉ F_forb → s((pairs i).1, b) ∉ M_od_W := by
      intro i b hb2 hb1 hnf hm
      by_cases h0 : i.1 = 0
      · simp only [pairs, h0, ↓reduceDIte] at hb2 hb1 hnf hm ⊢
        by_cases h1 : s(v₀, b) = f₁
        · exact hnf (h1 ▸ hf1_in_forb)
        · exact hMod_rb'.1.2 _ hm _ hf1_in_Mod h1 v₀ (Sym2.mem_mk_left _ _)
            (by rw [hf1_eq]; exact Sym2.mem_mk_left _ _)
      · simp only [pairs, h0, ↓reduceDIte] at hb2 hb1 hnf hm ⊢
        set j : Fin (s - 2) := ⟨i.1 - 1, by omega⟩
        have he : s((p_rem j).1, (p_rem j).2) ∈ M_od_W :=
          Finset.mem_of_mem_erase (Finset.mem_of_mem_erase ((hp_rem_eq _).mpr ⟨j, rfl⟩))
        have hne : s((p_rem j).1, b) ≠ s((p_rem j).1, (p_rem j).2) := by
          intro h; rcases Sym2.eq_iff.mp h with ⟨_, h'⟩ | ⟨_, h'⟩
          · exact hb2 h'
          · exact hb1 h'
        exact hMod_rb'.1.2 _ hm _ he hne (p_rem j).1 (Sym2.mem_mk_left _ _) (Sym2.mem_mk_left _ _)
    have hnot_Mod_of_forb2 : ∀ i b, b ≠ (pairs i).2 → b ≠ (pairs i).1 →
        s((pairs i).2, b) ∉ F_forb → s((pairs i).2, b) ∉ M_od_W := by
      intro i b hb2 hb1 hnf hm
      by_cases h0 : i.1 = 0
      · simp only [pairs, h0, ↓reduceDIte] at hb2 hb1 hnf hm ⊢
        by_cases h1 : s(a_j, b) = f_j
        · exact hnf (h1 ▸ hfj_in_forb)
        · exact hMod_rb'.1.2 _ hm _ hfj_mem h1 a_j (Sym2.mem_mk_left _ _)
            (by rw [hfj_eq]; exact Sym2.mem_mk_left _ _)
      · simp only [pairs, h0, ↓reduceDIte] at hb2 hb1 hnf hm ⊢
        set j : Fin (s - 2) := ⟨i.1 - 1, by omega⟩
        have he : s((p_rem j).1, (p_rem j).2) ∈ M_od_W :=
          Finset.mem_of_mem_erase (Finset.mem_of_mem_erase ((hp_rem_eq _).mpr ⟨j, rfl⟩))
        have hne : s((p_rem j).2, b) ≠ s((p_rem j).1, (p_rem j).2) := by
          intro h; rcases Sym2.eq_iff.mp h with ⟨h', _⟩ | ⟨_, h'⟩
          · exact hp_rem_ne j h'.symm
          · exact hb1 h'
        exact hMod_rb'.1.2 _ hm _ he hne (p_rem j).2 (Sym2.mem_mk_left _ _) (Sym2.mem_mk_right _ _)
    refine ⟨pairs, F, F_forb,
      fun i => if h0 : i.1 = 0 then by simp [pairs, h0, hv0_ne_aj] else by simp [pairs, h0]; exact hp_rem_ne _,
      hp_disj, hp_W, Finset.sdiff_subset,
      fun i => ⟨fun h => (Finset.mem_sdiff.mp h).2 (hp_in_VMod i).1,
                fun h => (Finset.mem_sdiff.mp h).2 (hp_in_VMod i).2⟩,
      by simp [symmDiffCard], ?_, ?_, hP0_sub_forb, ?_, ?_, hnot_Mod_of_forb, hnot_Mod_of_forb2, Or.inr ?_⟩
    · -- Uncovered set `univ \ (F ∪ biUnion pairs) ⊆ {0, 1, 2, 3, v₁, v₂}`:
      have hsub : Finset.univ \ (F ∪ Finset.univ.biUnion fun i => {(pairs i).1, (pairs i).2}) ⊆
          (Finset.univ.filter fun v : Fin n => v.1 < 4) ∪ {v₁, v₂} := by
        intro x hx
        have hnx := (Finset.mem_sdiff.mp hx).2
        simp only [Finset.mem_union, not_or] at hnx
        by_cases hx4 : x.1 < 4
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx4⟩)
        · refine Finset.mem_union_right _ ?_
          have hxW : x ∈ workingCols n := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
          have hxV : x ∈ matchingVerts M_od_W := by
            by_contra h; exact hnx.1 (Finset.mem_sdiff.mpr ⟨hxW, h⟩)
          rcases Finset.mem_biUnion.mp hxV with ⟨e, heM, hxe⟩
          have hxe' : x ∈ e := Sym2.mem_toFinset.mp hxe
          by_cases he1 : e = f₁
          · subst he1; rw [hf1_eq] at hxe'
            rcases Sym2.mem_iff.mp hxe' with rfl | rfl
            · exfalso; exact hnx.2 (Finset.mem_biUnion.mpr ⟨i₀, Finset.mem_univ _, by simp [hp_i0]⟩)
            · exact Finset.mem_insert_self _ _
          · by_cases hej : e = f_j
            · subst hej; rw [hfj_eq] at hxe'
              rcases Sym2.mem_iff.mp hxe' with rfl | rfl
              · exfalso; exact hnx.2 (Finset.mem_biUnion.mpr ⟨i₀, Finset.mem_univ _, by simp [hp_i0]⟩)
              · exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
            · exfalso
              have he_rem : e ∈ M_rem := Finset.mem_erase.mpr ⟨hej, Finset.mem_erase.mpr ⟨he1, heM⟩⟩
              rcases (hp_rem_eq e).mp he_rem with ⟨j, rfl⟩
              let i : Fin (s - 1) := ⟨j.1 + 1, by omega⟩
              have hpi : pairs i = p_rem j := by
                simp [pairs, i]
              exact hnx.2 (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, by
                rw [hpi]; rcases Sym2.mem_iff.mp hxe' with rfl | rfl <;> simp⟩)
      have h4 : (Finset.univ.filter fun v : Fin n => v.1 < 4).card ≤ 4 := by
        have hsub4 : (Finset.univ.filter fun v : Fin n => v.1 < 4) ⊆
            (Finset.univ : Finset (Fin 4)).image (fun i => ⟨i.1, by omega⟩) := by
          intro v hv; exact Finset.mem_image.mpr ⟨⟨v.1, (Finset.mem_filter.mp hv).2⟩, Finset.mem_univ _, Fin.ext rfl⟩
        exact le_trans (Finset.card_le_card hsub4) (le_trans Finset.card_image_le (by simp))
      have hle := le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
      have h2 : ({v₁, v₂} : Finset (Fin n)).card ≤ 2 := Finset.card_le_two
      omega
    · exact le_trans (Finset.card_insert_le _ _) hP0_card
    · intro j hj
      have hsub : (Finset.univ.filter fun i : Fin (s - 1) => (D.cycles j).Adj (pairs i).1 (pairs i).2) ⊆
          insert i₀ ((Finset.univ.erase i₀).filter fun i => (D.cycles j).Adj (pairs i).1 (pairs i).2) := by
        intro i hi; by_cases h : i = i₀
        · subst h; exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨h, Finset.mem_univ _⟩, (Finset.mem_filter.mp hi).2⟩)
      have hrest_le1 : ((Finset.univ.erase i₀).filter fun i : Fin (s - 1) => (D.cycles j).Adj (pairs i).1 (pairs i).2).card ≤ 1 := by
        refine Finset.card_le_one.mpr fun a ha b hb => ?_
        rcases Finset.mem_filter.mp ha with ⟨ha0, haJ⟩
        rcases Finset.mem_filter.mp hb with ⟨hb0, hbJ⟩
        have ha_ne : a ≠ i₀ := (Finset.mem_erase.mp ha0).1
        have hb_ne : b ≠ i₀ := (Finset.mem_erase.mp hb0).1
        rcases hp_ne_i0 a ha_ne with ⟨ja, hja⟩
        rcases hp_ne_i0 b hb_ne with ⟨jb, hjb⟩
        have hea : s((pairs a).1, (pairs a).2) ∈ M_rem := by rw [hja]; exact (hp_rem_eq _).mpr ⟨ja, rfl⟩
        have heb : s((pairs b).1, (pairs b).2) ∈ M_rem := by rw [hjb]; exact (hp_rem_eq _).mpr ⟨jb, rfl⟩
        have hea_M : s((pairs a).1, (pairs a).2) ∈ M_od_W := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hea)
        have heb_M : s((pairs b).1, (pairs b).2) ∈ M_od_W := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase heb)
        by_contra hab
        have he_ne : s((pairs a).1, (pairs a).2) ≠ s((pairs b).1, (pairs b).2) := by
          intro h; have hd := hp_disj a b hab
          rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩
          · exact hd.1 h1
          · exact hd.2.1 h1
        by_cases hj1 : j = ⟨1, by omega⟩
        · subst hj1
          have ha_f : s((pairs a).1, (pairs a).2) ∈ ({f₁, f₂} : Finset _) := (hMod_H2_eq _).mpr ⟨hea_M, haJ⟩
          have hb_f : s((pairs b).1, (pairs b).2) ∈ ({f₁, f₂} : Finset _) := (hMod_H2_eq _).mpr ⟨heb_M, hbJ⟩
          simp only [Finset.mem_insert, Finset.mem_singleton] at ha_f hb_f
          have ha_nf1 : s((pairs a).1, (pairs a).2) ≠ f₁ := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hea)).1
          have hb_nf1 : s((pairs b).1, (pairs b).2) ≠ f₁ := (Finset.mem_erase.mp (Finset.mem_of_mem_erase heb)).1
          rcases ha_f with h | ha2; · exact ha_nf1 h
          rcases hb_f with h | hb2; · exact hb_nf1 h
          exact he_ne (ha2.trans hb2.symm)
        · rcases hMod_rb'.2.2.2 j hj with ⟨Sj, hSj, hSjc⟩
          have hkj1 : k j = 1 := hk_rest j hj1
          have h1 := (hSj _).mpr ⟨hea_M, haJ⟩
          have h2 := (hSj _).mpr ⟨heb_M, hbJ⟩
          exact he_ne (Finset.card_le_one_iff.mp (by omega : Sj.card ≤ 1) h1 h2)
      have hcard_ins := Finset.card_insert_le i₀ ((Finset.univ.erase i₀).filter fun i : Fin (s - 1) => (D.cycles j).Adj (pairs i).1 (pairs i).2)
      have hcard_sub := Finset.card_le_card hsub
      omega
    · intro i; by_cases h0 : i.1 = 0
      · simp only [pairs, h0, ↓reduceDIte]
        have hv1_ne_aj : v₁ ≠ a_j := fun h =>
          hMod_rb'.1.2 f₁ hf1_in_Mod f_j hfj_mem hfj_ne_f1.symm v₁
            (by rw [hf1_eq]; exact Sym2.mem_mk_right _ _)
            (by rw [hfj_eq, ← h]; exact Sym2.mem_mk_left _ _)
        exact ⟨hv0_ne_v1.symm, hv1_ne_aj, hv2_ne_v0, haj_ne_v2.symm⟩
      · simp only [pairs, h0, ↓reduceDIte]
        have hd := hrem_disj_v0aj ⟨i.1 - 1, by omega⟩
        exact ⟨hd.2.2.2.2.1.symm, hd.2.2.2.2.2.1.symm, hd.2.2.2.2.2.2.1.symm, hd.2.2.2.2.2.2.2.symm⟩
    · refine ⟨a_j, f_j, i₀, hfj_eq, hfj_mem, hfj_ne_f1, hfj_ne_f2, hp_i0, ?_, ?_, ?_, ?_, ?_⟩
      · intro e
        rw [hp_rem_eq]
        constructor
        · rintro ⟨j, rfl⟩
          refine ⟨⟨j.1 + 1, by omega⟩, fun h => by have := congrArg Fin.val h; simp [i₀] at this, ?_⟩
          simp [pairs]
        · rintro ⟨i, hi, rfl⟩
          have h0 : i.1 ≠ 0 := fun h => hi (Fin.ext h)
          exact ⟨⟨i.1 - 1, by omega⟩, by simp [pairs, h0]⟩
      · exact fun h => (Finset.mem_sdiff.mp h).2 (hp_in_VMod i₀).1
      · exact fun h => (Finset.mem_sdiff.mp h).2
          (Finset.mem_biUnion.mpr ⟨f₁, hf1_in_Mod, Sym2.mem_toFinset.mpr (by rw [hf1_eq]; exact Sym2.mem_mk_right _ _)⟩)
      · exact fun h => (Finset.mem_sdiff.mp h).2 hv2M
      · exact fun h => (Finset.mem_sdiff.mp h).2 (hp_in_VMod i₀).2
  · -- Case 1: `v₂ ∉ matchingVerts M_od_W`!
    let M_rem := M_od_W.erase f₁
    have hMrem_match : IsMatching M_rem :=
      ⟨fun e he => hMod_rb'.1.1 e (Finset.mem_of_mem_erase he),
       fun e₁ h1 e₂ h2 => hMod_rb'.1.2 e₁ (Finset.mem_of_mem_erase h1) e₂ (Finset.mem_of_mem_erase h2)⟩
    have hMrem_card : M_rem.card = s - 1 := by
      rw [Finset.card_erase_of_mem hf1_in_Mod, hMod_W_card]
    obtain ⟨pairs, hp_ne, hp_disj, hp_eq⟩ := enumerate_matching_pairs hMrem_match hMrem_card
    let U_W : Finset (Fin n) := (insert v₀ F).erase v₂
    have hp_in_Mod : ∀ i, s((pairs i).1, (pairs i).2) ∈ M_od_W ∧ s((pairs i).1, (pairs i).2) ≠ f₁ := fun i =>
      let h := (hp_eq _).mpr ⟨i, rfl⟩
      ⟨Finset.mem_of_mem_erase h, (Finset.mem_erase.mp h).1⟩
    have hp_disj_v012 : ∀ i,
        (pairs i).1 ≠ v₀ ∧ (pairs i).2 ≠ v₀ ∧ (pairs i).1 ≠ v₁ ∧ (pairs i).2 ≠ v₁ ∧
        (pairs i).1 ≠ v₂ ∧ (pairs i).2 ≠ v₂ := by
      intro i
      have ⟨heM, hnef1⟩ := hp_in_Mod i
      have hd1 := hMod_rb'.1.2 _ heM _ hf1_in_Mod hnef1
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro h; exact hd1 v₀ (h ▸ Sym2.mem_mk_left _ _) (by rw [hf1_eq]; exact Sym2.mem_mk_left _ _)
      · intro h; exact hd1 v₀ (h ▸ Sym2.mem_mk_right _ _) (by rw [hf1_eq]; exact Sym2.mem_mk_left _ _)
      · intro h; exact hd1 v₁ (h ▸ Sym2.mem_mk_left _ _) (by rw [hf1_eq]; exact Sym2.mem_mk_right _ _)
      · intro h; exact hd1 v₁ (h ▸ Sym2.mem_mk_right _ _) (by rw [hf1_eq]; exact Sym2.mem_mk_right _ _)
      · intro h; exact hv2M (Finset.mem_biUnion.mpr ⟨_, heM, Sym2.mem_toFinset.mpr (h ▸ Sym2.mem_mk_left _ _)⟩)
      · intro h; exact hv2M (Finset.mem_biUnion.mpr ⟨_, heM, Sym2.mem_toFinset.mpr (h ▸ Sym2.mem_mk_right _ _)⟩)
    have hnot_Mod_1 : ∀ i b, b ≠ (pairs i).2 → b ≠ (pairs i).1 →
        s((pairs i).1, b) ∉ P₀ → s((pairs i).1, b) ∉ M_od_W := by
      intro i b hb2 hb1 _ hm
      have ⟨heM, _⟩ := hp_in_Mod i
      have hne : s((pairs i).1, b) ≠ s((pairs i).1, (pairs i).2) := by
        intro h; rcases Sym2.eq_iff.mp h with ⟨_, h'⟩ | ⟨_, h'⟩
        · exact hb2 h'
        · exact hb1 h'
      exact hMod_rb'.1.2 _ hm _ heM hne (pairs i).1 (Sym2.mem_mk_left _ _) (Sym2.mem_mk_left _ _)
    have hnot_Mod_2 : ∀ i b, b ≠ (pairs i).2 → b ≠ (pairs i).1 →
        s((pairs i).2, b) ∉ P₀ → s((pairs i).2, b) ∉ M_od_W := by
      intro i b hb2 hb1 _ hm
      have ⟨heM, _⟩ := hp_in_Mod i
      have hne : s((pairs i).2, b) ≠ s((pairs i).1, (pairs i).2) := by
        intro h; rcases Sym2.eq_iff.mp h with ⟨h', _⟩ | ⟨_, h'⟩
        · exact hp_ne i h'.symm
        · exact hb1 h'
      exact hMod_rb'.1.2 _ hm _ heM hne (pairs i).2 (Sym2.mem_mk_left _ _) (Sym2.mem_mk_right _ _)
    refine ⟨pairs, U_W, P₀, hp_ne, hp_disj,
      fun i => ⟨hMod_rb'.2.1 _ (hp_in_Mod i).1 _ (Sym2.mem_mk_left _ _),
                hMod_rb'.2.1 _ (hp_in_Mod i).1 _ (Sym2.mem_mk_right _ _)⟩,
      fun x hx => by
        have h1 := Finset.mem_of_mem_erase hx
        rcases Finset.mem_insert.mp h1 with rfl | hF
        · exact hv0_W
        · exact (Finset.mem_sdiff.mp hF).1,
      fun i => ⟨fun h => by
        rcases Finset.mem_insert.mp (Finset.mem_of_mem_erase h) with hv0 | hF
        · exact (hp_disj_v012 i).1 hv0
        · exact (Finset.mem_sdiff.mp hF).2 (Finset.mem_biUnion.mpr ⟨_, (hp_in_Mod i).1, Sym2.mem_toFinset.mpr (Sym2.mem_mk_left _ _)⟩),
        fun h => by
        rcases Finset.mem_insert.mp (Finset.mem_of_mem_erase h) with hv0 | hF
        · exact (hp_disj_v012 i).2.1 hv0
        · exact (Finset.mem_sdiff.mp hF).2 (Finset.mem_biUnion.mpr ⟨_, (hp_in_Mod i).1, Sym2.mem_toFinset.mpr (Sym2.mem_mk_right _ _)⟩)⟩,
      ?_, ?_, le_trans (Nat.le_succ _) hP0_card, Finset.Subset.refl _, ?_,
      fun i => ⟨(hp_disj_v012 i).2.2.1.symm, (hp_disj_v012 i).2.2.2.1.symm,
                (hp_disj_v012 i).2.2.2.2.1.symm, (hp_disj_v012 i).2.2.2.2.2.symm⟩,
      hnot_Mod_1, hnot_Mod_2, Or.inl ⟨hv2M, hp_eq,
        Finset.mem_erase.mpr ⟨hv2_ne_v0.symm, Finset.mem_insert_self _ _⟩,
        fun h => by
          rcases Finset.mem_insert.mp (Finset.mem_of_mem_erase h) with h10 | hF
          · exact hv0_ne_v1 h10.symm
          · exact (Finset.mem_sdiff.mp hF).2 (Finset.mem_biUnion.mpr ⟨f₁, hf1_in_Mod, Sym2.mem_toFinset.mpr (by rw [hf1_eq]; exact Sym2.mem_mk_right _ _)⟩),
        Finset.notMem_erase _ _⟩⟩
    · -- `symmDiffCard U_W F ≤ 4` (in fact `≤ 2`):
      have hsub : (U_W \ F) ∪ (F \ U_W) ⊆ {v₀, v₂} := by
        intro x hx
        rcases Finset.mem_union.mp hx with h1 | h2
        · rcases Finset.mem_sdiff.mp h1 with ⟨hxU, hnxF⟩
          rcases Finset.mem_insert.mp (Finset.mem_of_mem_erase hxU) with rfl | hF
          · exact Finset.mem_insert_self _ _
          · exact absurd hF hnxF
        · rcases Finset.mem_sdiff.mp h2 with ⟨hxF, hnxU⟩
          by_cases hx2 : x = v₂
          · subst hx2; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
          · exfalso; exact hnxU (Finset.mem_erase.mpr ⟨hx2, Finset.mem_insert_of_mem hxF⟩)
      exact le_trans (Finset.card_le_card hsub) (le_trans Finset.card_le_two (by omega))
    · -- Uncovered set `⊆ {0, 1, 2, 3, v₁, v₂}`:
      have hsub : Finset.univ \ (U_W ∪ Finset.univ.biUnion fun i => {(pairs i).1, (pairs i).2}) ⊆
          (Finset.univ.filter fun v : Fin n => v.1 < 4) ∪ {v₁, v₂} := by
        intro x hx
        have hnx := (Finset.mem_sdiff.mp hx).2
        simp only [Finset.mem_union, not_or] at hnx
        by_cases hx4 : x.1 < 4
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx4⟩)
        · refine Finset.mem_union_right _ ?_
          by_cases hx2 : x = v₂
          · subst hx2; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
          · have hxW : x ∈ workingCols n := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
            have hxV : x ∈ matchingVerts M_od_W := by
              by_contra h
              exact hnx.1 (Finset.mem_erase.mpr ⟨hx2, Finset.mem_insert_of_mem (Finset.mem_sdiff.mpr ⟨hxW, h⟩)⟩)
            rcases Finset.mem_biUnion.mp hxV with ⟨e, heM, hxe⟩
            have hxe' : x ∈ e := Sym2.mem_toFinset.mp hxe
            by_cases he1 : e = f₁
            · subst he1; rw [hf1_eq] at hxe'
              rcases Sym2.mem_iff.mp hxe' with rfl | rfl
              · exfalso; exact hnx.1 (Finset.mem_erase.mpr ⟨hv2_ne_v0.symm, Finset.mem_insert_self _ _⟩)
              · exact Finset.mem_insert_self _ _
            · exfalso
              rcases (hp_eq e).mp (Finset.mem_erase.mpr ⟨he1, heM⟩) with ⟨i, rfl⟩
              exact hnx.2 (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, by
                rcases Sym2.mem_iff.mp hxe' with rfl | rfl <;> simp⟩)
      have h4 : (Finset.univ.filter fun v : Fin n => v.1 < 4).card ≤ 4 := by
        have hsub4 : (Finset.univ.filter fun v : Fin n => v.1 < 4) ⊆
            (Finset.univ : Finset (Fin 4)).image (fun i => ⟨i.1, by omega⟩) := by
          intro v hv; exact Finset.mem_image.mpr ⟨⟨v.1, (Finset.mem_filter.mp hv).2⟩, Finset.mem_univ _, Fin.ext rfl⟩
        exact le_trans (Finset.card_le_card hsub4) (le_trans Finset.card_image_le (by simp))
      have hle := le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
      have h2 : ({v₁, v₂} : Finset (Fin n)).card ≤ 2 := Finset.card_le_two
      omega
    · -- At most `1 ≤ 2` pair in color `j`:
      intro j hj
      have hle1 : (Finset.univ.filter fun i : Fin (s - 1) => (D.cycles j).Adj (pairs i).1 (pairs i).2).card ≤ 1 := by
        refine Finset.card_le_one.mpr fun a ha b hb => ?_
        have haJ := (Finset.mem_filter.mp ha).2
        have hbJ := (Finset.mem_filter.mp hb).2
        have ⟨haM, hanf1⟩ := hp_in_Mod a
        have ⟨hbM, hbnf1⟩ := hp_in_Mod b
        by_contra hab
        have he_ne : s((pairs a).1, (pairs a).2) ≠ s((pairs b).1, (pairs b).2) := by
          intro h; have hd := hp_disj a b hab
          rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩
          · exact hd.1 h1
          · exact hd.2.1 h1
        by_cases hj1 : j = ⟨1, by omega⟩
        · subst hj1
          have ha_f := (hMod_H2_eq _).mpr ⟨haM, haJ⟩
          have hb_f := (hMod_H2_eq _).mpr ⟨hbM, hbJ⟩
          simp only [Finset.mem_insert, Finset.mem_singleton] at ha_f hb_f
          rcases ha_f with h | ha2; · exact hanf1 h
          rcases hb_f with h | hb2; · exact hbnf1 h
          exact he_ne (ha2.trans hb2.symm)
        · rcases hMod_rb'.2.2.2 j hj with ⟨Sj, hSj, hSjc⟩
          have hkj1 : k j = 1 := hk_rest j hj1
          exact he_ne (Finset.card_le_one_iff.mp (by omega : Sj.card ≤ 1) ((hSj _).mpr ⟨haM, haJ⟩) ((hSj _).mpr ⟨hbM, hbJ⟩))
      omega

set_option maxHeartbeats 1200000 in
/-- **Cycle-factor fixed-slack theorem (`cycle_factor_fixed_slack`):**
For every `η > 0`, there exists `t_η` such that for all `s ≥ t_η`, odd `m ≥ 3`,
and Hamilton-decomposable `H` of rank `s` on `|W| ≥ (2 + η) s` vertices,
`C_m □ H` is Hamilton-decomposable into `s + 1` Hamilton cycles. -/
theorem cycle_factor_fixed_slack
    (hStong : Stong1991Hypothesis)
    (hTal : Talagrand1995Hypothesis) :
    ∀ η : ℝ, 0 < η →
      ∃ t_η : ℕ, ∀ (s m : ℕ) {W : Type} [Fintype W] (H : SimpleGraph W),
        t_η ≤ s → Odd m → 3 ≤ m →
        (2 + η) * (s : ℝ) ≤ (Fintype.card W : ℝ) →
        IsHamiltonDecomposable H s →
        IsHamiltonDecomposable (SimpleGraph.cycleGraph m □ H) (s + 1) := by
  classical
  intro η hη
  let f_min : ℝ := η / (2 * (2 + η))
  have hf_min_pos : 0 < f_min := div_pos hη (by positivity)
  let C_forb : ℕ := 90042
  -- Obtain uniform constants from Theorem 3.1, Lemma 4.1, Lemma 4.2, and Lemma 3.2:
  obtain ⟨C_deg, C_edge, C_rect, ε₀_S1, hCd, hCe, hCr, hεS1, hS1_all⟩ :=
    thm_3_1_stage1_matching_proved ((1 : ℝ) / 12) f_min ((1 : ℝ) / 2)
      (by norm_num) hf_min_pos (by norm_num) C_forb
  obtain ⟨ε₀_pf, C_abs, hεpf, hCabs, hpf_all⟩ :=
    lem_4_1_port_flow_proved f_min hf_min_pos C_rect C_deg C_edge hCr hCd hCe C_forb
  let ε : ℝ := min ε₀_S1 ε₀_pf
  have hε_pos : 0 < ε := lt_min hεS1 hεpf
  obtain ⟨s_S1, hS1⟩ := hS1_all ε hε_pos (min_le_left _ _)
  obtain ⟨s_pf, hpf⟩ := hpf_all ε hε_pos (min_le_right _ _) ((1 : ℝ) / 2) (by norm_num)
  obtain ⟨k₀, hAbs⟩ := lem_4_2_acyclic_absorber_proved hTal (f_min / 3) C_abs (by positivity) (le_of_lt hCabs)
  obtain ⟨s_seed, hSeed⟩ := lem_3_2_even_s_lock_seeds_proved
  let t_η : ℕ := max (max (max s_S1 s_pf) (max (k₀ + 1) s_seed)) (max 100000 (Nat.ceil (10 / η) + 1))
  refine ⟨t_η, ?_⟩
  intro s m W _ H hs hm_odd hm3 hn_slack hH
  have hs_S1 : s_S1 ≤ s := le_trans (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_left _ _)) hs
  have hs_pf : s_pf ≤ s := le_trans (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_left _ _)) hs
  have hs_k0 : k₀ + 1 ≤ s := le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_left _ _)) hs
  have hs_seed : s_seed ≤ s := le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_left _ _)) hs
  have hs_100k : 100000 ≤ s := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hs
  have hs_η : Nat.ceil (10 / η) + 1 ≤ s := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hs
  have hηs_ge10 : (10 : ℝ) ≤ η * (s : ℝ) := by
    have h1 : (10 / η : ℝ) ≤ (Nat.ceil (10 / η) : ℝ) := Nat.le_ceil _
    have h2 : (Nat.ceil (10 / η) : ℝ) ≤ (s : ℝ) := by exact_mod_cast (by omega : Nat.ceil (10 / η) ≤ s)
    have h3 : 10 / η ≤ (s : ℝ) := le_trans h1 h2
    have h4 : (10 : ℝ) ≤ (s : ℝ) * η := (div_le_iff₀ hη).mp h3
    linarith only [h4]
  set n : ℕ := Fintype.card W
  have hn_ge_2s10 : 2 * s + 10 ≤ n := by
    have hreal : (2 * (s : ℝ) + 10 : ℝ) ≤ (n : ℝ) := by linarith only [hn_slack, hηs_ge10]
    exact_mod_cast hreal
  -- Case 0: `6 * s - 3 ≤ n` → Stong (1991) directly!
  by_cases hstong : 6 * s - 3 ≤ n
  · have hCm : IsHamiltonDecomposable (SimpleGraph.cycleGraph m) 1 := by
      refine ⟨⟨fun _ => SimpleGraph.cycleGraph m, ?_, ?_, ?_⟩⟩
      · intro _; exact ⟨by rw [Fintype.card_fin]; exact hm3, ⟨by rw [Fintype.card_fin]⟩⟩
      · intro i j hij; exact absurd (Fin.ext (by omega)) hij
      · ext u v; simp only [SimpleGraph.iSup_adj]; exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨⟨0, by omega⟩, h⟩⟩
    have hceil : ceilDiv s 1 = s := by unfold ceilDiv; omega
    have hprod := stong_of_fintype hStong (SimpleGraph.cycleGraph m) H le_rfl (by omega) hCm hH
      (Or.inr (Or.inr (Or.inr (by rw [hceil]; exact hstong))))
    have h1s : 1 + s = s + 1 := by omega
    rwa [h1s] at hprod
  -- Remaining regime: `(2 + η) s ≤ n ≤ 6 * s - 4`:
  have hn_hi : n ≤ 6 * s := by omega
  have _ : NeZero n := ⟨by omega⟩
  -- Transport `H` to `Fin n` with `D.cycles 0 = SimpleGraph.cycleGraph n`:
  rcases hH with ⟨D₀⟩
  rcases (D₀.isCycle ⟨0, by omega⟩).2 with ⟨iso0⟩
  let H' : SimpleGraph (Fin n) := H.comap iso0.toEquiv
  have isoH : H' ≃g H :=
    { toEquiv := iso0.toEquiv
      map_rel_iff' := fun {_ _} => Iff.rfl }
  let D : HamiltonDecomp H' s :=
    { cycles := fun j => (D₀.cycles j).comap iso0.toEquiv
      isCycle := fun j => by
        have hmap : D₀.cycles j ≃g (D₀.cycles j).comap iso0.toEquiv :=
          { toEquiv := iso0.toEquiv.symm
            map_rel_iff' := fun {a b} => by
              change (D₀.cycles j).Adj (iso0.toEquiv (iso0.toEquiv.symm a))
                (iso0.toEquiv (iso0.toEquiv.symm b)) ↔ _
              simp }
        exact isHamiltonCycleGraph_of_iso hmap (D₀.isCycle j)
      pairwiseDisjoint := fun {i j} hij => by
        dsimp only [Function.onFun]
        rw [disjoint_iff]; ext u v
        simp only [SimpleGraph.inf_adj, SimpleGraph.comap_adj, SimpleGraph.bot_adj, iff_false, not_and]
        intro h1 h2
        exact (D₀.pairwiseDisjoint hij).le_bot
          (show (D₀.cycles i ⊓ D₀.cycles j).Adj (iso0 u) (iso0 v) from ⟨h1, h2⟩)
      iSup_eq := by
        ext u v
        simp only [SimpleGraph.iSup_adj, SimpleGraph.comap_adj, H']
        rw [← SimpleGraph.iSup_adj, D₀.iSup_eq] }
  have hH1 : D.cycles ⟨0, by omega⟩ = SimpleGraph.cycleGraph n := by
    ext u v
    simp only [D, SimpleGraph.comap_adj, RelIso.coe_fn_toEquiv]
    exact iso0.map_rel_iff
  suffices hFin : IsHamiltonDecomposable (SimpleGraph.cycleGraph m □ H') (s + 1) by
    exact isHamiltonDecomposable_of_iso (boxProdIso SimpleGraph.Iso.refl isoH) hFin
  -- Common bounds on `f_min * n` and `n`:
  have hfmin_n_ge5 : (5 : ℝ) ≤ f_min * (n : ℝ) := by
    have hmul : (2 + η) * f_min = η / 2 := by dsimp only [f_min]; field_simp [show (2 + η : ℝ) ≠ 0 by linarith]
    have h1 : f_min * ((2 + η) * (s : ℝ)) ≤ f_min * (n : ℝ) := mul_le_mul_of_nonneg_left hn_slack (le_of_lt hf_min_pos)
    have h2 : f_min * ((2 + η) * (s : ℝ)) = (η * (s : ℝ)) / 2 := by
      calc f_min * ((2 + η) * (s : ℝ)) = ((2 + η) * f_min) * (s : ℝ) := by ring
        _ = (η / 2) * (s : ℝ) := by rw [hmul]
        _ = (η * (s : ℝ)) / 2 := by ring
    linarith
  have hn_sub_2s : 2 * f_min * (n : ℝ) ≤ (n : ℝ) - 2 * (s : ℝ) := by
    have h1 : 2 * (s : ℝ) ≤ (2 / (2 + η)) * (n : ℝ) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith : (0 : ℝ) < 2 + η)]
      linarith
    have h2 : (n : ℝ) - (2 / (2 + η)) * (n : ℝ) = 2 * f_min * (n : ℝ) := by
      dsimp only [f_min]; field_simp [show (2 + η : ℝ) ≠ 0 by linarith]; ring
    linarith
  let C_colors : Finset (Fin s) := Finset.univ.erase ⟨0, by omega⟩
  have hC_card : C_colors.card = s - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
  have h0_not_C : ⟨0, by omega⟩ ∉ C_colors := Finset.notMem_erase _ _
  have hW_card : (workingCols n).card = n - 4 := by
    have himg : workingCols n = Finset.univ.image (workingColEquiv n) := by
      ext x; simp only [workingCols, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, workingColEquiv]
      constructor
      · intro hx; have := x.2; exact ⟨⟨x.1 - 4, by omega⟩, Fin.ext (show x.1 - 4 + 4 = x.1 by omega)⟩
      · rintro ⟨i, rfl⟩; simp
    rw [himg, Finset.card_image_of_injective _ (workingColEquiv_inj n), Finset.card_univ, Fintype.card_fin]
  -- Split by parity of `s`!
  rcases Nat.even_or_odd s with hs_even | hs_odd
  · -- ============================================================
    -- EVEN `s` BRANCH (`k 1 = 2`, `k j = 1` for `j ≥ 2`, `q = s`):
    -- ============================================================
    let k : Fin s → ℕ := fun j => if j.1 = 1 then 2 else 1
    have hsum_k : ∑ j ∈ C_colors, k j = s := by
      have h1mem : (⟨1, by omega⟩ : Fin s) ∈ C_colors :=
        Finset.mem_erase.mpr ⟨by intro h; have := congrArg Fin.val h; simp at this, Finset.mem_univ _⟩
      rw [← Finset.add_sum_erase _ _ h1mem]
      have hk1 : k ⟨1, by omega⟩ = 2 := by simp [k]
      have hrest : ∑ j ∈ C_colors.erase ⟨1, by omega⟩, k j = (C_colors.erase ⟨1, by omega⟩).card := by
        calc ∑ j ∈ C_colors.erase ⟨1, by omega⟩, k j
            = ∑ _j ∈ C_colors.erase ⟨1, by omega⟩, 1 := by
                refine Finset.sum_congr rfl fun j hj => ?_
                have hne : j ≠ ⟨1, by omega⟩ := (Finset.mem_erase.mp hj).1
                have hv : j.1 ≠ 1 := fun h => hne (Fin.ext h)
                simp [k, hv]
          _ = (C_colors.erase ⟨1, by omega⟩).card := by simp
      rw [hk1, hrest, Finset.card_erase_of_mem h1mem, hC_card]; omega
    -- Step 1: Lemma 3.2 paired lock seeds!
    obtain ⟨φ, start, hP0_W, M₀_od, t₁, t₂, ht1, ht2, hM0od_m, hM0od_c, hM0od_det,
        hf1_mem0, hf2_mem0, ⟨j₁, j₂, g₁, g₂, hj1_ge, hj2_ge, hj12, hg1, hg2, hM0od_set⟩,
        hM0ev_gen, hdisj_a21_f2⟩ :=
      hSeed n s H' D hs_even (by omega) hs_seed (by omega) hn_hi hH1
    let φ₂ : SimpleGraph.cycleGraph n ≃g D.cycles ⟨1, by omega⟩ := rotateCycleIso (by omega) φ start
    let edgeAt (t : ℕ) : Sym2 (Fin n) :=
      s(φ ⟨(start + t) % n, Nat.mod_lt _ (NeZero.pos n)⟩,
        φ ⟨(start + t + 1) % n, Nat.mod_lt _ (NeZero.pos n)⟩)
    have hedgeAt_φ₂ : ∀ (t : ℕ) (ht : t < n), edgeAt t = s(φ₂ ⟨t, ht⟩, φ₂ (⟨t, ht⟩ + 1)) := by
      intro t ht
      dsimp only [edgeAt]
      rw [rotateCycleIso_apply (by omega) φ start t ht, rotateCycleIso_apply_succ (by omega) φ start t ht]
    have hedgeAt_memH2 : ∀ t : ℕ, t < n → edgeAt t ∈ (D.cycles ⟨1, by omega⟩).edgeSet := by
      intro t ht; rw [hedgeAt_φ₂ t ht]
      change (D.cycles ⟨1, by omega⟩).Adj (φ₂ ⟨t, ht⟩) (φ₂ (⟨t, ht⟩ + 1))
      rw [φ₂.map_rel_iff, cycleGraph_adj_iff_add (by omega)]; exact Or.inr rfl
    let f₁ : Sym2 (Fin n) := edgeAt t₁
    let f₂ : Sym2 (Fin n) := edgeAt (60020 + t₂)
    let a₂₁ : Sym2 (Fin n) := edgeAt (t₁ + 1)
    let P₀ : Finset (Sym2 (Fin n)) := (Finset.range 90040).image edgeAt
    let I₂ : Finset (Sym2 (Fin n)) := (Finset.range (n - 90040)).image fun t => edgeAt (90040 + t)
    have hP0_card : P₀.card ≤ 90040 := le_trans Finset.card_image_le (by simp)
    have hI2_arc : IsLargeArcOfCycle (D.cycles ⟨1, by omega⟩) I₂ C_forb := by
      refine ⟨φ, start + 90040, n - 90040, by dsimp only [C_forb]; omega, by omega, fun e => ?_⟩
      simp only [I₂, Finset.mem_image, Finset.mem_range, edgeAt]
      constructor
      · rintro ⟨t, ht, rfl⟩
        refine ⟨t, ht, ?_⟩
        congr 1 <;> congr 1 <;> ext
        · simp [Nat.add_assoc]
        · have h1 : (1 : Fin n).1 = 1 := fin_one_val (by omega)
          simp only [Fin.val_add, h1, Nat.mod_add_mod]
          congr 1; omega
      · rintro ⟨t, ht, rfl⟩
        refine ⟨t, ht, ?_⟩
        congr 1 <;> congr 1 <;> ext
        · simp [Nat.add_assoc]
        · have h1 : (1 : Fin n).1 = 1 := fin_one_val (by omega)
          simp only [Fin.val_add, h1, Nat.mod_add_mod]
          congr 1; omega
    -- Helper: `edgeAt t = edgeAt t'` implies `t = t'` for `t, t' < n`:
    have hedgeAt_inj : ∀ t t' : ℕ, t < n → t' < n → edgeAt t = edgeAt t' → t = t' := by
      intro t t' ht ht' heq
      rw [hedgeAt_φ₂ t ht, hedgeAt_φ₂ t' ht'] at heq
      rcases Sym2.eq_iff.mp heq with ⟨ha, _⟩ | ⟨ha, hb⟩
      · exact congrArg Fin.val (φ₂.injective ha)
      · have h1 : (⟨t, ht⟩ : Fin n) = ⟨t', ht'⟩ + 1 := φ₂.injective ha
        have h2 : (⟨t', ht'⟩ : Fin n) = ⟨t, ht⟩ + 1 := (φ₂.injective hb).symm
        exact (fin_add_one_no_two_cycle (by omega) h1 h2).elim
    -- Disjointness of `H₂`-edges from other colors `j ≥ 2`:
    have hdisj_color : ∀ {j a : Fin s} {e : Sym2 (Fin n)}, j ≠ a →
        e ∈ (D.cycles j).edgeSet → e ∉ (D.cycles a).edgeSet := by
      intro j a e hne hj ha
      induction e using Sym2.ind with
      | _ u v => exact (D.pairwiseDisjoint hne).le_bot (show (D.cycles j ⊓ D.cycles a).Adj u v from ⟨hj, ha⟩)
    -- Helper: build `Stage1Setup` for `M_od` (empty `F_forb`, `M₀ = M₀_od`):
    have hM0od_quotas : ∀ j ∈ C_colors,
        ∃ S : Finset (Sym2 (Fin (n - 4))),
          (∀ e, e ∈ S ↔ e ∈ M₀_od ∧ Sym2.map (fun i => (workingColEquivSub n i).1) e ∈ (D.cycles j).edgeSet) ∧
          S.card ≤ k j := by
      intro j hj
      let S := M₀_od.filter fun e => Sym2.map (fun i => (workingColEquivSub n i).1) e ∈ (D.cycles j).edgeSet
      refine ⟨S, fun e => Finset.mem_filter, ?_⟩
      have hlift_eq : (S.image (Sym2.map (workingColEquiv n))) =
          (liftWorkingMatching M₀_od).filter fun e => e ∈ (D.cycles j).edgeSet := by
        ext e; simp only [S, liftWorkingMatching, Finset.mem_image, Finset.mem_filter]
        constructor
        · rintro ⟨x, ⟨hxM, hxJ⟩, rfl⟩; exact ⟨⟨x, hxM, rfl⟩, hxJ⟩
        · rintro ⟨⟨x, hxM, rfl⟩, hxJ⟩; exact ⟨x, ⟨hxM, hxJ⟩, rfl⟩
      have hScard : S.card = ((liftWorkingMatching M₀_od).filter fun e => e ∈ (D.cycles j).edgeSet).card := by
        rw [← hlift_eq, Finset.card_image_of_injective _ (Sym2.map.injective (workingColEquiv_inj n))]
      rw [hScard, hM0od_set]
      have hf1H2 : edgeAt t₁ ∈ (D.cycles ⟨1, by omega⟩).edgeSet := hedgeAt_memH2 t₁ (by omega)
      have hf2H2 : edgeAt (60020 + t₂) ∈ (D.cycles ⟨1, by omega⟩).edgeSet := hedgeAt_memH2 (60020 + t₂) (by omega)
      by_cases hj1_eq : j = ⟨1, by omega⟩
      · rw [hj1_eq]
        have hsub : ({edgeAt t₁, edgeAt (60020 + t₂), g₁, g₂} : Finset _).filter
            (fun e => e ∈ (D.cycles ⟨1, by omega⟩).edgeSet) ⊆ {edgeAt t₁, edgeAt (60020 + t₂)} := by
          intro e he
          rcases Finset.mem_filter.mp he with ⟨hm, hH2⟩
          simp only [Finset.mem_insert, Finset.mem_singleton] at hm ⊢
          rcases hm with rfl | rfl | rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr rfl
          · exact absurd hH2 (hdisj_color (fun h => by have := congrArg Fin.val h; simp at this; omega) hg1)
          · exact absurd hH2 (hdisj_color (fun h => by have := congrArg Fin.val h; simp at this; omega) hg2)
        have hle := le_trans (Finset.card_le_card hsub) Finset.card_le_two
        simpa [k] using hle
      · have hne1 : j.1 ≠ 1 := fun h => hj1_eq (Fin.ext h)
        have hsub : ({edgeAt t₁, edgeAt (60020 + t₂), g₁, g₂} : Finset _).filter
            (fun e => e ∈ (D.cycles j).edgeSet) ⊆ if j = j₁ then {g₁} else if j = j₂ then {g₂} else ∅ := by
          intro e he
          rcases Finset.mem_filter.mp he with ⟨hm, hHj⟩
          simp only [Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with rfl | rfl | rfl | rfl
          · exact absurd hHj (hdisj_color (Ne.symm hj1_eq) hf1H2)
          · exact absurd hHj (hdisj_color (Ne.symm hj1_eq) hf2H2)
          · have hjj1 : j = j₁ := by by_contra h; exact hdisj_color (Ne.symm h) hg1 hHj
            simp [hjj1]
          · have hjj2 : j = j₂ := by by_contra h; exact hdisj_color (Ne.symm h) hg2 hHj
            have hj21 : j₂ ≠ j₁ := hj12.symm
            simp [hjj2, hj21]
        have hle : (({edgeAt t₁, edgeAt (60020 + t₂), g₁, g₂} : Finset _).filter
            fun e => e ∈ (D.cycles j).edgeSet).card ≤ 1 := by
          refine le_trans (Finset.card_le_card hsub) ?_
          split_ifs <;> simp
        simpa [k, hne1] using hle
    have hM0od_H2_card2 : ∃ S : Finset (Sym2 (Fin (n - 4))),
        (∀ e, e ∈ S ↔ e ∈ M₀_od ∧ Sym2.map (fun i => (workingColEquivSub n i).1) e ∈ (D.cycles ⟨1, by omega⟩).edgeSet) ∧
        S.card = 2 := by
      let S := M₀_od.filter fun e => Sym2.map (fun i => (workingColEquivSub n i).1) e ∈ (D.cycles ⟨1, by omega⟩).edgeSet
      refine ⟨S, fun e => Finset.mem_filter, ?_⟩
      have hlift_eq : S.image (Sym2.map (workingColEquiv n)) =
          (liftWorkingMatching M₀_od).filter fun e => e ∈ (D.cycles ⟨1, by omega⟩).edgeSet := by
        ext e; simp only [S, liftWorkingMatching, Finset.mem_image, Finset.mem_filter]
        constructor
        · rintro ⟨x, ⟨hxM, hxJ⟩, rfl⟩; exact ⟨⟨x, hxM, rfl⟩, hxJ⟩
        · rintro ⟨⟨x, hxM, rfl⟩, hxJ⟩; exact ⟨x, ⟨hxM, hxJ⟩, rfl⟩
      rw [← Finset.card_image_of_injective S (Sym2.map.injective (workingColEquiv_inj n)), hlift_eq, hM0od_set]
      have heq2 : ({edgeAt t₁, edgeAt (60020 + t₂), g₁, g₂} : Finset _).filter
          (fun e => e ∈ (D.cycles ⟨1, by omega⟩).edgeSet) = {edgeAt t₁, edgeAt (60020 + t₂)} := by
        ext e; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨rfl | rfl | rfl | rfl, hH2⟩
          · exact Or.inl rfl
          · exact Or.inr rfl
          · exact absurd hH2 (hdisj_color (fun h => by have := congrArg Fin.val h; simp at this; omega) hg1)
          · exact absurd hH2 (hdisj_color (fun h => by have := congrArg Fin.val h; simp at this; omega) hg2)
        · rintro (rfl | rfl)
          · exact ⟨Or.inl rfl, hedgeAt_memH2 t₁ (by omega)⟩
          · exact ⟨Or.inr (Or.inl rfl), hedgeAt_memH2 (60020 + t₂) (by omega)⟩
      rw [heq2, Finset.card_pair]
      intro h; have := hedgeAt_inj t₁ (60020 + t₂) (by omega) (by omega) h; omega
    let st_od : Stage1Setup n s ((1 : ℝ) / 12) f_min ((1 : ℝ) / 2) C_forb :=
      { H := H', decomp := D, hs := by omega, hn_lo := by omega, hn_hi := hn_hi, hW_pos := by omega,
        C_init := workingColEquivSub n, σ := altPortSign n, C_colors := C_colors, h0_not_mem := h0_not_C,
        k := k, hk_range := fun j _ => by dsimp only [k]; split_ifs <;> simp,
        hk_at_most_one_two := fun j₁ _ j₂ _ h1 h2 => by
          dsimp only [k] at h1 h2
          have hj1v : j₁.1 = 1 := by by_contra h; simp [h] at h1
          have hj2v : j₂.1 = 1 := by by_contra h; simp [h] at h2
          exact Fin.ext (hj1v.trans hj2v.symm),
        hq_even := by rw [hsum_k]; exact hs_even,
        hq_floor := by
          rw [hsum_k]
          have h6 : (n : ℝ) ≤ 6 * (s : ℝ) := by exact_mod_cast hn_hi
          linarith,
        hfree_floor := by rw [hsum_k]; linarith,
        F_forb := ∅,
        hforb_color := fun _ _ => by simp [forbCountInColor],
        hforb_deg := fun _ => by simp,
        hnonperim := fun j hj => nonperim_cycle_lower_bound (by omega) D (by omega) hH1
          (Finset.mem_erase.mp hj).1 (by simp [forbCountInColor] : forbCountInColor (D.cycles j) ∅ ≤ 0) (by omega),
        M₀ := M₀_od, hM₀_match := hM0od_m, hM₀_det := hM0od_det,
        hM₀_eligible := fun e he => by
          refine ⟨by simp, ?_⟩
          have hl : Sym2.map (workingColEquiv n) e ∈ liftWorkingMatching M₀_od :=
            Finset.mem_image_of_mem _ he
          rw [hM0od_set] at hl
          simp only [Finset.mem_insert, Finset.mem_singleton] at hl
          rcases hl with h | h | h | h
          · exact ⟨⟨1, by omega⟩, Finset.mem_erase.mpr ⟨by intro h'; exact absurd (congrArg Fin.val h') (by simp), Finset.mem_univ _⟩,
              by change Sym2.map (workingColEquiv n) e ∈ _; rw [h]; exact hedgeAt_memH2 t₁ (by omega)⟩
          · exact ⟨⟨1, by omega⟩, Finset.mem_erase.mpr ⟨by intro h'; exact absurd (congrArg Fin.val h') (by simp), Finset.mem_univ _⟩,
              by change Sym2.map (workingColEquiv n) e ∈ _; rw [h]; exact hedgeAt_memH2 (60020 + t₂) (by omega)⟩
          · exact ⟨j₁, Finset.mem_erase.mpr ⟨by intro h'; have := congrArg Fin.val h'; simp at this; omega, Finset.mem_univ _⟩,
              by change Sym2.map (workingColEquiv n) e ∈ _; rw [h]; exact hg1⟩
          · exact ⟨j₂, Finset.mem_erase.mpr ⟨by intro h'; have := congrArg Fin.val h'; simp at this; omega, Finset.mem_univ _⟩,
              by change Sym2.map (workingColEquiv n) e ∈ _; rw [h]; exact hg2⟩,
        hM₀_quotas := hM0od_quotas,
        I₂ := ∅,
        hM₀_cases := Or.inr ⟨⟨1, by omega⟩,
          Finset.mem_erase.mpr ⟨by intro h'; exact absurd (congrArg Fin.val h') (by simp), Finset.mem_univ _⟩,
          by simp [k], Or.inl ⟨hM0od_c, hM0od_H2_card2⟩⟩ }
    -- Call Theorem 3.1 to obtain `M_od`:
    obtain ⟨M_od, hMod_sub0, hMod_rb, _, _, hMod_det, hMod_deg, hMod_edge, hMod_rect⟩ :=
      hS1 n s st_od hs_S1
    -- `st_od`'s `M_W` is definitionally `liftWorkingMatching M_od`:
    have hMod_rb' : IsRainbowMatching D.cycles C_colors k (workingCols n) (liftWorkingMatching M_od) := hMod_rb
    set M_od_W : Finset (Sym2 (Fin n)) := liftWorkingMatching M_od
    set F : Finset (Fin n) := workingCols n \ matchingVerts M_od_W
    have hMod_W_card : M_od_W.card = s := by
      rw [rainbow_card_eq_sum D hMod_rb', hsum_k]
    have hF_card : F.card = n - 4 - 2 * s := by
      have hsub : matchingVerts M_od_W ⊆ workingCols n := by
        intro v hv
        rcases Finset.mem_biUnion.mp hv with ⟨e, he, hve⟩
        exact hMod_rb'.2.1 e he v (Sym2.mem_toFinset.mp hve)
      rw [Finset.card_sdiff_of_subset hsub, hW_card, matching_card_and_verts hMod_rb'.1, hMod_W_card]
    have hF_ge_fmin : f_min * (n : ℝ) ≤ (F.card : ℝ) := by
      have hcast : (F.card : ℝ) = (n : ℝ) - 4 - 2 * (s : ℝ) := by
        rw [hF_card]; have : 2 * s + 4 ≤ n := by omega
        rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
      linarith
    -- Step 2: Obtain `M₀_ev` from Lemma 3.2(2) and call Theorem 3.1 to obtain `M_ev`:
    obtain ⟨M₀_ev, e₁, g₃, j₃, hM0ev_m, hM0ev_c, hM0ev_disj, hM0ev_det, he1_W2, hj3_ge, hg3, hM0ev_set⟩ :=
      hM0ev_gen M_od hMod_sub0 hMod_rb'
    have he1_idx : ∃ t_ev < 30000, e₁ = edgeAt (30010 + t_ev) := by
      rcases Finset.mem_image.mp he1_W2 with ⟨t_ev, ht_ev, rfl⟩
      exact ⟨t_ev, Finset.mem_range.mp ht_ev, rfl⟩
    rcases he1_idx with ⟨t_ev, ht_ev, he1_eq⟩
    have he1_H2 : e₁ ∈ (D.cycles ⟨1, by omega⟩).edgeSet := by
      rw [he1_eq]; exact hedgeAt_memH2 (30010 + t_ev) (by omega)
    have hforb_od := forb_matching_bounds D hMod_rb' (fun j _ => by dsimp only [k]; split_ifs <;> omega)
    have hM0ev_quotas : ∀ j ∈ C_colors,
        ∃ S : Finset (Sym2 (Fin (n - 4))),
          (∀ e, e ∈ S ↔ e ∈ M₀_ev ∧ Sym2.map (fun i => (workingColEquivSub n i).1) e ∈ (D.cycles j).edgeSet) ∧
          S.card ≤ k j := by
      intro j _
      let S := M₀_ev.filter fun e => Sym2.map (fun i => (workingColEquivSub n i).1) e ∈ (D.cycles j).edgeSet
      refine ⟨S, fun e => Finset.mem_filter, ?_⟩
      have hlift_eq : S.image (Sym2.map (workingColEquiv n)) =
          (liftWorkingMatching M₀_ev).filter fun e => e ∈ (D.cycles j).edgeSet := by
        ext e; simp only [S, liftWorkingMatching, Finset.mem_image, Finset.mem_filter]
        constructor
        · rintro ⟨x, ⟨hxM, hxJ⟩, rfl⟩; exact ⟨⟨x, hxM, rfl⟩, hxJ⟩
        · rintro ⟨⟨x, hxM, rfl⟩, hxJ⟩; exact ⟨x, ⟨hxM, hxJ⟩, rfl⟩
      rw [← Finset.card_image_of_injective S (Sym2.map.injective (workingColEquiv_inj n)), hlift_eq, hM0ev_set]
      have hle : (({e₁, g₃} : Finset _).filter fun e => e ∈ (D.cycles j).edgeSet).card ≤ 1 := by
        refine Finset.card_le_one.mpr fun x hx y hy => ?_
        rcases Finset.mem_filter.mp hx with ⟨hxS, hxJ⟩
        rcases Finset.mem_filter.mp hy with ⟨hyS, hyJ⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at hxS hyS
        rcases hxS with rfl | rfl <;> rcases hyS with rfl | rfl
        · rfl
        · have hj1 : j = ⟨1, by omega⟩ := by by_contra h; exact hdisj_color (Ne.symm h) he1_H2 hxJ
          subst hj1; exact absurd hyJ (hdisj_color (fun h => by have := congrArg Fin.val h; simp at this; omega) hg3)
        · have hj1 : j = ⟨1, by omega⟩ := by by_contra h; exact hdisj_color (Ne.symm h) he1_H2 hyJ
          subst hj1; exact absurd hxJ (hdisj_color (fun h => by have := congrArg Fin.val h; simp at this; omega) hg3)
        · rfl
      dsimp only [k]; split_ifs <;> omega
    have hM0ev_H2_card1 : ∃ S : Finset (Sym2 (Fin (n - 4))),
        (∀ e, e ∈ S ↔ e ∈ M₀_ev ∧ Sym2.map (fun i => (workingColEquivSub n i).1) e ∈ (D.cycles ⟨1, by omega⟩).edgeSet) ∧
        S.card = 1 := by
      let S := M₀_ev.filter fun e => Sym2.map (fun i => (workingColEquivSub n i).1) e ∈ (D.cycles ⟨1, by omega⟩).edgeSet
      refine ⟨S, fun e => Finset.mem_filter, ?_⟩
      have hlift_eq : S.image (Sym2.map (workingColEquiv n)) =
          (liftWorkingMatching M₀_ev).filter fun e => e ∈ (D.cycles ⟨1, by omega⟩).edgeSet := by
        ext e; simp only [S, liftWorkingMatching, Finset.mem_image, Finset.mem_filter]
        constructor
        · rintro ⟨x, ⟨hxM, hxJ⟩, rfl⟩; exact ⟨⟨x, hxM, rfl⟩, hxJ⟩
        · rintro ⟨⟨x, hxM, rfl⟩, hxJ⟩; exact ⟨x, ⟨hxM, hxJ⟩, rfl⟩
      rw [← Finset.card_image_of_injective S (Sym2.map.injective (workingColEquiv_inj n)), hlift_eq, hM0ev_set]
      have heq1 : ({e₁, g₃} : Finset _).filter (fun e => e ∈ (D.cycles ⟨1, by omega⟩).edgeSet) = {e₁} := by
        ext e; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨rfl | rfl, hH2⟩
          · rfl
          · exact absurd hH2 (hdisj_color (fun h => by have := congrArg Fin.val h; simp at this; omega) hg3)
        · rintro rfl; exact ⟨Or.inl rfl, he1_H2⟩
      rw [heq1, Finset.card_singleton]
    let st_ev : Stage1Setup n s ((1 : ℝ) / 12) f_min ((1 : ℝ) / 2) C_forb :=
      { H := H', decomp := D, hs := by omega, hn_lo := by omega, hn_hi := hn_hi, hW_pos := by omega,
        C_init := workingColEquivSub n, σ := altPortSign n, C_colors := C_colors, h0_not_mem := h0_not_C,
        k := k, hk_range := fun j _ => by dsimp only [k]; split_ifs <;> simp,
        hk_at_most_one_two := fun j₁ _ j₂ _ h1 h2 => by
          dsimp only [k] at h1 h2
          have hj1v : j₁.1 = 1 := by by_contra h; simp [h] at h1
          have hj2v : j₂.1 = 1 := by by_contra h; simp [h] at h2
          exact Fin.ext (hj1v.trans hj2v.symm),
        hq_even := by rw [hsum_k]; exact hs_even,
        hq_floor := by
          rw [hsum_k]
          have h6 : (n : ℝ) ≤ 6 * (s : ℝ) := by exact_mod_cast hn_hi
          linarith only [h6],
        hfree_floor := by
          rw [hsum_k]
          have hnn : 0 ≤ f_min * (n : ℝ) := mul_nonneg (le_of_lt hf_min_pos) (Nat.cast_nonneg n)
          linarith only [hn_sub_2s, hnn],
        F_forb := M_od_W,
        hforb_color := fun j hj => le_trans (hforb_od.1 j hj) (by dsimp only [C_forb]; omega),
        hforb_deg := fun v => le_trans (hforb_od.2 v) (by dsimp only [C_forb]; omega),
        hnonperim := fun j hj => nonperim_cycle_lower_bound (by omega) D (by omega) hH1
          (Finset.mem_erase.mp hj).1 (hforb_od.1 j hj) (by omega),
        M₀ := M₀_ev, hM₀_match := hM0ev_m, hM₀_det := hM0ev_det,
        hM₀_eligible := fun e he => by
          have hl : Sym2.map (workingColEquiv n) e ∈ liftWorkingMatching M₀_ev :=
            Finset.mem_image_of_mem _ he
          have hnot : Sym2.map (workingColEquiv n) e ∉ M_od_W := by
            intro hm
            rcases Finset.mem_image.mp hm with ⟨e', he', heq⟩
            have := Sym2.map.injective (workingColEquiv_inj n) heq
            subst this
            exact Finset.disjoint_left.mp hM0ev_disj he he'
          refine ⟨hnot, ?_⟩
          rw [hM0ev_set] at hl
          simp only [Finset.mem_insert, Finset.mem_singleton] at hl
          rcases hl with h | h
          · exact ⟨⟨1, by omega⟩, Finset.mem_erase.mpr ⟨by intro h'; exact absurd (congrArg Fin.val h') (by simp), Finset.mem_univ _⟩,
              by change Sym2.map (workingColEquiv n) e ∈ _; rw [h]; exact he1_H2⟩
          · exact ⟨j₃, Finset.mem_erase.mpr ⟨by intro h'; have := congrArg Fin.val h'; simp at this; omega, Finset.mem_univ _⟩,
              by change Sym2.map (workingColEquiv n) e ∈ _; rw [h]; exact hg3⟩,
        hM₀_quotas := hM0ev_quotas,
        I₂ := I₂,
        hM₀_cases := Or.inr ⟨⟨1, by omega⟩,
          Finset.mem_erase.mpr ⟨by intro h'; exact absurd (congrArg Fin.val h') (by simp), Finset.mem_univ _⟩,
          by simp [k], Or.inr ⟨hM0ev_c, hM0ev_H2_card1, hI2_arc⟩⟩ }
    obtain ⟨M_ev, hMev_sub0, hMev_rb, hMev_avoid, hMev_I2, hMev_det, _, _, _⟩ :=
      hS1 n s st_ev hs_S1
    have hMev_rb' : IsRainbowMatching D.cycles C_colors k (workingCols n) (liftWorkingMatching M_ev) := hMev_rb
    have hdisj_ev_od : Disjoint M_ev M_od := by
      refine disjoint_of_liftWorkingMatching_disjoint ?_
      rw [Finset.disjoint_left]; exact hMev_avoid
    -- `H₂`-edge set of `M_od_W` is `{f₁, f₂}`:
    have hMod_H2_eq : ∀ e, e ∈ ({f₁, f₂} : Finset (Sym2 (Fin n))) ↔
        e ∈ M_od_W ∧ e ∈ (D.cycles ⟨1, by omega⟩).edgeSet := by
      have h1C : (⟨1, by omega⟩ : Fin s) ∈ C_colors :=
        Finset.mem_erase.mpr ⟨by intro h; exact absurd (congrArg Fin.val h) (by simp), Finset.mem_univ _⟩
      rcases hMod_rb'.2.2.2 ⟨1, by omega⟩ h1C with ⟨S_od, hSod, hSod_c⟩
      have hf1_in : f₁ ∈ S_od := (hSod f₁).mpr ⟨Finset.image_subset_image hMod_sub0 hf1_mem0, hedgeAt_memH2 t₁ (by omega)⟩
      have hf2_in : f₂ ∈ S_od := (hSod f₂).mpr ⟨Finset.image_subset_image hMod_sub0 hf2_mem0, hedgeAt_memH2 (60020 + t₂) (by omega)⟩
      have hf12 : f₁ ≠ f₂ := fun h => by have := hedgeAt_inj t₁ (60020 + t₂) (by omega) (by omega) h; omega
      have hsub : ({f₁, f₂} : Finset _) ⊆ S_od := by
        intro e he; simp only [Finset.mem_insert, Finset.mem_singleton] at he
        rcases he with rfl | rfl; exact hf1_in; exact hf2_in
      have heq : ({f₁, f₂} : Finset _) = S_od :=
        Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair hf12, hSod_c]; simp [k])
      intro e; rw [heq, hSod]
    -- `H₂`-edge set of `M_ev` is `{e₁, e₂}` with `e₁ ∈ W₂` and `e₂ ∈ I₂`, hence alternates with `{f₁, f₂}`!
    have halt_ev : k ⟨1, by omega⟩ = 2 →
        ∃ S_ev S_od : Finset (Sym2 (Fin n)),
          (∀ e, e ∈ S_ev ↔ e ∈ liftWorkingMatching M_ev ∧ e ∈ (D.cycles ⟨1, by omega⟩).edgeSet) ∧
          (∀ e, e ∈ S_od ↔ e ∈ liftWorkingMatching M_od ∧ e ∈ (D.cycles ⟨1, by omega⟩).edgeSet) ∧
          CyclicallyAlternatesOnCycle (D.cycles ⟨1, by omega⟩) S_ev S_od := by
      intro _
      have h1C : (⟨1, by omega⟩ : Fin s) ∈ C_colors :=
        Finset.mem_erase.mpr ⟨by intro h; exact absurd (congrArg Fin.val h) (by simp), Finset.mem_univ _⟩
      rcases hMev_rb'.2.2.2 ⟨1, by omega⟩ h1C with ⟨S_ev, hSev, hSev_c⟩
      have he1_0 : e₁ ∈ liftWorkingMatching M₀_ev := by rw [hM0ev_set]; exact Finset.mem_insert_self _ _
      have he1_in : e₁ ∈ S_ev := (hSev e₁).mpr ⟨Finset.image_subset_image hMev_sub0 he1_0, he1_H2⟩
      have hex_e2 : ∃ e₂ ∈ S_ev, e₂ ≠ e₁ := by
        have hgt : 1 < S_ev.card := by rw [hSev_c]; simp [k]
        rcases Finset.one_lt_card.mp hgt with ⟨a, ha, b, hb, hab⟩
        by_cases ha1 : a = e₁
        · exact ⟨b, hb, fun h => hab (ha1.trans h.symm)⟩
        · exact ⟨a, ha, ha1⟩
      rcases hex_e2 with ⟨e₂, he2_in, he2_ne1⟩
      have hSev_eq : S_ev = {e₁, e₂} := by
        symm; refine Finset.eq_of_subset_of_card_le ?_ (by rw [Finset.card_pair he2_ne1.symm, hSev_c]; simp [k])
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl; exact he1_in; exact he2_in
      -- Show `e₂ ∈ I₂`:
      rcases (hSev e₂).mp he2_in with ⟨he2_Mev, he2_H2⟩
      rcases Finset.mem_image.mp he2_Mev with ⟨x₂, hx2_Mev, rfl⟩
      have hx2_not0 : x₂ ∉ M₀_ev := by
        intro hx0
        have hl : Sym2.map (workingColEquiv n) x₂ ∈ liftWorkingMatching M₀_ev := Finset.mem_image_of_mem _ hx0
        rw [hM0ev_set] at hl
        simp only [Finset.mem_insert, Finset.mem_singleton] at hl
        rcases hl with h | h
        · exact he2_ne1 h
        · rw [h] at he2_H2
          exact hdisj_color (fun h' => by have := congrArg Fin.val h'; simp at this; omega) hg3 he2_H2
      have he2_I2 : Sym2.map (workingColEquiv n) x₂ ∈ I₂ :=
        hMev_I2 ⟨1, by omega⟩ h1C rfl hM0ev_c x₂ (Finset.mem_sdiff.mpr ⟨hx2_Mev, hx2_not0⟩) he2_H2
      rcases Finset.mem_image.mp he2_I2 with ⟨t_long, ht_long, he2_eq⟩
      have ht_long_lt : t_long < n - 90040 := Finset.mem_range.mp ht_long
      refine ⟨S_ev, {f₁, f₂}, hSev, hMod_H2_eq, ?_⟩
      refine ⟨φ₂, ⟨30010 + t_ev, by omega⟩, ⟨90040 + t_long, by omega⟩,
        ⟨t₁, by omega⟩, ⟨60020 + t₂, by omega⟩,
        by simp [Fin.lt_def]; omega, by simp [Fin.lt_def]; omega,
        Or.inr ⟨by simp [Fin.lt_def]; omega, by simp [Fin.lt_def]; omega, by simp [Fin.lt_def]; omega⟩,
        ?_, ?_⟩
      · rw [hSev_eq, he1_eq, ← he2_eq, hedgeAt_φ₂ (30010 + t_ev) (by omega),
          hedgeAt_φ₂ (90040 + t_long) (by omega)]
      · dsimp only [f₁, f₂]
        rw [hedgeAt_φ₂ t₁ (by omega), hedgeAt_φ₂ (60020 + t₂) (by omega)]
    -- Step 3: When `5 ≤ m`, build `M_A` via pre-lock `a₂₁` + contraction + Lemma 4.1 + Lemma 4.2 + Claim 4!
    have hMA_exists : 5 ≤ m →
        ∃ M_A : Finset (Sym2 (Fin (n - 4))),
          IsRainbowMatching D.cycles C_colors k (workingCols n) (liftWorkingMatching M_A) ∧
          IsEvenPathForest (liftWorkingMatching M_A) (liftWorkingMatching M_od) ∧
          (k ⟨1, by omega⟩ = 2 →
            ∃ S_A S_od : Finset (Sym2 (Fin n)),
              (∀ e, e ∈ S_A ↔ e ∈ liftWorkingMatching M_A ∧ e ∈ (D.cycles ⟨1, by omega⟩).edgeSet) ∧
              (∀ e, e ∈ S_od ↔ e ∈ liftWorkingMatching M_od ∧ e ∈ (D.cycles ⟨1, by omega⟩).edgeSet) ∧
              CyclicallyAlternatesOnCycle (D.cycles ⟨1, by omega⟩) S_A S_od) := by
      intro _
      let i₁_fin : Fin n := ⟨t₁, by omega⟩
      let j₁_fin : Fin n := ⟨60020 + t₂, by omega⟩
      let k₁_fin : Fin n := ⟨t₁ + 1, by omega⟩
      let v₀ : Fin n := φ₂ i₁_fin
      let v₁ : Fin n := φ₂ (i₁_fin + 1)
      let v₂ : Fin n := φ₂ (k₁_fin + 1)
      have hk1_eq : k₁_fin = i₁_fin + 1 := by
        ext; rw [fin_add_one_val (by omega) i₁_fin (by simp [i₁_fin]; omega)]
      have hf1_eq : f₁ = s(v₀, v₁) := hedgeAt_φ₂ t₁ (by omega)
      have ha21_eq : a₂₁ = s(v₁, v₂) := by
        dsimp only [a₂₁]; rw [hedgeAt_φ₂ (t₁ + 1) (by omega)]; simp only [v₁, v₂, k₁_fin, ← hk1_eq]
      have hv2_ne_v0 : v₂ ≠ v₀ := by
        intro h
        have := congrArg Fin.val (φ₂.injective h)
        have hv : (k₁_fin + 1 : Fin n).1 = t₁ + 2 :=
          fin_add_one_val (by omega) k₁_fin (by simp [k₁_fin]; omega)
        rw [hv] at this; simp [i₁_fin] at this
      have hv0_ne_v1 : v₀ ≠ v₁ := by
        intro h; have := congrArg Fin.val (φ₂.injective h)
        have hv : (i₁_fin + 1 : Fin n).1 = t₁ + 1 :=
          fin_add_one_val (by omega) i₁_fin (by simp [i₁_fin]; omega)
        rw [hv] at this; simp [i₁_fin] at this
      have hv1_ne_v2 : v₁ ≠ v₂ := by
        intro h; have := congrArg Fin.val (φ₂.injective h)
        have h1 : (i₁_fin + 1 : Fin n).1 = t₁ + 1 :=
          fin_add_one_val (by omega) i₁_fin (by simp [i₁_fin]; omega)
        have h2 : (k₁_fin + 1 : Fin n).1 = t₁ + 2 :=
          fin_add_one_val (by omega) k₁_fin (by simp [k₁_fin]; omega)
        rw [h1, h2] at this; omega
      have hf1_in_Mod : f₁ ∈ M_od_W := Finset.image_subset_image hMod_sub0 hf1_mem0
      have hf2_in_Mod : f₂ ∈ M_od_W := Finset.image_subset_image hMod_sub0 hf2_mem0
      have hf12_ne : f₁ ≠ f₂ := fun h => by have := hedgeAt_inj t₁ (60020 + t₂) (by omega) (by omega) h; omega
      have ha21_not_Mod : a₂₁ ∉ M_od_W := by
        intro haM
        have hne : a₂₁ ≠ f₁ := by
          intro h; rw [ha21_eq, hf1_eq] at h
          rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨_, h2⟩
          · exact hv0_ne_v1 h1.symm
          · exact hv2_ne_v0 h2
        exact hMod_rb'.1.2 a₂₁ haM f₁ hf1_in_Mod hne v₁
          (by rw [ha21_eq]; exact Sym2.mem_mk_left _ _)
          (by rw [hf1_eq]; exact Sym2.mem_mk_right _ _)
      have hv0_W : v₀ ∈ workingCols n := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        change 4 ≤ (rotateCycleIso (by omega) φ start ⟨t₁, by omega⟩).1
        rw [rotateCycleIso_apply (by omega) φ start t₁ (by omega)]
        exact hP0_W t₁ (by omega)
      have hv1_W : v₁ ∈ workingCols n := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        change 4 ≤ (rotateCycleIso (by omega) φ start (⟨t₁, by omega⟩ + 1)).1
        rw [rotateCycleIso_apply_succ (by omega) φ start t₁ (by omega)]
        exact hP0_W (t₁ + 1) (by omega)
      have hv2_W : v₂ ∈ workingCols n := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        change 4 ≤ (rotateCycleIso (by omega) φ start (⟨t₁ + 1, by omega⟩ + 1)).1
        rw [rotateCycleIso_apply_succ (by omega) φ start (t₁ + 1) (by omega)]
        have h1 : start + (t₁ + 1) + 1 = start + (t₁ + 2) := by omega
        rw [h1]; exact hP0_W (t₁ + 2) (by omega)
      -- Construct contracted `(pairs, U_W, F_forb)` uniformly across Case 1 (`v₂ ∉ V(M_od)`) and Case 2 (`v₂ ∈ V(M_od)`):
      have hcontract_pack := even_s_contraction_pack (C_forb := C_forb) (by omega) (by omega) D C_colors k
        (fun j hj => by dsimp only [k]; have : j.1 ≠ 1 := fun h => hj (Fin.ext h); simp [this])
        M_od_W hMod_rb' hMod_W_card f₁ f₂ a₂₁ v₀ v₁ v₂ P₀ hf1_eq ha21_eq
        hv2_ne_v0 hv0_ne_v1 hv1_ne_v2 hf1_in_Mod hf2_in_Mod hdisj_a21_f2 hv0_W
        (by dsimp only [C_forb]; omega)
        (Finset.mem_image.mpr ⟨t₁, Finset.mem_range.mpr (by omega), rfl⟩)
        hMod_H2_eq
      rcases hcontract_pack with ⟨pairs, U_W, F_forb, hp_ne, hp_disj, hp_W, hU_W, hU_disj,
        hsdiff, huncov, hforb_card, hP0_sub, hcol_le2, hp_disj_v12, hnot_Mod1, hnot_Mod2, hcontract⟩
      -- Call Lemma 4.1 (`lem_4_1_port_flow_proved`)!
      have hpf_res := hpf n s (s - 1) H' D pairs C_colors U_W F F_forb
        hs_pf rfl hC_card (by omega) hn_hi hF_ge_fmin hforb_card
        hp_ne hp_disj hU_disj hsdiff huncov hcol_le2
        (fun z => by
          have hz := hMod_deg z
          rw [hC_card] at hz
          exact hz)
        hMod_edge hMod_rect
      rcases hpf_res with ⟨hDstar_lo, hprob_ge⟩
      -- Extract an outcome `σ_split` with `Hstar`:
      obtain ⟨σ_split, Hstar, hH_edges, hH_degA, hH_degC, hH_degB, hH_codeg, hH_good⟩ :=
        exists_of_prob_pos _ (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 - 1 / 2) hprob_ge)
      -- Re-index `{c // c ∈ C_colors}` via `eC : Fin (s - 1) ≃ {c // c ∈ C_colors}` with `eC 0 = ⟨1, ...⟩`!
      let eC : Fin (s - 1) ≃ {c // c ∈ C_colors} :=
        { toFun := fun i => ⟨⟨i.1 + 1, by omega⟩, Finset.mem_erase.mpr ⟨by intro h; have := congrArg Fin.val h; simp at this, Finset.mem_univ _⟩⟩
          invFun := fun c => ⟨c.1.1 - 1, by
            have hne : c.1.1 ≠ 0 := fun h => (Finset.mem_erase.mp c.2).1 (Fin.ext h)
            omega⟩
          left_inv := fun i => by ext; simp
          right_inv := fun c => by
            ext; simp only; have hne : c.1.1 ≠ 0 := fun h => (Finset.mem_erase.mp c.2).1 (Fin.ext h); omega }
      let Hstar' := reindexTripartite eC Hstar
      have hre := reindexTripartite_props eC Hstar
      set D_star : ℕ := Nat.floor ((1 + ((F.card : ℝ) / (n : ℝ)) / 2) * ((s - 1 : ℕ) : ℝ))
      have hf_ge : f_min ≤ (F.card : ℝ) / (n : ℝ) :=
        (le_div_iff₀ (by exact_mod_cast (by omega : 0 < n) : (0 : ℝ) < (n : ℝ))).mpr hF_ge_fmin
      have hf_le1 : (F.card : ℝ) / (n : ℝ) ≤ 1 :=
        (div_le_one (by exact_mod_cast (by omega : 0 < n) : (0 : ℝ) < (n : ℝ))).mpr (by exact_mod_cast (by omega : F.card ≤ n))
      have hD_le2k : D_star ≤ 2 * (s - 1) := by
        apply Nat.floor_le_of_le
        have h1 : 1 + ((F.card : ℝ) / (n : ℝ)) / 2 ≤ 2 := by linarith
        have h2 := mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg (s - 1))
        push_cast; linarith
      have hB_inj : Function.Injective (splitB pairs σ_split) := by
        intro i j h; by_contra hne
        have hd := hp_disj i j hne
        dsimp only [splitB] at h
        cases hi : σ_split i <;> cases hj : σ_split j <;> simp only [hi, hj, ↓reduceIte, Bool.false_eq_true] at h
        · exact hd.1 h
        · exact hd.2.1 h
        · exact hd.2.2.1 h
        · exact hd.2.2.2 h
      -- Call Lemma 4.2 (`lem_4_2_acyclic_absorber_proved`)!
      obtain ⟨M'_A, hM'_rb, hM'_card, hM'_acyc⟩ :=
        hAbs (s - 1) (splitB pairs σ_split) hB_inj Hstar' D_star (by omega)
          (by have hk_nn : (0 : ℝ) ≤ ((s - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
              nlinarith only [hf_ge, hk_nn, hDstar_lo])
          hD_le2k
          (fun t ht => (hH_edges _ ((reindexTripartite_mem eC Hstar t.1 t.2.1 t.2.2).mp ht)).2.1)
          (fun a => (hre.1 a).trans (hH_degA a))
          (fun c => (hre.2.1 c).trans (hH_degC (eC c)))
          (fun b => (hre.2.2.1 b).trans_le (hH_degB b))
          (hre.2.2.2.1 hH_codeg)
          (fun a₀ β => by
            have heq := hre.2.2.2.2 a₀ β
            have hgood := hH_good a₀ (eC β)
            have hge : (f_min / 3) * ((s - 1 : ℕ) : ℝ) ^ 2 ≤
                (((F.card : ℝ) / (n : ℝ)) / 3) * ((s - 1 : ℕ) : ℝ) ^ 2 := by
              nlinarith only [hf_ge, sq_nonneg ((s - 1 : ℕ) : ℝ)]
            dsimp only at hgood ⊢
            refine le_trans (by linarith only [hge]) (le_trans hgood (le_of_eq ?_))
            exact_mod_cast (by convert heq.symm))
      -- Check `hM'_dst`, `hM'_no_forb`, and `hM'_H2` for Claim 4 (`claim_4_even_s_contraction_proved`)!
      have hM'_Hstar : ∀ t ∈ M'_A, (t.1, eC t.2.1, t.2.2) ∈ Hstar.edges := fun t ht =>
        (reindexTripartite_mem eC Hstar t.1 t.2.1 t.2.2).mp (hM'_rb.1 ht)
      have hM'_dst : ∀ t ∈ M'_A, t.2.2 ∈ U_W ∨ ∃ j : Fin (s - 1), j ≠ t.1 ∧ t.2.2 = splitB pairs σ_split j := by
        intro t ht
        have he := hH_edges _ (hM'_Hstar t ht)
        rcases Finset.mem_union.mp he.1 with hU | hB
        · exact Or.inl hU
        · rcases Finset.mem_image.mp hB with ⟨j, _, hj⟩
          exact Or.inr ⟨j, fun h => he.2.1 (by rw [← hj, h]), hj.symm⟩
      have hM'_no_forb : ∀ t ∈ M'_A,
          s(splitA pairs σ_split t.1, t.2.2) ∉ M_od_W ∧ s(splitA pairs σ_split t.1, t.2.2) ≠ a₂₁ := by
        intro t ht
        have he := hH_edges _ (hM'_Hstar t ht)
        have ha21_in_forb : a₂₁ ∈ F_forb := hP0_sub (Finset.mem_image.mpr ⟨t₁ + 1, Finset.mem_range.mpr (by omega), rfl⟩)
        refine ⟨?_, fun h => he.2.2.1 (h ▸ ha21_in_forb)⟩
        have hne_A : t.2.2 ≠ splitA pairs σ_split t.1 := by
          intro h
          have hadj := he.2.2.2
          rw [h] at hadj; exact (D.cycles (eC t.2.1).1).ne_of_adj hadj rfl
        have hnf := he.2.2.1
        have hnb := he.2.1
        dsimp only [splitA, splitB] at hne_A hnf hnb ⊢
        cases hσ : σ_split t.1
        · simp only [hσ, Bool.false_eq_true, ↓reduceIte] at hne_A hnf hnb ⊢
          exact hnot_Mod2 t.1 t.2.2 hne_A hnb hnf
        · simp only [hσ, ↓reduceIte] at hne_A hnf hnb ⊢
          exact hnot_Mod1 t.1 t.2.2 hnb hne_A hnf
      have hM'_H2 : ∃ t₂ ∈ M'_A, t₂.2.1 = ⟨0, by omega⟩ ∧
          ∃ k₂ : Fin n, (k₂ < i₁_fin ∨ j₁_fin < k₂) ∧
            s(splitA pairs σ_split t₂.1, t₂.2.2) = s(φ₂ k₂, φ₂ (k₂ + 1)) := by
        have hinjC : Set.InjOn (fun t : Fin (s - 1) × Fin (s - 1) × Fin n => t.2.1) (M'_A : Set _) :=
          fun t₁ h1 t₂ h2 heq => by by_contra hne; exact (hM'_rb.2 t₁ (Finset.mem_coe.mp h1) t₂ (Finset.mem_coe.mp h2) hne).2.1 heq
        have hunivC : M'_A.image (fun t => t.2.1) = Finset.univ :=
          Finset.eq_univ_of_card _ (by rw [Finset.card_image_of_injOn hinjC, hM'_card, Fintype.card_fin])
        have h0in : (⟨0, by omega⟩ : Fin (s - 1)) ∈ M'_A.image (fun t => t.2.1) := hunivC ▸ Finset.mem_univ _
        rcases Finset.mem_image.mp h0in with ⟨t₂, ht₂, ht₂0⟩
        have he := hH_edges _ (hM'_Hstar t₂ ht₂)
        have hcol1 : (eC t₂.2.1).1 = ⟨1, by omega⟩ := by rw [ht₂0]; ext; simp [eC]
        have hmemH2 : s(splitA pairs σ_split t₂.1, t₂.2.2) ∈ (D.cycles ⟨1, by omega⟩).edgeSet := by
          rw [← hcol1]; exact he.2.2.2
        rcases cycle_edge_eq_step (by omega) φ₂ hmemH2 with ⟨k₂, hk₂⟩
        have hk2_ge : 90040 ≤ k₂.1 := by
          by_contra hlt; push Not at hlt
          have hmemP0 : s(splitA pairs σ_split t₂.1, t₂.2.2) ∈ P₀ := by
            rw [hk₂, ← hedgeAt_φ₂ k₂.1 k₂.2]
            exact Finset.mem_image.mpr ⟨k₂.1, Finset.mem_range.mpr hlt, rfl⟩
          exact he.2.2.1 (hP0_sub hmemP0)
        refine ⟨t₂, ht₂, ht₂0, k₂, Or.inr ?_, hk₂⟩
        simp only [Fin.lt_def, j₁_fin]; omega
      -- Apply Claim 4 (`claim_4_even_s_contraction_proved`)!
      have hClaim4 := claim_4_even_s_contraction_proved (by omega : 4 ≤ s) hs_even
        (D.cycles ⟨1, by omega⟩) φ₂ i₁_fin j₁_fin (by simp [Fin.lt_def, i₁_fin, j₁_fin]; omega)
        M_od_W f₁ f₂ a₂₁ v₀ v₁ v₂
        (hedgeAt_φ₂ t₁ (by omega)) (hedgeAt_φ₂ (60020 + t₂) (by omega))
        hf1_eq ha21_eq ⟨k₁_fin, by simp [Fin.lt_def, i₁_fin, k₁_fin], by simp [Fin.lt_def, k₁_fin, j₁_fin]; omega,
          by dsimp only [a₂₁]; exact hedgeAt_φ₂ (t₁ + 1) (by omega)⟩
        hMod_rb'.1 hf1_in_Mod hf2_in_Mod hf12_ne hdisj_a21_f2 hv2_ne_v0 ha21_not_Mod
        pairs hp_disj hp_ne U_W hU_disj hcontract σ_split M'_A hM'_card hM'_rb.2 hM'_dst hM'_no_forb hM'_acyc hM'_H2
      rcases hClaim4 with ⟨hMA_epf, a₂₂, ha22_in, ha22_ne, halt_A⟩
      set M_A_W : Finset (Sym2 (Fin n)) :=
        insert a₂₁ (M'_A.image fun t => s(splitA pairs σ_split t.1, t.2.2))
      -- Every edge of `M_A_W` lies in `workingCols n`:
      have hMA_W_inW : ∀ e ∈ M_A_W, ∀ v ∈ e, v ∈ workingCols n := by
        intro e he v hv
        rcases Finset.mem_insert.mp he with rfl | himg
        · rw [ha21_eq] at hv; rcases Sym2.mem_iff.mp hv with rfl | rfl; exact hv1_W; exact hv2_W
        · rcases Finset.mem_image.mp himg with ⟨t, ht, rfl⟩
          rcases Sym2.mem_iff.mp hv with rfl | rfl
          · dsimp only [splitA]; cases σ_split t.1; exact (hp_W t.1).2; exact (hp_W t.1).1
          · rcases hM'_dst t ht with hU | ⟨j, _, hj⟩
            · exact hU_W hU
            · rw [hj]; dsimp only [splitB]; cases σ_split j; exact (hp_W j).1; exact (hp_W j).2
      obtain ⟨M_A, hMA_lift⟩ := exists_preimage_liftWorkingMatching (by omega) M_A_W hMA_W_inW
      -- Check `IsRainbowMatching D.cycles C_colors k (workingCols n) M_A_W`:
      have hMA_rb : IsRainbowMatching D.cycles C_colors k (workingCols n) M_A_W := by
        refine ⟨hMA_epf.2.1, hMA_W_inW, ?_, ?_⟩
        · intro e he
          rcases Finset.mem_insert.mp he with rfl | himg
          · exact ⟨⟨1, by omega⟩, Finset.mem_erase.mpr ⟨by intro h; exact absurd (congrArg Fin.val h) (by simp), Finset.mem_univ _⟩,
              hedgeAt_memH2 (t₁ + 1) (by omega)⟩
          · rcases Finset.mem_image.mp himg with ⟨t, ht, rfl⟩
            exact ⟨(eC t.2.1).1, (eC t.2.1).2, (hH_edges _ (hM'_Hstar t ht)).2.2.2⟩
        · intro j hj
          let S_j := M_A_W.filter fun e => e ∈ (D.cycles j).edgeSet
          refine ⟨S_j, fun e => Finset.mem_filter, ?_⟩
          -- For every `c : Fin (s - 1)`, there is a unique `t_c ∈ M'_A` with `t_c.2.1 = c`:
          have hex_c : ∀ c : Fin (s - 1), ∃! t, t ∈ M'_A ∧ t.2.1 = c := by
            have hinjC : Set.InjOn (fun t : Fin (s - 1) × Fin (s - 1) × Fin n => t.2.1) (M'_A : Set _) :=
              fun t₁ h1 t₂ h2 heq => by by_contra hne; exact (hM'_rb.2 t₁ (Finset.mem_coe.mp h1) t₂ (Finset.mem_coe.mp h2) hne).2.1 heq
            have hunivC : M'_A.image (fun t => t.2.1) = Finset.univ :=
              Finset.eq_univ_of_card _ (by rw [Finset.card_image_of_injOn hinjC, hM'_card, Fintype.card_fin])
            intro c
            rcases Finset.mem_image.mp (hunivC ▸ Finset.mem_univ c) with ⟨t, ht, htc⟩
            exact ⟨t, ⟨ht, htc⟩, fun t' ⟨ht', ht'c⟩ => hinjC ht' ht (ht'c.trans htc.symm)⟩
          rcases hex_c (eC.symm ⟨j, hj⟩) with ⟨t_j, ⟨htj_M, htj_c⟩, htj_uniq⟩
          have htj_col : (eC t_j.2.1).1 = j := by rw [htj_c, Equiv.apply_symm_apply]
          have htj_edge : s(splitA pairs σ_split t_j.1, t_j.2.2) ∈ (D.cycles j).edgeSet := by
            rw [← htj_col]; exact (hH_edges _ (hM'_Hstar t_j htj_M)).2.2.2
          by_cases hj1 : j = ⟨1, by omega⟩
          · have hne_a21 : s(splitA pairs σ_split t_j.1, t_j.2.2) ≠ a₂₁ := (hM'_no_forb t_j htj_M).2
            have hEq : S_j = {a₂₁, s(splitA pairs σ_split t_j.1, t_j.2.2)} := by
              ext e; simp only [S_j, Finset.mem_filter, M_A_W, Finset.mem_insert, Finset.mem_image, Finset.mem_singleton]
              constructor
              · rintro ⟨rfl | ⟨t, ht, rfl⟩, heJ⟩
                · exact Or.inl rfl
                · right
                  have heq_col : (eC t.2.1).1 = j := by
                    by_contra hne
                    exact hdisj_color hne (hH_edges _ (hM'_Hstar t ht)).2.2.2 heJ
                  have htc : t.2.1 = eC.symm ⟨j, hj⟩ := by
                    apply eC.injective; apply Subtype.ext; rw [Equiv.apply_symm_apply]; exact heq_col
                  rw [htj_uniq t ⟨ht, htc⟩]
              · rintro (rfl | rfl)
                · exact ⟨Or.inl rfl, by rw [hj1]; exact hedgeAt_memH2 (t₁ + 1) (by omega)⟩
                · exact ⟨Or.inr ⟨t_j, htj_M, rfl⟩, htj_edge⟩
            rw [hEq, Finset.card_pair hne_a21.symm, hj1]; simp [k]
          · have hne1 : j.1 ≠ 1 := fun h => hj1 (Fin.ext h)
            have hEq : S_j = {s(splitA pairs σ_split t_j.1, t_j.2.2)} := by
              ext e; simp only [S_j, Finset.mem_filter, M_A_W, Finset.mem_insert, Finset.mem_image, Finset.mem_singleton]
              constructor
              · rintro ⟨rfl | ⟨t, ht, rfl⟩, heJ⟩
                · exact absurd heJ (hdisj_color (Ne.symm hj1) (hedgeAt_memH2 (t₁ + 1) (by omega)))
                · have heq_col : (eC t.2.1).1 = j := by
                    by_contra hne
                    exact hdisj_color hne (hH_edges _ (hM'_Hstar t ht)).2.2.2 heJ
                  have htc : t.2.1 = eC.symm ⟨j, hj⟩ := by
                    apply eC.injective; apply Subtype.ext; rw [Equiv.apply_symm_apply]; exact heq_col
                  rw [htj_uniq t ⟨ht, htc⟩]
              · rintro rfl; exact ⟨Or.inr ⟨t_j, htj_M, rfl⟩, htj_edge⟩
            rw [hEq, Finset.card_singleton]; simp [k, hne1]
      refine ⟨M_A, hMA_lift.symm ▸ hMA_rb, hMA_lift.symm ▸ hMA_epf, fun _ => ?_⟩
      -- Show `S_A = {a₂₁, a₂₂}`:
      have h1C : (⟨1, by omega⟩ : Fin s) ∈ C_colors :=
        Finset.mem_erase.mpr ⟨by intro h; exact absurd (congrArg Fin.val h) (by simp), Finset.mem_univ _⟩
      rcases hMA_rb.2.2.2 ⟨1, by omega⟩ h1C with ⟨S_A, hSA, hSAc⟩
      have ha21_SA : a₂₁ ∈ S_A := (hSA a₂₁).mpr ⟨Finset.mem_insert_self _ _, hedgeAt_memH2 (t₁ + 1) (by omega)⟩
      -- From `halt_A`, `a₂₂` is an edge of `D.cycles 1`!
      have ha22_H2 : a₂₂ ∈ (D.cycles ⟨1, by omega⟩).edgeSet := by
        rcases halt_A with ⟨ψ, p₁, p₂, _, _, _, _, _, hS1, _⟩
        have hm : a₂₂ ∈ ({a₂₁, a₂₂} : Finset _) := Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
        rw [hS1] at hm
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with rfl | rfl
        · change (D.cycles ⟨1, by omega⟩).Adj (ψ p₁) (ψ (p₁ + 1))
          rw [ψ.map_rel_iff, cycleGraph_adj_iff_add (by omega)]; exact Or.inr rfl
        · change (D.cycles ⟨1, by omega⟩).Adj (ψ p₂) (ψ (p₂ + 1))
          rw [ψ.map_rel_iff, cycleGraph_adj_iff_add (by omega)]; exact Or.inr rfl
      have ha22_SA : a₂₂ ∈ S_A := (hSA a₂₂).mpr ⟨ha22_in, ha22_H2⟩
      have hSA_eq : ({a₂₁, a₂₂} : Finset _) = S_A :=
        Finset.eq_of_subset_of_card_le
          (fun e he => by simp only [Finset.mem_insert, Finset.mem_singleton] at he; rcases he with rfl | rfl; exact ha21_SA; exact ha22_SA)
          (by rw [Finset.card_pair ha22_ne.symm, hSAc]; simp [k])
      refine ⟨{a₂₁, a₂₂}, {f₁, f₂}, fun e => by rw [hMA_lift, hSA_eq, hSA], hMod_H2_eq, halt_A⟩
    -- Step 4: Invoke `thm_2_3_slab_lift_proved`!
    by_cases hm5 : 5 ≤ m
    · rcases hMA_exists hm5 with ⟨M_A, hMA1, hMA2, hMA3⟩
      exact thm_2_3_slab_lift_proved m n s hm_odd hm3 (by omega) H' D hH1 k
        (Or.inr (by simp [k]))
        (fun j hj => by
          dsimp only [k]
          have hne : j.1 ≠ 1 := by omega
          simp [hne])
        C_colors rfl (by rw [hsum_k]; exact hs_even) (by rw [hsum_k]; omega)
        M_od M_ev M_A hMod_rb' hMev_rb' hMod_det hMev_det hdisj_ev_od halt_ev
        (fun _ => ⟨hMA1, hMA2, hMA3⟩)
    · exact thm_2_3_slab_lift_proved m n s hm_odd hm3 (by omega) H' D hH1 k
        (Or.inr (by simp [k]))
        (fun j hj => by
          dsimp only [k]
          have hne : j.1 ≠ 1 := by omega
          simp [hne])
        C_colors rfl (by rw [hsum_k]; exact hs_even) (by rw [hsum_k]; omega)
        M_od M_ev ∅ hMod_rb' hMev_rb' hMod_det hMev_det hdisj_ev_od halt_ev
        (fun h => absurd h hm5)
  · -- ============================================================
    -- ODD `s` BRANCH (`k j = 1` for all `j`, `q = s - 1` even):
    -- ============================================================
    let k : Fin s → ℕ := fun _ => 1
    have hsum_k : ∑ j ∈ C_colors, k j = s - 1 := by
      simp [k, hC_card]
    have hq_even : Even (∑ j ∈ C_colors, k j) := by
      rw [hsum_k]; rcases hs_odd with ⟨r, rfl⟩; exact ⟨r, by omega⟩
    let st_od : Stage1Setup n s ((1 : ℝ) / 12) f_min ((1 : ℝ) / 2) C_forb :=
      { H := H', decomp := D, hs := by omega, hn_lo := by omega, hn_hi := hn_hi, hW_pos := by omega,
        C_init := workingColEquivSub n, σ := altPortSign n, C_colors := C_colors, h0_not_mem := h0_not_C,
        k := k, hk_range := fun _ _ => Or.inl rfl,
        hk_at_most_one_two := fun _ _ _ _ h1 => by simp [k] at h1,
        hq_even := hq_even,
        hq_floor := by
          rw [hsum_k]
          have h6 : (n : ℝ) ≤ 6 * (s : ℝ) := by exact_mod_cast hn_hi
          have hs1 : ((s - 1 : ℕ) : ℝ) = (s : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
          rw [hs1]; have : (2 : ℝ) ≤ (s : ℝ) := by exact_mod_cast (by omega : 2 ≤ s)
          linarith,
        hfree_floor := by
          rw [hsum_k]
          have hs1 : ((s - 1 : ℕ) : ℝ) ≤ (s : ℝ) := by exact_mod_cast (by omega : s - 1 ≤ s)
          linarith,
        F_forb := ∅,
        hforb_color := fun _ _ => by simp [forbCountInColor],
        hforb_deg := fun _ => by simp,
        hnonperim := fun j hj => nonperim_cycle_lower_bound (by omega) D (by omega) hH1
          (Finset.mem_erase.mp hj).1 (by simp [forbCountInColor] : forbCountInColor (D.cycles j) ∅ ≤ 0) (by omega),
        M₀ := ∅, hM₀_match := ⟨by simp, by simp⟩,
        hM₀_det := by
          have _ : IsEmpty {e // e ∈ (∅ : Finset (Sym2 (Fin (n - 4))))} := ⟨fun x => Finset.notMem_empty x.1 x.2⟩
          exact Matrix.det_isEmpty,
        hM₀_eligible := by simp,
        hM₀_quotas := fun j _ => ⟨∅, by simp, by simp [k]⟩,
        I₂ := ∅,
        hM₀_cases := Or.inl ⟨fun _ _ => rfl, rfl⟩ }
    obtain ⟨M_od, _, hMod_rb, _, _, hMod_det, hMod_deg, hMod_edge, hMod_rect⟩ :=
      hS1 n s st_od hs_S1
    have hMod_rb' : IsRainbowMatching D.cycles C_colors k (workingCols n) (liftWorkingMatching M_od) := hMod_rb
    set M_od_W : Finset (Sym2 (Fin n)) := liftWorkingMatching M_od
    set F : Finset (Fin n) := workingCols n \ matchingVerts M_od_W
    have hMod_W_card : M_od_W.card = s - 1 := by rw [rainbow_card_eq_sum D hMod_rb', hsum_k]
    have hF_card : F.card = n - 4 - 2 * (s - 1) := by
      have hsub : matchingVerts M_od_W ⊆ workingCols n := by
        intro v hv; rcases Finset.mem_biUnion.mp hv with ⟨e, he, hve⟩
        exact hMod_rb'.2.1 e he v (Sym2.mem_toFinset.mp hve)
      rw [Finset.card_sdiff_of_subset hsub, hW_card, matching_card_and_verts hMod_rb'.1, hMod_W_card]
    have hF_ge_fmin : f_min * (n : ℝ) ≤ (F.card : ℝ) := by
      have hcast : (F.card : ℝ) = (n : ℝ) - 4 - 2 * ((s - 1 : ℕ) : ℝ) := by
        rw [hF_card]; rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
      have hs1 : ((s - 1 : ℕ) : ℝ) ≤ (s : ℝ) := by exact_mod_cast (by omega : s - 1 ≤ s)
      linarith
    -- Second Stage-1 call for `M_ev` avoiding `M_od_W`:
    have hforb_od := forb_matching_bounds D hMod_rb' (fun _ _ => by simp [k])
    let st_ev : Stage1Setup n s ((1 : ℝ) / 12) f_min ((1 : ℝ) / 2) C_forb :=
      { H := H', decomp := D, hs := by omega, hn_lo := by omega, hn_hi := hn_hi, hW_pos := by omega,
        C_init := workingColEquivSub n, σ := altPortSign n, C_colors := C_colors, h0_not_mem := h0_not_C,
        k := k, hk_range := fun _ _ => Or.inl rfl,
        hk_at_most_one_two := fun _ _ _ _ h1 => by simp [k] at h1,
        hq_even := hq_even,
        hq_floor := st_od.hq_floor,
        hfree_floor := st_od.hfree_floor,
        F_forb := M_od_W,
        hforb_color := fun j hj => le_trans (hforb_od.1 j hj) (by dsimp only [C_forb]; omega),
        hforb_deg := fun v => le_trans (hforb_od.2 v) (by dsimp only [C_forb]; omega),
        hnonperim := fun j hj => nonperim_cycle_lower_bound (by omega) D (by omega) hH1
          (Finset.mem_erase.mp hj).1 (hforb_od.1 j hj) (by omega),
        M₀ := ∅, hM₀_match := ⟨by simp, by simp⟩,
        hM₀_det := st_od.hM₀_det,
        hM₀_eligible := by simp,
        hM₀_quotas := fun j _ => ⟨∅, by simp, by simp [k]⟩,
        I₂ := ∅,
        hM₀_cases := Or.inl ⟨fun _ _ => rfl, rfl⟩ }
    obtain ⟨M_ev, _, hMev_rb, hMev_avoid, _, hMev_det, _, _, _⟩ :=
      hS1 n s st_ev hs_S1
    have hMev_rb' : IsRainbowMatching D.cycles C_colors k (workingCols n) (liftWorkingMatching M_ev) := hMev_rb
    have hdisj_ev_od : Disjoint M_ev M_od :=
      disjoint_of_liftWorkingMatching_disjoint (Finset.disjoint_left.mpr hMev_avoid)
    -- When `5 ≤ m`, build `M_A` via Lemma 4.1 + Lemma 4.2 + `odd_s_isEvenPathForest`!
    have hMA_exists : 5 ≤ m →
        ∃ M_A : Finset (Sym2 (Fin (n - 4))),
          IsRainbowMatching D.cycles C_colors k (workingCols n) (liftWorkingMatching M_A) ∧
          IsEvenPathForest (liftWorkingMatching M_A) (liftWorkingMatching M_od) := by
      intro _
      obtain ⟨pairs, hp_ne, hp_disj, hp_eq⟩ := enumerate_matching_pairs hMod_rb'.1 hMod_W_card
      have hp_W : ∀ i, (pairs i).1 ∈ workingCols n ∧ (pairs i).2 ∈ workingCols n := fun i =>
        let he := (hp_eq _).mpr ⟨i, rfl⟩
        ⟨hMod_rb'.2.1 _ he _ (Sym2.mem_mk_left _ _), hMod_rb'.2.1 _ he _ (Sym2.mem_mk_right _ _)⟩
      have hU_disj : ∀ i, (pairs i).1 ∉ F ∧ (pairs i).2 ∉ F := fun i =>
        let he := (hp_eq _).mpr ⟨i, rfl⟩
        ⟨fun h => (Finset.mem_sdiff.mp h).2 (Finset.mem_biUnion.mpr ⟨_, he, Sym2.mem_toFinset.mpr (Sym2.mem_mk_left _ _)⟩),
         fun h => (Finset.mem_sdiff.mp h).2 (Finset.mem_biUnion.mpr ⟨_, he, Sym2.mem_toFinset.mpr (Sym2.mem_mk_right _ _)⟩)⟩
      have huncov : (Finset.univ \ (F ∪ Finset.univ.biUnion fun i => {(pairs i).1, (pairs i).2})).card ≤ 10 := by
        have hsub : Finset.univ \ (F ∪ Finset.univ.biUnion fun i => {(pairs i).1, (pairs i).2}) ⊆
            (Finset.univ.filter fun v : Fin n => v.1 < 4) := by
          intro x hx
          have hnx := (Finset.mem_sdiff.mp hx).2
          simp only [Finset.mem_union, not_or] at hnx
          by_contra hx4
          have hxW : x ∈ workingCols n := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hx4; exact hx4⟩
          have hxV : x ∈ matchingVerts M_od_W := by
            by_contra h; exact hnx.1 (Finset.mem_sdiff.mpr ⟨hxW, h⟩)
          rcases Finset.mem_biUnion.mp hxV with ⟨e, heM, hxe⟩
          rcases (hp_eq e).mp heM with ⟨i, rfl⟩
          exact hnx.2 (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, by
            rcases Sym2.mem_iff.mp (Sym2.mem_toFinset.mp hxe) with rfl | rfl <;> simp⟩)
        have h4 : (Finset.univ.filter fun v : Fin n => v.1 < 4).card ≤ 4 := by
          have hsub4 : (Finset.univ.filter fun v : Fin n => v.1 < 4) ⊆
              (Finset.univ : Finset (Fin 4)).image (fun i => ⟨i.1, by omega⟩) := by
            intro v hv; exact Finset.mem_image.mpr ⟨⟨v.1, (Finset.mem_filter.mp hv).2⟩, Finset.mem_univ _, Fin.ext rfl⟩
          exact le_trans (Finset.card_le_card hsub4) (le_trans Finset.card_image_le (by simp))
        exact le_trans (Finset.card_le_card hsub) (by omega)
      have hcol_le2 : ∀ j ∈ C_colors,
          (Finset.univ.filter fun i : Fin (s - 1) => (D.cycles j).Adj (pairs i).1 (pairs i).2).card ≤ 2 := by
        intro j hj
        refine le_trans (Finset.card_le_one.mpr fun a ha b hb => ?_) (by omega)
        rcases hMod_rb'.2.2.2 j hj with ⟨Sj, hSj, hSjc⟩
        have h1 : s((pairs a).1, (pairs a).2) ∈ Sj :=
          (hSj _).mpr ⟨(hp_eq _).mpr ⟨a, rfl⟩, (Finset.mem_filter.mp ha).2⟩
        have h2 : s((pairs b).1, (pairs b).2) ∈ Sj :=
          (hSj _).mpr ⟨(hp_eq _).mpr ⟨b, rfl⟩, (Finset.mem_filter.mp hb).2⟩
        have heq := Finset.card_le_one_iff.mp (by rw [hSjc] : Sj.card ≤ 1) h1 h2
        by_contra hab
        have hd := hp_disj a b hab
        rcases Sym2.eq_iff.mp heq with ⟨h, _⟩ | ⟨h, _⟩
        · exact hd.1 h
        · exact hd.2.1 h
      have hpf_res := hpf n s (s - 1) H' D pairs C_colors F F ∅
        hs_pf rfl hC_card (by omega) hn_hi hF_ge_fmin (by simp)
        hp_ne hp_disj hU_disj (by simp [symmDiffCard]) huncov hcol_le2
        (fun z => by have hz := hMod_deg z; rw [hC_card] at hz; exact hz)
        hMod_edge hMod_rect
      rcases hpf_res with ⟨hDstar_lo, hprob_ge⟩
      obtain ⟨σ_split, Hstar, hH_edges, hH_degA, hH_degC, hH_degB, hH_codeg, hH_good⟩ :=
        exists_of_prob_pos _ (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 - 1 / 2) hprob_ge)
      let eC : Fin (s - 1) ≃ {c // c ∈ C_colors} :=
        { toFun := fun i => ⟨⟨i.1 + 1, by omega⟩, Finset.mem_erase.mpr ⟨by intro h; have := congrArg Fin.val h; simp at this, Finset.mem_univ _⟩⟩
          invFun := fun c => ⟨c.1.1 - 1, by
            have hne : c.1.1 ≠ 0 := fun h => (Finset.mem_erase.mp c.2).1 (Fin.ext h)
            omega⟩
          left_inv := fun i => by ext; simp
          right_inv := fun c => by
            ext; simp only; have hne : c.1.1 ≠ 0 := fun h => (Finset.mem_erase.mp c.2).1 (Fin.ext h); omega }
      let Hstar' := reindexTripartite eC Hstar
      have hre := reindexTripartite_props eC Hstar
      set D_star : ℕ := Nat.floor ((1 + ((F.card : ℝ) / (n : ℝ)) / 2) * ((s - 1 : ℕ) : ℝ))
      have hf_ge : f_min ≤ (F.card : ℝ) / (n : ℝ) :=
        (le_div_iff₀ (by exact_mod_cast (by omega : 0 < n) : (0 : ℝ) < (n : ℝ))).mpr hF_ge_fmin
      have hf_le1 : (F.card : ℝ) / (n : ℝ) ≤ 1 :=
        (div_le_one (by exact_mod_cast (by omega : 0 < n) : (0 : ℝ) < (n : ℝ))).mpr (by exact_mod_cast (by omega : F.card ≤ n))
      have hD_le2k : D_star ≤ 2 * (s - 1) := by
        apply Nat.floor_le_of_le
        have h1 : 1 + ((F.card : ℝ) / (n : ℝ)) / 2 ≤ 2 := by linarith
        have h2 := mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg (s - 1))
        push_cast; linarith
      have hB_inj : Function.Injective (splitB pairs σ_split) := by
        intro i j h; by_contra hne
        have hd := hp_disj i j hne
        dsimp only [splitB] at h
        cases hi : σ_split i <;> cases hj : σ_split j <;> simp only [hi, hj, ↓reduceIte, Bool.false_eq_true] at h
        · exact hd.1 h
        · exact hd.2.1 h
        · exact hd.2.2.1 h
        · exact hd.2.2.2 h
      obtain ⟨M'_A, hM'_rb, hM'_card, hM'_acyc⟩ :=
        hAbs (s - 1) (splitB pairs σ_split) hB_inj Hstar' D_star (by omega)
          (by have hk_nn : (0 : ℝ) ≤ ((s - 1 : ℕ) : ℝ) := Nat.cast_nonneg _; nlinarith only [hf_ge, hk_nn, hDstar_lo])
          hD_le2k
          (fun t ht => (hH_edges _ ((reindexTripartite_mem eC Hstar t.1 t.2.1 t.2.2).mp ht)).2.1)
          (fun a => (hre.1 a).trans (hH_degA a))
          (fun c => (hre.2.1 c).trans (hH_degC (eC c)))
          (fun b => (hre.2.2.1 b).trans_le (hH_degB b))
          (hre.2.2.2.1 hH_codeg)
          (fun a₀ β => by
            have heq := hre.2.2.2.2 a₀ β
            have hgood := hH_good a₀ (eC β)
            have hge : (f_min / 3) * ((s - 1 : ℕ) : ℝ) ^ 2 ≤
                (((F.card : ℝ) / (n : ℝ)) / 3) * ((s - 1 : ℕ) : ℝ) ^ 2 := by
              nlinarith only [hf_ge, sq_nonneg ((s - 1 : ℕ) : ℝ)]
            dsimp only at hgood ⊢
            refine le_trans (by linarith only [hge]) (le_trans hgood (le_of_eq ?_))
            exact_mod_cast (by convert heq.symm))
      have hM'_Hstar : ∀ t ∈ M'_A, (t.1, eC t.2.1, t.2.2) ∈ Hstar.edges := fun t ht =>
        (reindexTripartite_mem eC Hstar t.1 t.2.1 t.2.2).mp (hM'_rb.1 ht)
      have hM'_dst : ∀ t ∈ M'_A, t.2.2 ∈ F ∨ ∃ j : Fin (s - 1), j ≠ t.1 ∧ t.2.2 = splitB pairs σ_split j := by
        intro t ht
        have he := hH_edges _ (hM'_Hstar t ht)
        rcases Finset.mem_union.mp he.1 with hU | hB
        · exact Or.inl hU
        · rcases Finset.mem_image.mp hB with ⟨j, _, hj⟩
          exact Or.inr ⟨j, fun h => he.2.1 (by rw [← hj, h]), hj.symm⟩
      have hMA_epf := odd_s_isEvenPathForest M_od_W pairs hp_ne hp_disj hp_eq F hU_disj
        σ_split M'_A hM'_card hM'_rb.2 hM'_dst hM'_acyc
      set M_A_W : Finset (Sym2 (Fin n)) := M'_A.image fun t => s(splitA pairs σ_split t.1, t.2.2)
      have hMA_W_inW : ∀ e ∈ M_A_W, ∀ v ∈ e, v ∈ workingCols n := by
        intro e he v hv
        rcases Finset.mem_image.mp he with ⟨t, ht, rfl⟩
        rcases Sym2.mem_iff.mp hv with rfl | rfl
        · dsimp only [splitA]; cases σ_split t.1; exact (hp_W t.1).2; exact (hp_W t.1).1
        · rcases hM'_dst t ht with hF | ⟨j, _, hj⟩
          · exact (Finset.mem_sdiff.mp hF).1
          · rw [hj]; dsimp only [splitB]; cases σ_split j; exact (hp_W j).1; exact (hp_W j).2
      obtain ⟨M_A, hMA_lift⟩ := exists_preimage_liftWorkingMatching (by omega) M_A_W hMA_W_inW
      have hMA_rb : IsRainbowMatching D.cycles C_colors k (workingCols n) M_A_W := by
        refine ⟨hMA_epf.2.1, hMA_W_inW, ?_, ?_⟩
        · intro e he
          rcases Finset.mem_image.mp he with ⟨t, ht, rfl⟩
          exact ⟨(eC t.2.1).1, (eC t.2.1).2, (hH_edges _ (hM'_Hstar t ht)).2.2.2⟩
        · intro j hj
          let S_j := M_A_W.filter fun e => e ∈ (D.cycles j).edgeSet
          refine ⟨S_j, fun e => Finset.mem_filter, ?_⟩
          have hinjC : Set.InjOn (fun t : Fin (s - 1) × Fin (s - 1) × Fin n => t.2.1) (M'_A : Set _) :=
            fun t₁ h1 t₂ h2 heq => by by_contra hne; exact (hM'_rb.2 t₁ (Finset.mem_coe.mp h1) t₂ (Finset.mem_coe.mp h2) hne).2.1 heq
          have hunivC : M'_A.image (fun t => t.2.1) = Finset.univ :=
            Finset.eq_univ_of_card _ (by rw [Finset.card_image_of_injOn hinjC, hM'_card, Fintype.card_fin])
          rcases Finset.mem_image.mp (hunivC ▸ Finset.mem_univ (eC.symm ⟨j, hj⟩)) with ⟨t_j, htj_M, htj_c⟩
          have htj_col : (eC t_j.2.1).1 = j := by rw [htj_c, Equiv.apply_symm_apply]
          have htj_edge : s(splitA pairs σ_split t_j.1, t_j.2.2) ∈ (D.cycles j).edgeSet := by
            rw [← htj_col]; exact (hH_edges _ (hM'_Hstar t_j htj_M)).2.2.2
          have hEq : S_j = {s(splitA pairs σ_split t_j.1, t_j.2.2)} := by
            ext e; simp only [S_j, Finset.mem_filter, M_A_W, Finset.mem_image, Finset.mem_singleton]
            constructor
            · rintro ⟨⟨t, ht, rfl⟩, heJ⟩
              have heq_col : (eC t.2.1).1 = j := by
                by_contra hne
                exact (D.pairwiseDisjoint hne).le_bot
                  (show (D.cycles (eC t.2.1).1 ⊓ D.cycles j).Adj _ _ from ⟨(hH_edges _ (hM'_Hstar t ht)).2.2.2, heJ⟩)
              have htc : t.2.1 = t_j.2.1 := by
                apply eC.injective; apply Subtype.ext; rw [htj_col]; exact heq_col
              rw [hinjC ht htj_M htc]
            · rintro rfl; exact ⟨⟨t_j, htj_M, rfl⟩, htj_edge⟩
          rw [hEq, Finset.card_singleton]
      exact ⟨M_A, hMA_lift.symm ▸ hMA_rb, hMA_lift.symm ▸ hMA_epf⟩
    by_cases hm5 : 5 ≤ m
    · rcases hMA_exists hm5 with ⟨M_A, hMA1, hMA2⟩
      exact thm_2_3_slab_lift_proved m n s hm_odd hm3 (by omega) H' D hH1 k
        (Or.inl rfl) (fun _ _ => rfl) C_colors rfl hq_even (by rw [hsum_k]; omega)
        M_od M_ev M_A hMod_rb' hMev_rb' hMod_det hMev_det hdisj_ev_od
        (fun h => by simp [k] at h) (fun _ => ⟨hMA1, hMA2, fun h => by simp [k] at h⟩)
    · exact thm_2_3_slab_lift_proved m n s hm_odd hm3 (by omega) H' D hH1 k
        (Or.inl rfl) (fun _ _ => rfl) C_colors rfl hq_even (by rw [hsum_k]; omega)
        M_od M_ev ∅ hMod_rb' hMev_rb' hMod_det hMev_det hdisj_ev_od
        (fun h => by simp [k] at h) (fun h => absurd h hm5)

end CycleFactorFixedSlack

section FinalTheorems

/-- **Theorem 1.2 (`thm:B`):** Fixed-slack resolution directly from supplied decompositions. -/
theorem thm_1_2_fixed_slack_proved
    (hStong : Stong1991Hypothesis)
    (hTal : Talagrand1995Hypothesis) :
    ∀ η : ℝ, 0 < η →
      ∃ s₁ : ℕ, ∀ (s r : ℕ) {V W : Type} [Fintype V] [Fintype W]
        (G : SimpleGraph V) (H : SimpleGraph W),
        s₁ ≤ s → 1 ≤ r → 3 ≤ Fintype.card V →
        (2 + η) * (s : ℝ) ≤ (Fintype.card W : ℝ) →
        IsHamiltonDecomposable G r →
        IsHamiltonDecomposable H s →
        IsHamiltonDecomposable (G □ H) (r + s) :=
  all_rank_of_cycle_factor hStong (cycle_factor_fixed_slack hStong hTal)

/-- **Corollary 1.3 (`cor:C`):** All simple bipartite graphs at large rank. -/
theorem cor_1_3_bipartite_large_rank_proved
    (hStong : Stong1991Hypothesis)
    (hTal : Talagrand1995Hypothesis) :
    ∃ s₂ : ℕ, ∀ (s r : ℕ) {V W : Type} [Fintype V] [Fintype W]
      (G : SimpleGraph V) (H : SimpleGraph W),
      s₂ ≤ s → 1 ≤ r → 3 ≤ Fintype.card V →
      IsHamiltonDecomposable G r →
      IsHamiltonDecomposable H s →
      H.IsBipartite →
      IsHamiltonDecomposable (G □ H) (r + s) :=
  cor_1_3_of_fixed_slack (thm_1_2_fixed_slack_proved hStong hTal)

/-- **Theorem 1.1 (`thm:A`):** Uniform asymptotic resolution of Bermond's (1978) conjecture. -/
theorem thm_1_1_bermond_large_rank_proved
    (hStong : Stong1991Hypothesis)
    (hKOT : KOT2010Thm16Hypothesis)
    (hKS : KS2022Hypothesis)
    (hTal : Talagrand1995Hypothesis) :
    ∃ s₀ : ℕ, ∀ (s r : ℕ) {V W : Type} [Fintype V] [Fintype W]
      (G : SimpleGraph V) (H : SimpleGraph W),
      s₀ ≤ s → 1 ≤ r → 3 ≤ Fintype.card V → 2 * s + 1 ≤ Fintype.card W →
      IsHamiltonDecomposable G r →
      IsHamiltonDecomposable H s →
      IsHamiltonDecomposable (G □ H) (r + s) :=
  thm_1_1_of_fixed_slack hStong hKOT hKS (thm_1_2_fixed_slack_proved hStong hTal)

end FinalTheorems

end Bermond
