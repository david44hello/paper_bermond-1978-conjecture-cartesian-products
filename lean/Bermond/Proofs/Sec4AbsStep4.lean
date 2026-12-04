-- Copyright (C) Dave Goel 2026--now.
-- SPDX-License-Identifier: Apache-2.0
module

public import Bermond.Defs.Stage1
public import Mathlib.Tactic.Linarith

/-!
# Section 4: Lemma 4.2 Step 4 (Pure Depth-1 Deterministic Acyclic Absorption)

Self-contained deterministic induction (`acyclic_absorption_step4`):
given an acyclic rainbow matching `M₁ ⊆ Hstar` of size `k - q_rem` using only `B₁`,
with rich absorbing families `≥ 14 * q_rem + C_close + 5` per `(a₀, β)` whose fixed
witnesses lie in `B₀` (`Disjoint B₀ B₁`) and at most `C_close` initial cycle-closing
vertices per color `β`, absorbs all `q_rem` remaining slots one at a time while
preserving acyclicity of `M ∪ M'_od`, producing a full size-`k` acyclic rainbow
matching `M'_A`.
-/

@[expose] public section

namespace Bermond

section Step4AcyclicAbsorption

/-- `y : B` is the path-start of vertex `v` in `directedUnionGraph mate M`:
`Sum.inr y` has no incoming arc in `directedUnionGraph mate M` and reaches `v`. -/
def IsPathStart {k : ℕ} {B : Type*} [DecidableEq B]
    (mate : Fin k → B) (M : Finset (Fin k × Fin k × B)) (v : Fin k ⊕ B) (y : B) : Prop :=
  (∀ u, ¬ (Tripartite3Graph.directedUnionGraph mate M).Adj u (Sum.inr y)) ∧
  Relation.ReflTransGen (Tripartite3Graph.directedUnionGraph mate M).Adj (Sum.inr y) v

/-- In an acyclic rainbow matching `M`, every vertex `v : Fin k ⊕ B` has a unique
path-start `y : B`. -/
private lemma exists_unique_pathStart {k : ℕ} {B : Type*} [Fintype B] [DecidableEq B]
    (mate : Fin k → B) {Hstar : Tripartite3Graph (Fin k) (Fin k) B}
    {M : Finset (Fin k × Fin k × B)}
    (hM_rb : Hstar.IsRainbowMatching M)
    (hM_acyc : Tripartite3Graph.IsAcyclicUnion mate M) :
    ∀ v : Fin k ⊕ B, ∃! y : B, IsPathStart mate M v y := by
  classical
  let G := Tripartite3Graph.directedUnionGraph mate M
  -- Every vertex has in-degree at most `1`:
  have hin_uniq : ∀ {u₁ u₂ v : Fin k ⊕ B}, G.Adj u₁ v → G.Adj u₂ v → u₁ = u₂ := by
    intro u₁ u₂ v h1 h2
    rcases v with a | b
    · rcases u₁ with _ | b₁
      · cases h1
      rcases u₂ with _ | b₂
      · cases h2
      have hb1 : mate a = b₁ := h1
      have hb2 : mate a = b₂ := h2
      rw [← hb1, ← hb2]
    · rcases u₁ with a₁ | _
      · rcases u₂ with a₂ | _
        · rcases h1 with ⟨c₁, hm1⟩
          rcases h2 with ⟨c₂, hm2⟩
          by_contra hne
          have hne' : (a₁, c₁, b) ≠ (a₂, c₂, b) := fun h => hne (congrArg Sum.inl (Prod.mk.inj h).1)
          exact (hM_rb.2 _ hm1 _ hm2 hne').2.2 rfl
        · cases h2
      · cases h1
  -- Existence by strong induction on ancestor count:
  have hex : ∀ (m : ℕ) (v : Fin k ⊕ B),
      (Finset.univ.filter fun u : Fin k ⊕ B => Relation.TransGen G.Adj u v).card ≤ m →
      ∃ y : B, IsPathStart mate M v y := by
    intro m
    induction m with
    | zero =>
      intro v hcard
      have hno_in : ∀ u, ¬ G.Adj u v := fun u huv => by
        have hpos : 0 < (Finset.univ.filter fun w : Fin k ⊕ B => Relation.TransGen G.Adj w v).card :=
          Finset.card_pos.mpr ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Relation.TransGen.single huv⟩⟩
        omega
      rcases v with a | b
      · exact absurd (show G.Adj (Sum.inr (mate a)) (Sum.inl a) from rfl) (hno_in (Sum.inr (mate a)))
      · exact ⟨b, hno_in, Relation.ReflTransGen.refl⟩
    | succ m ih =>
      intro v hcard
      by_cases hin : ∃ u, G.Adj u v
      · rcases hin with ⟨u, huv⟩
        have hlt : (Finset.univ.filter fun w : Fin k ⊕ B => Relation.TransGen G.Adj w u).card <
            (Finset.univ.filter fun w : Fin k ⊕ B => Relation.TransGen G.Adj w v).card := by
          apply Finset.card_lt_card
          rw [Finset.ssubset_iff_of_subset]
          · exact ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Relation.TransGen.single huv⟩,
              fun h => hM_acyc u (Finset.mem_filter.mp h).2⟩
          · intro w hw
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              Relation.TransGen.tail (Finset.mem_filter.mp hw).2 huv⟩
        rcases ih u (by omega) with ⟨y, hy0, hyr⟩
        exact ⟨y, hy0, Relation.ReflTransGen.tail hyr huv⟩
      · push Not at hin
        rcases v with a | b
        · exact absurd (show G.Adj (Sum.inr (mate a)) (Sum.inl a) from rfl) (hin (Sum.inr (mate a)))
        · exact ⟨b, hin, Relation.ReflTransGen.refl⟩
  -- Uniqueness by induction on `ReflTransGen` using `hin_uniq`:
  have huniq : ∀ {v : Fin k ⊕ B} {y₁ y₂ : B},
      IsPathStart mate M v y₁ → IsPathStart mate M v y₂ → y₁ = y₂ := by
    intro v y₁ y₂ ⟨h10, h1r⟩ ⟨h20, h2r⟩
    -- Prove by induction on `h1r` that any `u` with `∀ w, ¬ G.Adj w u` reaching `v` equals `Sum.inr y₁`:
    have hgen : ∀ {x v : Fin k ⊕ B}, Relation.ReflTransGen G.Adj x v →
        (∀ w, ¬ G.Adj w x) → ∀ {z : Fin k ⊕ B}, Relation.ReflTransGen G.Adj z v →
        (∀ w, ¬ G.Adj w z) → x = z := by
      intro x v hxv hx0 z hzv hz0
      induction hxv with
      | refl =>
        cases hzv with
        | refl => rfl
        | tail _ hlast => exact absurd hlast (hx0 _)
      | @tail b c hxb hbc ih =>
        cases hzv with
        | refl => exact absurd hbc (hz0 _)
        | @tail b' _ hzb' hb'c =>
          have hbb' : b = b' := hin_uniq hbc hb'c
          subst hbb'
          exact ih hzb'
    exact Sum.inr.inj (hgen h1r h10 h2r h20)
  intro v
  rcases hex (Fintype.card (Fin k ⊕ B)) v (by
    have := Finset.card_le_univ (Finset.univ.filter fun u : Fin k ⊕ B => Relation.TransGen G.Adj u v)
    simpa using this) with ⟨y, hy⟩
  exact ⟨y, hy, fun y' hy' => huniq hy' hy⟩

/-- The unique path-start in `B` of vertex `Sum.inl a` in an acyclic rainbow matching `M`. -/
noncomputable def pathStartA {k : ℕ} {B : Type*} [Fintype B] [DecidableEq B]
    (mate : Fin k → B) (M : Finset (Fin k × Fin k × B)) (a : Fin k) : B := by
  classical
  exact if h : ∃ y : B, IsPathStart mate M (Sum.inl a) y then Classical.choose h else mate a

lemma pathStartA_spec {k : ℕ} {B : Type*} [Fintype B] [DecidableEq B]
    (mate : Fin k → B) {Hstar : Tripartite3Graph (Fin k) (Fin k) B}
    {M : Finset (Fin k × Fin k × B)}
    (hM_rb : Hstar.IsRainbowMatching M)
    (hM_acyc : Tripartite3Graph.IsAcyclicUnion mate M) (a : Fin k) :
    IsPathStart mate M (Sum.inl a) (pathStartA mate M a) := by
  classical
  have hex : ∃ y : B, IsPathStart mate M (Sum.inl a) y :=
    let ⟨y, hy, _⟩ := exists_unique_pathStart mate hM_rb hM_acyc (Sum.inl a); ⟨y, hy⟩
  unfold pathStartA
  simp only [hex, ↓reduceDIte]
  exact Classical.choose_spec hex

private lemma pathStartA_eq_of_isPathStart {k : ℕ} {B : Type*} [Fintype B] [DecidableEq B]
    (mate : Fin k → B) {Hstar : Tripartite3Graph (Fin k) (Fin k) B}
    {M : Finset (Fin k × Fin k × B)}
    (hM_rb : Hstar.IsRainbowMatching M)
    (hM_acyc : Tripartite3Graph.IsAcyclicUnion mate M) {a : Fin k} {y : B}
    (hy : IsPathStart mate M (Sum.inl a) y) :
    pathStartA mate M a = y := by
  rcases exists_unique_pathStart mate hM_rb hM_acyc (Sum.inl a) with ⟨y₀, _, huniq⟩
  exact (huniq _ (pathStartA_spec mate hM_rb hM_acyc a)).trans (huniq y hy).symm

/-- **Core one-step augmentation lemma:** replacing `(a_γ, γ, b_γ) ∈ M` with
`(a₀, γ, y₁)` and `(a_γ, β, y₂)` preserves acyclicity AND ensures any new `B₀`-valued
`pathStartA` equals `pathStartA mate M a₀` or `pathStartA mate M a_γ`. -/
private lemma augment_step_acyclic_and_starts {k : ℕ} {B : Type*} [Fintype B] [DecidableEq B]
    (mate : Fin k → B) {Hstar : Tripartite3Graph (Fin k) (Fin k) B}
    {M : Finset (Fin k × Fin k × B)}
    (hM_rb : Hstar.IsRainbowMatching M)
    (hM_acyc : Tripartite3Graph.IsAcyclicUnion mate M)
    (B₀ : Finset B)
    {a₀ β a_γ γ : Fin k} {b_γ y₁ y₂ : B}
    (ht_mem : (a_γ, γ, b_γ) ∈ M)
    (hbγ_not_B0 : b_γ ∉ B₀)
    (ha₀_free : ∀ t ∈ M, t.1 ≠ a₀)
    (hβ_free : ∀ t ∈ M, t.2.1 ≠ β)
    (hy₁_free : ∀ t ∈ M, t.2.2 ≠ y₁)
    (hy₂_free : ∀ t ∈ M, t.2.2 ≠ y₂)
    (hy12_ne : y₁ ≠ y₂)
    (he₁_H : (a₀, γ, y₁) ∈ Hstar.edges)
    (he₂_H : (a_γ, β, y₂) ∈ Hstar.edges)
    (hy₁_ns : y₁ ≠ pathStartA mate M a₀)
    (hy₂_ns0 : y₂ ≠ pathStartA mate M a₀)
    (hy₂_nsg : y₂ ≠ pathStartA mate M a_γ) :
    let M' : Finset (Fin k × Fin k × B) :=
      insert (a₀, γ, y₁) (insert (a_γ, β, y₂) (M.erase (a_γ, γ, b_γ)))
    Hstar.IsRainbowMatching M' ∧
    M'.card = M.card + 1 ∧
    Tripartite3Graph.IsAcyclicUnion mate M' ∧
    (∀ a : Fin k, pathStartA mate M' a ∈ B₀ →
      pathStartA mate M' a = pathStartA mate M a ∨
      pathStartA mate M' a = pathStartA mate M a₀ ∨
      pathStartA mate M' a = pathStartA mate M a_γ) := by
  classical
  intro M'
  have ha0_ne_ag : a₀ ≠ a_γ := fun h => ha₀_free (a_γ, γ, b_γ) ht_mem h.symm
  have hβ_ne_γ : β ≠ γ := fun h => hβ_free (a_γ, γ, b_γ) ht_mem h.symm
  have hy1_ne_bg : y₁ ≠ b_γ := fun h => hy₁_free (a_γ, γ, b_γ) ht_mem h.symm
  have hy2_ne_bg : y₂ ≠ b_γ := fun h => hy₂_free (a_γ, γ, b_γ) ht_mem h.symm
  -- (1) `M'` is a rainbow matching of size `M.card + 1`:
  have hM'_rb : Hstar.IsRainbowMatching M' := by
    refine ⟨?_, ?_⟩
    · intro t ht
      simp only [M', Finset.mem_insert, Finset.mem_erase] at ht
      rcases ht with rfl | rfl | ⟨_, hm⟩
      · exact he₁_H
      · exact he₂_H
      · exact hM_rb.1 hm
    · intro t₁ h1 t₂ h2 hne
      simp only [M', Finset.mem_insert, Finset.mem_erase] at h1 h2
      rcases h1 with rfl | rfl | ⟨hne1, hm1⟩ <;> rcases h2 with rfl | rfl | ⟨hne2, hm2⟩
      · exact absurd rfl hne
      · exact ⟨ha0_ne_ag, hβ_ne_γ.symm, hy12_ne⟩
      · refine ⟨(ha₀_free t₂ hm2).symm, ?_, (hy₁_free t₂ hm2).symm⟩
        intro hγ; exact hne2 (by
          by_contra hneq; exact (hM_rb.2 _ hm2 _ ht_mem hneq).2.1 hγ.symm)
      · exact ⟨ha0_ne_ag.symm, hβ_ne_γ, hy12_ne.symm⟩
      · exact absurd rfl hne
      · refine ⟨?_, (hβ_free t₂ hm2).symm, (hy₂_free t₂ hm2).symm⟩
        intro ha; exact hne2 (by
          by_contra hneq; exact (hM_rb.2 _ hm2 _ ht_mem hneq).1 ha.symm)
      · refine ⟨ha₀_free t₁ hm1, ?_, hy₁_free t₁ hm1⟩
        intro hγ; exact hne1 (by
          by_contra hneq; exact (hM_rb.2 _ hm1 _ ht_mem hneq).2.1 hγ)
      · refine ⟨?_, hβ_free t₁ hm1, hy₂_free t₁ hm1⟩
        intro ha; exact hne1 (by
          by_contra hneq; exact (hM_rb.2 _ hm1 _ ht_mem hneq).1 ha)
      · exact hM_rb.2 t₁ hm1 t₂ hm2 hne
  have hM'_card : M'.card = M.card + 1 := by
    have hnot2 : (a_γ, β, y₂) ∉ M.erase (a_γ, γ, b_γ) := fun h =>
      hβ_free _ (Finset.mem_erase.mp h).2 rfl
    have hnot1 : (a₀, γ, y₁) ∉ insert (a_γ, β, y₂) (M.erase (a_γ, γ, b_γ)) := by
      simp only [Finset.mem_insert, Finset.mem_erase, Prod.mk.injEq, not_or]
      exact ⟨fun h => ha0_ne_ag h.1, fun h => ha₀_free _ h.2 rfl⟩
    dsimp only [M']
    rw [Finset.card_insert_of_notMem hnot1, Finset.card_insert_of_notMem hnot2,
      Finset.card_erase_of_mem ht_mem]
    have hpos : 1 ≤ M.card := Finset.card_pos.mpr ⟨_, ht_mem⟩
    omega
  -- Compare `G_old := directedUnionGraph mate (M.erase t_γ)` and `G_new := directedUnionGraph mate M'`:
  let G_M := Tripartite3Graph.directedUnionGraph mate M
  let G_old := Tripartite3Graph.directedUnionGraph mate (M.erase (a_γ, γ, b_γ))
  let G_new := Tripartite3Graph.directedUnionGraph mate M'
  have hGold_sub_GM : ∀ u v, G_old.Adj u v → G_M.Adj u v := by
    intro u v huv
    rcases u with a | b <;> rcases v with a' | b'
    · cases huv
    · rcases huv with ⟨c, hc⟩; exact ⟨c, (Finset.mem_erase.mp hc).2⟩
    · exact huv
    · cases huv
  have hGold_reach_GM : ∀ {u v}, Relation.ReflTransGen G_old.Adj u v → Relation.ReflTransGen G_M.Adj u v :=
    fun h => Relation.ReflTransGen.mono hGold_sub_GM _ _ h
  have hGnew_cases : ∀ {u v}, G_new.Adj u v →
      G_old.Adj u v ∨ (u = Sum.inl a₀ ∧ v = Sum.inr y₁) ∨ (u = Sum.inl a_γ ∧ v = Sum.inr y₂) := by
    intro u v huv
    rcases u with a | b <;> rcases v with a' | b'
    · cases huv
    · rcases huv with ⟨c, hc⟩
      simp only [M', Finset.mem_insert] at hc
      rcases hc with heq | heq | hold
      · rcases Prod.mk.inj heq with ⟨rfl, hcb⟩
        rcases Prod.mk.inj hcb with ⟨rfl, rfl⟩
        exact Or.inr (Or.inl ⟨rfl, rfl⟩)
      · rcases Prod.mk.inj heq with ⟨rfl, hcb⟩
        rcases Prod.mk.inj hcb with ⟨rfl, rfl⟩
        exact Or.inr (Or.inr ⟨rfl, rfl⟩)
      · exact Or.inl ⟨c, hold⟩
    · exact Or.inl huv
    · cases huv
  -- Neither `Sum.inr y₁` nor `Sum.inr y₂` has an incoming arc in `G_M`:
  have hy1_no_in : ∀ u, ¬ G_M.Adj u (Sum.inr y₁) := by
    intro u huv; rcases u with a | _
    · rcases huv with ⟨c, hc⟩; exact hy₁_free _ hc rfl
    · cases huv
  have hy2_no_in : ∀ u, ¬ G_M.Adj u (Sum.inr y₂) := by
    intro u huv; rcases u with a | _
    · rcases huv with ⟨c, hc⟩; exact hy₂_free _ hc rfl
    · cases huv
  -- Hence `G_old` has NO paths `y₁ ⇝ a₀`, `y₂ ⇝ a₀`, `y₂ ⇝ a_γ`:
  have hno_y1_a0 : ¬ Relation.ReflTransGen G_old.Adj (Sum.inr y₁) (Sum.inl a₀) := fun h =>
    hy₁_ns (pathStartA_eq_of_isPathStart mate hM_rb hM_acyc ⟨hy1_no_in, hGold_reach_GM h⟩).symm
  have hno_y2_a0 : ¬ Relation.ReflTransGen G_old.Adj (Sum.inr y₂) (Sum.inl a₀) := fun h =>
    hy₂_ns0 (pathStartA_eq_of_isPathStart mate hM_rb hM_acyc ⟨hy2_no_in, hGold_reach_GM h⟩).symm
  have hno_y2_ag : ¬ Relation.ReflTransGen G_old.Adj (Sum.inr y₂) (Sum.inl a_γ) := fun h =>
    hy₂_nsg (pathStartA_eq_of_isPathStart mate hM_rb hM_acyc ⟨hy2_no_in, hGold_reach_GM h⟩).symm
  -- Helper: any `G_new`-reachability `x ⇝ y` either stays in `G_old`, or decomposes at its FIRST new arc:
  have hdecomp_first : ∀ {x y : Fin k ⊕ B}, Relation.ReflTransGen G_new.Adj x y →
      Relation.ReflTransGen G_old.Adj x y ∨
      (Relation.ReflTransGen G_old.Adj x (Sum.inl a₀) ∧ Relation.ReflTransGen G_new.Adj (Sum.inr y₁) y) ∨
      (Relation.ReflTransGen G_old.Adj x (Sum.inl a_γ) ∧ Relation.ReflTransGen G_new.Adj (Sum.inr y₂) y) := by
    intro x y hxy
    induction hxy using Relation.ReflTransGen.head_induction_on with
    | refl => exact Or.inl Relation.ReflTransGen.refl
    | @head u w huw hwy ih =>
      rcases hGnew_cases huw with hold | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rcases ih with h1 | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl (Relation.ReflTransGen.head hold h1)
        · exact Or.inr (Or.inl ⟨Relation.ReflTransGen.head hold h1, h2⟩)
        · exact Or.inr (Or.inr ⟨Relation.ReflTransGen.head hold h1, h2⟩)
      · exact Or.inr (Or.inl ⟨Relation.ReflTransGen.refl, hwy⟩)
      · exact Or.inr (Or.inr ⟨Relation.ReflTransGen.refl, hwy⟩)
  -- Immediately from `hdecomp_first`: `Sum.inr y₂` NEVER reaches `Sum.inl a₀` or `Sum.inl a_γ` in `G_new`!
  have hno_y2_new : ¬ Relation.ReflTransGen G_new.Adj (Sum.inr y₂) (Sum.inl a₀) ∧
      ¬ Relation.ReflTransGen G_new.Adj (Sum.inr y₂) (Sum.inl a_γ) := by
    constructor
    · intro h; rcases hdecomp_first h with h1 | ⟨h1, _⟩ | ⟨h1, _⟩
      · exact hno_y2_a0 h1
      · exact hno_y2_a0 h1
      · exact hno_y2_ag h1
    · intro h; rcases hdecomp_first h with h1 | ⟨h1, _⟩ | ⟨h1, _⟩
      · exact hno_y2_ag h1
      · exact hno_y2_a0 h1
      · exact hno_y2_ag h1
  -- And `Sum.inr y₁` NEVER reaches `Sum.inl a₀` in `G_new`!
  have hno_y1_a0_new : ¬ Relation.ReflTransGen G_new.Adj (Sum.inr y₁) (Sum.inl a₀) := by
    intro h; rcases hdecomp_first h with h1 | ⟨h1, _⟩ | ⟨_, h2⟩
    · exact hno_y1_a0 h1
    · exact hno_y1_a0 h1
    · exact hno_y2_new.1 h2
  -- (2) Acyclicity of `G_new`:
  have hGold_sub_Gnew : ∀ a b, G_old.Adj a b → G_new.Adj a b := by
    intro a b hab
    rcases a with a | b' <;> rcases b with a' | b''
    · cases hab
    · rcases hab with ⟨c, hc⟩; exact ⟨c, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hc)⟩
    · exact hab
    · cases hab
  have hM'_acyc : Tripartite3Graph.IsAcyclicUnion mate M' := by
    intro v hvv
    rcases Relation.TransGen.head'_iff.mp hvv with ⟨w, hvw, hwv⟩
    rcases hGnew_cases hvw with hold | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rcases hdecomp_first hwv with h1 | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact hM_acyc v (Relation.TransGen.head' (hGold_sub_GM _ _ hold) (hGold_reach_GM h1))
      · exact hno_y1_a0_new (Relation.ReflTransGen.trans h2
          (Relation.ReflTransGen.head hvw (Relation.ReflTransGen.mono hGold_sub_Gnew _ _ h1)))
      · exact hno_y2_new.2 (Relation.ReflTransGen.trans h2
          (Relation.ReflTransGen.head hvw (Relation.ReflTransGen.mono hGold_sub_Gnew _ _ h1)))
    · exact hno_y1_a0_new hwv
    · exact hno_y2_new.2 hwv
  -- (3) `pathStartA mate M'` characterization for `B₀`-valued starts:
  have hstarts : ∀ a : Fin k, pathStartA mate M' a ∈ B₀ →
      pathStartA mate M' a = pathStartA mate M a ∨
      pathStartA mate M' a = pathStartA mate M a₀ ∨
      pathStartA mate M' a = pathStartA mate M a_γ := by
    intro a hyB0
    set y := pathStartA mate M' a
    have hy_spec : IsPathStart mate M' (Sum.inl a) y := pathStartA_spec mate hM'_rb hM'_acyc a
    have hy_no_in_M : ∀ u, ¬ G_M.Adj u (Sum.inr y) := by
      intro u huv
      rcases u with a' | _
      · rcases huv with ⟨c', hc'⟩
        by_cases heq : (a', c', y) = (a_γ, γ, b_γ)
        · have hyb : y = b_γ := (Prod.mk.inj (Prod.mk.inj heq).2).2
          exact hbγ_not_B0 (hyb ▸ hyB0)
        · exact hy_spec.1 (Sum.inl a') ⟨c', Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
            (Finset.mem_erase.mpr ⟨heq, hc'⟩))⟩
      · cases huv
    rcases hdecomp_first hy_spec.2 with h1 | ⟨h1, _⟩ | ⟨h1, _⟩
    · left; exact (pathStartA_eq_of_isPathStart mate hM_rb hM_acyc ⟨hy_no_in_M, hGold_reach_GM h1⟩).symm
    · right; left; exact (pathStartA_eq_of_isPathStart mate hM_rb hM_acyc ⟨hy_no_in_M, hGold_reach_GM h1⟩).symm
    · right; right; exact (pathStartA_eq_of_isPathStart mate hM_rb hM_acyc ⟨hy_no_in_M, hGold_reach_GM h1⟩).symm
  exact ⟨hM'_rb, hM'_card, hM'_acyc, hstarts⟩

/-- **Step 4 of Lemma 4.2 (`acyclic_absorption_step4`):**
Pure depth-`1` deterministic acyclic absorption turning any acyclic rainbow matching
`M₁ ⊆ Hstar` of size `k - q_rem` using `B₁` into a full size-`k` acyclic rainbow
matching `M'_A`. -/
theorem acyclic_absorption_step4 {k : ℕ} {B : Type*} [Fintype B] [DecidableEq B]
    (mate : Fin k → B)
    (Hstar : Tripartite3Graph (Fin k) (Fin k) B)
    (hcodeg : Hstar.CodegLe 2)
    (B₀ B₁ : Finset B) (hdisj01 : Disjoint B₀ B₁)
    (wit : Fin k → Fin k → (Fin k × Fin k × B) → B × B)
    (M₁ : Finset (Fin k × Fin k × B)) (q_rem C_close : ℕ)
    (hq_le : q_rem ≤ k)
    (hM1_rb : Hstar.IsRainbowMatching M₁)
    (hM1_acyc : Tripartite3Graph.IsAcyclicUnion mate M₁)
    (hM1_card : M₁.card = k - q_rem)
    (hM1_B1 : ∀ t ∈ M₁, t.2.2 ∈ B₁)
    (hM1_abs : ∀ (a₀ β : Fin k),
      14 * q_rem + C_close + 5 ≤
        (M₁.filter fun t =>
          t.1 ≠ a₀ ∧ t.2.1 ≠ β ∧
          (wit a₀ β t).1 ∈ B₀ ∧ (wit a₀ β t).2 ∈ B₀ ∧
          t.2.2 ≠ (wit a₀ β t).1 ∧ t.2.2 ≠ (wit a₀ β t).2 ∧ (wit a₀ β t).1 ≠ (wit a₀ β t).2 ∧
          (a₀, t.2.1, (wit a₀ β t).1) ∈ Hstar.edges ∧
          (t.1, β, (wit a₀ β t).2) ∈ Hstar.edges).card)
    (hM1_close : ∀ β : Fin k,
      (Finset.univ.filter fun a : Fin k =>
        pathStartA mate M₁ a ∈ B₀ ∧ (a, β, pathStartA mate M₁ a) ∈ Hstar.edges).card ≤ C_close) :
    ∃ M'_A : Finset (Fin k × Fin k × B),
      Hstar.IsRainbowMatching M'_A ∧
      M'_A.card = k ∧
      Tripartite3Graph.IsAcyclicUnion mate M'_A := by
  classical
  -- Induction on `r ≤ q_rem`:
  have hind : ∀ r : ℕ, r ≤ q_rem →
      ∃ M : Finset (Fin k × Fin k × B),
        Hstar.IsRainbowMatching M ∧
        M.card = k - q_rem + r ∧
        Tripartite3Graph.IsAcyclicUnion mate M ∧
        (M₁ \ M).card ≤ r ∧
        ((M.image fun t => t.2.2) ∩ B₀).card ≤ 2 * r ∧
        (∀ β : Fin k,
          (Finset.univ.filter fun a : Fin k =>
            pathStartA mate M a ∈ B₀ ∧ (a, β, pathStartA mate M a) ∈ Hstar.edges).card ≤ C_close + 4 * r) := by
    intro r
    induction r with
    | zero =>
      intro _
      refine ⟨M₁, hM1_rb, by omega, hM1_acyc, by simp, ?_, fun β => by simpa using hM1_close β⟩
      rw [Nat.mul_zero]
      refine Nat.le_zero.mpr ?_
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro b hb
      rcases Finset.mem_inter.mp hb with ⟨hbM, hb0⟩
      rcases Finset.mem_image.mp hbM with ⟨t, ht, rfl⟩
      exact Finset.disjoint_left.mp hdisj01 hb0 (hM1_B1 t ht)
    | succ r ih =>
      intro hr_le
      obtain ⟨M, hM_rb, hM_card, hM_acyc, hdel_le, hcov_le, hclose_le⟩ := ih (by omega)
      -- Pick an unmatched `a₀ : Fin k` and an unused `β : Fin k` (since `M.card < k`):
      have hex_a0 : ∃ a₀ : Fin k, ∀ t ∈ M, t.1 ≠ a₀ := by
        have hlt : (M.image fun t => t.1).card < (Finset.univ : Finset (Fin k)).card := by
          have := Finset.card_image_le (s := M) (f := fun t : Fin k × Fin k × B => t.1)
          rw [Finset.card_univ, Fintype.card_fin]; omega
        obtain ⟨a₀, _, hna⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
        exact ⟨a₀, fun t ht h => hna (Finset.mem_image.mpr ⟨t, ht, h⟩)⟩
      have hex_β : ∃ β : Fin k, ∀ t ∈ M, t.2.1 ≠ β := by
        have hlt : (M.image fun t => t.2.1).card < (Finset.univ : Finset (Fin k)).card := by
          have := Finset.card_image_le (s := M) (f := fun t : Fin k × Fin k × B => t.2.1)
          rw [Finset.card_univ, Fintype.card_fin]; omega
        obtain ⟨β, _, hnβ⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
        exact ⟨β, fun t ht h => hnβ (Finset.mem_image.mpr ⟨t, ht, h⟩)⟩
      rcases hex_a0 with ⟨a₀, ha₀_free⟩
      rcases hex_β with ⟨β, hβ_free⟩
      -- Candidate absorbing edges `Cand ⊆ M₁`:
      let Cand := M₁.filter fun t =>
        t.1 ≠ a₀ ∧ t.2.1 ≠ β ∧
        (wit a₀ β t).1 ∈ B₀ ∧ (wit a₀ β t).2 ∈ B₀ ∧
        t.2.2 ≠ (wit a₀ β t).1 ∧ t.2.2 ≠ (wit a₀ β t).2 ∧ (wit a₀ β t).1 ≠ (wit a₀ β t).2 ∧
        (a₀, t.2.1, (wit a₀ β t).1) ∈ Hstar.edges ∧
        (t.1, β, (wit a₀ β t).2) ∈ Hstar.edges
      let Cov0 : Finset B := (M.image fun t => t.2.2) ∩ B₀
      let Closeβ : Finset (Fin k) := Finset.univ.filter fun a : Fin k =>
        pathStartA mate M a ∈ B₀ ∧ (a, β, pathStartA mate M a) ∈ Hstar.edges
      -- Define the 6 bad subsets of `Cand`:
      let D1 := Cand.filter fun t => t ∉ M
      let D2 := Cand.filter fun t => (wit a₀ β t).1 ∈ Cov0
      let D3 := Cand.filter fun t => (wit a₀ β t).2 ∈ Cov0
      let D4 := Cand.filter fun t => (wit a₀ β t).1 = pathStartA mate M a₀
      let D5 := Cand.filter fun t => (wit a₀ β t).2 = pathStartA mate M a₀
      let D6 := Cand.filter fun t => t.1 ∈ Closeβ
      -- Bound each `D1..D6`:
      have hD1 : D1.card ≤ r := le_trans (Finset.card_le_card fun t ht =>
        Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp ht).1).1, (Finset.mem_filter.mp ht).2⟩) hdel_le
      -- For any fixed `y : B`, at most `2` triples `t ∈ Cand` have `(wit a₀ β t).1 = y`:
      have hw1_le2 : ∀ y : B, (Cand.filter fun t => (wit a₀ β t).1 = y).card ≤ 2 := by
        intro y
        have hle : (Cand.filter fun t => (wit a₀ β t).1 = y).card ≤
            (Hstar.edges.filter fun e => e.1 = a₀ ∧ e.2.2 = y).card := by
          refine Finset.card_le_card_of_injOn (fun t => (a₀, t.2.1, y)) ?_ ?_
          · intro t ht
            rcases Finset.mem_filter.mp ht with ⟨htC, hy⟩
            have hH := (Finset.mem_filter.mp htC).2.2.2.2.2.2.2.2.1
            exact Finset.mem_filter.mpr ⟨hy ▸ hH, rfl, rfl⟩
          · intro t₁ h1 t₂ h2 heq
            have hc : t₁.2.1 = t₂.2.1 := (Prod.mk.inj (Prod.mk.inj heq).2).1
            by_contra hne
            have hm1 := (Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).1
            have hm2 := (Finset.mem_filter.mp (Finset.mem_filter.mp h2).1).1
            exact (hM1_rb.2 t₁ hm1 t₂ hm2 hne).2.1 hc
        exact le_trans hle (hcodeg.2.1 a₀ y)
      -- For any fixed `y : B`, at most `2` triples `t ∈ Cand` have `(wit a₀ β t).2 = y`:
      have hw2_le2 : ∀ y : B, (Cand.filter fun t => (wit a₀ β t).2 = y).card ≤ 2 := by
        intro y
        have hle : (Cand.filter fun t => (wit a₀ β t).2 = y).card ≤
            (Hstar.edges.filter fun e => e.2.1 = β ∧ e.2.2 = y).card := by
          refine Finset.card_le_card_of_injOn (fun t => (t.1, β, y)) ?_ ?_
          · intro t ht
            rcases Finset.mem_filter.mp ht with ⟨htC, hy⟩
            have hH := (Finset.mem_filter.mp htC).2.2.2.2.2.2.2.2.2
            exact Finset.mem_filter.mpr ⟨hy ▸ hH, rfl, rfl⟩
          · intro t₁ h1 t₂ h2 heq
            have ha : t₁.1 = t₂.1 := (Prod.mk.inj heq).1
            by_contra hne
            have hm1 := (Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).1
            have hm2 := (Finset.mem_filter.mp (Finset.mem_filter.mp h2).1).1
            exact (hM1_rb.2 t₁ hm1 t₂ hm2 hne).1 ha
        exact le_trans hle (hcodeg.2.2 β y)
      have hCov0_le : Cov0.card ≤ 2 * r := hcov_le
      have hD2 : D2.card ≤ 4 * r := by
        have hsub : D2 ⊆ Cov0.biUnion fun y => Cand.filter fun t => (wit a₀ β t).1 = y := by
          intro t ht; rcases Finset.mem_filter.mp ht with ⟨htC, hy⟩
          exact Finset.mem_biUnion.mpr ⟨(wit a₀ β t).1, hy, Finset.mem_filter.mpr ⟨htC, rfl⟩⟩
        calc D2.card ≤ _ := Finset.card_le_card hsub
          _ ≤ ∑ y ∈ Cov0, (Cand.filter fun t => (wit a₀ β t).1 = y).card := Finset.card_biUnion_le
          _ ≤ ∑ _y ∈ Cov0, 2 := Finset.sum_le_sum fun y _ => hw1_le2 y
          _ = 2 * Cov0.card := by simp [mul_comm]
          _ ≤ 4 * r := by omega
      have hD3 : D3.card ≤ 4 * r := by
        have hsub : D3 ⊆ Cov0.biUnion fun y => Cand.filter fun t => (wit a₀ β t).2 = y := by
          intro t ht; rcases Finset.mem_filter.mp ht with ⟨htC, hy⟩
          exact Finset.mem_biUnion.mpr ⟨(wit a₀ β t).2, hy, Finset.mem_filter.mpr ⟨htC, rfl⟩⟩
        calc D3.card ≤ _ := Finset.card_le_card hsub
          _ ≤ ∑ y ∈ Cov0, (Cand.filter fun t => (wit a₀ β t).2 = y).card := Finset.card_biUnion_le
          _ ≤ ∑ _y ∈ Cov0, 2 := Finset.sum_le_sum fun y _ => hw2_le2 y
          _ = 2 * Cov0.card := by simp [mul_comm]
          _ ≤ 4 * r := by omega
      have hD4 : D4.card ≤ 2 := hw1_le2 (pathStartA mate M a₀)
      have hD5 : D5.card ≤ 2 := hw2_le2 (pathStartA mate M a₀)
      have hD6 : D6.card ≤ C_close + 4 * r := by
        have hle : D6.card ≤ Closeβ.card := by
          refine Finset.card_le_card_of_injOn (fun t => t.1) (fun t ht => (Finset.mem_filter.mp ht).2) ?_
          intro t₁ h1 t₂ h2 ha
          by_contra hne
          have hm1 := (Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).1
          have hm2 := (Finset.mem_filter.mp (Finset.mem_filter.mp h2).1).1
          exact (hM1_rb.2 t₁ hm1 t₂ hm2 hne).1 ha
        exact le_trans hle (hclose_le β)
      -- Therefore `Cand \ (D1 ∪ D2 ∪ D3 ∪ D4 ∪ D5 ∪ D6)` is nonempty!
      let Bad := D1 ∪ D2 ∪ D3 ∪ D4 ∪ D5 ∪ D6
      have hBad_le : Bad.card ≤ 13 * r + C_close + 4 := by
        have u1 : Bad.card ≤ (D1 ∪ D2 ∪ D3 ∪ D4 ∪ D5).card + D6.card := Finset.card_union_le _ D6
        have u2 := Finset.card_union_le (D1 ∪ D2 ∪ D3 ∪ D4) D5
        have u3 := Finset.card_union_le (D1 ∪ D2 ∪ D3) D4
        have u4 := Finset.card_union_le (D1 ∪ D2) D3
        have u5 := Finset.card_union_le D1 D2
        omega
      have hCand_lb : 14 * q_rem + C_close + 5 ≤ Cand.card := hM1_abs a₀ β
      have hne : (Cand \ Bad).Nonempty := by
        apply Finset.card_pos.mp
        have := Finset.le_card_sdiff Bad Cand
        omega
      rcases hne with ⟨⟨a_γ, γ, b_γ⟩, ht_clean⟩
      rcases Finset.mem_sdiff.mp ht_clean with ⟨htC, hnb⟩
      rcases Finset.mem_filter.mp htC with ⟨htM1, _, _, hy1B0, hy2B0, _, _, hy12, he1H, he2H⟩
      have hmemM : (a_γ, γ, b_γ) ∈ M := by
        by_contra hnm
        exact hnb (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨htC, hnm⟩))))))
      have hy1_free : ∀ t ∈ M, t.2.2 ≠ (wit a₀ β (a_γ, γ, b_γ)).1 := fun t ht h =>
        hnb (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_filter.mpr ⟨htC, Finset.mem_inter.mpr ⟨Finset.mem_image.mpr ⟨t, ht, h⟩, hy1B0⟩⟩))))))
      have hy2_free : ∀ t ∈ M, t.2.2 ≠ (wit a₀ β (a_γ, γ, b_γ)).2 := fun t ht h =>
        hnb (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_union_right _
            (Finset.mem_filter.mpr ⟨htC, Finset.mem_inter.mpr ⟨Finset.mem_image.mpr ⟨t, ht, h⟩, hy2B0⟩⟩)))))
      have hy1_ns : (wit a₀ β (a_γ, γ, b_γ)).1 ≠ pathStartA mate M a₀ := fun h =>
        hnb (Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨htC, h⟩))))
      have hy2_ns0 : (wit a₀ β (a_γ, γ, b_γ)).2 ≠ pathStartA mate M a₀ := fun h =>
        hnb (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨htC, h⟩)))
      have hy2_nsg : (wit a₀ β (a_γ, γ, b_γ)).2 ≠ pathStartA mate M a_γ := fun h =>
        hnb (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨htC,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, h ▸ hy2B0, h ▸ he2H⟩⟩))
      have hbγ_not_B0 : b_γ ∉ B₀ := fun h => Finset.disjoint_left.mp hdisj01 h (hM1_B1 _ htM1)
      -- Apply `augment_step_acyclic_and_starts`!
      obtain ⟨hM'_rb, hM'_card, hM'_acyc, hM'_starts⟩ :=
        augment_step_acyclic_and_starts mate hM_rb hM_acyc B₀ hmemM hbγ_not_B0 ha₀_free hβ_free
          hy1_free hy2_free hy12 he1H he2H hy1_ns hy2_ns0 hy2_nsg
      let M' := insert (a₀, γ, (wit a₀ β (a_γ, γ, b_γ)).1)
        (insert (a_γ, β, (wit a₀ β (a_γ, γ, b_γ)).2) (M.erase (a_γ, γ, b_γ)))
      have hM'_c : M'.card = M.card + 1 := hM'_card
      refine ⟨M', hM'_rb, by omega, hM'_acyc, ?_, ?_, ?_⟩
      · -- `(M₁ \ M').card ≤ r + 1`:
        have hsub : M₁ \ M' ⊆ insert (a_γ, γ, b_γ) (M₁ \ M) := by
          intro t ht; rcases Finset.mem_sdiff.mp ht with ⟨ht1, hnt'⟩
          by_cases heq : t = (a_γ, γ, b_γ)
          · exact Finset.mem_insert.mpr (Or.inl heq)
          · refine Finset.mem_insert_of_mem (Finset.mem_sdiff.mpr ⟨ht1, fun htm => hnt' ?_⟩)
            exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨heq, htm⟩))
        have := le_trans (Finset.card_le_card hsub) (Finset.card_insert_le _ _)
        omega
      · -- `((M'.image ·.2.2) ∩ B₀).card ≤ 2 * (r + 1)`:
        have hsub : ((M'.image fun t => t.2.2) ∩ B₀) ⊆
            insert (wit a₀ β (a_γ, γ, b_γ)).1 (insert (wit a₀ β (a_γ, γ, b_γ)).2 Cov0) := by
          intro b hb; rcases Finset.mem_inter.mp hb with ⟨hbI, hb0⟩
          rcases Finset.mem_image.mp hbI with ⟨t, ht', rfl⟩
          simp only [M', Finset.mem_insert, Finset.mem_erase] at ht'
          rcases ht' with rfl | rfl | ⟨_, htm⟩
          · exact Finset.mem_insert_self _ _
          · exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
          · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
              (Finset.mem_inter.mpr ⟨Finset.mem_image.mpr ⟨t, htm, rfl⟩, hb0⟩))
        have h1 := le_trans (Finset.card_le_card hsub)
          (le_trans (Finset.card_insert_le _ _) (Nat.add_le_add_right (Finset.card_insert_le _ _) 1))
        omega
      · -- Closing count for every `β'`: increases by at most `4`!
        intro β'
        let New0 := Finset.univ.filter fun a : Fin k => (a, β', pathStartA mate M a₀) ∈ Hstar.edges
        let NewG := Finset.univ.filter fun a : Fin k => (a, β', pathStartA mate M a_γ) ∈ Hstar.edges
        have hNew0 : New0.card ≤ 2 := by
          have hle : New0.card ≤ (Hstar.edges.filter fun e => e.2.1 = β' ∧ e.2.2 = pathStartA mate M a₀).card :=
            Finset.card_le_card_of_injOn (fun a => (a, β', pathStartA mate M a₀))
              (fun a ha => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp ha).2, rfl, rfl⟩)
              (fun _ _ _ _ h => (Prod.mk.inj h).1)
          exact le_trans hle (hcodeg.2.2 β' _)
        have hNewG : NewG.card ≤ 2 := by
          have hle : NewG.card ≤ (Hstar.edges.filter fun e => e.2.1 = β' ∧ e.2.2 = pathStartA mate M a_γ).card :=
            Finset.card_le_card_of_injOn (fun a => (a, β', pathStartA mate M a_γ))
              (fun a ha => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp ha).2, rfl, rfl⟩)
              (fun _ _ _ _ h => (Prod.mk.inj h).1)
          exact le_trans hle (hcodeg.2.2 β' _)
        let OldClose := Finset.univ.filter fun a : Fin k =>
          pathStartA mate M a ∈ B₀ ∧ (a, β', pathStartA mate M a) ∈ Hstar.edges
        have hsub : (Finset.univ.filter fun a : Fin k =>
            pathStartA mate M' a ∈ B₀ ∧ (a, β', pathStartA mate M' a) ∈ Hstar.edges) ⊆
            OldClose ∪ New0 ∪ NewG := by
          intro a ha
          rcases (Finset.mem_filter.mp ha).2 with ⟨hyB0, hyH⟩
          rcases hM'_starts a hyB0 with heq | heq | heq
          · exact Finset.mem_union_left _ (Finset.mem_union_left _
              (Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq ▸ hyB0, heq ▸ hyH⟩))
          · exact Finset.mem_union_left _ (Finset.mem_union_right _
              (Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq ▸ hyH⟩))
          · exact Finset.mem_union_right _
              (Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq ▸ hyH⟩)
        have hu1 := Finset.card_union_le (OldClose ∪ New0) NewG
        have hu2 := Finset.card_union_le OldClose New0
        have hle := Finset.card_le_card hsub
        have hcl : OldClose.card ≤ C_close + 4 * r := hclose_le β'
        omega
  obtain ⟨M'_A, hrb, hcard, hacyc, _, _, _⟩ := hind q_rem le_rfl
  exact ⟨M'_A, hrb, by omega, hacyc⟩

end Step4AcyclicAbsorption

end Bermond
