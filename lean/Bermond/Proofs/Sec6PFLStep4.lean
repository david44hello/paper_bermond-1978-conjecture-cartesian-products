-- Copyright (C) Dave Goel 2026--now.
-- SPDX-License-Identifier: Apache-2.0
module

public import Bermond.Defs.External
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Section 6: Theorem 6.3 Step 4 (Greedy Connector Path Embedding)

Self-contained greedy path-embedding primitives for Step 4 of Theorem 6.3 (`thm:PFL`):
- `eta_rpow_bounds`: elementary `rpow` estimates for `0 < η ≤ 1 / 1000`;
- `pathArcList`: recursive arc list of a directed path `u :: mid ++ [v]`;
- `embed_connector_path`: greedily embeds a length-`L` (`L ≥ 2`) directed path
  from `u` to `v` (`u ≠ v`) through unsaturated vertices of `ksSpoke0 I ω w` using
  unused arcs of `G₁ \ C₀` via KS Lemma 5.5(iii);
- `embed_one_connector_segment`: embeds either a normal `segKind = 2` connector
  segment or the designated `markSlot` (`L ≥ 11`) with `(x_w, y_w)` pre-placed as
  edge `6`.
-/

@[expose] public section

namespace Bermond

section GreedyConnector

private lemma le_of_pow_le_pow_ten {x y : ℝ} (hy : 0 ≤ y)
    (h : x ^ (10 : ℕ) ≤ y ^ (10 : ℕ)) : x ≤ y := by
  by_contra hgt
  push Not at hgt
  have hlt : y ^ (10 : ℕ) < x ^ (10 : ℕ) :=
    pow_lt_pow_left₀ hgt hy (by decide : 10 ≠ 0)
  linarith

/-- Elementary `rpow` estimates for `0 < η ≤ 1 / 1000`:
`η^(1/10) ≤ 51/100`, `η^(9/10) ≤ (1/200) * η^(1/10)`, `η ≤ (51/100) * η^(9/10)`,
and `η = η^(1/10) * η^(9/10)`. -/
lemma eta_rpow_bounds {η : ℝ} (hη_pos : 0 < η) (hη_le : η ≤ (1 : ℝ) / 1000) :
    η ^ ((1 : ℝ) / 10) ≤ (51 : ℝ) / 100 ∧
    η ^ ((9 : ℝ) / 10) ≤ (1 : ℝ) / 200 * η ^ ((1 : ℝ) / 10) ∧
    η ≤ (51 : ℝ) / 100 * η ^ ((9 : ℝ) / 10) ∧
    η = η ^ ((1 : ℝ) / 10) * η ^ ((9 : ℝ) / 10) := by
  have hprod : η = η ^ ((1 : ℝ) / 10) * η ^ ((9 : ℝ) / 10) := by
    rw [← Real.rpow_add hη_pos]
    norm_num
  have h10 : (η ^ ((1 : ℝ) / 10)) ^ (10 : ℕ) = η := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hη_pos)]
    norm_num
  have hη1 : η ^ ((1 : ℝ) / 10) ≤ (51 : ℝ) / 100 := by
    apply le_of_pow_le_pow_ten (by norm_num)
    rw [h10]
    calc η ≤ (1 : ℝ) / 1000 := hη_le
      _ ≤ ((51 : ℝ) / 100) ^ (10 : ℕ) := by norm_num
  have h8 : η ^ ((9 : ℝ) / 10) = (η ^ ((1 : ℝ) / 10)) ^ (8 : ℕ) * η ^ ((1 : ℝ) / 10) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hη_pos), ← Real.rpow_add hη_pos]
    norm_num
  have hpow8 : (η ^ ((1 : ℝ) / 10)) ^ (8 : ℕ) ≤ (1 : ℝ) / 200 := by
    calc (η ^ ((1 : ℝ) / 10)) ^ (8 : ℕ)
        ≤ ((51 : ℝ) / 100) ^ (8 : ℕ) :=
          pow_le_pow_left₀ (Real.rpow_nonneg (le_of_lt hη_pos) _) hη1 8
      _ ≤ (1 : ℝ) / 200 := by norm_num
  have hη9 : η ^ ((9 : ℝ) / 10) ≤ (1 : ℝ) / 200 * η ^ ((1 : ℝ) / 10) := by
    rw [h8]
    exact mul_le_mul_of_nonneg_right hpow8 (Real.rpow_nonneg (le_of_lt hη_pos) _)
  have hη_vs_9 : η ≤ (51 : ℝ) / 100 * η ^ ((9 : ℝ) / 10) := by
    calc η = η ^ ((1 : ℝ) / 10) * η ^ ((9 : ℝ) / 10) := hprod
      _ ≤ (51 : ℝ) / 100 * η ^ ((9 : ℝ) / 10) :=
          mul_le_mul_of_nonneg_right hη1 (Real.rpow_nonneg (le_of_lt hη_pos) _)
  exact ⟨hη1, hη9, hη_vs_9, hprod⟩

/-- Recursive arc list of the directed path `u :: mid ++ [v]`. -/
def pathArcList {V : Type*} : V → List V → V → List (V × V)
  | u, [], v => [(u, v)]
  | u, z :: rest, v => (u, z) :: pathArcList z rest v

lemma pathArcList_length {V : Type*} (u : V) (mid : List V) (v : V) :
    (pathArcList u mid v).length = mid.length + 1 := by
  induction mid generalizing u with
  | nil => rfl
  | cons z rest ih =>
    simp [pathArcList, ih]

lemma pathArcList_append_pair {V : Type*} (u : V) (mid1 : List V) (x y : V)
    (mid2 : List V) (v : V) :
    pathArcList u (mid1 ++ [x, y] ++ mid2) v =
      pathArcList u mid1 x ++ [(x, y)] ++ pathArcList y mid2 v := by
  induction mid1 generalizing u with
  | nil => simp [pathArcList]
  | cons z rest ih =>
    rw [List.cons_append, List.cons_append, pathArcList, pathArcList, ih z]
    simp

lemma pathArcList_mem_fst {V : Type*} {u : V} {mid : List V} {v : V} {e : V × V}
    (he : e ∈ pathArcList u mid v) : e.1 = u ∨ e.1 ∈ mid := by
  induction mid generalizing u with
  | nil => simp [pathArcList] at he; subst he; exact Or.inl rfl
  | cons z rest ih =>
    simp only [pathArcList, List.mem_cons] at he
    rcases he with rfl | hrest
    · exact Or.inl rfl
    · rcases ih hrest with h | h
      · exact Or.inr (List.mem_cons_self .. |> fun hm => h.symm ▸ hm)
      · exact Or.inr (List.mem_cons_of_mem z h)

lemma pathArcList_mem_snd {V : Type*} {u : V} {mid : List V} {v : V} {e : V × V}
    (he : e ∈ pathArcList u mid v) : e.2 ∈ mid ∨ e.2 = v := by
  induction mid generalizing u with
  | nil => simp [pathArcList] at he; subst he; exact Or.inr rfl
  | cons z rest ih =>
    simp only [pathArcList, List.mem_cons] at he
    rcases he with rfl | hrest
    · exact Or.inl (List.mem_cons_self ..)
    · rcases ih hrest with h | h
      · exact Or.inl (List.mem_cons_of_mem z h)
      · exact Or.inr h

lemma pathArcList_fst_unique {V : Type*} {u : V} {mid : List V} {v : V}
    (hnd : mid.Nodup) (hu_not : u ∉ mid) {e₁ e₂ : V × V}
    (h1 : e₁ ∈ pathArcList u mid v) (h2 : e₂ ∈ pathArcList u mid v) (heq : e₁.1 = e₂.1) :
    e₁ = e₂ := by
  induction mid generalizing u with
  | nil =>
    simp only [pathArcList, List.mem_singleton] at h1 h2
    rw [h1, h2]
  | cons z rest ih =>
    simp only [pathArcList, List.mem_cons] at h1 h2
    have hnd' := List.nodup_cons.mp hnd
    have huz : u ≠ z := fun h => hu_not (h ▸ List.mem_cons_self ..)
    have hu_rest : u ∉ rest := fun h => hu_not (List.mem_cons_of_mem z h)
    rcases h1 with rfl | h1' <;> rcases h2 with rfl | h2'
    · rfl
    · exfalso; dsimp only at heq
      rcases pathArcList_mem_fst h2' with h | h
      · exact huz (heq.trans h)
      · exact hu_rest (heq.symm ▸ h)
    · exfalso; dsimp only at heq
      rcases pathArcList_mem_fst h1' with h | h
      · exact huz (heq.symm.trans h)
      · exact hu_rest (heq ▸ h)
    · exact ih hnd'.2 hnd'.1 h1' h2'

lemma pathArcList_snd_unique {V : Type*} {u : V} {mid : List V} {v : V}
    (hnd : mid.Nodup) (hv_not : v ∉ mid) {e₁ e₂ : V × V}
    (h1 : e₁ ∈ pathArcList u mid v) (h2 : e₂ ∈ pathArcList u mid v) (heq : e₁.2 = e₂.2) :
    e₁ = e₂ := by
  induction mid generalizing u with
  | nil =>
    simp only [pathArcList, List.mem_singleton] at h1 h2
    rw [h1, h2]
  | cons z rest ih =>
    simp only [pathArcList, List.mem_cons] at h1 h2
    have hnd' := List.nodup_cons.mp hnd
    have hvz : v ≠ z := fun h => hv_not (h ▸ List.mem_cons_self ..)
    have hv_rest : v ∉ rest := fun h => hv_not (List.mem_cons_of_mem z h)
    rcases h1 with rfl | h1' <;> rcases h2 with rfl | h2'
    · rfl
    · exfalso; dsimp only at heq
      rcases pathArcList_mem_snd h2' with h | h
      · exact hnd'.1 (heq.symm ▸ h)
      · exact hvz (heq.trans h).symm
    · exfalso; dsimp only at heq
      rcases pathArcList_mem_snd h1' with h | h
      · exact hnd'.1 (heq ▸ h)
      · exact hvz (heq.symm.trans h).symm
    · exact ih hnd'.2 hv_rest h1' h2'

/-- Greedily embed a directed path of length `L ≥ 2` from `u` to `v` (`u ≠ v`)
with `L - 1` distinct internal vertices in `Spoke \ ForbVerts` and all `L` arcs
in `G₁` avoiding `UsedArcs`. -/
lemma embed_connector_path {n : ℕ}
    (G₁ : Digraph (Fin n)) (Spoke : Finset (Fin n))
    (M_min maxOut maxIn : ℕ)
    (hconn : ∀ a b : Fin n, a ≠ b →
      letI := Classical.decPred fun z : Fin n => G₁.Adj a z ∧ G₁.Adj z b
      M_min ≤ (Spoke.filter fun z => G₁.Adj a z ∧ G₁.Adj z b).card)
    (UsedArcs : Finset (Fin n × Fin n))
    (ForbVerts : Finset (Fin n))
    (u v : Fin n) (huv : u ≠ v) (huF : u ∈ ForbVerts) (hvF : v ∈ ForbVerts)
    (hOut_u : (UsedArcs.filter fun e => e.1 = u).card ≤ maxOut)
    (hOut_free : ∀ z ∈ Spoke, z ∉ ForbVerts → (UsedArcs.filter fun e => e.1 = z).card ≤ maxOut)
    (hIn_v : (UsedArcs.filter fun e => e.2 = v).card ≤ maxIn)
    (L : ℕ) (hL : 2 ≤ L)
    (hroom : ForbVerts.card + L + maxOut + maxIn < M_min) :
    ∃ mid : List (Fin n),
      mid.length = L - 1 ∧
      mid.Nodup ∧
      (∀ z ∈ mid, z ∈ Spoke ∧ z ∉ ForbVerts) ∧
      (∀ e ∈ pathArcList u mid v, G₁.Adj e.1 e.2 ∧ e ∉ UsedArcs) ∧
      (pathArcList u mid v).Nodup := by
  classical
  have hconn' : ∀ a b : Fin n, a ≠ b →
      M_min ≤ (Spoke.filter fun z => G₁.Adj a z ∧ G₁.Adj z b).card := by
    intro a b hab
    have h := hconn a b hab
    convert h using 2; ext z; simp
  have hgen : ∀ (k : ℕ) (UsedArcs : Finset (Fin n × Fin n)) (ForbVerts : Finset (Fin n))
      (u : Fin n),
      u ≠ v → u ∈ ForbVerts → v ∈ ForbVerts →
      (UsedArcs.filter fun e => e.1 = u).card ≤ maxOut →
      (∀ z ∈ Spoke, z ∉ ForbVerts → (UsedArcs.filter fun e => e.1 = z).card ≤ maxOut) →
      (UsedArcs.filter fun e => e.2 = v).card ≤ maxIn →
      ForbVerts.card + (k + 2) + maxOut + maxIn < M_min →
      ∃ mid : List (Fin n),
        mid.length = k + 1 ∧
        mid.Nodup ∧
        (∀ z ∈ mid, z ∈ Spoke ∧ z ∉ ForbVerts) ∧
        (∀ e ∈ pathArcList u mid v, G₁.Adj e.1 e.2 ∧ e ∉ UsedArcs) ∧
        (pathArcList u mid v).Nodup := by
    intro k
    induction k with
    | zero =>
      intro UsedArcs ForbVerts u huv huF hvF hOu hOf hIv hrm
      let Cand := Spoke.filter fun z => G₁.Adj u z ∧ G₁.Adj z v
      let BadOut := (UsedArcs.filter fun e => e.1 = u).image Prod.snd
      let BadIn := (UsedArcs.filter fun e => e.2 = v).image Prod.fst
      let Excl := ForbVerts ∪ BadOut ∪ BadIn
      have hExcl_lt : Excl.card < Cand.card := by
        have h1 : Excl.card ≤ ForbVerts.card + BadOut.card + BadIn.card :=
          le_trans (Finset.card_union_le _ _) (Nat.add_le_add_right (Finset.card_union_le _ _) _)
        have h2 : BadOut.card ≤ maxOut := le_trans Finset.card_image_le hOu
        have h3 : BadIn.card ≤ maxIn := le_trans Finset.card_image_le hIv
        have h4 : M_min ≤ Cand.card := hconn' u v huv
        omega
      obtain ⟨z, hzC, hzE⟩ := Finset.exists_mem_notMem_of_card_lt_card hExcl_lt
      have hzC' := Finset.mem_filter.mp hzC
      have hzF : z ∉ ForbVerts := fun h => hzE (Finset.mem_union_left _ (Finset.mem_union_left _ h))
      have hzO : (u, z) ∉ UsedArcs := fun h =>
        hzE (Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_image.mpr ⟨(u, z), Finset.mem_filter.mpr ⟨h, rfl⟩, rfl⟩)))
      have hzI : (z, v) ∉ UsedArcs := fun h =>
        hzE (Finset.mem_union_right _
          (Finset.mem_image.mpr ⟨(z, v), Finset.mem_filter.mpr ⟨h, rfl⟩, rfl⟩))
      have hzu : z ≠ u := fun h => hzF (h ▸ huF)
      refine ⟨[z], rfl, List.nodup_singleton z, ?_, ?_, ?_⟩
      · intro w hw; simp only [List.mem_singleton] at hw; subst hw; exact ⟨hzC'.1, hzF⟩
      · intro e he
        simp only [pathArcList, List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl
        · exact ⟨hzC'.2.1, hzO⟩
        · exact ⟨hzC'.2.2, hzI⟩
      · simp only [pathArcList, List.nodup_cons, List.mem_singleton, List.nodup_nil, and_true,
          List.not_mem_nil, not_false_eq_true]
        intro heq; exact hzu (Prod.mk.inj heq).1.symm
    | succ r ih =>
      intro UsedArcs ForbVerts u huv huF hvF hOu hOf hIv hrm
      let Cand := Spoke.filter fun z => G₁.Adj u z ∧ G₁.Adj z v
      let BadOut := (UsedArcs.filter fun e => e.1 = u).image Prod.snd
      let Excl := ForbVerts ∪ BadOut
      have hExcl_lt : Excl.card < Cand.card := by
        have h1 : Excl.card ≤ ForbVerts.card + BadOut.card := Finset.card_union_le _ _
        have h2 : BadOut.card ≤ maxOut := le_trans Finset.card_image_le hOu
        have h4 : M_min ≤ Cand.card := hconn' u v huv
        omega
      obtain ⟨z, hzC, hzE⟩ := Finset.exists_mem_notMem_of_card_lt_card hExcl_lt
      have hzC' := Finset.mem_filter.mp hzC
      have hzF : z ∉ ForbVerts := fun h => hzE (Finset.mem_union_left _ h)
      have hzO : (u, z) ∉ UsedArcs := fun h =>
        hzE (Finset.mem_union_right _
          (Finset.mem_image.mpr ⟨(u, z), Finset.mem_filter.mpr ⟨h, rfl⟩, rfl⟩))
      have hzu : z ≠ u := fun h => hzF (h ▸ huF)
      have hzv : z ≠ v := fun h => hzF (h ▸ hvF)
      let Used' := insert (u, z) UsedArcs
      let Forb' := insert z ForbVerts
      have hOz : (Used'.filter fun e => e.1 = z).card ≤ maxOut := by
        have hfilt : Used'.filter (fun e => e.1 = z) = UsedArcs.filter (fun e => e.1 = z) := by
          ext e; simp only [Used', Finset.mem_filter, Finset.mem_insert]
          constructor
          · rintro ⟨rfl | h, h1⟩
            · exact absurd h1 hzu.symm
            · exact ⟨h, h1⟩
          · rintro ⟨h, h1⟩; exact ⟨Or.inr h, h1⟩
        rw [hfilt]; exact hOf z hzC'.1 hzF
      have hOf' : ∀ w ∈ Spoke, w ∉ Forb' → (Used'.filter fun e => e.1 = w).card ≤ maxOut := by
        intro w hwS hwF'
        have hwF : w ∉ ForbVerts := fun h => hwF' (Finset.mem_insert_of_mem h)
        have hwu : w ≠ u := fun h => hwF (h ▸ huF)
        have hfilt : Used'.filter (fun e => e.1 = w) = UsedArcs.filter (fun e => e.1 = w) := by
          ext e; simp only [Used', Finset.mem_filter, Finset.mem_insert]
          constructor
          · rintro ⟨rfl | h, h1⟩
            · exact absurd h1 hwu.symm
            · exact ⟨h, h1⟩
          · rintro ⟨h, h1⟩; exact ⟨Or.inr h, h1⟩
        rw [hfilt]; exact hOf w hwS hwF
      have hIv' : (Used'.filter fun e => e.2 = v).card ≤ maxIn := by
        have hfilt : Used'.filter (fun e => e.2 = v) = UsedArcs.filter (fun e => e.2 = v) := by
          ext e; simp only [Used', Finset.mem_filter, Finset.mem_insert]
          constructor
          · rintro ⟨rfl | h, h2⟩
            · exact absurd h2 hzv
            · exact ⟨h, h2⟩
          · rintro ⟨h, h2⟩; exact ⟨Or.inr h, h2⟩
        rw [hfilt]; exact hIv
      have hrm' : Forb'.card + (r + 2) + maxOut + maxIn < M_min := by
        rw [Finset.card_insert_of_notMem hzF]; omega
      obtain ⟨tail, htail_len, htail_nd, htail_mem, htail_arcs, htail_arc_nd⟩ :=
        ih Used' Forb' z hzv (Finset.mem_insert_self _ _) (Finset.mem_insert_of_mem hvF)
          hOz hOf' hIv' hrm'
      have hz_not_tail : z ∉ tail := fun h => (htail_mem z h).2 (Finset.mem_insert_self _ _)
      refine ⟨z :: tail, by simp [htail_len], List.nodup_cons.mpr ⟨hz_not_tail, htail_nd⟩, ?_, ?_, ?_⟩
      · intro w hw
        rcases List.mem_cons.mp hw with rfl | hwt
        · exact ⟨hzC'.1, hzF⟩
        · have hm := htail_mem w hwt
          exact ⟨hm.1, fun h => hm.2 (Finset.mem_insert_of_mem h)⟩
      · intro e he
        simp only [pathArcList, List.mem_cons] at he
        rcases he with rfl | het
        · exact ⟨hzC'.2.1, hzO⟩
        · have ha := htail_arcs e het
          exact ⟨ha.1, fun h => ha.2 (Finset.mem_insert_of_mem h)⟩
      · simp only [pathArcList]
        refine List.nodup_cons.mpr ⟨fun hmem => ?_, htail_arc_nd⟩
        exact (htail_arcs (u, z) hmem).2 (Finset.mem_insert_self _ _)
  obtain ⟨mid, hlen, hnd, hmem, harcs, harc_nd⟩ :=
    hgen (L - 2) UsedArcs ForbVerts u huv huF hvF hOut_u hOut_free hIn_v (by omega)
  exact ⟨mid, by omega, hnd, hmem, harcs, harc_nd⟩

/-- Embed a single connector segment `i` of `bp w` (either a normal `segKind = 2`
segment of length `L ≥ 2`, or the designated `markSlot` of length `L ≥ 11` with
edge `5 → 6` pre-placed as `mark = (x_w, y_w)`). -/
lemma embed_one_connector_segment {n : ℕ}
    (G₁ : Digraph (Fin n)) (Spoke : Finset (Fin n))
    (M_min maxOut maxIn : ℕ)
    (hconn : ∀ a b : Fin n, a ≠ b →
      letI := Classical.decPred fun z : Fin n => G₁.Adj a z ∧ G₁.Adj z b
      M_min ≤ (Spoke.filter fun z => G₁.Adj a z ∧ G₁.Adj z b).card)
    (UsedArcs : Finset (Fin n × Fin n))
    (ForbVerts : Finset (Fin n))
    (u v : Fin n) (huv : u ≠ v) (huF : u ∈ ForbVerts) (hvF : v ∈ ForbVerts)
    (hOut_u : (UsedArcs.filter fun e => e.1 = u).card ≤ maxOut)
    (hOut_free : ∀ z ∈ Spoke, z ∉ ForbVerts → (UsedArcs.filter fun e => e.1 = z).card ≤ maxOut)
    (hIn_v : (UsedArcs.filter fun e => e.2 = v).card ≤ maxIn)
    (L : ℕ) (isMark : Bool)
    (hL : if isMark then 11 ≤ L else 2 ≤ L)
    (x_w y_w : Fin n) (hxy : x_w ≠ y_w)
    (hxS : x_w ∈ Spoke) (hyS : y_w ∈ Spoke)
    (hxF : x_w ∈ ForbVerts) (hyF : y_w ∈ ForbVerts)
    (hux : u ≠ x_w) (hvy : v ≠ y_w)
    (hIn_xw : (UsedArcs.filter fun e => e.2 = x_w).card ≤ maxIn)
    (hOut_yw : (UsedArcs.filter fun e => e.1 = y_w).card ≤ maxOut)
    (hroom : ForbVerts.card + L + maxOut + maxIn + 2 < M_min) :
    ∃ mid : List (Fin n),
      mid.length = L - 1 ∧
      mid.Nodup ∧
      (∀ z ∈ mid, z ∈ Spoke ∧ (z ∉ ForbVerts ∨ (isMark = true ∧ (z = x_w ∨ z = y_w)))) ∧
      (∀ e ∈ pathArcList u mid v,
        (isMark = true ∧ e = (x_w, y_w)) ∨ (G₁.Adj e.1 e.2 ∧ e ∉ UsedArcs)) ∧
      (pathArcList u mid v).Nodup ∧
      (isMark = true → (x_w, y_w) ∈ pathArcList u mid v ∧ x_w ∈ mid ∧ y_w ∈ mid) := by
  classical
  cases isMark with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at hL
    obtain ⟨mid, hlen, hnd, hmem, harcs, harc_nd⟩ :=
      embed_connector_path G₁ Spoke M_min maxOut maxIn hconn UsedArcs ForbVerts
        u v huv huF hvF hOut_u hOut_free hIn_v L hL (by omega)
    exact ⟨mid, hlen, hnd, fun z hz => ⟨(hmem z hz).1, Or.inl (hmem z hz).2⟩,
      fun e he => Or.inr (harcs e he), harc_nd, fun h => by cases h⟩
  | true =>
    simp only [↓reduceIte] at hL
    obtain ⟨mid1, hm1_len, hm1_nd, hm1_mem, hm1_arcs, hm1_arc_nd⟩ :=
      embed_connector_path G₁ Spoke M_min maxOut maxIn hconn UsedArcs ForbVerts
        u x_w hux huF hxF hOut_u hOut_free hIn_xw 5 (by omega) (by omega)
    have hu_not_m1 : u ∉ mid1 := fun h => (hm1_mem u h).2 huF
    have hx_not_m1 : x_w ∉ mid1 := fun h => (hm1_mem x_w h).2 hxF
    let Used1 := UsedArcs ∪ (pathArcList u mid1 x_w).toFinset
    let Forb1 := ForbVerts ∪ mid1.toFinset
    have hOut1_yw : (Used1.filter fun e => e.1 = y_w).card ≤ maxOut + 1 := by
      have hsub : (Used1.filter fun e => e.1 = y_w) ⊆
          (UsedArcs.filter fun e => e.1 = y_w) ∪
          ((pathArcList u mid1 x_w).toFinset.filter fun e => e.1 = y_w) := by
        intro e he; rcases Finset.mem_filter.mp he with ⟨hu1, h1⟩
        rcases Finset.mem_union.mp hu1 with h | h
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨h, h1⟩)
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨h, h1⟩)
      have hcard_p : ((pathArcList u mid1 x_w).toFinset.filter fun e => e.1 = y_w).card ≤ 1 := by
        apply Finset.card_le_one.mpr
        intro e₁ he₁ e₂ he₂
        exact pathArcList_fst_unique hm1_nd hu_not_m1
          (List.mem_toFinset.mp (Finset.mem_filter.mp he₁).1)
          (List.mem_toFinset.mp (Finset.mem_filter.mp he₂).1)
          ((Finset.mem_filter.mp he₁).2.trans (Finset.mem_filter.mp he₂).2.symm)
      exact le_trans (Finset.card_le_card hsub) (le_trans (Finset.card_union_le _ _) (Nat.add_le_add hOut_yw hcard_p))
    have hOut1_free : ∀ z ∈ Spoke, z ∉ Forb1 → (Used1.filter fun e => e.1 = z).card ≤ maxOut + 1 := by
      intro z hzS hzF1
      have hzF : z ∉ ForbVerts := fun h => hzF1 (Finset.mem_union_left _ h)
      have hzm : z ∉ mid1 := fun h => hzF1 (Finset.mem_union_right _ (List.mem_toFinset.mpr h))
      have hfilt : Used1.filter (fun e => e.1 = z) = UsedArcs.filter (fun e => e.1 = z) := by
        ext e; simp only [Used1, Finset.mem_filter, Finset.mem_union, List.mem_toFinset]
        constructor
        · rintro ⟨h | hp, he1⟩
          · exact ⟨h, he1⟩
          · exfalso
            rcases pathArcList_mem_fst hp with h | h
            · exact hzF (he1 ▸ h ▸ huF)
            · exact hzm (he1 ▸ h)
        · rintro ⟨h, he1⟩; exact ⟨Or.inl h, he1⟩
      rw [hfilt]; exact le_trans (hOut_free z hzS hzF) (Nat.le_succ _)
    have hIn1_v : (Used1.filter fun e => e.2 = v).card ≤ maxIn + 1 := by
      have hsub : (Used1.filter fun e => e.2 = v) ⊆
          (UsedArcs.filter fun e => e.2 = v) ∪
          ((pathArcList u mid1 x_w).toFinset.filter fun e => e.2 = v) := by
        intro e he; rcases Finset.mem_filter.mp he with ⟨hu1, h2⟩
        rcases Finset.mem_union.mp hu1 with h | h
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨h, h2⟩)
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨h, h2⟩)
      have hcard_p : ((pathArcList u mid1 x_w).toFinset.filter fun e => e.2 = v).card ≤ 1 := by
        apply Finset.card_le_one.mpr
        intro e₁ he₁ e₂ he₂
        exact pathArcList_snd_unique hm1_nd hx_not_m1
          (List.mem_toFinset.mp (Finset.mem_filter.mp he₁).1)
          (List.mem_toFinset.mp (Finset.mem_filter.mp he₂).1)
          ((Finset.mem_filter.mp he₁).2.trans (Finset.mem_filter.mp he₂).2.symm)
      exact le_trans (Finset.card_le_card hsub) (le_trans (Finset.card_union_le _ _) (Nat.add_le_add hIn_v hcard_p))
    have hForb1_le : Forb1.card ≤ ForbVerts.card + 4 := by
      have h1 := Finset.card_union_le ForbVerts mid1.toFinset
      rw [List.toFinset_card_of_nodup hm1_nd, hm1_len] at h1
      omega
    obtain ⟨mid2, hm2_len, hm2_nd, hm2_mem, hm2_arcs, hm2_arc_nd⟩ :=
      embed_connector_path G₁ Spoke M_min (maxOut + 1) (maxIn + 1) hconn Used1 Forb1
        y_w v hvy.symm (Finset.mem_union_left _ hyF) (Finset.mem_union_left _ hvF)
        hOut1_yw hOut1_free hIn1_v (L - 6) (by omega) (by omega)
    let mid : List (Fin n) := mid1 ++ [x_w, y_w] ++ mid2
    have hmid_len : mid.length = L - 1 := by simp [mid, hm1_len, hm2_len]; omega
    have hmid_nd : mid.Nodup := by
      have hdisj12 : ∀ a ∈ mid1, a ∉ ([x_w, y_w] : List (Fin n)) := by
        intro a ha hm
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with rfl | rfl
        · exact (hm1_mem a ha).2 hxF
        · exact (hm1_mem a ha).2 hyF
      have hnd1 : (mid1 ++ [x_w, y_w]).Nodup :=
        List.nodup_append.mpr ⟨hm1_nd, List.nodup_cons.mpr ⟨by simp [hxy], List.nodup_singleton _⟩,
          fun a ha b hb heq => hdisj12 a ha (heq ▸ hb)⟩
      refine List.nodup_append.mpr ⟨hnd1, hm2_nd, fun a ha b hb heq => ?_⟩
      subst heq
      have ha_not : a ∉ Forb1 := (hm2_mem a hb).2
      rcases List.mem_append.mp ha with hm1 | hxy_m
      · exact ha_not (Finset.mem_union_right _ (List.mem_toFinset.mpr hm1))
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hxy_m
        rcases hxy_m with rfl | rfl
        · exact ha_not (Finset.mem_union_left _ hxF)
        · exact ha_not (Finset.mem_union_left _ hyF)
    have harc_split : pathArcList u mid v =
        pathArcList u mid1 x_w ++ [(x_w, y_w)] ++ pathArcList y_w mid2 v :=
      pathArcList_append_pair u mid1 x_w y_w mid2 v
    have harcs_all : ∀ e ∈ pathArcList u mid v,
        (e = (x_w, y_w)) ∨ (G₁.Adj e.1 e.2 ∧ e ∉ UsedArcs) := by
      intro e he
      rw [harc_split, List.mem_append, List.mem_append, List.mem_singleton] at he
      rcases he with (h1 | rfl) | h2
      · exact Or.inr (hm1_arcs e h1)
      · exact Or.inl rfl
      · have ha := hm2_arcs e h2
        exact Or.inr ⟨ha.1, fun hm => ha.2 (Finset.mem_union_left _ hm)⟩
    have harc_nd : (pathArcList u mid v).Nodup := by
      rw [harc_split]
      have hxy_not1 : (x_w, y_w) ∉ pathArcList u mid1 x_w := by
        intro hm
        rcases pathArcList_mem_fst hm with h | h
        · exact hux h.symm
        · exact hx_not_m1 h
      have hxy_not2 : (x_w, y_w) ∉ pathArcList y_w mid2 v := by
        intro hm
        rcases pathArcList_mem_snd hm with h | h
        · exact (hm2_mem y_w h).2 (Finset.mem_union_left _ hyF)
        · exact hvy h.symm
      have hnd_pref : (pathArcList u mid1 x_w ++ [(x_w, y_w)]).Nodup :=
        List.nodup_append.mpr ⟨hm1_arc_nd, List.nodup_singleton _, fun a ha b hb heq => by
          simp only [List.mem_singleton] at hb; subst hb; exact hxy_not1 (heq ▸ ha)⟩
      refine List.nodup_append.mpr ⟨hnd_pref, hm2_arc_nd, fun a ha b hb heq => ?_⟩
      subst heq
      rcases List.mem_append.mp ha with h1 | hxy_m
      · exact (hm2_arcs a hb).2 (Finset.mem_union_right _ (List.mem_toFinset.mpr h1))
      · simp only [List.mem_singleton] at hxy_m; subst hxy_m; exact hxy_not2 hb
    refine ⟨mid, hmid_len, hmid_nd, fun z hz => ?_, fun e he => ?_, harc_nd, fun _ => ?_⟩
    · simp only [mid, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with (h1 | (rfl | rfl)) | h2
      · exact ⟨(hm1_mem z h1).1, Or.inl (hm1_mem z h1).2⟩
      · exact ⟨hxS, Or.inr ⟨rfl, Or.inl rfl⟩⟩
      · exact ⟨hyS, Or.inr ⟨rfl, Or.inr rfl⟩⟩
      · exact ⟨(hm2_mem z h2).1, Or.inl (fun h => (hm2_mem z h2).2 (Finset.mem_union_left _ h))⟩
    · rcases harcs_all e he with rfl | h2
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr h2
    · refine ⟨?_, ?_, ?_⟩
      · rw [harc_split]; simp
      · simp [mid]
      · simp [mid]

end GreedyConnector

end Bermond
