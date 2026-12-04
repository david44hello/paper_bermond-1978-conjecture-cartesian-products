-- Copyright (C) Dave Goel 2026--now.
-- SPDX-License-Identifier: Apache-2.0
module

public import Bermond.Defs.External
public import Bermond.Proofs.Sec6PFLGlue
public import Bermond.Proofs.Sec6PFLStep4
public import Mathlib.Tactic.Linarith

/-!
# Section 6: Theorem 6.3 Step 4B (Sequential Embedding of All Connector Subgraphs `R_w`)

Sequentially invokes `embed_one_connector_segment` over all connector segments
`(w, i)` (`(bp w).segKind i = 2`) across all `h` hubs, producing pairwise
arc-disjoint connector path collections `R_paths w` (with each assigned mark
`e_w` pre-placed at `(bp w).markSlot`) and internal vertex sets `R_int w ⊆ Spoke w`
satisfying the exact load bounds required by `KSSetting81`.
-/

@[expose] public section

namespace Bermond

section EmbedAllConnectors

/-- Convert a nodup internal list `mid` from `u` to `v` into an injective indexed path
`Fin (mid.length + 1 + 1) → V` whose consecutive pairs are `pathArcList u mid v`. -/
private lemma pathArcList_to_fin_path {V : Type*} (u v : V) (mid : List V)
    (hnd : mid.Nodup) (huv : u ≠ v) (hu : u ∉ mid) (hv : v ∉ mid) :
    ∃ p : Fin (mid.length + 1 + 1) → V,
      Function.Injective p ∧
      p ⟨0, by omega⟩ = u ∧
      p ⟨mid.length + 1, by omega⟩ = v ∧
      (∀ i : Fin (mid.length + 1),
        (p ⟨i.1, by omega⟩, p ⟨i.1 + 1, by omega⟩) ∈ pathArcList u mid v) ∧
      (∀ e ∈ pathArcList u mid v,
        ∃ i : Fin (mid.length + 1), e = (p ⟨i.1, by omega⟩, p ⟨i.1 + 1, by omega⟩)) := by
  let full : List V := u :: mid ++ [v]
  have hfull_len : full.length = mid.length + 2 := by simp [full]
  have hfull_nd : full.Nodup := by
    have h1 : (u :: mid).Nodup := List.nodup_cons.mpr ⟨hu, hnd⟩
    refine List.nodup_append.mpr ⟨h1, List.nodup_singleton v, fun a ha b hb heq => ?_⟩
    simp only [List.mem_singleton] at hb; subst hb; subst heq
    rcases List.mem_cons.mp ha with rfl | hm
    · exact huv rfl
    · exact hv hm
  let p : Fin (mid.length + 1 + 1) → V := fun i => full[i.1]'(by rw [hfull_len]; omega)
  have hp_inj : Function.Injective p := by
    intro a b heq
    have h := congrArg Fin.val
      (List.nodup_iff_injective_getElem.mp hfull_nd
        (a₁ := ⟨a.1, by rw [hfull_len]; omega⟩) (a₂ := ⟨b.1, by rw [hfull_len]; omega⟩) heq)
    exact Fin.ext h
  have hp0 : p ⟨0, by omega⟩ = u := rfl
  have hplast : p ⟨mid.length + 1, by omega⟩ = v := by
    dsimp only [p, full]
    have : u :: mid ++ [v] = (u :: mid) ++ [v] := rfl
    rw [List.getElem_append_right (by simp)]
    simp
  -- Show `pathArcList u mid v` equals the list of consecutive pairs of `full`:
  have harc_eq : ∀ (a : V) (m : List V) (b : V),
      pathArcList a m b =
        (List.finRange (m.length + 1)).map fun i =>
          ((a :: m ++ [b])[i.1]'(by simp), (a :: m ++ [b])[i.1 + 1]'(by simp; omega)) := by
    intro a m b
    induction m generalizing a with
    | nil => simp [pathArcList]
    | cons z rest ih =>
      rw [pathArcList, ih z]
      apply List.ext_getElem
      · simp
      · intro k h1 h2
        cases k with
        | zero => simp
        | succ r => simp
  refine ⟨p, hp_inj, hp0, hplast, fun i => ?_, fun e he => ?_⟩
  · rw [harc_eq u mid v]
    exact List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩
  · rw [harc_eq u mid v] at he
    rcases List.mem_map.mp he with ⟨i, _, rfl⟩
    exact ⟨i, rfl⟩

/-- Every vertex has at most one outgoing arc in a nodup `pathArcList u mid v`. -/
private lemma pathArcList_out_unique {V : Type*} {u v z y₁ y₂ : V} {mid : List V}
    (hnd : mid.Nodup) (huv : u ≠ v) (hu : u ∉ mid) (hv : v ∉ mid)
    (h1 : (z, y₁) ∈ pathArcList u mid v) (h2 : (z, y₂) ∈ pathArcList u mid v) :
    y₁ = y₂ := by
  obtain ⟨p, hp_inj, _, _, _, hcov⟩ := pathArcList_to_fin_path u v mid hnd huv hu hv
  rcases hcov (z, y₁) h1 with ⟨i₁, heq1⟩
  rcases hcov (z, y₂) h2 with ⟨i₂, heq2⟩
  have hfst : p ⟨i₁.1, by omega⟩ = p ⟨i₂.1, by omega⟩ :=
    (congrArg Prod.fst heq1).symm.trans (congrArg Prod.fst heq2)
  have hi : i₁.1 = i₂.1 := Fin.mk.inj (hp_inj hfst)
  have hs1 : y₁ = p ⟨i₁.1 + 1, by omega⟩ := congrArg Prod.snd heq1
  have hs2 : y₂ = p ⟨i₂.1 + 1, by omega⟩ := congrArg Prod.snd heq2
  rw [hs1, hs2]
  congr 1; exact Fin.ext (by dsimp only; omega)

/-- Every vertex has at most one incoming arc in a nodup `pathArcList u mid v`. -/
private lemma pathArcList_in_unique {V : Type*} {u v x₁ x₂ z : V} {mid : List V}
    (hnd : mid.Nodup) (huv : u ≠ v) (hu : u ∉ mid) (hv : v ∉ mid)
    (h1 : (x₁, z) ∈ pathArcList u mid v) (h2 : (x₂, z) ∈ pathArcList u mid v) :
    x₁ = x₂ := by
  obtain ⟨p, hp_inj, _, _, _, hcov⟩ := pathArcList_to_fin_path u v mid hnd huv hu hv
  rcases hcov (x₁, z) h1 with ⟨i₁, heq1⟩
  rcases hcov (x₂, z) h2 with ⟨i₂, heq2⟩
  have hsnd : p ⟨i₁.1 + 1, by omega⟩ = p ⟨i₂.1 + 1, by omega⟩ :=
    (congrArg Prod.snd heq1).symm.trans (congrArg Prod.snd heq2)
  have hi : i₁.1 = i₂.1 := by have := Fin.mk.inj (hp_inj hsnd); omega
  have hf1 : x₁ = p ⟨i₁.1, by omega⟩ := congrArg Prod.fst heq1
  have hf2 : x₂ = p ⟨i₂.1, by omega⟩ := congrArg Prod.fst heq2
  rw [hf1, hf2]
  congr 1; exact Fin.ext hi

private lemma pathArcList_mem_getElem {V : Type*} {u v a b : V} {mid : List V}
    (h : (a, b) ∈ pathArcList u mid v) :
    ∃ (k : ℕ) (hk : k < mid.length + 1),
      a = (u :: mid ++ [v])[k]'(by simp; omega) ∧
      b = (u :: mid ++ [v])[k + 1]'(by simp; omega) := by
  induction mid generalizing u with
  | nil =>
    simp only [pathArcList, List.mem_singleton, Prod.mk.injEq] at h
    exact ⟨0, by simp, h.1, h.2⟩
  | cons z rest ih =>
    simp only [pathArcList, List.mem_cons, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩ | hr
    · exact ⟨0, by simp, rfl, rfl⟩
    · rcases ih hr with ⟨k, hk, ha, hb⟩
      exact ⟨k + 1, by simp; omega, ha, hb⟩

/-- Every internal vertex `z ∈ mid` has at least one outgoing and one incoming arc
in `pathArcList u mid v`, `u` has an outgoing arc, and `v` has an incoming arc. -/
private lemma pathArcList_exists_out_in {V : Type*} {u v : V} {mid : List V}
    (hnd : mid.Nodup) (huv : u ≠ v) (hu : u ∉ mid) (hv : v ∉ mid) :
    (∃ y, (u, y) ∈ pathArcList u mid v) ∧
    (∃ x, (x, v) ∈ pathArcList u mid v) ∧
    (∀ z ∈ mid, (∃ y, (z, y) ∈ pathArcList u mid v) ∧ (∃ x, (x, z) ∈ pathArcList u mid v)) := by
  have hmid_oi : ∀ (u' : V) (m : List V), m.Nodup → u' ≠ v → u' ∉ m → v ∉ m →
      ∀ z ∈ m, (∃ y, (z, y) ∈ pathArcList u' m v) ∧ (∃ x, (x, z) ∈ pathArcList u' m v) := by
    intro u' m
    induction m generalizing u' with
    | nil => intro _ _ _ _ _ hz; simp at hz
    | cons a rest ih =>
      intro hnd' _ hu' hv' z hz
      simp only [List.nodup_cons] at hnd'
      have hva : v ≠ a := fun h => hv' (h ▸ List.mem_cons_self ..)
      have hvrest : v ∉ rest := fun h => hv' (List.mem_cons_of_mem a h)
      rcases List.mem_cons.mp hz with rfl | hzr
      · constructor
        · cases rest with
          | nil => exact ⟨v, by simp [pathArcList]⟩
          | cons b rest' => exact ⟨b, by simp [pathArcList]⟩
        · exact ⟨u', by simp [pathArcList]⟩
      · rcases ih a hnd'.2 hva.symm hnd'.1 hvrest z hzr with ⟨⟨y, hy⟩, ⟨x, hx⟩⟩
        exact ⟨⟨y, by simp [pathArcList, hy]⟩, ⟨x, by simp [pathArcList, hx]⟩⟩
  obtain ⟨p, _, hp0, hplast, hmem, _⟩ := pathArcList_to_fin_path u v mid hnd huv hu hv
  exact ⟨⟨p ⟨1, by omega⟩, by have h := hmem ⟨0, by omega⟩; rw [hp0] at h; exact h⟩,
    ⟨p ⟨mid.length, by omega⟩, by have h := hmem ⟨mid.length, by omega⟩; rw [hplast] at h; exact h⟩,
    hmid_oi u mid hnd huv hu hv⟩

/-- No cycle in `R_paths` when every connector segment `i` joins distinct `segStart`s
outside `R_int` and has pairwise disjoint internal vertex lists inside `R_int`. -/
private lemma connector_digraph_acyclic {n : ℕ}
    (bp : KSCycleBlueprint n)
    (midOf : Fin bp.numSegs → List (Fin n))
    (hnd : ∀ i, bp.segKind i = 2 → (midOf i).Nodup)
    (hdisj : ∀ i₁ i₂, bp.segKind i₁ = 2 → bp.segKind i₂ = 2 → i₁ ≠ i₂ →
      ∀ z ∈ midOf i₁, z ∉ midOf i₂)
    (hnot_start : ∀ i, bp.segKind i = 2 → ∀ z ∈ midOf i, ∀ j, z ≠ bp.segStart j) :
    let R : Digraph (Fin n) := {
      Adj := fun a b => ∃ i : Fin bp.numSegs, bp.segKind i = 2 ∧
        (a, b) ∈ pathArcList (bp.segStart i) (midOf i) (bp.segStart (bpNext bp i))
      loopless := by
        intro v ⟨i, hk, hmem⟩
        have hv_ne : bp.segStart i ≠ bp.segStart (bpNext bp i) := by
          intro h; have h1 := bp.hstarts_inj h
          have h2 := (bp_hkind2_alt bp i).mp hk
          rw [← h1] at h2; exact h2 hk
        obtain ⟨p, hp_inj, _, _, _, hcov⟩ := pathArcList_to_fin_path
          (bp.segStart i) (bp.segStart (bpNext bp i)) (midOf i) (hnd i hk) hv_ne
          (fun hm => hnot_start i hk _ hm i rfl)
          (fun hm => hnot_start i hk _ hm (bpNext bp i) rfl)
        rcases hcov (v, v) hmem with ⟨idx, heq⟩
        have h1' := congrArg Prod.fst heq
        have h2' := congrArg Prod.snd heq
        have hp_eq := hp_inj (h1'.symm.trans h2')
        have hval := congrArg Fin.val hp_eq
        dsimp only at hval; omega
    }
    ∀ v : Fin n, ¬ Relation.TransGen R.Adj v v := by
  intro R
  -- Every vertex `bp.segStart j` with `bp.segKind j ≠ 2` has NO outgoing arc in `R`,
  -- and every vertex `bp.segStart i` with `bp.segKind i = 2` has NO incoming arc in `R`!
  -- Moreover, within any single `segKind i = 2` segment, arcs strictly increase path index `0 < 1 < ... < L`!
  have hno_out_finish : ∀ j : Fin bp.numSegs, bp.segKind j ≠ 2 → ∀ w, ¬ R.Adj (bp.segStart j) w := by
    intro j hj w ⟨i, hk, hmem⟩
    rcases pathArcList_mem_fst hmem with h | h
    · have hij := bp.hstarts_inj h; subst hij; exact hj hk
    · exact hnot_start i hk _ h j rfl
  -- Track position along the unique segment `i`:
  have hstep_same_seg : ∀ {a b : Fin n}, R.Adj a b →
      ∃ (i : Fin bp.numSegs) (_hk : bp.segKind i = 2)
        (k₁ k₂ : ℕ) (_hlt : k₁ < k₂) (hle : k₂ ≤ (midOf i).length + 1),
        let full := bp.segStart i :: midOf i ++ [bp.segStart (bpNext bp i)]
        a = full[k₁]'(by simp [full]; omega) ∧ b = full[k₂]'(by simp [full]; omega) := by
    intro a b ⟨i, hk, hmem⟩
    rcases pathArcList_mem_getElem hmem with ⟨k, hk_lt, ha, hb⟩
    exact ⟨i, hk, k, k + 1, by omega, by omega, ha, hb⟩
  have hreach_same_seg : ∀ {a b : Fin n}, Relation.TransGen R.Adj a b →
      ∃ (i : Fin bp.numSegs) (_hk : bp.segKind i = 2)
        (k₁ k₂ : ℕ) (_hlt : k₁ < k₂) (hle : k₂ ≤ (midOf i).length + 1),
        let full := bp.segStart i :: midOf i ++ [bp.segStart (bpNext bp i)]
        a = full[k₁]'(by simp [full]; omega) ∧ b = full[k₂]'(by simp [full]; omega) := by
    intro a b hab
    induction hab with
    | single h => exact hstep_same_seg h
    | @tail b c _ hbc ih =>
      rcases ih with ⟨i₁, hk₁, k₁, k₂, hlt1, hle1, ha_eq, hb_eq1⟩
      rcases hstep_same_seg hbc with ⟨i₂, hk₂, r₁, r₂, hlt2, hle2, hb_eq2, hc_eq⟩
      -- `b` cannot be the finish `bp.segStart (bpNext bp i₁)` since `b` has an outgoing arc `hbc`!
      have hk2_lt : k₂ < (midOf i₁).length + 1 := by
        by_contra hge
        have hk2_eq : k₂ = (midOf i₁).length + 1 := by omega
        have hb_fin : b = bp.segStart (bpNext bp i₁) := by
          rw [hb_eq1]
          have : (bp.segStart i₁ :: midOf i₁ ++ [bp.segStart (bpNext bp i₁)])[k₂]'(by simp; omega) =
              bp.segStart (bpNext bp i₁) := by
            rw [List.getElem_append_right (by simp; omega)]; simp [hk2_eq]
          exact this
        rw [hb_fin] at hbc
        exact hno_out_finish (bpNext bp i₁) ((bp_hkind2_alt bp i₁).mp hk₁) c hbc
      -- Hence `k₂ ≥ 1` and `k₂ ≤ (midOf i₁).length`, so `b ∈ midOf i₁`!
      have hb_mid1 : b ∈ midOf i₁ := by
        rw [hb_eq1]
        have h1 : (bp.segStart i₁ :: midOf i₁ ++ [bp.segStart (bpNext bp i₁)])[k₂]'(by simp; omega) =
            (midOf i₁)[k₂ - 1]'(by omega) := by
          cases k₂ with
          | zero => omega
          | succ t => simp [List.getElem_append_left (by omega : t < (midOf i₁).length)]
        rw [h1]; exact List.getElem_mem _
      -- Also `r₁ ≥ 1` (since `b ∈ midOf i₁` cannot equal `bp.segStart i₂`) and `r₁ ≤ (midOf i₂).length`, so `b ∈ midOf i₂`!
      have hr1_pos : 0 < r₁ := by
        by_contra h0
        have hr1_0 : r₁ = 0 := by omega
        have hb_st : b = bp.segStart i₂ := by simpa [hr1_0] using hb_eq2
        exact hnot_start i₁ hk₁ b hb_mid1 i₂ hb_st
      have hb_mid2 : b ∈ midOf i₂ := by
        rw [hb_eq2]
        have h1 : (bp.segStart i₂ :: midOf i₂ ++ [bp.segStart (bpNext bp i₂)])[r₁]'(by simp; omega) =
            (midOf i₂)[r₁ - 1]'(by omega) := by
          cases r₁ with
          | zero => omega
          | succ t => simp [List.getElem_append_left (by omega : t < (midOf i₂).length)]
        rw [h1]; exact List.getElem_mem _
      -- By `hdisj`, `i₁ = i₂`!
      have hi_eq : i₁ = i₂ := by
        by_contra hne; exact hdisj i₁ i₂ hk₁ hk₂ hne b hb_mid1 hb_mid2
      subst hi_eq
      -- By `Nodup` of `midOf i₁`, `k₂ = r₁`, so `k₁ < k₂ = r₁ < r₂`!
      have hk2_eq_r1 : k₂ = r₁ := by
        have hm1 : (midOf i₁)[k₂ - 1]'(by omega) = b := by
          have h1 : (bp.segStart i₁ :: midOf i₁ ++ [bp.segStart (bpNext bp i₁)])[k₂]'(by simp; omega) =
              (midOf i₁)[k₂ - 1]'(by omega) := by
            cases k₂ with
            | zero => omega
            | succ t => simp [List.getElem_append_left (by omega : t < (midOf i₁).length)]
          exact h1.symm.trans hb_eq1.symm
        have hm2 : (midOf i₁)[r₁ - 1]'(by omega) = b := by
          have h1 : (bp.segStart i₁ :: midOf i₁ ++ [bp.segStart (bpNext bp i₁)])[r₁]'(by simp; omega) =
              (midOf i₁)[r₁ - 1]'(by omega) := by
            cases r₁ with
            | zero => omega
            | succ t => simp [List.getElem_append_left (by omega : t < (midOf i₁).length)]
          exact h1.symm.trans hb_eq2.symm
        have hval := congrArg Fin.val
          (List.nodup_iff_injective_getElem.mp (hnd i₁ hk₁)
            (a₁ := ⟨k₂ - 1, by omega⟩) (a₂ := ⟨r₁ - 1, by omega⟩) (hm1.trans hm2.symm))
        dsimp only at hval; omega
      exact ⟨i₁, hk₁, k₁, r₂, by omega, hle2, ha_eq, hc_eq⟩
  intro v hvv
  rcases hreach_same_seg hvv with ⟨i, hk, k₁, k₂, hlt, hle, hv1, hv2⟩
  have hv_ne : bp.segStart i ≠ bp.segStart (bpNext bp i) := by
    intro h; have h1 := bp.hstarts_inj h
    have h2 := (bp_hkind2_alt bp i).mp hk
    rw [← h1] at h2; exact h2 hk
  have hfull_nd : (bp.segStart i :: midOf i ++ [bp.segStart (bpNext bp i)]).Nodup := by
    have ha : (bp.segStart i :: midOf i).Nodup :=
      List.nodup_cons.mpr ⟨fun hm => hnot_start i hk _ hm i rfl, hnd i hk⟩
    refine List.nodup_append.mpr ⟨ha, List.nodup_singleton _, fun x hx y hy heq => ?_⟩
    simp only [List.mem_singleton] at hy; subst hy; subst heq
    rcases List.mem_cons.mp hx with h | hm
    · exact hv_ne h.symm
    · exact hnot_start i hk _ hm (bpNext bp i) rfl
  have hval := congrArg Fin.val
    (List.nodup_iff_injective_getElem.mp hfull_nd
      (a₁ := ⟨k₁, by simp; omega⟩) (a₂ := ⟨k₂, by simp; omega⟩) (hv1.symm.trans hv2))
  dsimp only at hval; omega

/-- **Sequential embedding of all connector subgraphs `R_w` across all `h` hubs:**
produces pairwise arc-disjoint connector digraphs `R_paths w` and internal vertex
sets `R_int w ⊆ Spoke w` with planted marks `e_w` at `(bp w).markSlot`, satisfying
every degree, load, and `IsDirectedPathCollection` property needed for `KSSetting81`
and `glue_hub_cycle_of_blueprint`. -/
theorem embed_all_hub_connectors {n h : ℕ}
    (G₁ : Digraph (Fin n)) (C0_arcs : Finset (Fin n × Fin n))
    (Spoke : Fin h → Finset (Fin n))
    (bp : Fin h → KSCycleBlueprint n)
    (e_w : Fin h → Fin n × Fin n)
    (cap_load M_min maxEndLoad maxHubInt : ℕ)
    (hC0_out : ∀ x : Fin n, (C0_arcs.filter fun e => e.1 = x).card ≤ 1)
    (hC0_in : ∀ x : Fin n, (C0_arcs.filter fun e => e.2 = x).card ≤ 1)
    (hconn : ∀ (v v' : Fin n) (w : Fin h), v ≠ v' →
      letI := Classical.decPred fun z : Fin n => G₁.Adj v z ∧ G₁.Adj z v'
      M_min ≤ ((Spoke w).filter fun z => G₁.Adj v z ∧ G₁.Adj z v').card)
    (hstart_not_spoke : ∀ (w : Fin h) (i : Fin (bp w).numSegs), (bp w).segStart i ∉ Spoke w)
    (he_w_ne : ∀ w : Fin h, (e_w w).1 ≠ (e_w w).2)
    (he_w_inj : Function.Injective e_w)
    (he_w_not_G1 : ∀ w : Fin h, ¬ G₁.Adj (e_w w).1 (e_w w).2)
    (he_w_spoke : ∀ w : Fin h, (e_w w).1 ∈ Spoke w ∧ (e_w w).2 ∈ Spoke w)
    (he_w_deg2 : ∀ x : Fin n, (Finset.univ.filter fun w : Fin h =>
      (e_w w).1 = x ∨ (e_w w).2 = x).card ≤ 2)
    (hEndLoad : ∀ x : Fin n,
      (Finset.univ.filter fun w : Fin h =>
        ∃ i : Fin (bp w).numSegs, (bp w).segKind i = 2 ∧
          ((bp w).segStart i = x ∨ (bp w).segStart (bpNext (bp w) i) = x)).card ≤ maxEndLoad)
    (hHubInt : ∀ w : Fin h,
      (∑ i ∈ Finset.univ.filter (fun i : Fin (bp w).numSegs => (bp w).segKind i = 2),
        ((bp w).segLen i - 1)) ≤ maxHubInt)
    (hcap_pos : 0 < cap_load)
    (hroom : (h * maxHubInt) / cap_load + maxHubInt + 5 +
      (1 + maxEndLoad + cap_load + 2) + (1 + maxEndLoad + cap_load + 2) + 2 < M_min) :
    ∃ (R_paths : Fin h → Digraph (Fin n)) (R_int : Fin h → Finset (Fin n)),
      -- (1) Every arc of `R_paths w` is either `e_w w` or in `G₁ \ C0_arcs`:
      (∀ w u v, (R_paths w).Adj u v →
        (u, v) = e_w w ∨ (G₁.Adj u v ∧ (u, v) ∉ C0_arcs)) ∧
      -- (2) `R_paths w` contains the planted mark `e_w w`:
      (∀ w, (R_paths w).Adj (e_w w).1 (e_w w).2) ∧
      -- (3) Pairwise arc-disjoint across distinct hubs:
      (∀ w₁ w₂ u v, w₁ ≠ w₂ → (R_paths w₁).Adj u v → ¬ (R_paths w₂).Adj u v) ∧
      -- (4) `R_int w ⊆ Spoke w` and exact cardinality `∑_{kind=2} (segLen - 1)`:
      (∀ w, R_int w ⊆ Spoke w) ∧
      (∀ w, (R_int w).card =
        ∑ i ∈ Finset.univ.filter (fun i : Fin (bp w).numSegs => (bp w).segKind i = 2),
          ((bp w).segLen i - 1)) ∧
      -- (5) Each `R_paths w` is an `IsDirectedPathCollection` for `segKind = 2` segments:
      (∀ w, IsDirectedPathCollection (R_paths w) (bpSegEndpoints (bp w) 2)
        (R_int w ∪ Finset.univ.image (bp w).segStart)) ∧
      -- (6) Vertex-wise internal load and `G₁`-arc load bounds:
      (∀ x : Fin n, (Finset.univ.filter fun w : Fin h => x ∈ R_int w).card ≤ cap_load + 2) ∧
      (∀ x : Fin n,
        letI := Classical.decPred fun y : Fin n => ∃ w : Fin h, (R_paths w).Adj x y ∧ (x, y) ≠ e_w w
        letI := Classical.decPred fun y : Fin n => ∃ w : Fin h, (R_paths w).Adj y x ∧ (y, x) ≠ e_w w
        (Finset.univ.filter fun y : Fin n => ∃ w : Fin h, (R_paths w).Adj x y ∧ (x, y) ≠ e_w w).card ≤
          maxEndLoad + cap_load + 2 ∧
        (Finset.univ.filter fun y : Fin n => ∃ w : Fin h, (R_paths w).Adj y x ∧ (y, x) ≠ e_w w).card ≤
          maxEndLoad + cap_load + 2) := by
  classical
  -- Flatten all connector tasks `⟨w, i⟩` with `(bp w).segKind i = 2`:
  let Task := (w : Fin h) × Fin (bp w).numSegs
  let allTasks : List Task :=
    (List.finRange h).flatMap fun w =>
      ((List.finRange (bp w).numSegs).filter fun i => decide ((bp w).segKind i = 2)).map
        fun i => (⟨w, i⟩ : Task)
  have hallTasks_nd : allTasks.Nodup := by
    rw [List.nodup_flatMap]
    refine ⟨fun w _ => ?_, ?_⟩
    · apply List.Nodup.map (fun a b h => by cases h; rfl)
      exact (List.nodup_finRange _).filter _
    · rw [List.pairwise_iff_getElem]
      intro a b ha hb hab x hxa hxb
      rcases List.mem_map.mp hxa with ⟨i₁, _, rfl⟩
      rcases List.mem_map.mp hxb with ⟨i₂, _, heq⟩
      have hw : (List.finRange h)[a]'ha = (List.finRange h)[b]'hb := (congrArg Sigma.fst heq).symm
      simp only [List.getElem_finRange, Fin.ext_iff, Fin.val_cast] at hw
      omega
  have hallTasks_mem : ∀ (p : Task), p ∈ allTasks ↔ (bp p.1).segKind p.2 = 2 := by
    intro ⟨w, i⟩
    simp only [allTasks, List.mem_flatMap, List.mem_finRange, true_and, List.mem_map,
      List.mem_filter, decide_eq_true_eq]
    constructor
    · rintro ⟨w', j, hj, heq⟩
      cases heq; exact hj
    · intro hk
      exact ⟨w, i, hk, rfl⟩
  let segArcs (p : Task) (mid : List (Fin n)) : List (Fin n × Fin n) :=
    pathArcList ((bp p.1).segStart p.2) mid ((bp p.1).segStart (bpNext (bp p.1) p.2))
  -- Reusable static degree bound: for ANY nodup task list `L` with valid `midOf` and `flexLoad`,
  -- the non-mark arcs of `L` have out-degree and in-degree at most `maxEndLoad + flexLoad z + 2`:
  have hG1_deg_bound : ∀ (L : List Task) (midOf : Task → List (Fin n)) (flexLoad : Fin n → ℕ),
      L.Nodup →
      (∀ q ∈ L, (bp q.1).segKind q.2 = 2) →
      (∀ q ∈ L, (midOf q).Nodup ∧ (∀ z ∈ midOf q, z ∈ Spoke q.1)) →
      (∀ z : Fin n, flexLoad z =
        (L.filter fun q => decide (z ∈ midOf q ∧ ¬ (q.2 = (bp q.1).markSlot ∧ (z = (e_w q.1).1 ∨ z = (e_w q.1).2)))).length) →
      ∀ z : Fin n,
        let G1A : Finset (Fin n × Fin n) := Finset.univ.filter fun e =>
          ∃ q ∈ L, e ∈ segArcs q (midOf q) ∧ ¬ (q.2 = (bp q.1).markSlot ∧ e = e_w q.1)
        (G1A.filter fun e => e.1 = z).card ≤ maxEndLoad + flexLoad z + 2 ∧
        (G1A.filter fun e => e.2 = z).card ≤ maxEndLoad + flexLoad z + 2 := by
    intro L midOf flexLoad hLnd hLkind hLspec hflex z
    let G1A : Finset (Fin n × Fin n) := Finset.univ.filter fun e =>
      ∃ q ∈ L, e ∈ segArcs q (midOf q) ∧ ¬ (q.2 = (bp q.1).markSlot ∧ e = e_w q.1)
    let S2 : Finset Task := L.toFinset.filter fun q =>
      z ∈ midOf q ∧ ¬ (q.2 = (bp q.1).markSlot ∧ (z = (e_w q.1).1 ∨ z = (e_w q.1).2))
    let S3 : Finset Task := L.toFinset.filter fun q =>
      q.2 = (bp q.1).markSlot ∧ (z = (e_w q.1).1 ∨ z = (e_w q.1).2)
    have hS2_card : S2.card = flexLoad z := by
      rw [hflex z, ← List.toFinset_card_of_nodup (hLnd.filter _)]
      congr 1; ext q; simp [S2]; tauto
    have hS3_card : S3.card ≤ 2 := by
      have hinj : Set.InjOn (fun q : Task => q.1) (S3 : Set Task) := by
        intro ⟨w₁, i₁⟩ h1 ⟨w₂, i₂⟩ h2 hw
        dsimp only at hw; subst hw
        have hm1 := (Finset.mem_filter.mp h1).2.1
        have hm2 := (Finset.mem_filter.mp h2).2.1
        dsimp only at hm1 hm2; rw [hm1, ← hm2]
      have hsub : S3.image (fun q : Task => q.1) ⊆
          Finset.univ.filter fun w' : Fin h => (e_w w').1 = z ∨ (e_w w').2 = z := by
        intro w' hw'
        rcases Finset.mem_image.mp hw' with ⟨q, hq, rfl⟩
        have h := (Finset.mem_filter.mp hq).2.2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rcases h with h | h <;> [exact Or.inl h.symm; exact Or.inr h.symm]⟩
      calc S3.card = (S3.image (fun q : Task => q.1)).card := (Finset.card_image_of_injOn hinj).symm
        _ ≤ (Finset.univ.filter fun w' : Fin h => (e_w w').1 = z ∨ (e_w w').2 = z).card := Finset.card_le_card hsub
        _ ≤ 2 := he_w_deg2 z
    have hq_valid : ∀ q ∈ L,
        (bp q.1).segStart q.2 ≠ (bp q.1).segStart (bpNext (bp q.1) q.2) ∧
        (bp q.1).segStart q.2 ∉ midOf q ∧
        (bp q.1).segStart (bpNext (bp q.1) q.2) ∉ midOf q := by
      intro q hq
      have hk := hLkind q hq
      refine ⟨?_, fun hm => hstart_not_spoke q.1 q.2 ((hLspec q hq).2 _ hm),
        fun hm => hstart_not_spoke q.1 (bpNext (bp q.1) q.2) ((hLspec q hq).2 _ hm)⟩
      intro heq
      have h1 := (bp q.1).hstarts_inj heq
      have h2 := (bp_hkind2_alt (bp q.1) q.2).mp hk
      rw [← h1] at h2; exact h2 hk
    constructor
    · -- Out-degree bound:
      let S1 : Finset Task := L.toFinset.filter fun q => (bp q.1).segStart q.2 = z
      have hS1_card : S1.card ≤ maxEndLoad := by
        have hinj : Set.InjOn (fun q : Task => q.1) (S1 : Set Task) := by
          intro ⟨w₁, i₁⟩ h1 ⟨w₂, i₂⟩ h2 hw
          dsimp only at hw; subst hw
          have hs1 := (Finset.mem_filter.mp h1).2
          have hs2 := (Finset.mem_filter.mp h2).2
          dsimp only at hs1 hs2
          have hi := (bp w₁).hstarts_inj (hs1.trans hs2.symm)
          subst hi; rfl
        have hsub : S1.image (fun q : Task => q.1) ⊆
            Finset.univ.filter fun w' : Fin h => ∃ i', (bp w').segKind i' = 2 ∧
              ((bp w').segStart i' = z ∨ (bp w').segStart (bpNext (bp w') i') = z) := by
          intro w' hw'
          rcases Finset.mem_image.mp hw' with ⟨q, hq, rfl⟩
          have hqL := List.mem_toFinset.mp (Finset.mem_filter.mp hq).1
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, q.2, hLkind q hqL, Or.inl (Finset.mem_filter.mp hq).2⟩
        calc S1.card = (S1.image (fun q : Task => q.1)).card := (Finset.card_image_of_injOn hinj).symm
          _ ≤ _ := Finset.card_le_card hsub
          _ ≤ maxEndLoad := hEndLoad z
      let A := G1A.filter fun e => e.1 = z
      have hA_le : A.card ≤ (S1 ∪ S2 ∪ S3).card := by
        have hwit : ∀ e ∈ A, ∃ q ∈ S1 ∪ S2 ∪ S3, q ∈ L ∧ e ∈ segArcs q (midOf q) := by
          intro e he
          rcases Finset.mem_filter.mp he with ⟨heG, he1⟩
          rcases (Finset.mem_filter.mp heG).2 with ⟨q, hqL, heq, _⟩
          have hqmem : q ∈ S1 ∪ S2 ∪ S3 := by
            rcases pathArcList_mem_fst heq with hst | hmid
            · exact Finset.mem_union_left _ (Finset.mem_union_left _
                (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hqL, hst.symm.trans he1⟩))
            · by_cases hm : q.2 = (bp q.1).markSlot ∧ (z = (e_w q.1).1 ∨ z = (e_w q.1).2)
              · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hqL, hm⟩)
              · exact Finset.mem_union_left _ (Finset.mem_union_right _
                  (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hqL, he1 ▸ hmid, hm⟩))
          exact ⟨q, hqmem, hqL, heq⟩
        by_cases hA_empty : A = ∅
        · simp [hA_empty]
        · obtain ⟨e₀, he₀⟩ := Finset.nonempty_iff_ne_empty.mpr hA_empty
          let q₀ : Task := Classical.choose (hwit e₀ he₀)
          let g : Fin n × Fin n → Task := fun e =>
            if h : e ∈ A then Classical.choose (hwit e h) else q₀
          refine Finset.card_le_card_of_injOn g (fun e he => ?_) (fun e₁ h1 e₂ h2 hg => ?_)
          · dsimp only [g]; split_ifs with h
            · exact (Classical.choose_spec (hwit e h)).1
            · exact absurd he h
          · dsimp only [g] at hg
            split_ifs at hg with h1' h2'
            all_goals try exact absurd h1 h1'
            all_goals try exact absurd h2 h2'
            set q := Classical.choose (hwit e₁ h1)
            have hs1 := Classical.choose_spec (hwit e₁ h1)
            have hs2 := Classical.choose_spec (hwit e₂ h2)
            rw [← hg] at hs2
            have hz1 : e₁.1 = z := (Finset.mem_filter.mp h1).2
            have hz2 : e₂.1 = z := (Finset.mem_filter.mp h2).2
            have hv := hq_valid q hs1.2.1
            have hy : e₁.2 = e₂.2 := pathArcList_out_unique (hLspec q hs1.2.1).1 hv.1 hv.2.1 hv.2.2
              (by have h : (z, e₁.2) = e₁ := Prod.ext hz1.symm rfl; rw [h]; exact hs1.2.2)
              (by have h : (z, e₂.2) = e₂ := Prod.ext hz2.symm rfl; rw [h]; exact hs2.2.2)
            exact Prod.ext (hz1.trans hz2.symm) hy
      have hu1 := Finset.card_union_le (S1 ∪ S2) S3
      have hu2 := Finset.card_union_le S1 S2
      change A.card ≤ maxEndLoad + flexLoad z + 2
      omega
    · -- In-degree bound:
      let S1' : Finset Task := L.toFinset.filter fun q => (bp q.1).segStart (bpNext (bp q.1) q.2) = z
      have hS1'_card : S1'.card ≤ maxEndLoad := by
        have hinj : Set.InjOn (fun q : Task => q.1) (S1' : Set Task) := by
          intro ⟨w₁, i₁⟩ h1 ⟨w₂, i₂⟩ h2 hw
          dsimp only at hw; subst hw
          have hs1 := (Finset.mem_filter.mp h1).2
          have hs2 := (Finset.mem_filter.mp h2).2
          dsimp only at hs1 hs2
          have hn := (bp w₁).hstarts_inj (hs1.trans hs2.symm)
          have hi : i₁ = i₂ := by
            have := congrArg (bpPrev (bp w₁)) hn
            rwa [bpPrev_bpNext, bpPrev_bpNext] at this
          subst hi; rfl
        have hsub : S1'.image (fun q : Task => q.1) ⊆
            Finset.univ.filter fun w' : Fin h => ∃ i', (bp w').segKind i' = 2 ∧
              ((bp w').segStart i' = z ∨ (bp w').segStart (bpNext (bp w') i') = z) := by
          intro w' hw'
          rcases Finset.mem_image.mp hw' with ⟨q, hq, rfl⟩
          have hqL := List.mem_toFinset.mp (Finset.mem_filter.mp hq).1
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, q.2, hLkind q hqL, Or.inr (Finset.mem_filter.mp hq).2⟩
        calc S1'.card = (S1'.image (fun q : Task => q.1)).card := (Finset.card_image_of_injOn hinj).symm
          _ ≤ _ := Finset.card_le_card hsub
          _ ≤ maxEndLoad := hEndLoad z
      let A := G1A.filter fun e => e.2 = z
      have hA_le : A.card ≤ (S1' ∪ S2 ∪ S3).card := by
        have hwit : ∀ e ∈ A, ∃ q ∈ S1' ∪ S2 ∪ S3, q ∈ L ∧ e ∈ segArcs q (midOf q) := by
          intro e he
          rcases Finset.mem_filter.mp he with ⟨heG, he2⟩
          rcases (Finset.mem_filter.mp heG).2 with ⟨q, hqL, heq, _⟩
          have hqmem : q ∈ S1' ∪ S2 ∪ S3 := by
            rcases pathArcList_mem_snd heq with hmid | hfin
            · by_cases hm : q.2 = (bp q.1).markSlot ∧ (z = (e_w q.1).1 ∨ z = (e_w q.1).2)
              · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hqL, hm⟩)
              · exact Finset.mem_union_left _ (Finset.mem_union_right _
                  (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hqL, he2 ▸ hmid, hm⟩))
            · exact Finset.mem_union_left _ (Finset.mem_union_left _
                (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hqL, hfin.symm.trans he2⟩))
          exact ⟨q, hqmem, hqL, heq⟩
        by_cases hA_empty : A = ∅
        · simp [hA_empty]
        · obtain ⟨e₀, he₀⟩ := Finset.nonempty_iff_ne_empty.mpr hA_empty
          let q₀ : Task := Classical.choose (hwit e₀ he₀)
          let g : Fin n × Fin n → Task := fun e =>
            if h : e ∈ A then Classical.choose (hwit e h) else q₀
          refine Finset.card_le_card_of_injOn g (fun e he => ?_) (fun e₁ h1 e₂ h2 hg => ?_)
          · dsimp only [g]; split_ifs with h
            · exact (Classical.choose_spec (hwit e h)).1
            · exact absurd he h
          · dsimp only [g] at hg
            split_ifs at hg with h1' h2'
            all_goals try exact absurd h1 h1'
            all_goals try exact absurd h2 h2'
            set q := Classical.choose (hwit e₁ h1)
            have hs1 := Classical.choose_spec (hwit e₁ h1)
            have hs2 := Classical.choose_spec (hwit e₂ h2)
            rw [← hg] at hs2
            have hz1 : e₁.2 = z := (Finset.mem_filter.mp h1).2
            have hz2 : e₂.2 = z := (Finset.mem_filter.mp h2).2
            have hv := hq_valid q hs1.2.1
            have hx : e₁.1 = e₂.1 := pathArcList_in_unique (hLspec q hs1.2.1).1 hv.1 hv.2.1 hv.2.2
              (by have h : (e₁.1, z) = e₁ := Prod.ext rfl hz1.symm; rw [h]; exact hs1.2.2)
              (by have h : (e₂.1, z) = e₂ := Prod.ext rfl hz2.symm; rw [h]; exact hs2.2.2)
            exact Prod.ext hx (hz1.trans hz2.symm)
      have hu1 := Finset.card_union_le (S1' ∪ S2) S3
      have hu2 := Finset.card_union_le S1' S2
      change A.card ≤ maxEndLoad + flexLoad z + 2
      omega
  -- Build the greedy state by induction on any nodup sublist `L` of `allTasks`:
  have hbuild : ∀ (L : List Task), L.Nodup → (∀ p ∈ L, (bp p.1).segKind p.2 = 2) →
      ∃ (midOf : Task → List (Fin n)) (UsedArcs : Finset (Fin n × Fin n)) (flexLoad : Fin n → ℕ),
        -- (a) `midOf p` specs for `p ∈ L` (and `[]` outside `L`):
        (∀ p ∉ L, midOf p = []) ∧
        (∀ p ∈ L,
          (midOf p).length = (bp p.1).segLen p.2 - 1 ∧
          (midOf p).Nodup ∧
          (∀ z ∈ midOf p, z ∈ Spoke p.1) ∧
          (∀ e ∈ segArcs p (midOf p),
            (p.2 = (bp p.1).markSlot ∧ e = e_w p.1) ∨ (G₁.Adj e.1 e.2 ∧ e ∉ C0_arcs)) ∧
          (segArcs p (midOf p)).Nodup ∧
          (p.2 = (bp p.1).markSlot → e_w p.1 ∈ segArcs p (midOf p) ∧
            (e_w p.1).1 ∈ midOf p ∧ (e_w p.1).2 ∈ midOf p) ∧
          (p.2 ≠ (bp p.1).markSlot → (e_w p.1).1 ∉ midOf p ∧ (e_w p.1).2 ∉ midOf p)) ∧
        -- (b) Disjoint internal lists within the same hub:
        (∀ p₁ ∈ L, ∀ p₂ ∈ L, p₁ ≠ p₂ → p₁.1 = p₂.1 → ∀ z ∈ midOf p₁, z ∉ midOf p₂) ∧
        -- (c) Pairwise arc-disjointness across all `p₁ ≠ p₂ ∈ L`:
        (∀ p₁ ∈ L, ∀ p₂ ∈ L, p₁ ≠ p₂ → ∀ e ∈ segArcs p₁ (midOf p₁), e ∉ segArcs p₂ (midOf p₂)) ∧
        -- (d) `UsedArcs` = `C0_arcs` ∪ all `G₁`-arcs of `L`:
        (∀ e : Fin n × Fin n, e ∈ UsedArcs ↔
          e ∈ C0_arcs ∨ ∃ p ∈ L, e ∈ segArcs p (midOf p) ∧ ¬ (p.2 = (bp p.1).markSlot ∧ e = e_w p.1)) ∧
        -- (e) `flexLoad z` counts flexible (non-mark) internal uses of `z` in `L`, capped at `cap_load`:
        (∀ z : Fin n, flexLoad z ≤ cap_load) ∧
        (∀ z : Fin n, flexLoad z =
          (L.filter fun p => decide (z ∈ midOf p ∧ ¬ (p.2 = (bp p.1).markSlot ∧ (z = (e_w p.1).1 ∨ z = (e_w p.1).2)))).length) := by
    intro L
    induction L with
    | nil =>
      intro _ _
      refine ⟨fun _ => [], C0_arcs, fun _ => 0, fun _ _ => rfl,
        fun _ h => by simp at h, fun _ h => by simp at h, fun _ h => by simp at h,
        fun e => by simp, fun _ => Nat.zero_le _, fun _ => rfl⟩
    | cons p rest ih =>
      intro hnd hall
      have hnd' := List.nodup_cons.mp hnd
      have hp_kind : (bp p.1).segKind p.2 = 2 := hall p (List.mem_cons_self ..)
      have hrest_kind : ∀ q ∈ rest, (bp q.1).segKind q.2 = 2 :=
        fun q hq => hall q (List.mem_cons_of_mem p hq)
      obtain ⟨midOf, UsedArcs, flexLoad, hmid_out, hmid_spec, hmid_disj, harc_disj,
        hUsed_iff, hflex_le, hflex_eq⟩ := ih hnd'.2 hrest_kind
      have hUsed_deg : ∀ z : Fin n,
          (UsedArcs.filter fun e => e.1 = z).card ≤ 1 + maxEndLoad + flexLoad z + 2 ∧
          (UsedArcs.filter fun e => e.2 = z).card ≤ 1 + maxEndLoad + flexLoad z + 2 := by
        intro z
        have hG1d := hG1_deg_bound rest midOf flexLoad hnd'.2 hrest_kind
          (fun q hq => ⟨(hmid_spec q hq).2.1, (hmid_spec q hq).2.2.1⟩) hflex_eq z
        let G1A : Finset (Fin n × Fin n) := Finset.univ.filter fun e =>
          ∃ q ∈ rest, e ∈ segArcs q (midOf q) ∧ ¬ (q.2 = (bp q.1).markSlot ∧ e = e_w q.1)
        have hUeq : UsedArcs = C0_arcs ∪ G1A := by
          ext e; simp only [Finset.mem_union, hUsed_iff, G1A, Finset.mem_filter, Finset.mem_univ, true_and]
        rw [hUeq]
        constructor
        · have hsub : ((C0_arcs ∪ G1A).filter fun e => e.1 = z) ⊆
              (C0_arcs.filter fun e => e.1 = z) ∪ (G1A.filter fun e => e.1 = z) := by
            intro e he; simp at he ⊢; rcases he.1 with h | h <;> [exact Or.inl ⟨h, he.2⟩; exact Or.inr ⟨h, he.2⟩]
          have h1 := le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
          have h2 := hC0_out z
          have h3 : (G1A.filter fun e => e.1 = z).card ≤ maxEndLoad + flexLoad z + 2 := hG1d.1
          omega
        · have hsub : ((C0_arcs ∪ G1A).filter fun e => e.2 = z) ⊆
              (C0_arcs.filter fun e => e.2 = z) ∪ (G1A.filter fun e => e.2 = z) := by
            intro e he; simp at he ⊢; rcases he.1 with h | h <;> [exact Or.inl ⟨h, he.2⟩; exact Or.inr ⟨h, he.2⟩]
          have h1 := le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
          have h2 := hC0_in z
          have h3 : (G1A.filter fun e => e.2 = z).card ≤ maxEndLoad + flexLoad z + 2 := hG1d.2
          omega
      -- Set up `embed_one_connector_segment` for `p = ⟨w, i⟩`:
      let w := p.1
      let i := p.2
      let u := (bp w).segStart i
      let v := (bp w).segStart (bpNext (bp w) i)
      have huv : u ≠ v := by
        intro h; have h1 := (bp w).hstarts_inj h
        have h2 := (bp_hkind2_alt (bp w) i).mp hp_kind
        rw [← h1] at h2; exact h2 hp_kind
      let Sat : Finset (Fin n) := Finset.univ.filter fun z => flexLoad z = cap_load
      let hubInt : Finset (Fin n) :=
        (rest.filter fun q => decide (q.1 = w)).toFinset.biUnion fun q => (midOf q).toFinset
      let ForbVerts : Finset (Fin n) := Sat ∪ hubInt ∪ {u, v, (e_w w).1, (e_w w).2}
      -- Bound `Sat.card ≤ (h * maxHubInt) / cap_load`:
      have hSat_card : Sat.card ≤ (h * maxHubInt) / cap_load := by
        have hsum_flex : ∑ z : Fin n, flexLoad z ≤ h * maxHubInt := by
          have h1 : ∀ z : Fin n, flexLoad z ≤ (rest.filter fun q => decide (z ∈ midOf q)).length := by
            intro z; rw [hflex_eq z]
            -- Sublist of filter:
            have hle : ∀ (l : List Task) (P Q : Task → Bool),
                (∀ x, P x = true → Q x = true) → (l.filter P).length ≤ (l.filter Q).length := by
              intro l P Q hPQ
              induction l with
              | nil => simp
              | cons a t iht =>
                simp only [List.filter_cons]
                by_cases hP : P a = true
                · rw [hP, hPQ a hP]; simp; exact iht
                · have hPf : P a = false := Bool.eq_false_iff.mpr hP
                  rw [hPf]; cases Q a <;> simp <;> omega
            exact hle rest _ _ fun q hq => by simp at hq ⊢; exact hq.1
          have h2 : ∑ z : Fin n, (rest.filter fun q => decide (z ∈ midOf q)).length =
              ∑ q ∈ rest.toFinset, (midOf q).length := by
            have hswap : ∀ z : Fin n, (rest.filter fun q => decide (z ∈ midOf q)).length =
                ∑ q ∈ rest.toFinset, if z ∈ midOf q then 1 else 0 := by
              intro z
              rw [← List.toFinset_card_of_nodup (hnd'.2.filter _)]
              have hto : (rest.filter fun q => decide (z ∈ midOf q)).toFinset =
                  rest.toFinset.filter fun q => z ∈ midOf q := by
                ext q; simp
              rw [hto, Finset.card_filter]
            simp_rw [hswap]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun q hq => ?_
            rw [← Finset.card_filter]
            have hto : (Finset.univ.filter fun z : Fin n => z ∈ midOf q) = (midOf q).toFinset := by
              ext z; simp
            rw [hto, List.toFinset_card_of_nodup (hmid_spec q (List.mem_toFinset.mp hq)).2.1]
          have h3 : ∑ q ∈ rest.toFinset, (midOf q).length ≤ h * maxHubInt := by
            have hsub : rest.toFinset ⊆ allTasks.toFinset := fun q hq =>
              List.mem_toFinset.mpr ((hallTasks_mem q).mpr (hrest_kind q (List.mem_toFinset.mp hq)))
            have hlen_eq : ∀ q ∈ rest.toFinset, (midOf q).length = (bp q.1).segLen q.2 - 1 :=
              fun q hq => (hmid_spec q (List.mem_toFinset.mp hq)).1
            calc ∑ q ∈ rest.toFinset, (midOf q).length
                = ∑ q ∈ rest.toFinset, ((bp q.1).segLen q.2 - 1) := Finset.sum_congr rfl hlen_eq
              _ ≤ ∑ q ∈ allTasks.toFinset, ((bp q.1).segLen q.2 - 1) :=
                  Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => Nat.zero_le _
              _ = ∑ w' : Fin h, ∑ i' ∈ Finset.univ.filter (fun i' : Fin (bp w').numSegs => (bp w').segKind i' = 2),
                    ((bp w').segLen i' - 1) := by
                  have hpart : allTasks.toFinset =
                      Finset.univ.biUnion fun w' : Fin h =>
                        (Finset.univ.filter fun i' : Fin (bp w').numSegs => (bp w').segKind i' = 2).image
                          fun i' => (⟨w', i'⟩ : Task) := by
                    ext ⟨w', i'⟩
                    simp only [List.mem_toFinset, hallTasks_mem, Finset.mem_biUnion, Finset.mem_univ,
                      true_and, Finset.mem_image, Finset.mem_filter]
                    constructor
                    · intro hk; exact ⟨w', i', hk, rfl⟩
                    · rintro ⟨w'', i'', hk, heq⟩; cases heq; exact hk
                  rw [hpart, Finset.sum_biUnion]
                  · refine Finset.sum_congr rfl fun w' _ => ?_
                    rw [Finset.sum_image (fun a _ b _ h => by cases h; rfl)]
                  · intro w₁ _ w₂ _ hne
                    change Disjoint _ _
                    rw [Finset.disjoint_left]
                    intro q h1 h2
                    rcases Finset.mem_image.mp h1 with ⟨_, _, rfl⟩
                    rcases Finset.mem_image.mp h2 with ⟨_, _, heq⟩
                    exact hne (congrArg Sigma.fst heq).symm
              _ ≤ ∑ _w' : Fin h, maxHubInt := Finset.sum_le_sum fun w' _ => hHubInt w'
              _ = h * maxHubInt := by simp
          calc ∑ z : Fin n, flexLoad z
              ≤ ∑ z : Fin n, (rest.filter fun q => decide (z ∈ midOf q)).length :=
                Finset.sum_le_sum fun z _ => h1 z
            _ = ∑ q ∈ rest.toFinset, (midOf q).length := h2
            _ ≤ h * maxHubInt := h3
        have hmul : Sat.card * cap_load ≤ ∑ z : Fin n, flexLoad z := by
          calc Sat.card * cap_load = ∑ _z ∈ Sat, cap_load := by simp
            _ = ∑ z ∈ Sat, flexLoad z :=
                Finset.sum_congr rfl fun z hz => (Finset.mem_filter.mp hz).2.symm
            _ ≤ ∑ z : Fin n, flexLoad z := Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
        exact (Nat.le_div_iff_mul_le hcap_pos).mpr (le_trans hmul hsum_flex)
      -- Bound `hubInt.card + ((bp w).segLen i - 1) ≤ maxHubInt`:
      have hhub_plus_L : hubInt.card + (bp w).segLen i ≤ maxHubInt + 1 := by
        have hL_ge : 2 ≤ (bp w).segLen i := (bp w).hconn_len_ge i hp_kind
        let doneIdx : Finset (Fin (bp w).numSegs) :=
          (Finset.univ.filter fun j : Fin (bp w).numSegs => (⟨w, j⟩ : Task) ∈ rest)
        have hi_not : i ∉ doneIdx := by simp [doneIdx, i, w, hnd'.1]
        have hsub_all : insert i doneIdx ⊆
            Finset.univ.filter fun j : Fin (bp w).numSegs => (bp w).segKind j = 2 := by
          intro j hj
          rcases Finset.mem_insert.mp hj with rfl | hd
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp_kind⟩
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrest_kind ⟨w, j⟩ (Finset.mem_filter.mp hd).2⟩
        have hhub_le : hubInt.card ≤ ∑ j ∈ doneIdx, ((bp w).segLen j - 1) := by
          have h1 : hubInt.card ≤ ∑ q ∈ (rest.filter fun q => decide (q.1 = w)).toFinset, (midOf q).toFinset.card :=
            Finset.card_biUnion_le
          have h2 : ∑ q ∈ (rest.filter fun q => decide (q.1 = w)).toFinset, (midOf q).toFinset.card =
              ∑ j ∈ doneIdx, ((bp w).segLen j - 1) := by
            refine Finset.sum_bij (fun q hq => by
              have hqw : q.1 = w := by simp at hq; exact hq.2
              exact hqw ▸ q.2) ?_ ?_ ?_ ?_
            · intro ⟨w', j⟩ hq
              simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq] at hq
              rcases hq with ⟨hmem, rfl⟩
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem⟩
            · intro ⟨w₁, j₁⟩ hq₁ ⟨w₂, j₂⟩ hq₂ heq
              simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq] at hq₁ hq₂
              rcases hq₁ with ⟨_, rfl⟩; rcases hq₂ with ⟨_, rfl⟩
              simp at heq; subst heq; rfl
            · intro j hj
              refine ⟨⟨w, j⟩, ?_, rfl⟩
              simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
              exact ⟨(Finset.mem_filter.mp hj).2, trivial⟩
            · intro ⟨w', j⟩ hq
              simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq] at hq
              rcases hq with ⟨hmem, rfl⟩
              rw [List.toFinset_card_of_nodup (hmid_spec ⟨w, j⟩ hmem).2.1, (hmid_spec ⟨w, j⟩ hmem).1]
          omega
        have hsum_le : ((bp w).segLen i - 1) + ∑ j ∈ doneIdx, ((bp w).segLen j - 1) ≤ maxHubInt := by
          rw [← Finset.sum_insert (f := fun j => (bp w).segLen j - 1) hi_not]
          exact le_trans (Finset.sum_le_sum_of_subset_of_nonneg hsub_all fun _ _ _ => Nat.zero_le _) (hHubInt w)
        omega
      have hForb_room : ForbVerts.card + (bp w).segLen i +
          (1 + maxEndLoad + cap_load + 2) + (1 + maxEndLoad + cap_load + 2) + 2 < M_min := by
        have hF_le : ForbVerts.card ≤ Sat.card + hubInt.card + 4 := by
          have h1 : ForbVerts.card ≤ (Sat ∪ hubInt).card + ({u, v, (e_w w).1, (e_w w).2} : Finset (Fin n)).card :=
            Finset.card_union_le (Sat ∪ hubInt) {u, v, (e_w w).1, (e_w w).2}
          have h2 := Finset.card_union_le Sat hubInt
          have h3 : ({u, v, (e_w w).1, (e_w w).2} : Finset (Fin n)).card ≤ 4 :=
            le_trans (Finset.card_insert_le _ _)
              (Nat.add_le_add_right (le_trans (Finset.card_insert_le _ _)
                (Nat.add_le_add_right (le_trans (Finset.card_insert_le _ _) (by simp)) 1)) 1)
          omega
        have := hSat_card; have := hhub_plus_L; have := hroom
        omega
      -- Invoke `embed_one_connector_segment`:
      let isMark : Bool := decide (i = (bp w).markSlot)
      have hL_cond : if isMark then 11 ≤ (bp w).segLen i else 2 ≤ (bp w).segLen i := by
        dsimp only [isMark]
        by_cases hm : i = (bp w).markSlot
        · simp only [hm, decide_true, ↓reduceIte]; exact (bp w).hmark_len
        · simp only [hm, decide_false, Bool.false_eq_true, ↓reduceIte]; exact (bp w).hconn_len_ge i hp_kind
      have hux : u ≠ (e_w w).1 := fun h => hstart_not_spoke w i (by change u ∈ Spoke w; rw [h]; exact (he_w_spoke w).1)
      have hvy : v ≠ (e_w w).2 := fun h => hstart_not_spoke w (bpNext (bp w) i) (by change v ∈ Spoke w; rw [h]; exact (he_w_spoke w).2)
      obtain ⟨mid, hmid_len, hmid_nd, hmid_mem, hmid_arcs, hmid_arc_nd, hmid_mark⟩ :=
        embed_one_connector_segment G₁ (Spoke w) M_min
          (1 + maxEndLoad + cap_load + 2) (1 + maxEndLoad + cap_load + 2)
          (fun a b hab => hconn a b w hab) UsedArcs ForbVerts u v huv
          (Finset.mem_union_right _ (by simp)) (Finset.mem_union_right _ (by simp))
          (le_trans (hUsed_deg u).1 (by have := hflex_le u; omega))
          (fun z _ _ => le_trans (hUsed_deg z).1 (by have := hflex_le z; omega))
          (le_trans (hUsed_deg v).2 (by have := hflex_le v; omega))
          ((bp w).segLen i) isMark hL_cond (e_w w).1 (e_w w).2 (he_w_ne w)
          (he_w_spoke w).1 (he_w_spoke w).2
          (Finset.mem_union_right _ (by simp)) (Finset.mem_union_right _ (by simp))
          hux hvy
          (le_trans (hUsed_deg (e_w w).1).2 (by have := hflex_le (e_w w).1; omega))
          (le_trans (hUsed_deg (e_w w).2).1 (by have := hflex_le (e_w w).2; omega))
          hForb_room
      -- Update state `(midOf', UsedArcs', flexLoad')`:
      let midOf' : Task → List (Fin n) := fun q => if q = p then mid else midOf q
      let newG1Arcs : Finset (Fin n × Fin n) :=
        (segArcs p mid).toFinset.filter fun e => ¬ (i = (bp w).markSlot ∧ e = e_w w)
      let UsedArcs' : Finset (Fin n × Fin n) := UsedArcs ∪ newG1Arcs
      let isFlexInP (z : Fin n) : Bool :=
        decide (z ∈ mid ∧ ¬ (i = (bp w).markSlot ∧ (z = (e_w w).1 ∨ z = (e_w w).2)))
      let flexLoad' : Fin n → ℕ := fun z => flexLoad z + if isFlexInP z then 1 else 0
      -- Verify all invariants `(a)-(e)` for `(midOf', UsedArcs', flexLoad')`:
      have hmid_out' : ∀ q ∉ p :: rest, midOf' q = [] := by
        intro q hq
        have hqp : q ≠ p := fun h => hq (h ▸ List.mem_cons_self ..)
        have hqr : q ∉ rest := fun h => hq (List.mem_cons_of_mem p h)
        simp only [midOf', hqp, ↓reduceIte]
        exact hmid_out q hqr
      have hmid_spec' : ∀ q ∈ p :: rest,
          (midOf' q).length = (bp q.1).segLen q.2 - 1 ∧
          (midOf' q).Nodup ∧
          (∀ z ∈ midOf' q, z ∈ Spoke q.1) ∧
          (∀ e ∈ segArcs q (midOf' q),
            (q.2 = (bp q.1).markSlot ∧ e = e_w q.1) ∨ (G₁.Adj e.1 e.2 ∧ e ∉ C0_arcs)) ∧
          (segArcs q (midOf' q)).Nodup ∧
          (q.2 = (bp q.1).markSlot → e_w q.1 ∈ segArcs q (midOf' q) ∧
            (e_w q.1).1 ∈ midOf' q ∧ (e_w q.1).2 ∈ midOf' q) ∧
          (q.2 ≠ (bp q.1).markSlot → (e_w q.1).1 ∉ midOf' q ∧ (e_w q.1).2 ∉ midOf' q) := by
        intro q hq
        rcases List.mem_cons.mp hq with rfl | hqr
        · simp only [midOf', ↓reduceIte]
          refine ⟨hmid_len, hmid_nd, fun z hz => (hmid_mem z hz).1, fun e he => ?_, hmid_arc_nd,
            fun hm => hmid_mark (by simp [isMark, i, w, hm]), fun hnm => ?_⟩
          · rcases hmid_arcs e he with ⟨hmk, heq⟩ | ⟨hG, hnu⟩
            · exact Or.inl ⟨by simpa [isMark] using hmk, heq⟩
            · exact Or.inr ⟨hG, fun hc => hnu ((hUsed_iff e).mpr (Or.inl hc))⟩
          · have hisf : isMark = false := by simp [isMark, i, w, hnm]
            constructor
            · intro hmem
              rcases (hmid_mem _ hmem).2 with hnf | ⟨ht, _⟩
              · exact hnf (Finset.mem_union_right _ (by simp [w]))
              · rw [hisf] at ht; exact Bool.false_ne_true ht
            · intro hmem
              rcases (hmid_mem _ hmem).2 with hnf | ⟨ht, _⟩
              · exact hnf (Finset.mem_union_right _ (by simp [w]))
              · rw [hisf] at ht; exact Bool.false_ne_true ht
        · have hqp : q ≠ p := fun h => hnd'.1 (h ▸ hqr)
          simp only [midOf', hqp, ↓reduceIte]
          exact hmid_spec q hqr
      have hmid_disj_p_rest : ∀ q ∈ rest, p.1 = q.1 → ∀ z ∈ mid, z ∉ midOf q := by
        intro q hq hw_eq z hz₁ hz₂
        have hz_hub : z ∈ hubInt := Finset.mem_biUnion.mpr ⟨q,
          List.mem_toFinset.mpr (List.mem_filter.mpr ⟨hq, by simp [w, hw_eq.symm]⟩),
          List.mem_toFinset.mpr hz₂⟩
        rcases (hmid_mem z hz₁).2 with hnf | ⟨hmk, hxy_z⟩
        · exact hnf (Finset.mem_union_left _ (Finset.mem_union_right _ hz_hub))
        · have him : p.2 = (bp p.1).markSlot := by simpa [isMark, i, w] using hmk
          have hqnm : q.2 ≠ (bp q.1).markSlot := by
            intro hqm
            have hqp : p = q := by
              rcases p with ⟨pw, pi⟩; rcases q with ⟨qw, qi⟩
              dsimp only at hw_eq him hqm; subst hw_eq
              rw [him, ← hqm]
            exact hnd'.1 (hqp ▸ hq)
          have hnot := (hmid_spec q hq).2.2.2.2.2.2 hqnm
          rcases hxy_z with rfl | rfl
          · exact hnot.1 (by simpa [w, hw_eq] using hz₂)
          · exact hnot.2 (by simpa [w, hw_eq] using hz₂)
      have hmid_disj' : ∀ q₁ ∈ p :: rest, ∀ q₂ ∈ p :: rest, q₁ ≠ q₂ → q₁.1 = q₂.1 →
          ∀ z ∈ midOf' q₁, z ∉ midOf' q₂ := by
        intro q₁ hq₁ q₂ hq₂ hne hw_eq z hz₁ hz₂
        rcases List.mem_cons.mp hq₁ with h1eq | h1 <;> rcases List.mem_cons.mp hq₂ with h2eq | h2
        · exact hne (h1eq.trans h2eq.symm)
        · have h2p : q₂ ≠ p := fun h => hnd'.1 (h ▸ h2)
          rw [h1eq] at hz₁ hw_eq
          simp only [midOf', ↓reduceIte, h2p] at hz₁ hz₂
          exact hmid_disj_p_rest q₂ h2 hw_eq z hz₁ hz₂
        · have h1p : q₁ ≠ p := fun h => hnd'.1 (h ▸ h1)
          rw [h2eq] at hz₂ hw_eq
          simp only [midOf', ↓reduceIte, h1p] at hz₁ hz₂
          exact hmid_disj_p_rest q₁ h1 hw_eq.symm z hz₂ hz₁
        · have h1p : q₁ ≠ p := fun h => hnd'.1 (h ▸ h1)
          have h2p : q₂ ≠ p := fun h => hnd'.1 (h ▸ h2)
          simp only [midOf', h1p, h2p, ↓reduceIte] at hz₁ hz₂
          exact hmid_disj q₁ h1 q₂ h2 hne hw_eq z hz₁ hz₂
      have harc_disj_p_rest : ∀ q ∈ rest, ∀ e ∈ segArcs p mid, e ∉ segArcs q (midOf q) := by
        intro q hq e he1 he2
        rcases hmid_arcs e he1 with ⟨hmk, heq⟩ | ⟨hG, hnu⟩
        · have him : p.2 = (bp p.1).markSlot := by simpa [isMark, i, w] using hmk
          rcases (hmid_spec q hq).2.2.2.1 e he2 with ⟨hqm, heq2⟩ | ⟨hG2, _⟩
          · have hw_eq : p.1 = q.1 := he_w_inj (heq.symm.trans heq2)
            have hqp : p = q := by
              rcases p with ⟨pw, pi⟩; rcases q with ⟨qw, qi⟩
              dsimp only at hw_eq him hqm; subst hw_eq
              rw [him, ← hqm]
            exact hnd'.1 (hqp ▸ hq)
          · rw [heq] at hG2; exact he_w_not_G1 w hG2
        · have hnotmark : ¬ (q.2 = (bp q.1).markSlot ∧ e = e_w q.1) := by
            rintro ⟨_, rfl⟩; exact he_w_not_G1 q.1 hG
          exact hnu ((hUsed_iff e).mpr (Or.inr ⟨q, hq, he2, hnotmark⟩))
      have harc_disj' : ∀ q₁ ∈ p :: rest, ∀ q₂ ∈ p :: rest, q₁ ≠ q₂ →
          ∀ e ∈ segArcs q₁ (midOf' q₁), e ∉ segArcs q₂ (midOf' q₂) := by
        intro q₁ hq₁ q₂ hq₂ hne e he₁ he₂
        rcases List.mem_cons.mp hq₁ with h1eq | h1 <;> rcases List.mem_cons.mp hq₂ with h2eq | h2
        · exact hne (h1eq.trans h2eq.symm)
        · have h2p : q₂ ≠ p := fun h => hnd'.1 (h ▸ h2)
          rw [h1eq] at he₁
          simp only [midOf', ↓reduceIte, h2p] at he₁ he₂
          exact harc_disj_p_rest q₂ h2 e he₁ he₂
        · have h1p : q₁ ≠ p := fun h => hnd'.1 (h ▸ h1)
          rw [h2eq] at he₂
          simp only [midOf', ↓reduceIte, h1p] at he₁ he₂
          exact harc_disj_p_rest q₁ h1 e he₂ he₁
        · have h1p : q₁ ≠ p := fun h => hnd'.1 (h ▸ h1)
          have h2p : q₂ ≠ p := fun h => hnd'.1 (h ▸ h2)
          simp only [midOf', h1p, h2p, ↓reduceIte] at he₁ he₂
          exact harc_disj q₁ h1 q₂ h2 hne e he₁ he₂
      have hUsed_iff' : ∀ e : Fin n × Fin n, e ∈ UsedArcs' ↔
          e ∈ C0_arcs ∨ ∃ q ∈ p :: rest, e ∈ segArcs q (midOf' q) ∧
            ¬ (q.2 = (bp q.1).markSlot ∧ e = e_w q.1) := by
        intro e
        simp only [UsedArcs', newG1Arcs, Finset.mem_union, Finset.mem_filter, List.mem_toFinset, hUsed_iff]
        constructor
        · rintro ((hC | ⟨q, hq, heq, hnm⟩) | ⟨hep, hnm⟩)
          · exact Or.inl hC
          · have hqp : q ≠ p := fun h => hnd'.1 (h ▸ hq)
            exact Or.inr ⟨q, List.mem_cons_of_mem p hq, by simpa [midOf', hqp] using heq, hnm⟩
          · exact Or.inr ⟨p, List.mem_cons_self .., by simpa [midOf'] using hep, hnm⟩
        · rintro (hC | ⟨q, hq, heq, hnm⟩)
          · exact Or.inl (Or.inl hC)
          · rcases List.mem_cons.mp hq with rfl | hqr
            · exact Or.inr ⟨by simpa [midOf'] using heq, hnm⟩
            · have hqp : q ≠ p := fun h => hnd'.1 (h ▸ hqr)
              exact Or.inl (Or.inr ⟨q, hqr, by simpa [midOf', hqp] using heq, hnm⟩)
      have hflex_le' : ∀ z : Fin n, flexLoad' z ≤ cap_load := by
        intro z
        dsimp only [flexLoad']
        by_cases hf : isFlexInP z = true
        · simp only [hf, ↓reduceIte]
          simp only [isFlexInP, decide_eq_true_eq] at hf
          have hnf : z ∉ ForbVerts := by
            rcases (hmid_mem z hf.1).2 with hnf | ⟨hmk, hxy⟩
            · exact hnf
            · exfalso; exact hf.2 ⟨by simpa [isMark, i, w] using hmk, hxy⟩
          have hnsat : flexLoad z ≠ cap_load := fun heq =>
            hnf (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq⟩)))
          have := hflex_le z; omega
        · have hff : isFlexInP z = false := Bool.eq_false_iff.mpr hf
          rw [hff]; simp [hflex_le z]
      have hflex_eq' : ∀ z : Fin n, flexLoad' z =
          ((p :: rest).filter fun q =>
            decide (z ∈ midOf' q ∧ ¬ (q.2 = (bp q.1).markSlot ∧ (z = (e_w q.1).1 ∨ z = (e_w q.1).2)))).length := by
        intro z
        dsimp only [flexLoad']
        rw [List.filter_cons]
        have hrest_flt : (rest.filter fun q =>
            decide (z ∈ midOf' q ∧ ¬ (q.2 = (bp q.1).markSlot ∧ (z = (e_w q.1).1 ∨ z = (e_w q.1).2)))) =
            (rest.filter fun q =>
            decide (z ∈ midOf q ∧ ¬ (q.2 = (bp q.1).markSlot ∧ (z = (e_w q.1).1 ∨ z = (e_w q.1).2)))) := by
          refine List.filter_congr fun q hq => ?_
          have hqp : q ≠ p := fun h => hnd'.1 (h ▸ hq)
          simp [midOf', hqp]
        rw [hrest_flt, hflex_eq z]
        have hp_dec : decide (z ∈ midOf' p ∧ ¬ (p.2 = (bp p.1).markSlot ∧ (z = (e_w p.1).1 ∨ z = (e_w p.1).2))) =
            isFlexInP z := by
          simp [midOf', isFlexInP, i, w]
        rw [hp_dec]
        cases isFlexInP z <;> simp [Nat.add_comm]
      exact ⟨midOf', UsedArcs', flexLoad', hmid_out', hmid_spec', hmid_disj', harc_disj',
        hUsed_iff', hflex_le', hflex_eq'⟩
  -- Apply `hbuild` to `allTasks`:
  obtain ⟨midOf, UsedArcs, flexLoad, _, hmid_spec, hmid_disj, harc_disj, _, hflex_le, hflex_eq⟩ :=
    hbuild allTasks hallTasks_nd (fun p hp => (hallTasks_mem p).mp hp)
  -- Helper: segment validity for any `w, i` with `(bp w).segKind i = 2`:
  have hseg_valid : ∀ (w : Fin h) (i : Fin (bp w).numSegs), (bp w).segKind i = 2 →
      (bp w).segStart i ≠ (bp w).segStart (bpNext (bp w) i) ∧
      (bp w).segStart i ∉ midOf ⟨w, i⟩ ∧
      (bp w).segStart (bpNext (bp w) i) ∉ midOf ⟨w, i⟩ := by
    intro w i hk
    have hmem : (⟨w, i⟩ : Task) ∈ allTasks := (hallTasks_mem ⟨w, i⟩).mpr hk
    refine ⟨?_, fun hm => hstart_not_spoke w i ((hmid_spec _ hmem).2.2.1 _ hm),
      fun hm => hstart_not_spoke w (bpNext (bp w) i) ((hmid_spec _ hmem).2.2.1 _ hm)⟩
    intro heq
    have h1 := (bp w).hstarts_inj heq
    have h2 := (bp_hkind2_alt (bp w) i).mp hk
    rw [← h1] at h2; exact h2 hk
  -- Construct `R_paths w` and `R_int w` for each hub `w : Fin h`:
  let R_paths : Fin h → Digraph (Fin n) := fun w => {
    Adj := fun a b => ∃ i : Fin (bp w).numSegs, (bp w).segKind i = 2 ∧
      (a, b) ∈ segArcs ⟨w, i⟩ (midOf ⟨w, i⟩)
    loopless := by
      intro v ⟨i, hk, hmem⟩
      have hv := hseg_valid w i hk
      have hnd := (hmid_spec ⟨w, i⟩ ((hallTasks_mem _).mpr hk)).2.1
      obtain ⟨p, hp_inj, _, _, _, hcov⟩ := pathArcList_to_fin_path
        ((bp w).segStart i) ((bp w).segStart (bpNext (bp w) i)) (midOf ⟨w, i⟩) hnd hv.1 hv.2.1 hv.2.2
      rcases hcov (v, v) hmem with ⟨idx, heq⟩
      have hp_eq := hp_inj ((congrArg Prod.fst heq).symm.trans (congrArg Prod.snd heq))
      have hval := Fin.mk.inj hp_eq
      omega
  }
  let R_int : Fin h → Finset (Fin n) := fun w =>
    (Finset.univ.filter fun i : Fin (bp w).numSegs => (bp w).segKind i = 2).biUnion
      fun i => (midOf ⟨w, i⟩).toFinset
  refine ⟨R_paths, R_int, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- (1) Every arc of `R_paths w` is `e_w w` or in `G₁ \ C0_arcs`:
    intro w u v ⟨i, hk, hmem⟩
    rcases (hmid_spec ⟨w, i⟩ ((hallTasks_mem _).mpr hk)).2.2.2.1 (u, v) hmem with ⟨_, heq⟩ | hG
    · exact Or.inl heq
    · exact Or.inr hG
  · -- (2) `R_paths w` contains the planted mark `e_w w`:
    intro w
    have hk := (bp w).hmark_kind
    exact ⟨(bp w).markSlot, hk, ((hmid_spec ⟨w, (bp w).markSlot⟩ ((hallTasks_mem _).mpr hk)).2.2.2.2.2.1 rfl).1⟩
  · -- (3) Pairwise arc-disjoint across distinct hubs:
    intro w₁ w₂ u v hne ⟨i₁, hk₁, h1⟩ ⟨i₂, hk₂, h2⟩
    have hpne : (⟨w₁, i₁⟩ : Task) ≠ ⟨w₂, i₂⟩ := fun h => hne (congrArg Sigma.fst h)
    exact harc_disj ⟨w₁, i₁⟩ ((hallTasks_mem _).mpr hk₁) ⟨w₂, i₂⟩ ((hallTasks_mem _).mpr hk₂) hpne (u, v) h1 h2
  · -- (4a) `R_int w ⊆ Spoke w`:
    intro w z hz
    rcases Finset.mem_biUnion.mp hz with ⟨i, hi, hzm⟩
    exact (hmid_spec ⟨w, i⟩ ((hallTasks_mem _).mpr (Finset.mem_filter.mp hi).2)).2.2.1 z (List.mem_toFinset.mp hzm)
  · -- (4b) `(R_int w).card = ∑_{kind=2} (segLen - 1)`:
    intro w
    rw [Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun i hi => ?_
      have hk := (Finset.mem_filter.mp hi).2
      have hs := hmid_spec ⟨w, i⟩ ((hallTasks_mem _).mpr hk)
      rw [List.toFinset_card_of_nodup hs.2.1, hs.1]
    · intro i₁ hi₁ i₂ hi₂ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro z hz1 hz2
      have hk1 := (Finset.mem_filter.mp hi₁).2
      have hk2 := (Finset.mem_filter.mp hi₂).2
      have hpne : (⟨w, i₁⟩ : Task) ≠ ⟨w, i₂⟩ := fun h => hne (by cases h; rfl)
      exact hmid_disj ⟨w, i₁⟩ ((hallTasks_mem _).mpr hk1) ⟨w, i₂⟩ ((hallTasks_mem _).mpr hk2)
        hpne rfl z (List.mem_toFinset.mp hz1) (List.mem_toFinset.mp hz2)
  · -- (5) `IsDirectedPathCollection (R_paths w) (bpSegEndpoints (bp w) 2) (R_int w ∪ image segStart)`:
    intro w
    let cov := R_int w ∪ Finset.univ.image (bp w).segStart
    have hnot_start : ∀ i : Fin (bp w).numSegs, (bp w).segKind i = 2 →
        ∀ z ∈ midOf ⟨w, i⟩, ∀ j, z ≠ (bp w).segStart j := by
      intro i hk z hz j heq
      have hsp := (hmid_spec ⟨w, i⟩ ((hallTasks_mem _).mpr hk)).2.2.1 z hz
      exact hstart_not_spoke w j (heq ▸ hsp)
    refine ⟨?_, ?_, ?_, ?_⟩
    · -- (5.1) Endpoints of every arc lie in `cov`:
      intro a b ⟨i, hk, hmem⟩
      constructor
      · rcases pathArcList_mem_fst hmem with rfl | hm
        · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)
        · exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩,
            List.mem_toFinset.mpr hm⟩)
      · rcases pathArcList_mem_snd hmem with hm | rfl
        · exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩,
            List.mem_toFinset.mpr hm⟩)
        · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨bpNext (bp w) i, Finset.mem_univ _, rfl⟩)
    · -- (5.2) Exact out-degree and in-degree on `cov`:
      intro x hx
      rcases Finset.mem_union.mp hx with hx_int | hx_st
      · -- Case `x ∈ R_int w`:
        rcases Finset.mem_biUnion.mp hx_int with ⟨i, hi, hxm⟩
        have hk := (Finset.mem_filter.mp hi).2
        have hxm' : x ∈ midOf ⟨w, i⟩ := List.mem_toFinset.mp hxm
        have hno_fin : ¬ ∃ a len, (a, x, len) ∈ bpSegEndpoints (bp w) 2 := by
          rintro ⟨a, len, hep⟩
          rcases Finset.mem_image.mp hep with ⟨j, _, heq⟩
          have hx_eq : (bp w).segStart (bpNext (bp w) j) = x := congrArg (fun t => t.2.1) heq
          exact hnot_start i hk x hxm' (bpNext (bp w) j) hx_eq.symm
        have hno_st : ¬ ∃ b len, (x, b, len) ∈ bpSegEndpoints (bp w) 2 := by
          rintro ⟨b, len, hep⟩
          rcases Finset.mem_image.mp hep with ⟨j, _, heq⟩
          have hx_eq : (bp w).segStart j = x := congrArg Prod.fst heq
          exact hnot_start i hk x hxm' j hx_eq.symm
        simp only [hno_fin, hno_st, ↓reduceIte]
        have hv := hseg_valid w i hk
        have hnd := (hmid_spec ⟨w, i⟩ ((hallTasks_mem _).mpr hk)).2.1
        obtain ⟨_, _, hmid_oi⟩ := pathArcList_exists_out_in hnd hv.1 hv.2.1 hv.2.2
        rcases hmid_oi x hxm' with ⟨⟨y₀, hy₀⟩, ⟨x₀, hx₀⟩⟩
        constructor
        · -- `outDeg x = 1`:
          have hset : (Finset.univ.filter fun y => (R_paths w).Adj x y) = {y₀} := by
            ext y; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
            constructor
            · rintro ⟨j, hkj, hyj⟩
              have hj_eq : j = i := by
                by_contra hne
                rcases pathArcList_mem_fst hyj with hst | hm
                · exact hnot_start i hk x hxm' j hst
                · have hpne : (⟨w, i⟩ : Task) ≠ ⟨w, j⟩ := fun h => hne (by cases h; rfl)
                  exact hmid_disj ⟨w, i⟩ ((hallTasks_mem _).mpr hk) ⟨w, j⟩ ((hallTasks_mem _).mpr hkj) hpne rfl x hxm' hm
              subst hj_eq
              exact pathArcList_out_unique hnd hv.1 hv.2.1 hv.2.2 hyj hy₀
            · rintro rfl; exact ⟨i, hk, hy₀⟩
          have hcard : (R_paths w).outDeg x = (Finset.univ.filter fun y => (R_paths w).Adj x y).card := by
            unfold Digraph.outDeg; congr 1; ext y; simp
          rw [hcard, hset, Finset.card_singleton]
        · -- `inDeg x = 1`:
          have hset : (Finset.univ.filter fun y => (R_paths w).Adj y x) = {x₀} := by
            ext y; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
            constructor
            · rintro ⟨j, hkj, hxj⟩
              have hj_eq : j = i := by
                by_contra hne
                rcases pathArcList_mem_snd hxj with hm | hfin
                · have hpne : (⟨w, i⟩ : Task) ≠ ⟨w, j⟩ := fun h => hne (by cases h; rfl)
                  exact hmid_disj ⟨w, i⟩ ((hallTasks_mem _).mpr hk) ⟨w, j⟩ ((hallTasks_mem _).mpr hkj) hpne rfl x hxm' hm
                · exact hnot_start i hk x hxm' (bpNext (bp w) j) hfin
              subst hj_eq
              exact pathArcList_in_unique hnd hv.1 hv.2.1 hv.2.2 hxj hx₀
            · rintro rfl; exact ⟨i, hk, hx₀⟩
          have hcard : (R_paths w).inDeg x = (Finset.univ.filter fun y => (R_paths w).Adj y x).card := by
            unfold Digraph.inDeg; congr 1; ext y; simp
          rw [hcard, hset, Finset.card_singleton]
      · -- Case `x = (bp w).segStart j`:
        rcases Finset.mem_image.mp hx_st with ⟨j, _, rfl⟩
        by_cases hkj : (bp w).segKind j = 2
        · -- Start of a connector segment `j`: `outDeg = 1`, `inDeg = 0`!
          have hno_fin : ¬ ∃ a len, (a, (bp w).segStart j, len) ∈ bpSegEndpoints (bp w) 2 := by
            rintro ⟨a, len, hep⟩
            rcases Finset.mem_image.mp hep with ⟨k, hk_flt, heq⟩
            have hkk := (Finset.mem_filter.mp hk_flt).2
            have hnxt : bpNext (bp w) k = j := (bp w).hstarts_inj (congrArg (fun t => t.2.1) heq)
            have hne2 := (bp_hkind2_alt (bp w) k).mp hkk
            rw [hnxt] at hne2; exact hne2 hkj
          have hyes_st : ∃ b len, ((bp w).segStart j, b, len) ∈ bpSegEndpoints (bp w) 2 :=
            ⟨(bp w).segStart (bpNext (bp w) j), (bp w).segLen j,
              Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hkj⟩, rfl⟩⟩
          simp only [hno_fin, hyes_st, ↓reduceIte]
          have hv := hseg_valid w j hkj
          have hnd := (hmid_spec ⟨w, j⟩ ((hallTasks_mem _).mpr hkj)).2.1
          obtain ⟨⟨y₀, hy₀⟩, _, _⟩ := pathArcList_exists_out_in hnd hv.1 hv.2.1 hv.2.2
          constructor
          · have hset : (Finset.univ.filter fun y => (R_paths w).Adj ((bp w).segStart j) y) = {y₀} := by
              ext y; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
              constructor
              · rintro ⟨k, hkk, hyk⟩
                rcases pathArcList_mem_fst hyk with hst | hm
                · have hkj_eq : j = k := (bp w).hstarts_inj hst
                  subst hkj_eq
                  exact pathArcList_out_unique hnd hv.1 hv.2.1 hv.2.2 hyk hy₀
                · exact absurd rfl (hnot_start k hkk _ hm j)
              · rintro rfl; exact ⟨j, hkj, hy₀⟩
            have hcard : (R_paths w).outDeg ((bp w).segStart j) =
                (Finset.univ.filter fun y => (R_paths w).Adj ((bp w).segStart j) y).card := by
              unfold Digraph.outDeg; congr 1; ext y; simp
            rw [hcard, hset, Finset.card_singleton]
          · have hset : (Finset.univ.filter fun y => (R_paths w).Adj y ((bp w).segStart j)) = ∅ := by
              ext y; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
              rintro ⟨k, hkk, hxk⟩
              rcases pathArcList_mem_snd hxk with hm | hfin
              · exact hnot_start k hkk _ hm j rfl
              · have hnxt : j = bpNext (bp w) k := (bp w).hstarts_inj hfin
                have hne2 := (bp_hkind2_alt (bp w) k).mp hkk
                rw [← hnxt] at hne2; exact hne2 hkj
            have hcard : (R_paths w).inDeg ((bp w).segStart j) =
                (Finset.univ.filter fun y => (R_paths w).Adj y ((bp w).segStart j)).card := by
              unfold Digraph.inDeg; congr 1; ext y; simp
            rw [hcard, hset, Finset.card_empty]
        · -- Finish of connector segment `k = bpPrev (bp w) j`: `outDeg = 0`, `inDeg = 1`!
          let k := bpPrev (bp w) j
          have hkk : (bp w).segKind k = 2 := (bp_hkind2_alt (bp w) k).mpr (by rwa [bpNext_bpPrev])
          have hyes_fin : ∃ a len, (a, (bp w).segStart j, len) ∈ bpSegEndpoints (bp w) 2 :=
            ⟨(bp w).segStart k, (bp w).segLen k,
              Finset.mem_image.mpr ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hkk⟩, by
                simp only [bpSegTriple, k, bpNext_bpPrev]⟩⟩
          have hno_st : ¬ ∃ b len, ((bp w).segStart j, b, len) ∈ bpSegEndpoints (bp w) 2 := by
            rintro ⟨b, len, hep⟩
            rcases Finset.mem_image.mp hep with ⟨k', hk'_flt, heq⟩
            have hkj_eq : k' = j := (bp w).hstarts_inj (congrArg Prod.fst heq)
            subst hkj_eq; exact hkj (Finset.mem_filter.mp hk'_flt).2
          simp only [hyes_fin, hno_st, ↓reduceIte]
          have hv := hseg_valid w k hkk
          have hnd := (hmid_spec ⟨w, k⟩ ((hallTasks_mem _).mpr hkk)).2.1
          obtain ⟨_, ⟨x₀, hx₀⟩, _⟩ := pathArcList_exists_out_in hnd hv.1 hv.2.1 hv.2.2
          have hx₀' : (x₀, (bp w).segStart j) ∈ segArcs ⟨w, k⟩ (midOf ⟨w, k⟩) := by
            simpa [segArcs, k, bpNext_bpPrev] using hx₀
          constructor
          · have hset : (Finset.univ.filter fun y => (R_paths w).Adj ((bp w).segStart j) y) = ∅ := by
              ext y; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
              rintro ⟨k', hkk', hyk⟩
              rcases pathArcList_mem_fst hyk with hst | hm
              · have heq := (bp w).hstarts_inj hst; subst heq; exact hkj hkk'
              · exact hnot_start k' hkk' _ hm j rfl
            have hcard : (R_paths w).outDeg ((bp w).segStart j) =
                (Finset.univ.filter fun y => (R_paths w).Adj ((bp w).segStart j) y).card := by
              unfold Digraph.outDeg; congr 1; ext y; simp
            rw [hcard, hset, Finset.card_empty]
          · have hset : (Finset.univ.filter fun y => (R_paths w).Adj y ((bp w).segStart j)) = {x₀} := by
              ext y; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
              constructor
              · rintro ⟨k', hkk', hxk⟩
                rcases pathArcList_mem_snd hxk with hm | hfin
                · exact absurd rfl (hnot_start k' hkk' _ hm j)
                · have hnxt : j = bpNext (bp w) k' := (bp w).hstarts_inj hfin
                  have hk'_eq : k' = k := by
                    have := congrArg (bpPrev (bp w)) hnxt
                    rw [bpPrev_bpNext] at this; exact this.symm
                  subst hk'_eq
                  exact pathArcList_in_unique hnd hv.1 hv.2.1 hv.2.2
                    (by simpa [segArcs, k, bpNext_bpPrev] using hxk) hx₀
              · rintro rfl; exact ⟨k, hkk, hx₀'⟩
            have hcard : (R_paths w).inDeg ((bp w).segStart j) =
                (Finset.univ.filter fun y => (R_paths w).Adj y ((bp w).segStart j)).card := by
              unfold Digraph.inDeg; congr 1; ext y; simp
            rw [hcard, hset, Finset.card_singleton]
    · -- (5.3) Acyclicity:
      exact connector_digraph_acyclic (bp w) (fun i => midOf ⟨w, i⟩)
        (fun i hk => (hmid_spec ⟨w, i⟩ ((hallTasks_mem _).mpr hk)).2.1)
        (fun i₁ i₂ hk₁ hk₂ hne =>
          hmid_disj ⟨w, i₁⟩ ((hallTasks_mem _).mpr hk₁) ⟨w, i₂⟩ ((hallTasks_mem _).mpr hk₂)
            (fun h => hne (by cases h; rfl)) rfl)
        hnot_start
    · -- (5.4) Realizing path for every `ep ∈ bpSegEndpoints (bp w) 2`:
      intro ep hep
      rcases Finset.mem_image.mp hep with ⟨i, hi_flt, rfl⟩
      have hk := (Finset.mem_filter.mp hi_flt).2
      have hlen_ge := (bp w).hconn_len_ge i hk
      have hs := hmid_spec ⟨w, i⟩ ((hallTasks_mem _).mpr hk)
      have hv := hseg_valid w i hk
      obtain ⟨p, hp_inj, hp0, hplast, hmem, _⟩ := pathArcList_to_fin_path
        ((bp w).segStart i) ((bp w).segStart (bpNext (bp w) i)) (midOf ⟨w, i⟩) hs.2.1 hv.1 hv.2.1 hv.2.2
      have hlen_eq : (midOf ⟨w, i⟩).length = (bp w).segLen i - 1 := hs.1
      have hk_eq : (midOf ⟨w, i⟩).length + 1 = (bp w).segLen i := by omega
      exact ⟨(midOf ⟨w, i⟩).length + 1, hk_eq, p, hp_inj, hp0, hplast, fun idx => ⟨i, hk, hmem idx⟩⟩
  · -- (6a) Vertex-wise internal load `≤ cap_load + 2`:
    intro x
    let W_int := Finset.univ.filter fun w : Fin h => x ∈ R_int w
    let W_mk := Finset.univ.filter fun w : Fin h => (e_w w).1 = x ∨ (e_w w).2 = x
    let W_fl := W_int \ W_mk
    have hfl_card : W_fl.card ≤ flexLoad x := by
      let S2 : Finset Task := allTasks.toFinset.filter fun q =>
        x ∈ midOf q ∧ ¬ (q.2 = (bp q.1).markSlot ∧ (x = (e_w q.1).1 ∨ x = (e_w q.1).2))
      have hS2_eq : S2.card = flexLoad x := by
        rw [hflex_eq x, ← List.toFinset_card_of_nodup (hallTasks_nd.filter _)]
        congr 1; ext q; simp [S2]; tauto
      have hwit : ∀ w ∈ W_fl, ∃ i : Fin (bp w).numSegs, (⟨w, i⟩ : Task) ∈ S2 := by
        intro w hw
        rcases Finset.mem_sdiff.mp hw with ⟨hw_int, hw_nmk⟩
        rcases Finset.mem_biUnion.mp (Finset.mem_filter.mp hw_int).2 with ⟨i, hi, hxm⟩
        have hk := (Finset.mem_filter.mp hi).2
        refine ⟨i, Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr ((hallTasks_mem _).mpr hk),
          List.mem_toFinset.mp hxm, ?_⟩⟩
        rintro ⟨_, hx_eq⟩
        apply hw_nmk
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rcases hx_eq with h | h <;> [exact Or.inl h.symm; exact Or.inr h.symm]⟩
      by_cases hfl_empty : W_fl = ∅
      · simp [hfl_empty]
      · obtain ⟨w₀, hw₀⟩ := Finset.nonempty_iff_ne_empty.mpr hfl_empty
        let q₀ : Task := ⟨w₀, Classical.choose (hwit w₀ hw₀)⟩
        let g : Fin h → Task := fun w =>
          if hw : w ∈ W_fl then ⟨w, Classical.choose (hwit w hw)⟩ else q₀
        have hle : W_fl.card ≤ S2.card := Finset.card_le_card_of_injOn g
          (fun w hw => by
            dsimp only [g]; split_ifs with h
            · exact Classical.choose_spec (hwit w h)
            · exact absurd hw h)
          (fun w₁ h1 w₂ h2 hg => by
            dsimp only [g] at hg
            split_ifs at hg with h1' h2'
            · exact congrArg Sigma.fst hg
            · exact absurd h2 h2'
            · exact absurd h1 h1'
            · exact absurd h1 h1')
        omega
    have hsub : W_int ⊆ W_fl ∪ W_mk := fun w hw => by
      by_cases h : w ∈ W_mk
      · exact Finset.mem_union_right _ h
      · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hw, h⟩)
    have h1 := le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
    have h2 : W_mk.card ≤ 2 := he_w_deg2 x
    have h3 := hflex_le x
    change W_int.card ≤ cap_load + 2
    omega
  · -- (6b) Vertex-wise non-mark `G₁`-arc load `≤ maxEndLoad + cap_load + 2`:
    intro x
    have hG1d := hG1_deg_bound allTasks midOf flexLoad hallTasks_nd
      (fun q hq => (hallTasks_mem q).mp hq)
      (fun q hq => ⟨(hmid_spec q hq).2.1, (hmid_spec q hq).2.2.1⟩) hflex_eq x
    let G1A : Finset (Fin n × Fin n) := Finset.univ.filter fun e =>
      ∃ q ∈ allTasks, e ∈ segArcs q (midOf q) ∧ ¬ (q.2 = (bp q.1).markSlot ∧ e = e_w q.1)
    have hflex_x := hflex_le x
    constructor
    · have hle : (Finset.univ.filter fun y : Fin n => ∃ w : Fin h, (R_paths w).Adj x y ∧ (x, y) ≠ e_w w).card ≤
          (G1A.filter fun e => e.1 = x).card := by
        refine Finset.card_le_card_of_injOn (fun y => (x, y)) (fun y hy => ?_) (fun y₁ _ y₂ _ h => congrArg Prod.snd h)
        rcases (Finset.mem_filter.mp hy).2 with ⟨w, ⟨i, hk, hmem⟩, hne⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          ⟨w, i⟩, (hallTasks_mem _).mpr hk, hmem, fun h => hne h.2⟩, rfl⟩
      have hG1d1 : (G1A.filter fun e => e.1 = x).card ≤ maxEndLoad + flexLoad x + 2 := hG1d.1
      have heq : (Finset.univ.filter fun y : Fin n => ∃ w : Fin h, (R_paths w).Adj x y ∧ (x, y) ≠ e_w w).card ≤
          maxEndLoad + cap_load + 2 := by omega
      convert heq
    · have hle : (Finset.univ.filter fun y : Fin n => ∃ w : Fin h, (R_paths w).Adj y x ∧ (y, x) ≠ e_w w).card ≤
          (G1A.filter fun e => e.2 = x).card := by
        refine Finset.card_le_card_of_injOn (fun y => (y, x)) (fun y hy => ?_) (fun y₁ _ y₂ _ h => congrArg Prod.fst h)
        rcases (Finset.mem_filter.mp hy).2 with ⟨w, ⟨i, hk, hmem⟩, hne⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          ⟨w, i⟩, (hallTasks_mem _).mpr hk, hmem, fun h => hne h.2⟩, rfl⟩
      have hG1d2 : (G1A.filter fun e => e.2 = x).card ≤ maxEndLoad + flexLoad x + 2 := hG1d.2
      have heq : (Finset.univ.filter fun y : Fin n => ∃ w : Fin h, (R_paths w).Adj y x ∧ (y, x) ≠ e_w w).card ≤
          maxEndLoad + cap_load + 2 := by omega
      convert heq

end EmbedAllConnectors

end Bermond
