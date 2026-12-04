-- Copyright (C) Dave Goel 2026--now.
-- SPDX-License-Identifier: Apache-2.0
module

public import Bermond.Defs.External
public import Bermond.Proofs.Sec6Harvest
public import Mathlib.Tactic.Linarith

/-!
# Section 6: Blueprint Counting & Cyclic Gluing (`glue_hub_cycle_of_blueprint`)

Deterministic structural lemmas for `KSCycleBlueprint n` and
`IsDirectedPathCollection`:
- `blueprint_kind2_card_eq`: alternating property `hkind2_alt` implies
  `#{segKind = 2} = #{segKind = 0} + #{segKind = 1}`;
- `pathCollection_verts_card`: vertex count of an `IsDirectedPathCollection`
  with distinct starts/finishes;
- `glue_hub_cycle_of_blueprint`: glues `G2_frag w ∪ R_paths w ∪ G1_part w` along
  `bp w : KSCycleBlueprint n` into a single directed Hamilton cycle whose
  underlying simple graph satisfies `IsHamiltonCycleGraph`.
-/

@[expose] public section

namespace Bermond

/-- Next cyclic segment index in a `KSCycleBlueprint`. -/
def bpNext {n : ℕ} (bp : KSCycleBlueprint n) (i : Fin bp.numSegs) : Fin bp.numSegs :=
  ⟨(i.1 + 1) % bp.numSegs, Nat.mod_lt _ (by have := bp.hnum; omega)⟩

/-- Previous cyclic segment index in a `KSCycleBlueprint`. -/
def bpPrev {n : ℕ} (bp : KSCycleBlueprint n) (i : Fin bp.numSegs) : Fin bp.numSegs :=
  ⟨(i.1 + bp.numSegs - 1) % bp.numSegs, Nat.mod_lt _ (by have := bp.hnum; omega)⟩

lemma bpNext_bpPrev {n : ℕ} (bp : KSCycleBlueprint n) (i : Fin bp.numSegs) :
    bpNext bp (bpPrev bp i) = i := by
  have hm := bp.hnum
  apply Fin.ext
  dsimp only [bpNext, bpPrev]
  by_cases hi : i.1 = 0
  · have h1 : (0 + bp.numSegs - 1) % bp.numSegs = bp.numSegs - 1 := by
      rw [Nat.zero_add]
      have hlt : bp.numSegs - 1 < bp.numSegs := by omega
      exact Nat.mod_eq_of_lt hlt
    rw [hi, h1]
    have h2 : bp.numSegs - 1 + 1 = bp.numSegs := by omega
    rw [h2, Nat.mod_self]
  · have h1 : (i.1 + bp.numSegs - 1) % bp.numSegs = i.1 - 1 := by
      have hi2 := i.2
      have : i.1 + bp.numSegs - 1 = (i.1 - 1) + bp.numSegs := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [h1]
    have h2 : i.1 - 1 + 1 = i.1 := by omega
    rw [h2, Nat.mod_eq_of_lt i.2]

lemma bpPrev_bpNext {n : ℕ} (bp : KSCycleBlueprint n) (i : Fin bp.numSegs) :
    bpPrev bp (bpNext bp i) = i := by
  have hm := bp.hnum
  apply Fin.ext
  dsimp only [bpNext, bpPrev]
  by_cases hi : i.1 + 1 < bp.numSegs
  · rw [Nat.mod_eq_of_lt hi]
    have : i.1 + 1 + bp.numSegs - 1 = i.1 + bp.numSegs := by omega
    rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt i.2]
  · have hieq : i.1 + 1 = bp.numSegs := by omega
    rw [hieq, Nat.mod_self]
    have : 0 + bp.numSegs - 1 = i.1 := by omega
    rw [this, Nat.mod_eq_of_lt i.2]

lemma bpNext_bijective {n : ℕ} (bp : KSCycleBlueprint n) :
    Function.Bijective (bpNext bp) :=
  Function.bijective_iff_has_inverse.mpr ⟨bpPrev bp, bpPrev_bpNext bp, bpNext_bpPrev bp⟩

/-- Endpoint triple `(start, finish, len)` of segment `i` in `bp`. -/
def bpSegTriple {n : ℕ} (bp : KSCycleBlueprint n) (i : Fin bp.numSegs) :
    Fin n × Fin n × ℕ :=
  (bp.segStart i, bp.segStart (bpNext bp i), bp.segLen i)

/-- Set of segment endpoint triples of kind `k : Fin 3` in `bp`. -/
def bpSegEndpoints {n : ℕ} (bp : KSCycleBlueprint n) (k : Fin 3) :
    Finset (Fin n × Fin n × ℕ) :=
  (Finset.univ.filter fun i : Fin bp.numSegs => bp.segKind i = k).image (bpSegTriple bp)

lemma bpSegTriple_inj {n : ℕ} (bp : KSCycleBlueprint n) :
    Function.Injective (bpSegTriple bp) := fun _ _ h =>
  bp.hstarts_inj (Prod.mk.inj h).1

lemma bp_hkind2_alt {n : ℕ} (bp : KSCycleBlueprint n) (i : Fin bp.numSegs) :
    bp.segKind i = 2 ↔ bp.segKind (bpNext bp i) ≠ 2 :=
  bp.hkind2_alt i

/-- By `hkind2_alt`, the number of `segKind = 2` segments equals the number of
`segKind = 0` plus `segKind = 1` segments. -/
lemma blueprint_kind2_card_eq {n : ℕ} (bp : KSCycleBlueprint n) :
    (Finset.univ.filter fun i : Fin bp.numSegs => bp.segKind i = 2).card =
    (Finset.univ.filter fun i : Fin bp.numSegs => bp.segKind i = 0).card +
    (Finset.univ.filter fun i : Fin bp.numSegs => bp.segKind i = 1).card := by
  have hbij : (Finset.univ.filter fun i : Fin bp.numSegs => bp.segKind i = 2).card =
      (Finset.univ.filter fun i : Fin bp.numSegs => bp.segKind i ≠ 2).card := by
    refine Finset.card_bij (fun i _ => bpNext bp i) ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      exact (bp_hkind2_alt bp i).mp hi
    · intro i₁ _ i₂ _ heq; exact (bpNext_bijective bp).1 heq
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      refine ⟨bpPrev bp j, ?_, bpNext_bpPrev bp j⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact (bp_hkind2_alt bp (bpPrev bp j)).mpr (by rwa [bpNext_bpPrev bp j])
  rw [hbij]
  have hdisj : Disjoint (Finset.univ.filter fun i : Fin bp.numSegs => bp.segKind i = 0)
      (Finset.univ.filter fun i : Fin bp.numSegs => bp.segKind i = 1) := by
    rw [Finset.disjoint_left]
    intro i h0 h1
    have ha := (Finset.mem_filter.mp h0).2
    have hb := (Finset.mem_filter.mp h1).2
    rw [ha] at hb; cases hb
  rw [← Finset.card_union_of_disjoint hdisj]
  congr 1; ext i
  simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and]
  have hfin : ∀ c : Fin 3, c ≠ 2 ↔ c = 0 ∨ c = 1 := by decide
  exact hfin (bp.segKind i)

/-- Every vertex in an `IsDirectedPathCollection` has `outDeg ≤ 1` and `inDeg ≤ 1`. -/
lemma pathCollection_out_in_unique {V : Type*} [Fintype V] [DecidableEq V]
    {D : Digraph V} {eps : Finset (V × V × ℕ)} {cov : Finset V}
    (hD : IsDirectedPathCollection D eps cov) :
    (∀ u v₁ v₂ : V, D.Adj u v₁ → D.Adj u v₂ → v₁ = v₂) ∧
    (∀ u₁ u₂ v : V, D.Adj u₁ v → D.Adj u₂ v → u₁ = u₂) := by
  classical
  constructor
  · intro u v₁ v₂ h1 h2
    have hu : u ∈ cov := (hD.1 u v₁ h1).1
    have hout := (hD.2.1 u hu).1
    have hle1 : D.outDeg u ≤ 1 := by rw [hout]; split_ifs <;> omega
    unfold Digraph.outDeg at hle1
    have hm1 : v₁ ∈ @Finset.filter V (fun w => D.Adj u w) (Classical.decPred _) Finset.univ := by
      simp [h1]
    have hm2 : v₂ ∈ @Finset.filter V (fun w => D.Adj u w) (Classical.decPred _) Finset.univ := by
      simp [h2]
    exact Finset.card_le_one.mp hle1 v₁ hm1 v₂ hm2
  · intro u₁ u₂ v h1 h2
    have hv : v ∈ cov := (hD.1 u₁ v h1).2
    have hin := (hD.2.1 v hv).2
    have hle1 : D.inDeg v ≤ 1 := by rw [hin]; split_ifs <;> omega
    unfold Digraph.inDeg at hle1
    have hm1 : u₁ ∈ @Finset.filter V (fun u => D.Adj u v) (Classical.decPred _) Finset.univ := by
      simp [h1]
    have hm2 : u₂ ∈ @Finset.filter V (fun u => D.Adj u v) (Classical.decPred _) Finset.univ := by
      simp [h2]
    exact Finset.card_le_one.mp hle1 u₁ hm1 u₂ hm2

/-- Two distinct paths in an `IsDirectedPathCollection` with distinct start vertices
are completely vertex-disjoint. -/
lemma pathCollection_paths_disjoint {V : Type*} [Fintype V] [DecidableEq V]
    {D : Digraph V} {eps : Finset (V × V × ℕ)} {cov : Finset V}
    (hD : IsDirectedPathCollection D eps cov)
    {ep₁ ep₂ : V × V × ℕ} (hep₁ : ep₁ ∈ eps) (hep₂ : ep₂ ∈ eps) (hstart_ne : ep₁.1 ≠ ep₂.1)
    {k₁ k₂ : ℕ} {p₁ : Fin (k₁ + 1) → V} {p₂ : Fin (k₂ + 1) → V}
    (hp₁_0 : p₁ ⟨0, by omega⟩ = ep₁.1)
    (hp₂_0 : p₂ ⟨0, by omega⟩ = ep₂.1)
    (hp₁_adj : ∀ i : Fin k₁, D.Adj (p₁ ⟨i.1, by omega⟩) (p₁ ⟨i.1 + 1, by omega⟩))
    (hp₂_adj : ∀ i : Fin k₂, D.Adj (p₂ ⟨i.1, by omega⟩) (p₂ ⟨i.1 + 1, by omega⟩))
    (a : Fin (k₁ + 1)) (b : Fin (k₂ + 1)) :
    p₁ a ≠ p₂ b := by
  classical
  have hIn := (pathCollection_out_in_unique hD).2
  -- Walk backward simultaneously from `(a, b)` until reaching index `0`:
  have hback : ∀ (d : ℕ) (i : Fin (k₁ + 1)) (j : Fin (k₂ + 1)),
      i.1 + j.1 = d → p₁ i ≠ p₂ j := by
    intro d
    induction d using Nat.strong_induction_on with
    | h d ih =>
      intro i j hsum heq
      by_cases hi0 : i.1 = 0
      · by_cases hj0 : j.1 = 0
        · have hi' : i = ⟨0, by omega⟩ := Fin.ext hi0
          have hj' : j = ⟨0, by omega⟩ := Fin.ext hj0
          rw [hi', hj', hp₁_0, hp₂_0] at heq
          exact hstart_ne heq
        · have hadj : D.Adj (p₂ ⟨j.1 - 1, by omega⟩) (p₂ j) := by
            have h := hp₂_adj ⟨j.1 - 1, by omega⟩
            convert h using 2; apply Fin.ext; dsimp only; omega
          have hp1_i : p₁ i = ep₁.1 := by
            rw [show i = ⟨0, by omega⟩ from Fin.ext hi0, hp₁_0]
          rw [← heq, hp1_i] at hadj
          have hcov : ep₁.1 ∈ cov := (hD.1 _ _ hadj).2
          have hin0 : D.inDeg ep₁.1 = 0 := by
            have h := (hD.2.1 ep₁.1 hcov).2
            have hex : ∃ b len, (ep₁.1, b, len) ∈ eps := ⟨ep₁.2.1, ep₁.2.2, hep₁⟩
            simpa [hex] using h
          unfold Digraph.inDeg at hin0
          have hpos : 0 < (@Finset.filter V (fun u => D.Adj u ep₁.1) (Classical.decPred _) Finset.univ).card :=
            Finset.card_pos.mpr ⟨p₂ ⟨j.1 - 1, by omega⟩, by simp [hadj]⟩
          omega
      · by_cases hj0 : j.1 = 0
        · have hadj : D.Adj (p₁ ⟨i.1 - 1, by omega⟩) (p₁ i) := by
            have h := hp₁_adj ⟨i.1 - 1, by omega⟩
            convert h using 2; apply Fin.ext; dsimp only; omega
          have hp2_j : p₂ j = ep₂.1 := by
            rw [show j = ⟨0, by omega⟩ from Fin.ext hj0, hp₂_0]
          rw [heq, hp2_j] at hadj
          have hcov : ep₂.1 ∈ cov := (hD.1 _ _ hadj).2
          have hin0 : D.inDeg ep₂.1 = 0 := by
            have h := (hD.2.1 ep₂.1 hcov).2
            have hex : ∃ b len, (ep₂.1, b, len) ∈ eps := ⟨ep₂.2.1, ep₂.2.2, hep₂⟩
            simpa [hex] using h
          unfold Digraph.inDeg at hin0
          have hpos : 0 < (@Finset.filter V (fun u => D.Adj u ep₂.1) (Classical.decPred _) Finset.univ).card :=
            Finset.card_pos.mpr ⟨p₁ ⟨i.1 - 1, by omega⟩, by simp [hadj]⟩
          omega
        · have h1 : D.Adj (p₁ ⟨i.1 - 1, by omega⟩) (p₁ i) := by
            have h := hp₁_adj ⟨i.1 - 1, by omega⟩
            convert h using 2; apply Fin.ext; dsimp only; omega
          have h2 : D.Adj (p₂ ⟨j.1 - 1, by omega⟩) (p₁ i) := by
            rw [heq]
            have h := hp₂_adj ⟨j.1 - 1, by omega⟩
            convert h using 2; apply Fin.ext; dsimp only; omega
          have hprev := hIn _ _ _ h1 h2
          exact ih (i.1 - 1 + (j.1 - 1)) (by omega) ⟨i.1 - 1, by omega⟩ ⟨j.1 - 1, by omega⟩ rfl hprev
  exact hback (a.1 + b.1) a b rfl

/-- Vertex count of an `IsDirectedPathCollection`: when all starts are distinct and
every vertex in `cov` lies on one of the paths (i.e., `∑_{ep ∈ eps} (ep.2.2 + 1) ≤ cov.card`),
actually here we get the exact lower bound `∑_{ep ∈ eps} (ep.2.2 + 1) ≤ cov.card`! -/
lemma pathCollection_sum_le_card {V : Type*} [Fintype V] [DecidableEq V]
    {D : Digraph V} {eps : Finset (V × V × ℕ)} {cov : Finset V}
    (hD : IsDirectedPathCollection D eps cov)
    (hpos_len : ∀ ep ∈ eps, 1 ≤ ep.2.2)
    (hstarts : ∀ ep₁ ∈ eps, ∀ ep₂ ∈ eps, ep₁ ≠ ep₂ → ep₁.1 ≠ ep₂.1) :
    (∑ ep ∈ eps, (ep.2.2 + 1)) ≤ cov.card := by
  classical
  let chosen (ep : V × V × ℕ) : Finset V :=
    if h : ep ∈ eps then
      let hk := Classical.choose (hD.2.2.2 ep h)
      let hspec := Classical.choose_spec (hD.2.2.2 ep h)
      let p := Classical.choose hspec.2
      Finset.univ.image p
    else ∅
  have hcard_each : ∀ ep ∈ eps, (chosen ep).card = ep.2.2 + 1 := by
    intro ep hep
    dsimp only [chosen]
    simp only [hep, ↓reduceDIte]
    have hspec := Classical.choose_spec (hD.2.2.2 ep hep)
    have hpspec := Classical.choose_spec hspec.2
    rw [Finset.card_image_of_injective _ hpspec.1, Finset.card_univ, Fintype.card_fin, hspec.1]
  have hsub_cov : ∀ ep ∈ eps, chosen ep ⊆ cov := by
    intro ep hep v hv
    dsimp only [chosen] at hv
    simp only [hep, ↓reduceDIte] at hv
    rcases Finset.mem_image.mp hv with ⟨idx, _, rfl⟩
    have hspec := Classical.choose_spec (hD.2.2.2 ep hep)
    have hpspec := Classical.choose_spec hspec.2
    have hk_pos : 1 ≤ Classical.choose (hD.2.2.2 ep hep) := hspec.1.symm ▸ hpos_len ep hep
    by_cases hlt : idx.1 < Classical.choose (hD.2.2.2 ep hep)
    · have hadj := hpspec.2.2.2 ⟨idx.1, hlt⟩
      exact (hD.1 _ _ hadj).1
    · have hadj := hpspec.2.2.2 ⟨idx.1 - 1, by omega⟩
      have heq : (⟨idx.1 - 1 + 1, by omega⟩ : Fin (Classical.choose (hD.2.2.2 ep hep) + 1)) = idx :=
        Fin.ext (by dsimp only; omega)
      rw [heq] at hadj
      exact (hD.1 _ _ hadj).2
  have hdisj : (eps : Set (V × V × ℕ)).PairwiseDisjoint chosen := by
    intro ep₁ hep₁ ep₂ hep₂ hne
    change Disjoint (chosen ep₁) (chosen ep₂)
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    have hep₁' : ep₁ ∈ eps := Finset.mem_coe.mp hep₁
    have hep₂' : ep₂ ∈ eps := Finset.mem_coe.mp hep₂
    dsimp only [chosen] at hv1 hv2
    split_ifs at hv1 hv2
    rcases Finset.mem_image.mp hv1 with ⟨a, _, rfl⟩
    rcases Finset.mem_image.mp hv2 with ⟨b, _, heq⟩
    have hs1 := Classical.choose_spec (hD.2.2.2 ep₁ hep₁)
    have hp1 := Classical.choose_spec hs1.2
    have hs2 := Classical.choose_spec (hD.2.2.2 ep₂ hep₂)
    have hp2 := Classical.choose_spec hs2.2
    exact pathCollection_paths_disjoint hD hep₁ hep₂ (hstarts ep₁ hep₁ ep₂ hep₂ hne)
      hp1.2.1 hp2.2.1 hp1.2.2.2 hp2.2.2.2 a b heq.symm
  calc ∑ ep ∈ eps, (ep.2.2 + 1)
      = ∑ ep ∈ eps, (chosen ep).card := Finset.sum_congr rfl fun ep hep => (hcard_each ep hep).symm
    _ = (eps.biUnion chosen).card := (Finset.card_biUnion (fun a ha b hb hne => hdisj ha hb hne)).symm
    _ ≤ cov.card := Finset.card_le_card (Finset.biUnion_subset.mpr hsub_cov)

/-- **Blueprint cyclic gluing theorem:** Given `bp : KSCycleBlueprint n` (`n ≥ 3`),
three `IsDirectedPathCollection`s `D0, D1, D2` realizing the `segKind = 0, 1, 2`
segments of `bp` on pairwise disjoint vertex sets `V0, V1, V2_int` partitioning `Fin n`
(with `D2` attaching at the `bp.segStart` boundary vertices in `V0 ∪ V1`), their union
`D_tot = D0 ∪ D1 ∪ D2` has a Hamilton-cycle underlying simple graph `IsHamiltonCycleGraph D_tot.underlying`. -/
theorem glue_hub_cycle_of_blueprint {n : ℕ} (hn3 : 3 ≤ n)
    (bp : KSCycleBlueprint n)
    (D0 D1 D2 : Digraph (Fin n))
    (V0 V1 V2_int : Finset (Fin n))
    (hdisj01 : Disjoint V0 V1) (hdisj02 : Disjoint V0 V2_int) (hdisj12 : Disjoint V1 V2_int)
    (hD0 : IsDirectedPathCollection D0 (bpSegEndpoints bp 0) V0)
    (hD1 : IsDirectedPathCollection D1 (bpSegEndpoints bp 1) V1)
    (hD2 : IsDirectedPathCollection D2 (bpSegEndpoints bp 2)
      (V2_int ∪ Finset.univ.image bp.segStart))
    (_hV2_no_start : ∀ i : Fin bp.numSegs, bp.segStart i ∉ V2_int)
    (hkind1_pos : ∀ i : Fin bp.numSegs, bp.segKind i = 1 → 1 ≤ bp.segLen i) :
    let D_tot : Digraph (Fin n) := {
      Adj := fun u v => D0.Adj u v ∨ D1.Adj u v ∨ D2.Adj u v
      loopless := fun v h => h.elim (D0.loopless v) (fun h => h.elim (D1.loopless v) (D2.loopless v))
    }
    IsHamiltonCycleGraph D_tot.underlying ∧
    (∀ u v : Fin n, D_tot.Adj u v → ¬ D_tot.Adj v u) := by
  classical
  intro D_tot
  -- Step 1: Every segment `i : Fin bp.numSegs` has `1 ≤ bp.segLen i` and an injective directed
  -- path `segPath i : Fin (bp.segLen i + 1) → Fin n` in its respective digraph (`D0`, `D1`, or `D2`).
  have hseg_pos : ∀ i : Fin bp.numSegs, 1 ≤ bp.segLen i := by
    intro i
    rcases hk : bp.segKind i with ⟨c, hc⟩
    match c with
    | 0 => exact bp.hG2_len_ge i (by exact Fin.ext (by simpa using congrArg Fin.val hk))
    | 1 => exact hkind1_pos i (by exact Fin.ext (by simpa using congrArg Fin.val hk))
    | 2 =>
      have := bp.hconn_len_ge i (by exact Fin.ext (by simpa using congrArg Fin.val hk))
      omega
  have hseg_path : ∀ i : Fin bp.numSegs,
      ∃ p : Fin (bp.segLen i + 1) → Fin n,
        Function.Injective p ∧
        p ⟨0, by omega⟩ = bp.segStart i ∧
        p ⟨bp.segLen i, by omega⟩ = bp.segStart (bpNext bp i) ∧
        ∀ r : Fin (bp.segLen i),
          (if bp.segKind i = 0 then D0 else if bp.segKind i = 1 then D1 else D2).Adj
            (p ⟨r.1, by omega⟩) (p ⟨r.1 + 1, by omega⟩) := by
    intro i
    have hmem : ∀ k : Fin 3, bp.segKind i = k → bpSegTriple bp i ∈ bpSegEndpoints bp k := by
      intro k hk
      exact Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩, rfl⟩
    by_cases h0 : bp.segKind i = 0
    · obtain ⟨k, hk, p, hp_inj, hp0, hpk, hadj⟩ := hD0.2.2.2 _ (hmem 0 h0)
      have hkeq : k = bp.segLen i := hk
      subst hkeq
      refine ⟨p, hp_inj, hp0, hpk, fun r => ?_⟩
      simp only [h0, ↓reduceIte]; exact hadj r
    · by_cases h1 : bp.segKind i = 1
      · obtain ⟨k, hk, p, hp_inj, hp0, hpk, hadj⟩ := hD1.2.2.2 _ (hmem 1 h1)
        have hkeq : k = bp.segLen i := hk
        subst hkeq
        refine ⟨p, hp_inj, hp0, hpk, fun r => ?_⟩
        simp only [h1, ↓reduceIte]; exact hadj r
      · have h2 : bp.segKind i = 2 := by
          have : ∀ c : Fin 3, c ≠ 0 → c ≠ 1 → c = 2 := by decide
          exact this _ h0 h1
        obtain ⟨k, hk, p, hp_inj, hp0, hpk, hadj⟩ := hD2.2.2.2 _ (hmem 2 h2)
        have hkeq : k = bp.segLen i := hk
        subst hkeq
        refine ⟨p, hp_inj, hp0, hpk, fun r => ?_⟩
        simp only [h0, h1, ↓reduceIte]; exact hadj r
  let segPath (i : Fin bp.numSegs) : Fin (bp.segLen i + 1) → Fin n :=
    Classical.choose (hseg_path i)
  have hsegPath_spec : ∀ i : Fin bp.numSegs,
      Function.Injective (segPath i) ∧
      segPath i ⟨0, by omega⟩ = bp.segStart i ∧
      segPath i ⟨bp.segLen i, by omega⟩ = bp.segStart (bpNext bp i) ∧
      ∀ r : Fin (bp.segLen i),
        (if bp.segKind i = 0 then D0 else if bp.segKind i = 1 then D1 else D2).Adj
          (segPath i ⟨r.1, by omega⟩) (segPath i ⟨r.1 + 1, by omega⟩) :=
    fun i => Classical.choose_spec (hseg_path i)
  -- Step 2: Half-open vertex slice of segment `i`: `[segPath i 0, ..., segPath i (segLen i - 1)]`:
  let segSlice (i : Fin bp.numSegs) : List (Fin n) :=
    (List.finRange (bp.segLen i)).map fun r => segPath i ⟨r.1, by omega⟩
  have hslice_len : ∀ i, (segSlice i).length = bp.segLen i := fun i => by simp [segSlice]
  have hslice_ne : ∀ i, segSlice i ≠ [] := fun i h => by
    have := congrArg List.length h; rw [hslice_len i, List.length_nil] at this; have := hseg_pos i; omega
  have hslice_nd : ∀ i, (segSlice i).Nodup := fun i => by
    apply List.Nodup.map _ (List.nodup_finRange _)
    intro a b heq
    have h := (hsegPath_spec i).1 heq
    exact Fin.ext (Fin.mk.inj h)
  -- Step 3: Pairwise disjointness of `segSlice i` and `segSlice j` for `i ≠ j`!
  have hslice_disj : ∀ i j : Fin bp.numSegs, i ≠ j → ∀ v, v ∈ segSlice i → v ∉ segSlice j := by
    intro i j hij v hvi hvj
    rcases List.mem_map.mp hvi with ⟨ri, _, rfl⟩
    rcases List.mem_map.mp hvj with ⟨rj, _, heq⟩
    have hadj_i := (hsegPath_spec i).2.2.2 ri
    have hadj_j := (hsegPath_spec j).2.2.2 rj
    -- Check the 9 combinations of `(bp.segKind i, bp.segKind j)`:
    have hstarts_ne : bp.segStart i ≠ bp.segStart j := fun h => hij (bp.hstarts_inj h)
    have hmem_ep : ∀ (k : Fin 3) (idx : Fin bp.numSegs),
        bp.segKind idx = k → bpSegTriple bp idx ∈ bpSegEndpoints bp k := fun k idx hk =>
      Finset.mem_image.mpr ⟨idx, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩, rfl⟩
    -- Helper: if `segKind idx = 0`, `segPath idx r ∈ V0` and `D0.outDeg (segPath idx r) = 1`:
    -- Helper: if `segKind idx = 2` and `r > 0`, `segPath idx r ∈ V2_int`!
    have hkind2_int : ∀ (idx : Fin bp.numSegs) (r : Fin (bp.segLen idx)),
        bp.segKind idx = 2 → 0 < r.1 → segPath idx ⟨r.1, by omega⟩ ∈ V2_int := by
      intro idx r hk2 hrpos
      have hadj_r := (hsegPath_spec idx).2.2.2 r
      simp only [hk2, show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide, ↓reduceIte] at hadj_r
      have hcov := (hD2.1 _ _ hadj_r).1
      rcases Finset.mem_union.mp hcov with hv2 | hst
      · exact hv2
      · exfalso
        rcases Finset.mem_image.mp hst with ⟨m, _, hm_eq⟩
        by_cases hm2 : bp.segKind m = 2
        · -- `bp.segStart m` is a START of `D2` (`inDeg = 0`), contradicting incoming arc `r - 1 → r`!
          have hadj_prev := (hsegPath_spec idx).2.2.2 ⟨r.1 - 1, by omega⟩
          simp only [hk2, show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide, ↓reduceIte] at hadj_prev
          have hfin_eq : (⟨r.1 - 1 + 1, by omega⟩ : Fin (bp.segLen idx + 1)) = ⟨r.1, by omega⟩ :=
            Fin.ext (by dsimp only; omega)
          rw [hfin_eq, ← hm_eq] at hadj_prev
          have hin0 : D2.inDeg (bp.segStart m) = 0 := by
            have h := (hD2.2.1 (bp.segStart m) (hm_eq ▸ hcov)).2
            have hex : ∃ b len, (bp.segStart m, b, len) ∈ bpSegEndpoints bp 2 :=
              ⟨bp.segStart (bpNext bp m), bp.segLen m, hmem_ep 2 m hm2⟩
            simpa [hex] using h
          unfold Digraph.inDeg at hin0
          have hpos : 0 < (@Finset.filter (Fin n) (fun u => D2.Adj u (bp.segStart m))
              (Classical.decPred _) Finset.univ).card :=
            Finset.card_pos.mpr ⟨segPath idx ⟨r.1 - 1, by omega⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj_prev⟩⟩
          omega
        · -- `bp.segStart m` is a FINISH of `bpPrev bp m` (which has `segKind = 2`, so `D2.outDeg = 0`),
          -- contradicting outgoing arc `r → r + 1` in `D2`!
          have hprev2 : bp.segKind (bpPrev bp m) = 2 :=
            (bp_hkind2_alt bp (bpPrev bp m)).mpr (by rwa [bpNext_bpPrev bp m])
          have hout0 : D2.outDeg (bp.segStart m) = 0 := by
            have h := (hD2.2.1 (bp.segStart m) (hm_eq ▸ hcov)).1
            have hex : ∃ a len, (a, bp.segStart m, len) ∈ bpSegEndpoints bp 2 :=
              ⟨bp.segStart (bpPrev bp m), bp.segLen (bpPrev bp m),
                by simpa [bpSegTriple, bpNext_bpPrev bp m] using hmem_ep 2 (bpPrev bp m) hprev2⟩
            simpa [hex] using h
          rw [← hm_eq] at hadj_r
          unfold Digraph.outDeg at hout0
          have hpos : 0 < (@Finset.filter (Fin n) (fun w => D2.Adj (bp.segStart m) w)
              (Classical.decPred _) Finset.univ).card :=
            Finset.card_pos.mpr ⟨segPath idx ⟨r.1 + 1, by omega⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj_r⟩⟩
          omega
    -- Helper: if `segKind idx = 2` and `r.1 = 0`, `segPath idx 0 = bp.segStart idx` has `D0.outDeg = 0` AND `D1.outDeg = 0`!
    have hkind2_start_no_out01 : ∀ idx : Fin bp.numSegs, bp.segKind idx = 2 →
        (∀ w, ¬ D0.Adj (bp.segStart idx) w) ∧ (∀ w, ¬ D1.Adj (bp.segStart idx) w) := by
      intro idx hk2
      have hprev_ne2 : bp.segKind (bpPrev bp idx) ≠ 2 := by
        intro h2
        have := (bp_hkind2_alt bp (bpPrev bp idx)).mp h2
        rw [bpNext_bpPrev bp idx] at this
        exact this hk2
      have h01 : bp.segKind (bpPrev bp idx) = 0 ∨ bp.segKind (bpPrev bp idx) = 1 := by
        have : ∀ c : Fin 3, c ≠ 2 → c = 0 ∨ c = 1 := by decide
        exact this _ hprev_ne2
      rcases h01 with hp0 | hp1
      · -- `bp.segStart idx` is a finish of `D0` (so `∈ V0`, `D0.outDeg = 0`, and `∉ V1` so `D1.outDeg = 0`):
        have hlast_adj := (hsegPath_spec (bpPrev bp idx)).2.2.2
          ⟨bp.segLen (bpPrev bp idx) - 1, by have := hseg_pos (bpPrev bp idx); omega⟩
        simp only [hp0, ↓reduceIte] at hlast_adj
        have hfin_eq : (⟨bp.segLen (bpPrev bp idx) - 1 + 1, by have := hseg_pos (bpPrev bp idx); omega⟩ :
            Fin (bp.segLen (bpPrev bp idx) + 1)) = ⟨bp.segLen (bpPrev bp idx), by omega⟩ :=
          Fin.ext (by dsimp only; have := hseg_pos (bpPrev bp idx); omega)
        rw [hfin_eq, (hsegPath_spec (bpPrev bp idx)).2.2.1, bpNext_bpPrev bp idx] at hlast_adj
        have hmemV0 : bp.segStart idx ∈ V0 := (hD0.1 _ _ hlast_adj).2
        have hout0 : D0.outDeg (bp.segStart idx) = 0 := by
          have h := (hD0.2.1 (bp.segStart idx) hmemV0).1
          have hex : ∃ a len, (a, bp.segStart idx, len) ∈ bpSegEndpoints bp 0 :=
            ⟨bp.segStart (bpPrev bp idx), bp.segLen (bpPrev bp idx),
              by simpa [bpSegTriple, bpNext_bpPrev bp idx] using hmem_ep 0 (bpPrev bp idx) hp0⟩
          simpa [hex] using h
        refine ⟨fun w hw => ?_, fun w hw => Finset.disjoint_left.mp hdisj01 hmemV0 (hD1.1 _ _ hw).1⟩
        unfold Digraph.outDeg at hout0
        have hpos : 0 < (@Finset.filter (Fin n) (fun x => D0.Adj (bp.segStart idx) x)
            (Classical.decPred _) Finset.univ).card := Finset.card_pos.mpr ⟨w, by simp [hw]⟩
        omega
      · have hlast_adj := (hsegPath_spec (bpPrev bp idx)).2.2.2
          ⟨bp.segLen (bpPrev bp idx) - 1, by have := hseg_pos (bpPrev bp idx); omega⟩
        simp only [hp1, show (1 : Fin 3) ≠ 0 by decide, ↓reduceIte] at hlast_adj
        have hfin_eq : (⟨bp.segLen (bpPrev bp idx) - 1 + 1, by have := hseg_pos (bpPrev bp idx); omega⟩ :
            Fin (bp.segLen (bpPrev bp idx) + 1)) = ⟨bp.segLen (bpPrev bp idx), by omega⟩ :=
          Fin.ext (by dsimp only; have := hseg_pos (bpPrev bp idx); omega)
        rw [hfin_eq, (hsegPath_spec (bpPrev bp idx)).2.2.1, bpNext_bpPrev bp idx] at hlast_adj
        have hmemV1 : bp.segStart idx ∈ V1 := (hD1.1 _ _ hlast_adj).2
        have hout0 : D1.outDeg (bp.segStart idx) = 0 := by
          have h := (hD1.2.1 (bp.segStart idx) hmemV1).1
          have hex : ∃ a len, (a, bp.segStart idx, len) ∈ bpSegEndpoints bp 1 :=
            ⟨bp.segStart (bpPrev bp idx), bp.segLen (bpPrev bp idx),
              by simpa [bpSegTriple, bpNext_bpPrev bp idx] using hmem_ep 1 (bpPrev bp idx) hp1⟩
          simpa [hex] using h
        refine ⟨fun w hw => Finset.disjoint_right.mp hdisj01 hmemV1 (hD0.1 _ _ hw).1, fun w hw => ?_⟩
        unfold Digraph.outDeg at hout0
        have hpos : 0 < (@Finset.filter (Fin n) (fun x => D1.Adj (bp.segStart idx) x)
            (Classical.decPred _) Finset.univ).card := Finset.card_pos.mpr ⟨w, by simp [hw]⟩
        omega
    -- Now split on `(bp.segKind i, bp.segKind j)`:
    have hcases : ∀ idx : Fin bp.numSegs, bp.segKind idx = 0 ∨ bp.segKind idx = 1 ∨ bp.segKind idx = 2 := by
      intro idx
      have hf3 : ∀ c : Fin 3, c = 0 ∨ c = 1 ∨ c = 2 := by decide
      exact hf3 (bp.segKind idx)
    rcases hcases i with hi0 | hi1 | hi2 <;> rcases hcases j with hj0 | hj1 | hj2
    · -- (0, 0)
      exact pathCollection_paths_disjoint hD0 (hmem_ep 0 i hi0) (hmem_ep 0 j hj0) hstarts_ne
        (hsegPath_spec i).2.1 (hsegPath_spec j).2.1
        (fun r => by simpa [hi0] using (hsegPath_spec i).2.2.2 r)
        (fun r => by simpa [hj0] using (hsegPath_spec j).2.2.2 r)
        ⟨ri.1, by omega⟩ ⟨rj.1, by omega⟩ heq.symm
    · -- (0, 1)
      simp only [hi0, ↓reduceIte] at hadj_i
      simp only [hj1, show (1 : Fin 3) ≠ 0 by decide, ↓reduceIte] at hadj_j
      exact Finset.disjoint_left.mp hdisj01 (hD0.1 _ _ hadj_i).1 (heq ▸ (hD1.1 _ _ hadj_j).1)
    · -- (0, 2)
      simp only [hi0, ↓reduceIte] at hadj_i
      by_cases hrj0 : rj.1 = 0
      · have hs : segPath j ⟨rj.1, by omega⟩ = bp.segStart j := by
          rw [show (⟨rj.1, by omega⟩ : Fin (bp.segLen j + 1)) = ⟨0, by omega⟩ from Fin.ext hrj0]
          exact (hsegPath_spec j).2.1
        rw [hs] at heq; rw [← heq] at hadj_i
        exact (hkind2_start_no_out01 j hj2).1 _ hadj_i
      · exact Finset.disjoint_left.mp hdisj02 (hD0.1 _ _ hadj_i).1
          (heq ▸ hkind2_int j rj hj2 (by omega))
    · -- (1, 0)
      simp only [hi1, show (1 : Fin 3) ≠ 0 by decide, ↓reduceIte] at hadj_i
      simp only [hj0, ↓reduceIte] at hadj_j
      exact Finset.disjoint_right.mp hdisj01 (hD1.1 _ _ hadj_i).1 (heq ▸ (hD0.1 _ _ hadj_j).1)
    · -- (1, 1)
      exact pathCollection_paths_disjoint hD1 (hmem_ep 1 i hi1) (hmem_ep 1 j hj1) hstarts_ne
        (hsegPath_spec i).2.1 (hsegPath_spec j).2.1
        (fun r => by simpa [hi1] using (hsegPath_spec i).2.2.2 r)
        (fun r => by simpa [hj1] using (hsegPath_spec j).2.2.2 r)
        ⟨ri.1, by omega⟩ ⟨rj.1, by omega⟩ heq.symm
    · -- (1, 2)
      simp only [hi1, show (1 : Fin 3) ≠ 0 by decide, ↓reduceIte] at hadj_i
      by_cases hrj0 : rj.1 = 0
      · have hs : segPath j ⟨rj.1, by omega⟩ = bp.segStart j := by
          rw [show (⟨rj.1, by omega⟩ : Fin (bp.segLen j + 1)) = ⟨0, by omega⟩ from Fin.ext hrj0]
          exact (hsegPath_spec j).2.1
        rw [hs] at heq; rw [← heq] at hadj_i
        exact (hkind2_start_no_out01 j hj2).2 _ hadj_i
      · exact Finset.disjoint_left.mp hdisj12 (hD1.1 _ _ hadj_i).1
          (heq ▸ hkind2_int j rj hj2 (by omega))
    · -- (2, 0)
      simp only [hj0, ↓reduceIte] at hadj_j
      by_cases hri0 : ri.1 = 0
      · have hs : segPath i ⟨ri.1, by omega⟩ = bp.segStart i := by
          rw [show (⟨ri.1, by omega⟩ : Fin (bp.segLen i + 1)) = ⟨0, by omega⟩ from Fin.ext hri0]
          exact (hsegPath_spec i).2.1
        rw [hs] at heq; rw [heq] at hadj_j
        exact (hkind2_start_no_out01 i hi2).1 _ hadj_j
      · exact Finset.disjoint_right.mp hdisj02 (hkind2_int i ri hi2 (by omega))
          (heq.symm ▸ (hD0.1 _ _ hadj_j).1)
    · -- (2, 1)
      simp only [hj1, show (1 : Fin 3) ≠ 0 by decide, ↓reduceIte] at hadj_j
      by_cases hri0 : ri.1 = 0
      · have hs : segPath i ⟨ri.1, by omega⟩ = bp.segStart i := by
          rw [show (⟨ri.1, by omega⟩ : Fin (bp.segLen i + 1)) = ⟨0, by omega⟩ from Fin.ext hri0]
          exact (hsegPath_spec i).2.1
        rw [hs] at heq; rw [heq] at hadj_j
        exact (hkind2_start_no_out01 i hi2).2 _ hadj_j
      · exact Finset.disjoint_right.mp hdisj12 (hkind2_int i ri hi2 (by omega))
          (heq.symm ▸ (hD1.1 _ _ hadj_j).1)
    · -- (2, 2)
      exact pathCollection_paths_disjoint hD2 (hmem_ep 2 i hi2) (hmem_ep 2 j hj2) hstarts_ne
        (hsegPath_spec i).2.1 (hsegPath_spec j).2.1
        (fun r => by simpa [hi2] using (hsegPath_spec i).2.2.2 r)
        (fun r => by simpa [hj2] using (hsegPath_spec j).2.2.2 r)
        ⟨ri.1, by omega⟩ ⟨rj.1, by omega⟩ heq.symm
  -- Step 4: Concatenate `segSlice i` across `List.finRange bp.numSegs`:
  let L : List (Fin n) := (List.finRange bp.numSegs).flatMap segSlice
  have hL_nd : L.Nodup := by
    rw [List.nodup_flatMap]
    refine ⟨fun i _ => hslice_nd i, ?_⟩
    rw [List.pairwise_iff_getElem]
    intro a b ha hb hab v hva hvb
    have hne : (List.finRange bp.numSegs)[a]'ha ≠ (List.finRange bp.numSegs)[b]'hb := by
      simp [Fin.ext_iff]; omega
    exact hslice_disj _ _ hne v hva hvb
  have hL_len : L.length = n := by
    rw [List.length_flatMap]
    have hsum2 : ((List.finRange bp.numSegs).map fun i => (segSlice i).length).sum =
        ∑ i : Fin bp.numSegs, bp.segLen i := by
      rw [Fin.sum_univ_def]
      congr 1; exact List.map_congr_left fun i _ => hslice_len i
    rw [hsum2, bp.htotal_len]
  have hL_mem : ∀ v : Fin n, v ∈ L := by
    have hto : L.toFinset = Finset.univ := Finset.eq_univ_of_card L.toFinset (by
      rw [List.toFinset_card_of_nodup hL_nd, hL_len, Fintype.card_fin])
    intro v; exact List.mem_toFinset.mp (hto ▸ Finset.mem_univ v)
  -- Step 5: Every consecutive cyclic step in `L` is an arc of `D_tot`:
  have hseg_adj_tot : ∀ (i : Fin bp.numSegs) (r : Fin (bp.segLen i)),
      D_tot.Adj (segPath i ⟨r.1, by omega⟩) (segPath i ⟨r.1 + 1, by omega⟩) := by
    intro i r
    have h := (hsegPath_spec i).2.2.2 r
    dsimp only [D_tot]
    split_ifs at h with h0 h1
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  have hslice_step : ∀ (i : Fin bp.numSegs) (r : ℕ) (hr : r + 1 < (segSlice i).length),
      D_tot.Adj ((segSlice i)[r]'(by omega)) ((segSlice i)[r + 1]'hr) := by
    intro i r hr
    rw [hslice_len] at hr
    have h1 : (segSlice i)[r]'(by rw [hslice_len]; omega) = segPath i ⟨r, by omega⟩ := by
      simp [segSlice]
    have h2 : (segSlice i)[r + 1]'(by rw [hslice_len]; exact hr) = segPath i ⟨r + 1, by omega⟩ := by
      simp [segSlice]
    rw [h1, h2]
    exact hseg_adj_tot i ⟨r, by omega⟩
  have hslice_bridge : ∀ (i : Fin bp.numSegs),
      D_tot.Adj ((segSlice i).getLast (hslice_ne i)) ((segSlice (bpNext bp i)).head (hslice_ne _)) := by
    intro i
    have hlast : (segSlice i).getLast (hslice_ne i) =
        segPath i ⟨bp.segLen i - 1, by have := hseg_pos i; omega⟩ := by
      rw [List.getLast_eq_getElem]; simp [segSlice]
    have hhead : (segSlice (bpNext bp i)).head (hslice_ne _) = bp.segStart (bpNext bp i) := by
      rw [List.head_eq_getElem]; simp only [segSlice, List.getElem_map, List.getElem_finRange]
      exact (hsegPath_spec (bpNext bp i)).2.1
    rw [hlast, hhead, ← (hsegPath_spec i).2.2.1]
    have h := hseg_adj_tot i ⟨bp.segLen i - 1, by have := hseg_pos i; omega⟩
    have hfin : (⟨bp.segLen i - 1 + 1, by have := hseg_pos i; omega⟩ : Fin (bp.segLen i + 1)) =
        ⟨bp.segLen i, by omega⟩ := Fin.ext (by dsimp only; have := hseg_pos i; omega)
    simpa [hfin] using h
  -- Inductively prove `D_tot.Adj` along `xs.flatMap segSlice`:
  have hflat_adj : ∀ (xs : List (Fin bp.numSegs)),
      (∀ (r : ℕ) (hr : r + 1 < xs.length), xs[r + 1]'hr = bpNext bp (xs[r]'(by omega))) →
      (∀ (idx : ℕ) (hidx : idx + 1 < (xs.flatMap segSlice).length),
        D_tot.Adj ((xs.flatMap segSlice)[idx]'(by omega)) ((xs.flatMap segSlice)[idx + 1]'hidx)) ∧
      (∀ (hne_xs : xs ≠ []) (hne_f : xs.flatMap segSlice ≠ []),
        (xs.flatMap segSlice).head hne_f = (segSlice (xs.head hne_xs)).head (hslice_ne _) ∧
        (xs.flatMap segSlice).getLast hne_f = (segSlice (xs.getLast hne_xs)).getLast (hslice_ne _)) := by
    intro xs
    induction xs with
    | nil => intro _; exact ⟨fun _ h => by simp at h, fun hne => absurd rfl hne⟩
    | cons a tail ih =>
      intro hconsec
      cases tail with
      | nil =>
        simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
        exact ⟨hslice_step a, fun _ _ => ⟨rfl, rfl⟩⟩
      | cons b rest =>
        obtain ⟨ht_step, ht_ends⟩ := ih fun r hr => hconsec (r + 1) (by simpa using hr)
        have hne_t : b :: rest ≠ [] := List.cons_ne_nil _ _
        have hne_ft : (b :: rest).flatMap segSlice ≠ [] := by
          rw [List.flatMap_cons]; exact List.append_ne_nil_of_left_ne_nil (hslice_ne b) _
        obtain ⟨ht_hd, ht_lst⟩ := ht_ends hne_t hne_ft
        have hb_eq : b = bpNext bp a := hconsec 0 (by simp)
        have hbridge : D_tot.Adj ((segSlice a).getLast (hslice_ne a))
            (((b :: rest).flatMap segSlice).head hne_ft) := by
          rw [ht_hd]; simpa [hb_eq] using hslice_bridge a
        have hflat_eq : (a :: b :: rest).flatMap segSlice = segSlice a ++ (b :: rest).flatMap segSlice :=
          List.flatMap_cons
        refine ⟨?_, fun hne_ab hne_fab => ?_⟩
        · have hsub : ∀ l : List (Fin n), l = segSlice a ++ (b :: rest).flatMap segSlice →
              ∀ (idx : ℕ) (hidx : idx + 1 < l.length), D_tot.Adj (l[idx]'(by omega)) (l[idx + 1]'hidx) := by
            intro l hl; subst hl; intro idx hidx
            rw [List.length_append] at hidx
            by_cases hlt : idx + 1 < (segSlice a).length
            · rw [List.getElem_append_left (by omega), List.getElem_append_left hlt]
              exact hslice_step a idx hlt
            · by_cases heq : idx + 1 = (segSlice a).length
              · have h1 : (segSlice a ++ (b :: rest).flatMap segSlice)[idx]'(by rw [List.length_append]; omega) =
                    (segSlice a).getLast (hslice_ne a) := by
                  rw [List.getElem_append_left (by omega), List.getLast_eq_getElem]; congr 1; omega
                have h2 : (segSlice a ++ (b :: rest).flatMap segSlice)[idx + 1]'(by rw [List.length_append]; omega) =
                    ((b :: rest).flatMap segSlice).head hne_ft := by
                  rw [List.getElem_append_right (by omega), List.head_eq_getElem]; congr 1; omega
                rw [h1, h2]; exact hbridge
              · rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
                have hs := ht_step (idx - (segSlice a).length) (by omega)
                convert hs using 2; omega
          exact hsub _ hflat_eq
        · have hsub_ends : ∀ (l : List (Fin n)) (hl : l = segSlice a ++ (b :: rest).flatMap segSlice)
              (hne_l : l ≠ []),
              l.head hne_l = (segSlice ((a :: b :: rest).head hne_ab)).head (hslice_ne _) ∧
              l.getLast hne_l = (segSlice ((a :: b :: rest).getLast hne_ab)).getLast (hslice_ne _) := by
            intro l hl; subst hl; intro hne_l
            exact ⟨by rw [List.head_append_of_ne_nil (hslice_ne a)]; rfl,
              by rw [List.getLast_append_of_ne_nil _ hne_ft, ht_lst]; rfl⟩
          exact hsub_ends _ hflat_eq hne_fab
  have hfin_consec : ∀ (r : ℕ) (hr : r + 1 < (List.finRange bp.numSegs).length),
      (List.finRange bp.numSegs)[r + 1]'hr = bpNext bp ((List.finRange bp.numSegs)[r]'(by omega)) := by
    intro r hr
    simp only [List.length_finRange] at hr
    apply Fin.ext
    simp only [List.getElem_finRange, Fin.val_cast, bpNext, Nat.mod_eq_of_lt hr]
  obtain ⟨hL_step, hL_ends⟩ := hflat_adj (List.finRange bp.numSegs) hfin_consec
  have hfr_ne : List.finRange bp.numSegs ≠ [] := fun h => by
    have := congrArg List.length h; simp at this; have := bp.hnum; omega
  have hL_ne : L ≠ [] := fun h => by
    have := congrArg List.length h; rw [hL_len, List.length_nil] at this; omega
  obtain ⟨hL_hd, hL_lst⟩ := hL_ends hfr_ne hL_ne
  have hL_wrap : D_tot.Adj (L.getLast hL_ne) (L.head hL_ne) := by
    rw [hL_hd, hL_lst]
    have hhd : (List.finRange bp.numSegs).head hfr_ne = ⟨0, by have := bp.hnum; omega⟩ := by
      rw [List.head_eq_getElem]; simp
    have hlst : (List.finRange bp.numSegs).getLast hfr_ne = ⟨bp.numSegs - 1, by have := bp.hnum; omega⟩ := by
      rw [List.getLast_eq_getElem]; simp
    have hnx : bpNext bp ⟨bp.numSegs - 1, by have := bp.hnum; omega⟩ = ⟨0, by have := bp.hnum; omega⟩ := by
      apply Fin.ext; dsimp only [bpNext]
      have : bp.numSegs - 1 + 1 = bp.numSegs := by have := bp.hnum; omega
      rw [this, Nat.mod_self]
    rw [hhd, hlst, ← hnx]
    exact hslice_bridge _
  -- Step 6: Every vertex has out-degree ≤ 1 in `D_tot`, so `D_tot`'s arcs are EXACTLY the cyclic steps of `L`!
  have hD_tot_out_uniq : ∀ u v₁ v₂ : Fin n, D_tot.Adj u v₁ → D_tot.Adj u v₂ → v₁ = v₂ := by
    have hU0 := (pathCollection_out_in_unique hD0).1
    have hU1 := (pathCollection_out_in_unique hD1).1
    have hU2 := (pathCollection_out_in_unique hD2).1
    -- Also show `D0, D1, D2` have pairwise disjoint active out-sets:
    have hmem_ep2 : ∀ (k : Fin 3) (idx : Fin bp.numSegs),
        bp.segKind idx = k → bpSegTriple bp idx ∈ bpSegEndpoints bp k := fun k idx hk =>
      Finset.mem_image.mpr ⟨idx, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩, rfl⟩
    have h0_no_2 : ∀ u w₁ w₂, D0.Adj u w₁ → ¬ D2.Adj u w₂ := by
      intro u w₁ w₂ h0 h2
      have huV0 : u ∈ V0 := (hD0.1 _ _ h0).1
      have huD2 : u ∈ V2_int ∪ Finset.univ.image bp.segStart := (hD2.1 _ _ h2).1
      rcases Finset.mem_union.mp huD2 with hv2 | hst
      · exact Finset.disjoint_left.mp hdisj02 huV0 hv2
      · rcases Finset.mem_image.mp hst with ⟨idx, _, rfl⟩
        by_cases hk2 : bp.segKind idx = 2
        · have hprev_ne2 : bp.segKind (bpPrev bp idx) ≠ 2 := fun h2' =>
            ((bp_hkind2_alt bp (bpPrev bp idx)).mp h2') (by rw [bpNext_bpPrev bp idx]; exact hk2)
          have h01 : bp.segKind (bpPrev bp idx) = 0 ∨ bp.segKind (bpPrev bp idx) = 1 := by
            have hf3 : ∀ c : Fin 3, c ≠ 2 → c = 0 ∨ c = 1 := by decide
            exact hf3 _ hprev_ne2
          rcases h01 with hp0 | hp1
          · have hout0 : D0.outDeg (bp.segStart idx) = 0 := by
              have h := (hD0.2.1 (bp.segStart idx) huV0).1
              have hex : ∃ a len, (a, bp.segStart idx, len) ∈ bpSegEndpoints bp 0 :=
                ⟨bp.segStart (bpPrev bp idx), bp.segLen (bpPrev bp idx),
                  by simpa [bpSegTriple, bpNext_bpPrev bp idx] using hmem_ep2 0 (bpPrev bp idx) hp0⟩
              simpa [hex] using h
            unfold Digraph.outDeg at hout0
            have hpos : 0 < (@Finset.filter (Fin n) (fun x => D0.Adj (bp.segStart idx) x)
                (Classical.decPred _) Finset.univ).card := Finset.card_pos.mpr ⟨w₁, by simp [h0]⟩
            omega
          · have hlast_adj := (hsegPath_spec (bpPrev bp idx)).2.2.2
              ⟨bp.segLen (bpPrev bp idx) - 1, by have := hseg_pos (bpPrev bp idx); omega⟩
            simp only [hp1, show (1 : Fin 3) ≠ 0 by decide, ↓reduceIte] at hlast_adj
            have hfin_eq : (⟨bp.segLen (bpPrev bp idx) - 1 + 1, by have := hseg_pos (bpPrev bp idx); omega⟩ :
                Fin (bp.segLen (bpPrev bp idx) + 1)) = ⟨bp.segLen (bpPrev bp idx), by omega⟩ :=
              Fin.ext (by dsimp only; have := hseg_pos (bpPrev bp idx); omega)
            rw [hfin_eq, (hsegPath_spec (bpPrev bp idx)).2.2.1, bpNext_bpPrev bp idx] at hlast_adj
            exact Finset.disjoint_left.mp hdisj01 huV0 (hD1.1 _ _ hlast_adj).2
        · have hprev2 : bp.segKind (bpPrev bp idx) = 2 :=
            (bp_hkind2_alt bp (bpPrev bp idx)).mpr (by rwa [bpNext_bpPrev bp idx])
          have hout0 : D2.outDeg (bp.segStart idx) = 0 := by
            have h := (hD2.2.1 (bp.segStart idx) huD2).1
            have hex : ∃ a len, (a, bp.segStart idx, len) ∈ bpSegEndpoints bp 2 :=
              ⟨bp.segStart (bpPrev bp idx), bp.segLen (bpPrev bp idx),
                by simpa [bpSegTriple, bpNext_bpPrev bp idx] using hmem_ep2 2 (bpPrev bp idx) hprev2⟩
            simpa [hex] using h
          unfold Digraph.outDeg at hout0
          have hpos : 0 < (@Finset.filter (Fin n) (fun x => D2.Adj (bp.segStart idx) x)
              (Classical.decPred _) Finset.univ).card := Finset.card_pos.mpr ⟨w₂, by simp [h2]⟩
          omega
    have h1_no_2 : ∀ u w₁ w₂, D1.Adj u w₁ → ¬ D2.Adj u w₂ := by
      intro u w₁ w₂ h1 h2
      have huV1 : u ∈ V1 := (hD1.1 _ _ h1).1
      have huD2 : u ∈ V2_int ∪ Finset.univ.image bp.segStart := (hD2.1 _ _ h2).1
      rcases Finset.mem_union.mp huD2 with hv2 | hst
      · exact Finset.disjoint_left.mp hdisj12 huV1 hv2
      · rcases Finset.mem_image.mp hst with ⟨idx, _, rfl⟩
        by_cases hk2 : bp.segKind idx = 2
        · have hprev_ne2 : bp.segKind (bpPrev bp idx) ≠ 2 := fun h2' =>
            ((bp_hkind2_alt bp (bpPrev bp idx)).mp h2') (by rw [bpNext_bpPrev bp idx]; exact hk2)
          have h01 : bp.segKind (bpPrev bp idx) = 0 ∨ bp.segKind (bpPrev bp idx) = 1 := by
            have hf3 : ∀ c : Fin 3, c ≠ 2 → c = 0 ∨ c = 1 := by decide
            exact hf3 _ hprev_ne2
          rcases h01 with hp0 | hp1
          · have hlast_adj := (hsegPath_spec (bpPrev bp idx)).2.2.2
              ⟨bp.segLen (bpPrev bp idx) - 1, by have := hseg_pos (bpPrev bp idx); omega⟩
            simp only [hp0, ↓reduceIte] at hlast_adj
            have hfin_eq : (⟨bp.segLen (bpPrev bp idx) - 1 + 1, by have := hseg_pos (bpPrev bp idx); omega⟩ :
                Fin (bp.segLen (bpPrev bp idx) + 1)) = ⟨bp.segLen (bpPrev bp idx), by omega⟩ :=
              Fin.ext (by dsimp only; have := hseg_pos (bpPrev bp idx); omega)
            rw [hfin_eq, (hsegPath_spec (bpPrev bp idx)).2.2.1, bpNext_bpPrev bp idx] at hlast_adj
            exact Finset.disjoint_right.mp hdisj01 huV1 (hD0.1 _ _ hlast_adj).2
          · have hout0 : D1.outDeg (bp.segStart idx) = 0 := by
              have h := (hD1.2.1 (bp.segStart idx) huV1).1
              have hex : ∃ a len, (a, bp.segStart idx, len) ∈ bpSegEndpoints bp 1 :=
                ⟨bp.segStart (bpPrev bp idx), bp.segLen (bpPrev bp idx),
                  by simpa [bpSegTriple, bpNext_bpPrev bp idx] using hmem_ep2 1 (bpPrev bp idx) hp1⟩
              simpa [hex] using h
            unfold Digraph.outDeg at hout0
            have hpos : 0 < (@Finset.filter (Fin n) (fun x => D1.Adj (bp.segStart idx) x)
                (Classical.decPred _) Finset.univ).card := Finset.card_pos.mpr ⟨w₁, by simp [h1]⟩
            omega
        · have hprev2 : bp.segKind (bpPrev bp idx) = 2 :=
            (bp_hkind2_alt bp (bpPrev bp idx)).mpr (by rwa [bpNext_bpPrev bp idx])
          have hout0 : D2.outDeg (bp.segStart idx) = 0 := by
            have h := (hD2.2.1 (bp.segStart idx) huD2).1
            have hex : ∃ a len, (a, bp.segStart idx, len) ∈ bpSegEndpoints bp 2 :=
              ⟨bp.segStart (bpPrev bp idx), bp.segLen (bpPrev bp idx),
                by simpa [bpSegTriple, bpNext_bpPrev bp idx] using hmem_ep2 2 (bpPrev bp idx) hprev2⟩
            simpa [hex] using h
          unfold Digraph.outDeg at hout0
          have hpos : 0 < (@Finset.filter (Fin n) (fun x => D2.Adj (bp.segStart idx) x)
              (Classical.decPred _) Finset.univ).card := Finset.card_pos.mpr ⟨w₂, by simp [h2]⟩
          omega
    intro u v₁ v₂ h1 h2
    rcases h1 with h1 | h1 | h1 <;> rcases h2 with h2 | h2 | h2
    · exact hU0 u v₁ v₂ h1 h2
    · exact absurd (hD1.1 _ _ h2).1 (Finset.disjoint_left.mp hdisj01 (hD0.1 _ _ h1).1)
    · exact absurd h2 (h0_no_2 u v₁ v₂ h1)
    · exact absurd (hD0.1 _ _ h2).1 (Finset.disjoint_right.mp hdisj01 (hD1.1 _ _ h1).1)
    · exact hU1 u v₁ v₂ h1 h2
    · exact absurd h2 (h1_no_2 u v₁ v₂ h1)
    · exact absurd h1 (h0_no_2 u v₂ v₁ h2)
    · exact absurd h1 (h1_no_2 u v₂ v₁ h2)
    · exact hU2 u v₁ v₂ h1 h2
  -- Step 7: Characterize `D_tot.Adj` via cyclic steps of `L`, yielding `IsHamiltonCycleGraph D_tot.underlying`!
  have : NeZero L.length := ⟨by omega⟩
  have hL_cyc_adj : ∀ i : Fin L.length, D_tot.Adj (L.get i) (L.get (i + 1)) := by
    intro i
    have h1 : (1 : Fin L.length).1 = 1 := by change 1 % L.length = 1; exact Nat.mod_eq_of_lt (by omega)
    by_cases hlt : i.1 + 1 < L.length
    · have hsucc : (i + 1).1 = i.1 + 1 := by rw [Fin.val_add, h1, Nat.mod_eq_of_lt hlt]
      have hg1 : L.get i = L[i.1]'i.2 := rfl
      have hg2 : L.get (i + 1) = L[i.1 + 1]'hlt := by simp [List.get_eq_getElem, hsucc]
      rw [hg1, hg2]; exact hL_step i.1 hlt
    · have hsucc : (i + 1).1 = 0 := by
        rw [Fin.val_add, h1]
        have : i.1 + 1 = L.length := by omega
        rw [this, Nat.mod_self]
      have hg1 : L.get i = L.getLast hL_ne := by rw [List.get_eq_getElem, List.getLast_eq_getElem]; congr 1; omega
      have hg2 : L.get (i + 1) = L.head hL_ne := by rw [List.get_eq_getElem, List.head_eq_getElem]; congr 1
      rw [hg1, hg2]; exact hL_wrap
  have hD_tot_iff : ∀ i j : Fin L.length, D_tot.Adj (L.get i) (L.get j) ↔ j = i + 1 := by
    intro i j
    constructor
    · intro hadj
      have heq := hD_tot_out_uniq (L.get i) (L.get j) (L.get (i + 1)) hadj (hL_cyc_adj i)
      exact List.nodup_iff_injective_get.mp hL_nd heq
    · rintro rfl; exact hL_cyc_adj i
  refine ⟨isHamiltonCycleGraph_of_list L (by simpa using hn3) hL_nd hL_mem ?_, ?_⟩
  · intro i j
    have hcyc : (SimpleGraph.cycleGraph L.length).Adj i j ↔ j = i + 1 ∨ i = j + 1 := by
      obtain ⟨k, hk⟩ : ∃ k, L.length = k + 2 := ⟨L.length - 2, by omega⟩
      have hsub : ∀ {m : ℕ} [NeZero m] (hm : m = k + 2) (a b : Fin m),
          (SimpleGraph.cycleGraph m).Adj a b ↔ b = a + 1 ∨ a = b + 1 := by
        intro m _ hm; subst hm; intro a b
        rw [SimpleGraph.cycleGraph_adj]
        constructor
        · rintro (h | h)
          · right; have := congrArg (fun x => x + b) h; simpa [sub_add_cancel, add_comm] using this
          · left; have := congrArg (fun x => x + a) h; simpa [sub_add_cancel, add_comm] using this
        · rintro (rfl | rfl)
          · right; simp
          · left; simp
      exact hsub hk i j
    rw [hcyc]
    change (D_tot.Adj (L.get i) (L.get j) ∨ D_tot.Adj (L.get j) (L.get i)) ↔ j = i + 1 ∨ i = j + 1
    rw [hD_tot_iff i j, hD_tot_iff j i]
  · intro u v huv hvu
    obtain ⟨iu, hiu, rfl⟩ := List.mem_iff_getElem.mp (hL_mem u)
    obtain ⟨iv, hiv, rfl⟩ := List.mem_iff_getElem.mp (hL_mem v)
    have h1 : (⟨iv, hiv⟩ : Fin L.length) = ⟨iu, hiu⟩ + 1 :=
      (hD_tot_iff ⟨iu, hiu⟩ ⟨iv, hiv⟩).mp huv
    have h2 : (⟨iu, hiu⟩ : Fin L.length) = ⟨iv, hiv⟩ + 1 :=
      (hD_tot_iff ⟨iv, hiv⟩ ⟨iu, hiu⟩).mp hvu
    have h3 : (⟨iu, hiu⟩ : Fin L.length) = ⟨iu, hiu⟩ + (1 + 1) := by
      calc (⟨iu, hiu⟩ : Fin L.length) = ⟨iv, hiv⟩ + 1 := h2
        _ = (⟨iu, hiu⟩ + 1) + 1 := by rw [h1]
        _ = ⟨iu, hiu⟩ + (1 + 1) := add_assoc _ _ _
    have h20 : (1 + 1 : Fin L.length) = 0 := by
      have := congrArg (fun x : Fin L.length => x - ⟨iu, hiu⟩) h3
      simpa [add_sub_cancel_left] using this.symm
    have hval := congrArg Fin.val h20
    have h1v : (1 : Fin L.length).1 = 1 := by change 1 % L.length = 1; exact Nat.mod_eq_of_lt (by omega)
    rw [Fin.val_add, h1v] at hval
    have hmod : (1 + 1) % L.length = 2 := Nat.mod_eq_of_lt (by omega)
    rw [hmod] at hval
    simp at hval

end Bermond
