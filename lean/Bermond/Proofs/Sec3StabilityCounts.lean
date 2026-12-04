-- Copyright (C) Dave Goel 2026--now.
-- SPDX-License-Identifier: Apache-2.0
module

public import Bermond.Proofs.Sec3StageRepairRaw
public import Bermond.Proofs.Sec3StageRepairSites
public import Bermond.Proofs.Sec2SlabColorsDegree

@[expose] public section

namespace Bermond.Stability

open StageRepair

variable {n s b : ℕ} [NeZero n] {c f κ : ℝ}
variable (st : Stage1Setup n s c f κ b)

abbrev free (M : Finset (Chord n)) : Finset (Fin n) :=
  workingCols n \ matchingVerts (M.image (toEdge st))

noncomputable abbrev fraction (M : Finset (Chord n)) : ℝ := ((free st M).card : ℝ) / n

private theorem image_edits {α β : Type*} [DecidableEq α] [DecidableEq β] (u v : Finset α)
    (φ : α → β) (inj : Function.Injective φ) :
    symmDiffCard (u.image φ) (v.image φ) = symmDiffCard u v := by
  simp only [symmDiffCard, ← Finset.image_sdiff _ _ inj, ← Finset.image_union,
    Finset.card_image_of_injective _ inj]

theorem free_edits (U V : Finset (Chord n)) :
    symmDiffCard (free st U) (free st V) ≤ 2*symmDiffCard U V := by
  have h := sites_edits (U.image (toEdge st)) (V.image (toEdge st))
  rw [image_edits _ _ _ (toEdge_injective st)] at h
  apply le_trans _ h
  apply Finset.card_le_card
  intro v hv
  simp only [free, Finset.mem_union, Finset.mem_sdiff] at *
  tauto

theorem removed_le {α : Type*} [DecidableEq α] (A B : Finset α) :
    (A \ B).card ≤ symmDiffCard A B := Finset.card_le_card Finset.subset_union_left

private theorem symm_card {α : Type*} [DecidableEq α] (A B : Finset α) :
    symmDiffCard B A = symmDiffCard A B := by simp only [symmDiffCard,Finset.union_comm]

private theorem abs_card_le {α : Type*} [DecidableEq α] (A B : Finset α) {k : ℕ}
    (hAB : (A \ B).card ≤ k) (hBA : (B \ A).card ≤ k) :
    |(A.card : ℝ) - B.card| ≤ k := by
  have h₁ := Finset.card_le_card_sdiff_add_card (s := A) (t := B)
  have h₂ := Finset.card_le_card_sdiff_add_card (s := B) (t := A)
  rw [abs_le]
  have ab : (A.card : ℝ) ≤ B.card + (k : ℝ) := by exact_mod_cast (show A.card ≤ B.card+k by omega)
  have ba : (B.card : ℝ) ≤ A.card + (k : ℝ) := by exact_mod_cast (show B.card ≤ A.card+k by omega)
  constructor <;> linarith

theorem free_size (U V : Finset (Chord n)) {t : ℕ} (ht : symmDiffCard U V ≤ t) :
    |((free st U).card : ℝ) - (free st V).card| ≤ 2*(t : ℝ) := by
  have h := (free_edits st U V).trans (Nat.mul_le_mul_left 2 ht)
  have h' := removed_le (free st V) (free st U)
  rw [symm_card] at h'
  simpa using abs_card_le (free st U) (free st V) ((removed_le ..).trans h) (h'.trans h)

open Classical in
private theorem union_count (I : Finset (Fin s)) (z : Fin n) (F : Finset (Fin n)) :
    colorUnionDeg st.decomp.cycles I z F =
      (F.filter fun x => ∃ j ∈ I, (st.decomp.cycles j).Adj z x).card := by
  classical
  let row := fun j => F.filter fun x => (st.decomp.cycles j).Adj z x
  have eqv : I.biUnion row = F.filter fun x => ∃ j ∈ I, (st.decomp.cycles j).Adj z x := by
    ext x
    simp only [Finset.mem_biUnion, row, Finset.mem_filter]
    aesop
  rw [← eqv, Finset.card_biUnion]
  · rfl
  · intro i hi j hj hij
    apply Finset.disjoint_left.mpr
    intro w hw hw'
    exact SimpleGraph.disjoint_left.mp (st.decomp.pairwiseDisjoint hij) z w
      (Finset.mem_filter.mp hw).2 (Finset.mem_filter.mp hw').2

theorem degree_edit (U V : Finset (Chord n)) {t : ℕ} (ht : symmDiffCard U V ≤ t)
    (I : Finset (Fin s)) (z : Fin n) :
    |(colorUnionDeg st.decomp.cycles I z (free st U) : ℝ) -
      colorUnionDeg st.decomp.cycles I z (free st V)| ≤ 2*(t : ℝ) := by
  classical
  rw [union_count,union_count]
  let P := fun x => ∃ j ∈ I, (st.decomp.cycles j).Adj z x
  have mono (F G : Finset (Fin n)) : F.filter P \ G.filter P ⊆ F \ G := by
    intro x hx
    simp only [Finset.mem_sdiff,Finset.mem_filter] at hx ⊢
    exact ⟨hx.1.1, fun hg => hx.2 ⟨hg,hx.1.2⟩⟩
  have h := (free_edits st U V).trans (Nat.mul_le_mul_left 2 ht)
  have h' := removed_le (free st V) (free st U)
  rw [symm_card] at h'
  simpa using abs_card_le _ _ ((Finset.card_le_card (mono (free st U) (free st V))).trans
    ((removed_le ..).trans h)) ((Finset.card_le_card (mono (free st V) (free st U))).trans (h'.trans h))

private noncomputable def edgesOn (G : SimpleGraph (Fin n)) (F : Finset (Fin n)) := by
  classical exact Finset.univ.filter fun e : Sym2 (Fin n) => e ∈ G.edgeSet ∧ ∀ v ∈ e, v ∈ F

omit [NeZero n] in
private theorem edgesOn_card (G : SimpleGraph (Fin n)) (F : Finset (Fin n)) :
    (edgesOn G F).card = inducedEdgeCount G F := by
  classical
  unfold edgesOn inducedEdgeCount
  congr 1
  ext e
  simp

private theorem edges_removed (j : Fin s) (F H : Finset (Fin n)) :
    (edgesOn (st.decomp.cycles j) F \ edgesOn (st.decomp.cycles j) H).card ≤ 2*(F \ H).card := by
  classical
  let G := st.decomp.cycles j
  have sub : edgesOn G F \ edgesOn G H ⊆ (F \ H).biUnion (fun v => G.incidenceFinset v) := by
    intro e he
    obtain ⟨ha,hb⟩ := Finset.mem_sdiff.mp he
    obtain ⟨_,hg,hF⟩ := Finset.mem_filter.mp ha
    have hex : ∃ v ∈ e, v ∉ H := by
      by_contra! no
      exact hb (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hg,no⟩)
    obtain ⟨v,hv,hn⟩ := hex
    exact Finset.mem_biUnion.mpr ⟨v,Finset.mem_sdiff.mpr ⟨hF v hv, hn⟩,
      SimpleGraph.mem_incidenceFinset.mpr ⟨hg,hv⟩⟩
  apply (Finset.card_le_card sub).trans
  apply Finset.card_biUnion_le.trans
  have deg (v : Fin n) : (G.incidenceFinset v).card = 2 := by
    rw [SimpleGraph.card_incidenceFinset_eq_degree, ← SimpleGraph.ncard_neighborSet]
    exact SlabColors.cycle_neighbor_count (st.decomp.isCycle j) v
  simp [deg, Nat.mul_comm]

theorem edges_edit (U V : Finset (Chord n)) {t : ℕ} (ht : symmDiffCard U V ≤ t) (j : Fin s) :
    |(inducedEdgeCount (st.decomp.cycles j) (free st U) : ℝ) -
      inducedEdgeCount (st.decomp.cycles j) (free st V)| ≤ 4*(t : ℝ) := by
  have h := (free_edits st U V).trans (Nat.mul_le_mul_left 2 ht)
  have h₁ := (removed_le (free st U) (free st V)).trans h
  have h₂ := removed_le (free st V) (free st U)
  rw [symm_card] at h₂
  have e₁ := edges_removed st j (free st U) (free st V)
  have e₂ := edges_removed st j (free st V) (free st U)
  simp only [← edgesOn_card]
  simpa only [Nat.cast_mul, Nat.cast_ofNat] using abs_card_le
    (edgesOn (st.decomp.cycles j) (free st U)) (edgesOn (st.decomp.cycles j) (free st V))
    (by omega : _ ≤ 4*t) (by omega : _ ≤ 4*t)

theorem rectangle_edit (U V : Finset (Chord n)) {t : ℕ} (ht : symmDiffCard U V ≤ t)
    (S : Finset (Fin n)) (I : Finset (Fin s)) :
    |(incidenceSum st.decomp.cycles I S (free st U) : ℝ) -
      incidenceSum st.decomp.cycles I S (free st V)| ≤ 2*(t : ℝ)*n := by
  simp only [incidenceSum, Nat.cast_sum, ← Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs ..).trans
  calc
    _ ≤ ∑ _z ∈ S, 2*(t : ℝ) := Finset.sum_le_sum fun z _ => by
      simpa only [colorUnionDeg, Nat.cast_sum, ← Finset.sum_sub_distrib] using degree_edit st U V ht I z
    _ = 2*(t : ℝ)*S.card := by simp [mul_comm]
    _ ≤ _ := by
      gcongr
      exact_mod_cast Finset.card_le_univ S |>.trans_eq (Fintype.card_fin n)

end Bermond.Stability
