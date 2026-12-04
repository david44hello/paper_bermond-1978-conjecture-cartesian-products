-- Copyright (C) Dave Goel 2026--now.
-- SPDX-License-Identifier: Apache-2.0
module

public import Bermond.Proofs.Sec3StageRepairStep
public import Bermond.Proofs.Sec3StageRepairEven
public import Bermond.Proofs.Sec3StageRepairIteration
public import Bermond.Proofs.Sec3RepairThresholds

/-! # Construction from the raw greedy leaf and the per-step strict-chord pools -/

@[expose] public section

namespace Bermond
namespace StageRepair

variable {n s b : ℕ} [NeZero n] {c f κ : ℝ} (st : Stage1Setup n s c f κ b)

theorem raw_full_size {raw : Edges (n-4)} (v : Greedy.Valid st raw)
    (h : IsRainbowMatching st.decomp.cycles st.C_colors st.k (workingCols n) (raw.image (toEdge st))) :
    raw.card = st.targetSize := by
  classical
  rw [← Greedy.sum_used st v]
  apply Finset.sum_congr rfl
  intro j hj
  obtain ⟨S,hS,hcard⟩ := h.2.2.2 j hj
  let part := raw.filter fun e => toEdge st e ∈ (st.decomp.cycles j).edgeSet
  have eq : part.image (toEdge st) = S := by
    ext e
    rw [hS,Finset.mem_image]
    constructor
    · rintro ⟨x,hx,rfl⟩
      obtain ⟨hin,hc⟩ := Finset.mem_filter.mp hx
      exact ⟨Finset.mem_image_of_mem _ hin,hc⟩
    · rintro ⟨hin,hc⟩
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hin
      exact ⟨_,Finset.mem_filter.mpr ⟨hx,hc⟩,rfl⟩
  change part.card = _
  rw [← Finset.card_image_of_injective part (toEdge_injective st),eq,hcard]

theorem good_raw_leaf {Cd Ce Cr Cn ε : ℝ} (hp : 0 < greedyEventProb st
    (RawGood st Cd Ce Cr Cn ε) (st.targetSize-st.M₀.card) st.M₀) :
    ∃ raw, RawGood st Cd Ce Cr Cn ε raw ∧ Greedy.Valid st raw ∧ ArcOK st raw ∧ raw.card = st.targetSize := by
  let Q := fun M => Greedy.Valid st M ∧ ArcOK st M
  obtain ⟨raw,good,v,arc⟩ := greedy_trajectory st (Q := Q) (fun _ h _ e =>
    ⟨Greedy.valid_insert st h.1 e,arcOK_insert st h.2 e⟩) _ _ ⟨Greedy.valid_seed st,by
      intro _ _ _ _ _ h; simp at h⟩ hp
  exact ⟨raw,good,v,arc,raw_full_size st v good.2.1⟩

/-- The projected circle contains precisely the free host vertices. -/
theorem siteOrder_image [NeZero (n-4)] {N : ℕ} [NeZero N] {U : Edges (n-4)}
    (circ : SwitchedFreeCircle st.σ U N) :
    Finset.univ.image (siteOrder st circ.order) = Greedy.free st U := by
  rw [Greedy.free_eq_image]
  ext x
  constructor
  · intro hx
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_image.mpr ⟨_,Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,
      (circ.range_eq_free _).mp ⟨i,rfl⟩⟩,rfl⟩
  · intro hx
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨i,hi⟩ := (circ.range_eq_free _).mpr (Finset.mem_sdiff.mp hy).2
    exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,congrArg (toVertex st) hi⟩

/-- Quantitative deterministic repair, uniform over every intermediate matching
within the prescribed budget of the raw one. -/
theorem repair_raw [NeZero (n-4)] (raw : Edges (n-4)) (vraw : Greedy.Valid st raw)
    (arc : ArcOK st raw) (full : raw.card = st.targetSize)
    (d : ℕ) (hd : f2Nullity (signedCrossingMatrix st.σ raw) ≤ d)
    (density : 3*st.targetSize + 20*st.M₀.card ≤ 10*(st.targetSize-(d+1)))
    (room : ∀ U, Greedy.Valid st U → U.card ≤ st.targetSize → 9 ≤ (Greedy.free st U).card)
    (pools : ∀ U, Greedy.Valid st U → U.card < st.targetSize →
      symmDiffCard raw U ≤ 4*(d+1) → ∀ N [NeZero N] (circ : SwitchedFreeCircle st.σ U N),
      ∀ j ∈ missing st U, ∃ P₀ : Edges N,
        (∀ p ∈ P₀, ¬p.IsDiag ∧ Sym2.map circ.order p ∈ candidates st j) ∧
        Visibility st.decomp.cycles (siteOrder st circ.order) circ.portSign st.C_colors
          P₀ (24+4*b) st.targetSize) :
    ∃ M, Greedy.Valid st M ∧ ArcOK st M ∧ M.card = st.targetSize ∧
      (signedCrossingMatrix st.σ M).det = 1 ∧ symmDiffCard raw M ≤ 4*(d+1) := by
  classical
  obtain ⟨start,hs,hsub,hdet,even,loss⟩ := even_submatching st.σ vraw.seed (seed_even_small st).1 st.hM₀_det
  have size : start.card ≤ st.targetSize := full ▸ Finset.card_le_card hsub
  have loss' : raw.card-start.card ≤ d+1 := by omega
  let P := fun U => Greedy.Valid st U ∧ ArcOK st U ∧ Even U.card ∧
    (signedCrossingMatrix st.σ U).det = 1 ∧ start.card ≤ U.card
  have evenDiff : Even (st.targetSize-start.card) := by
    obtain ⟨k,hk⟩ := st.hq_even
    change st.targetSize = k+k at hk
    obtain ⟨l,hl⟩ := even
    exact ⟨k-l,by omega⟩
  have validStart := valid_subset st vraw hs hsub
  have arcStart : ArcOK st start := fun j hj h2 hsize e he =>
    arc j hj h2 hsize e (Finset.mem_sdiff.mpr ⟨hsub (Finset.mem_sdiff.mp he).1,(Finset.mem_sdiff.mp he).2⟩)
  obtain ⟨M,hM,mc,md⟩ := finish_by_pairs start P evenDiff size
    ⟨validStart,arcStart,even,hdet,le_rfl⟩ (by
      intro U hU short cost
      obtain ⟨v,ok,ev,det,grown⟩ := hU
      have close := raw_edit_budget hsub loss' (U := U) (by omega) cost
      let N := (Finset.univ \ matchingVerts U).card
      have cardF : (Greedy.free st U).card = N := by
        rw [Greedy.free_eq_image,Finset.card_image_of_injective _ (Greedy.col_injective st)]
      have hn : 9 ≤ N := cardF ▸ room U v short.le
      let : NeZero N := ⟨by omega⟩
      obtain ⟨circ⟩ := switchedFreeCircle_exists (N := N) st.σ U v.matching det rfl
      obtain ⟨T,vt,at',et,dt,ct,nt⟩ := extend_partial st v ok ev det short (by omega)
        circ hn (pools U v short close N circ)
      exact ⟨T,⟨vt,at',et,dt,by omega⟩,ct,nt⟩)
  exact ⟨M,hM.1,hM.2.1,mc,hM.2.2.2.1,raw_edit_budget hsub loss' (by omega) (mc ▸ md)⟩

end StageRepair
end Bermond

