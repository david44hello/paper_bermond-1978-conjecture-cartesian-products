-- Copyright (C) Dave Goel 2026--now.
-- SPDX-License-Identifier: Apache-2.0
module

public import Bermond.Proofs.Sec3StageRepairUniform
public import Bermond.Proofs.Sec3LocalOne

@[expose] public section

namespace Bermond.StageRepair

open SimpleGraph Finset

private theorem chord_incidence {J V : Type*} [Fintype J] [DecidableEq J] [Fintype V]
    (O : J ↪ V) (G : SimpleGraph V) (P : Finset (Sym2 J))
    (hG : IsHamiltonCycleGraph G) (hP : ∀ e ∈ P, Sym2.map O e ∈ G.edgeSet) (u : J) :
    (P.filter fun e => u ∈ e).card ≤ 2 := by
  classical
  let E := P.filter fun e => u ∈ e
  let other (e : {e // e ∈ E}) := Sym2.Mem.other (mem_filter.mp e.prop).2
  have adj (e : {e // e ∈ E}) : G.Adj (O u) (O (other e)) := by
    have h := hP e.val (mem_filter.mp e.prop).1
    rw [← Sym2.other_spec (mem_filter.mp e.prop).2] at h
    exact h
  have hinj : Function.Injective other := by
    intro e f he
    apply Subtype.ext
    calc _ = s(u,other e) := (Sym2.other_spec (mem_filter.mp e.prop).2).symm
         _ = _ := congrArg (fun w => s(u,w)) he
         _ = _ := Sym2.other_spec (mem_filter.mp f.prop).2
  let dest (e : {e // e ∈ E}) : G.neighborSet (O u) := ⟨_,adj e⟩
  have h := Fintype.card_le_of_injective dest (fun _ _ h => hinj (O.injective (congrArg Subtype.val h)))
  have hg := SlabColors.cycle_neighbor_count hG (O u)
  rw [Set.ncard_eq_toFinset_card',Set.toFinset_card] at hg
  change E.card ≤ 2
  rw [← Fintype.card_coe]
  exact h.trans_eq hg

/-- Pull the distinct surviving physical chords back to free-circle coordinates.
Every surviving four-site test puts both original flanks and the head in the
free set, so its physical edge is still a strict chord. -/
theorem testPoolInput (c f κ : ℝ) (b : ℕ) : TestPoolInput c f κ b := by
  classical
  intro n s _ _ st U hU N _ hN circ j Q good floor
  let o := siteOrder st circ.order
  let S := Q.image (Stability.testEdge st)
  let P : Edges N := univ.filter fun p => Sym2.map o p ∈ S
  have hN' : 4 ≤ n-4 := by
    have h := Fintype.card_le_of_injective _ circ.order.injective
    simp only [Fintype.card_fin] at h
    omega
  have fact (t : Stability.TestIndex n) (ht : t ∈ Q) :
      ∃ i k : Fin N, circ.order i = t.1 ∧ o k = t.2 ∧
        ¬ IsPerimeterEdge o s(o i,o k) := by
    obtain ⟨adj,_,_,np,hs⟩ := good t ht
    let u := t.1
    have freecol (a : Fin (n-4)) (ha : toVertex st a ∈ Stability.footprint st t) :
        a ∉ matchingVerts U := (Greedy.mem_free_col st a).mp (hs ha)
    have inF : t.2 ∈ Greedy.free st U := hs (by simp [Stability.footprint,quadrupleTest])
    rw [← siteOrder_image st circ] at inF
    obtain ⟨k,_,hk⟩ := mem_image.mp inF
    let v := circ.order k
    have hv : toVertex st v = t.2 := hk
    have diff : v ≠ u-1 ∧ v ≠ u ∧ v ≠ u+1 := by
      constructor
      · intro h
        apply np
        refine ⟨u-1,?_⟩
        rw [← hv,h,sub_add_cancel]
        exact Sym2.eq_swap
      · constructor
        · intro h
          have hr : (st.decomp.cycles j).Adj (toVertex st u) (toVertex st v) := hv ▸ adj
          exact hr.ne (congrArg _ h.symm)
        · intro h
          exact np ⟨u, by rw [← hv,h]⟩
    have allfree : ({u-1,u,u+1,v} : Finset (Fin (n-4))) ∩ matchingVerts U = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro a ha
      obtain ⟨hz,bad⟩ := mem_inter.mp ha
      simp only [mem_insert,mem_singleton] at hz
      rcases hz with rfl | rfl | rfl | rfl <;> apply freecol _ _ bad
      all_goals simp [Stability.footprint,quadrupleTest,u, v, hv]
    obtain ⟨i,k',hi,hk',strict⟩ := lem_3_4_part1_strict_chord_floor_proved
      hN' (by omega) st.σ U hU circ u v diff allfree
    refine ⟨i,k,hi,hk,?_⟩
    rintro ⟨l,hl⟩
    apply strict
    refine ⟨l,?_⟩
    apply Sym2.map.injective (toVertex_injective st)
    change s(toVertex st u,toVertex st v) = s(o l,o (l+1))
    rw [← hi]
    exact hl
  have image : P.image (Sym2.map o) = S := by
    apply Subset.antisymm
    · rintro e he
      obtain ⟨p,hp,rfl⟩ := mem_image.mp he
      exact (mem_filter.mp hp).2
    · rintro e he
      obtain ⟨t,ht,rfl⟩ := mem_image.mp he
      obtain ⟨i,k,hi,hk,_⟩ := fact t ht
      have h : Sym2.map o s(i,k) = Stability.testEdge st t := by
        change s(toVertex st (circ.order i),o k) = _
        rw [hi,hk]
      exact mem_image.mpr ⟨_,mem_filter.mpr ⟨mem_univ _,h ▸ mem_image_of_mem _ ht⟩,h⟩
  have each (p) (hp : p ∈ P) : ¬p.IsDiag ∧ Sym2.map circ.order p ∈ candidates st j ∧
      ¬ IsPerimeterEdge o (Sym2.map o p) := by
    obtain ⟨t,ht,he⟩ := mem_image.mp (mem_filter.mp hp).2
    obtain ⟨i,k,hi,hk,strict⟩ := fact t ht
    have h : Sym2.map o s(i,k) = Stability.testEdge st t := by
      change s(toVertex st (circ.order i),o k) = _
      rw [hi,hk]
    have hpt := Sym2.map.injective o.injective (h.trans he)
    obtain ⟨adj,allow,arc,_,_⟩ := good t ht
    have ik : i ≠ k := by
      intro eq
      have ho : o i = toVertex st t.1 := congrArg (toVertex st) hi
      apply (show (st.decomp.cycles j).Adj (toVertex st t.1) t.2 from adj).ne
      exact ho.symm.trans ((congrArg o eq).trans hk)
    subst p
    refine ⟨fun hd => ik (Sym2.mk_isDiag_iff.mp hd),(mem_candidates st).mpr ?_,strict⟩
    have heHost : toEdge st (Sym2.map circ.order s(i,k)) = Stability.testEdge st t := h
    rw [heHost]
    exact ⟨adj,allow,arc⟩
  refine ⟨P,each,?_,?_⟩
  · exact chord_incidence o _ P (st.decomp.isCycle j)
      (by
        intro p hp
        have eq : Sym2.map o p = toEdge st (Sym2.map circ.order p) := by
          induction p using Sym2.inductionOn with | _ x y => rfl
        exact eq ▸ ((mem_candidates st).mp (each p hp).2.1).1)
  · have hc : P.card = S.card := by rw [← image,card_image_of_injective _ (Sym2.map.injective o.injective)]
    rw [hc]
    dsimp only [S]
    linarith

end Bermond.StageRepair
