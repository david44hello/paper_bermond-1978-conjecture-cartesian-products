-- Copyright (C) Dave Goel 2026--now.
-- SPDX-License-Identifier: Apache-2.0
module

public import Bermond.Proofs.Sec3LocalOne
public import Bermond.Proofs.Sec2SlabPortsBlue
public import Bermond.Proofs.Sec2SlabColorsDegree
public import Mathlib.Data.Finset.Sort

/-! # Reading the free circle off the connected switched support -/

@[expose] public section

namespace Bermond
namespace CircleExist

open SimpleGraph LocalOne

variable {L : ℕ} [NeZero L] {σ : Fin L → Bool} {U : Finset (Sym2 (Fin L))}

/-- Remove the internal join between the two halves of every free port. -/
def cut (σ : Fin L → Bool) (U : Finset (Sym2 (Fin L))) : SimpleGraph (HalfEdge L) where
  Adj a b := (switchedGraph σ U).Adj a b ∧
    ¬ ∃ x ∉ matchingVerts U, s(a,b) = s((x,0),(x,1))
  symm := ⟨fun _ _ h => ⟨h.1.symm,fun ⟨x,hx,he⟩ =>
    h.2 ⟨x,hx,(Sym2.eq_swap ..).trans he⟩⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

theorem cut_le : cut σ U ≤ switchedGraph σ U := fun _ _ h => h.1

private theorem free_join {x : Fin L} (hx : x ∉ matchingVerts U) :
    (switchedGraph σ U).Adj (x,0) (x,1) := by
  refine ⟨by simp, Or.inr ⟨⟨by simp,by simp⟩,Or.inl ⟨rfl,by simp,?_⟩⟩⟩
  exact fun e he h => hx (Finset.mem_biUnion.mpr ⟨e,he,Sym2.mem_toFinset.mpr h⟩)

theorem free_leaf {a b c : HalfEdge L} (hx : a.1 ∉ matchingVerts U) (ha : a.2 ≠ 2)
    (hb : (cut σ U).Adj a b) (hc : (cut σ U).Adj a c) : b = c := by
  have arc {t : HalfEdge L} (ht : (cut σ U).Adj a t) : arcAdj a t := by
    obtain h | ⟨⟨ha2,ht2⟩,hu | hm⟩ := ht.1.2
    · exact h
    · exfalso
      apply ht.2
      refine ⟨a.1,hx,?_⟩
      obtain ⟨x,k⟩ := a
      obtain ⟨y,z⟩ := t
      obtain ⟨rfl,hn,_⟩ := hu
      change k ≠ 2 at ha2
      change z ≠ 2 at ht2
      change k ≠ z at hn
      fin_cases k <;> fin_cases z <;> simp_all [Sym2.eq_swap]
    · exact (hx (Finset.mem_biUnion.mpr ⟨_,hm.1,by simp⟩)).elim
  obtain ab := arc hb
  obtain ac := arc hc
  rcases ab with ⟨h,rfl⟩ | ⟨h,_⟩ | ⟨h,_⟩ | ⟨h,rfl⟩ <;>
    rcases ac with ⟨h',rfl⟩ | ⟨h',_⟩ | ⟨h',_⟩ | ⟨h',rfl⟩ <;> simp_all

private theorem interior_neighbors {W : Type*} {G : SimpleGraph W} {a b z : W}
    (w : G.Walk a b) (hp : w.IsPath) (hz : z ∈ w.support.tail.dropLast) :
    ∃ p q, G.Adj z p ∧ G.Adj z q ∧ p ≠ q := by
  induction w with
  | nil => simp at hz
  | @cons a t b e w ih =>
    obtain ⟨hq,havoid⟩ := (Walk.cons_isPath_iff ..).mp hp
    cases w with
    | nil => simp at hz
    | @cons _ c _ f r =>
      simp only [Walk.support_cons,List.tail_cons,List.dropLast_cons_of_ne_nil r.support_ne_nil,
        List.mem_cons] at hz
      rcases hz with rfl | hz
      · exact ⟨a,c,e.symm,f,fun he => havoid (by simp [he])⟩
      · exact ih hq hz

theorem cut_path_internal {a b : HalfEdge L} (w : (cut σ U).Walk a b) (hp : w.IsPath) :
    ∀ z ∈ w.support.tail.dropLast, Allowed U z := by
  intro z hz
  by_contra! h
  obtain ⟨a,b,ha,hb,hn⟩ := interior_neighbors w hp hz
  exact hn (free_leaf (fun hh => h (.inr hh)) (fun hh => h (.inl hh)) ha hb)

private theorem free_edge_rank {T : ℕ} [NeZero T] (hT : 3 ≤ T)
    (tour : cycleGraph T ≃g switchedGraph σ U) {x : Fin L} (hx : x ∉ matchingVerts U) :
    ∃ (k : Fin T) (b : Bool), tour k = entryHalf x b ∧ tour (k+1) = exitHalf x b := by
  let p := tour.symm (x,0)
  let q := tour.symm (x,1)
  have adj : (cycleGraph T).Adj p q := tour.symm.toHom.map_rel' (free_join hx)
  have one {j : Fin T} (h : j.val = 1) : j = 1 := Fin.ext (by
    simpa [Nat.mod_eq_of_lt (show 1 < T by omega)] using h)
  rcases cycleGraph_adj'.mp adj with h | h
  · have eq : p = q+1 := by simpa [add_comm] using sub_eq_iff_eq_add.mp (one h)
    exact ⟨q,false,tour.apply_symm_apply _,by rw [← eq]; exact tour.apply_symm_apply _⟩
  · have eq : q = p+1 := by simpa [add_comm] using sub_eq_iff_eq_add.mp (one h)
    exact ⟨p,true,tour.apply_symm_apply _,by rw [← eq]; exact tour.apply_symm_apply _⟩

private theorem of_tour {T N : ℕ} [NeZero T] [NeZero N] (hT : 3 ≤ T)
    (tour : cycleGraph T ≃g switchedGraph σ U)
    (hcard : (Finset.univ \ matchingVerts U).card = N) :
    Nonempty (SwitchedFreeCircle σ U N) := by
  classical
  let F : Finset (Fin L) := Finset.univ \ matchingVerts U
  have free (x : F) : x.val ∉ matchingVerts U := (Finset.mem_sdiff.mp x.property).2
  choose rank dir hr he using fun x : F => free_edge_rank hT tour (free x)
  have rank_inj : Function.Injective rank := by
    intro x y eq
    apply Subtype.ext
    exact congrArg Prod.fst ((hr x).symm.trans ((congrArg tour eq).trans (hr y)))
  let S := Finset.univ.image rank
  have hs : S.card = N := by
    rw [Finset.card_image_of_injective _ rank_inj,Finset.card_univ,Fintype.card_coe]
    exact hcard
  let pos := S.orderEmbOfFin hs
  have access (i : Fin N) : ∃ x : F, rank x = pos i := by
    obtain ⟨x,_,h⟩ := Finset.mem_image.mp (S.orderEmbOfFin_mem hs i)
    exact ⟨x,h⟩
  choose port hpos using access
  have all (x : F) : ∃ i, port i = x := by
    have hx : rank x ∈ S := Finset.mem_image_of_mem _ (Finset.mem_univ _)
    have hh : rank x ∈ Set.range pos := by rwa [show Set.range pos = S from S.range_orderEmbOfFin hs]
    obtain ⟨i,hi⟩ := hh
    exact ⟨i,rank_inj ((hpos i).trans hi)⟩
  let ord : Fin N ↪ Fin L := ⟨fun i => (port i).val,fun i j eq =>
    pos.injective (((hpos i).symm.trans (congrArg rank (Subtype.ext eq))).trans (hpos j))⟩
  have enter (i) : tour (pos i) = entryHalf (ord i) (dir (port i)) := hpos i ▸ hr (port i)
  have leave (i) : tour (pos i+1) = exitHalf (ord i) (dir (port i)) := hpos i ▸ he (port i)
  have keep (k : Fin T) (hk : ∀ i, pos i ≠ k) :
      (cut σ U).Reachable (tour k) (tour (k+1)) := by
    apply Adj.reachable
    refine ⟨tour.toHom.map_rel' (cycleGraph_adj'.mpr (Or.inr (by
      simp [Nat.mod_eq_of_lt (show 1 < T by omega)]))),?_⟩
    rintro ⟨x,hx,eq⟩
    let xf : F := ⟨x,Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,hx⟩⟩
    obtain ⟨i,hi⟩ := all xf
    apply hk i
    apply SlabPorts.edge_index_inj hT _ tour.injective
    change s(tour (pos i),tour (pos i+1)) = s(tour k,tour (k+1))
    rw [enter,leave,eq]
    have ho : ord i = x := congrArg Subtype.val hi
    rw [ho]
    cases dir (port i) <;> simp [entryHalf,exitHalf,Sym2.eq_swap]
  refine ⟨⟨ord,fun i => dir (port i),?_,?_⟩⟩
  · intro x
    constructor
    · rintro ⟨i,rfl⟩
      exact free (port i)
    · intro hx
      obtain ⟨i,hi⟩ := all ⟨x,Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,hx⟩⟩
      exact ⟨i,congrArg Subtype.val hi⟩
  · intro i
    have ar := SlabPorts.ordered_arcs (cut σ U) tour pos pos.strictMono keep i
    rw [enter,leave] at ar
    obtain ⟨w,hw⟩ := ar.exists_isPath
    let p := w.map (SimpleGraph.Hom.ofLE cut_le)
    have same : p.support = w.support := by simp [p,Walk.support_map,SimpleGraph.Hom.ofLE]
    have hp : p.IsPath := hw.map (show Function.Injective (SimpleGraph.Hom.ofLE cut_le) from fun _ _ eq => eq)
    have hlen : 1 ≤ p.length := by
      by_contra! h
      have eq := Walk.eq_of_length_eq_zero (p := p) (by omega)
      have ho := ord.injective (congrArg Prod.fst eq)
      have bits := congrArg Prod.snd eq
      change (exitHalf (ord i) (dir (port i))).2 = (entryHalf (ord (i+1)) (dir (port (i+1)))).2 at bits
      rw [← ho] at bits
      cases h : dir (port i) <;> simp [exitHalf,entryHalf,h] at bits
    refine ⟨p,hp,hlen,?_⟩
    intro z hz
    exact cut_path_internal w hw z (by rw [← same]; exact hz)

end CircleExist

/-- The connected signed switch induces an actual free-circle traversal for every
positive free-set cardinality, including a single free port. -/
theorem switchedFreeCircle_exists {L N : ℕ} [NeZero L] [NeZero N]
    (σ : Fin L → Bool) (U : Finset (Sym2 (Fin L))) (hm : IsMatching U)
    (hd : (signedCrossingMatrix σ U).det = 1)
    (hcard : (Finset.univ \ matchingVerts U).card = N) :
    Nonempty (SwitchedFreeCircle σ U N) := by
  let T := Fintype.card (HalfEdge L)
  have hT : 3 ≤ T := by
    have := NeZero.pos L
    simp [T,Fintype.card_prod]
    omega
  let : NeZero T := ⟨by omega⟩
  obtain ⟨_,⟨tour⟩⟩ := SlabColors.hamilton_of_preconnected_degree hT
    (switched_preconnected_of_det_one σ U hm hd) (switchedDegree σ U hm)
  exact CircleExist.of_tour hT tour hcard

end Bermond
