-- Copyright (C) Dave Goel 2026--now.
-- SPDX-License-Identifier: Apache-2.0
module

public import Bermond.Proofs.Sec3LocalOne
public import Bermond.Proofs.Sec2Degree

/-! # Components between consecutive free ports -/

@[expose] public section

namespace Bermond.LocalTwo

open SimpleGraph LocalOne

variable {L N : ℕ} [NeZero L] [NeZero N] {σ : Fin L → Bool}
variable {U : Finset (Sym2 (Fin L))}

/-- The part of a switched circle left after cutting its free port edges. -/
def gapGraph (σ : Fin L → Bool) (U : Finset (Sym2 (Fin L))) : SimpleGraph (HalfEdge L) where
  Adj v w := (switchedGraph σ U).Adj v w ∧ (v.1 ≠ w.1 ∨ v.2 = 2 ∨ w.2 = 2)
  symm := ⟨fun _ _ ⟨h,e⟩ => ⟨h.symm,by tauto⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

abbrev ent (C : SwitchedFreeCircle σ U N) (i : Fin N) := entryHalf (C.order i) (C.sign i)
abbrev extHalf (C : SwitchedFreeCircle σ U N) (i : Fin N) := exitHalf (C.order i) (C.sign i)

theorem entry_ne_exit (C : SwitchedFreeCircle σ U N) (i j : Fin N) :
    ent C i ≠ extHalf C j := by
  intro eq
  have ij := C.order.injective (congrArg Prod.fst eq)
  subst j
  have he := congrArg Prod.snd eq
  cases z : C.sign i <;> simp [ent,extHalf,entryHalf,exitHalf,z] at he

theorem next_ne (i : Fin N) (hN : 2 ≤ N) : i+1 ≠ i := by
  intro he
  have h : (1 : Fin N) = 0 := add_left_cancel (show i+1 = i+0 by simpa using he)
  have hh := congrArg Fin.val h
  simp [Nat.mod_eq_of_lt (show 1 < N by omega)] at hh

private theorem mem_middle {V : Type*} {G : SimpleGraph V} {x y z : V}
    (p : G.Walk x y) (hz : z ∈ p.support) (hx : z ≠ x) (hy : z ≠ y) :
    z ∈ p.support.tail.dropLast := by
  cases p with
  | nil => simp_all
  | cons e q =>
    simp only [Walk.support_cons,List.tail_cons] at *
    exact List.mem_dropLast_of_mem_of_ne_getLast ((List.mem_cons.mp hz).resolve_left hx)
      (by simpa using hy)

theorem reach_of_support_steps {V : Type*} {G H : SimpleGraph V} {x y : V}
    (p : G.Walk x y) (h : ∀ v ∈ p.support, ∀ w ∈ p.support, G.Adj v w → H.Adj v w) :
    H.Reachable x y := by
  induction p with
  | nil => exact Reachable.refl _
  | cons e q ih =>
    exact (h _ (by simp) _ (by simp) e).reachable.trans
      (ih fun v hv w hw => h v (by simp [hv]) w (by simp [hw]))

theorem step_reachable (C : SwitchedFreeCircle σ U N) (hN : 2 ≤ N) (i : Fin N) :
    (gapGraph σ U).Reachable (extHalf C i) (ent C (i+1)) := by
  obtain ⟨p,_,_,hin⟩ := C.step_path i
  apply reach_of_support_steps p
  intro v hv w hw e
  refine ⟨e,?_⟩
  by_contra! bad
  obtain ⟨eq,v2,w2⟩ := bad
  have free : v.1 ∉ matchingVerts U := by
    intro h
    obtain ⟨f,hf,hm⟩ := Finset.mem_biUnion.mp h
    rcases e.2 with ha | ⟨_,hfree | hpair⟩
    · rcases ha with ⟨_,hg⟩ | ⟨hg,_⟩ | ⟨hg,_⟩ | ⟨_,hg⟩
      · exact w2 (congrArg Prod.snd hg)
      · exact v2 hg
      · exact v2 hg
      · exact w2 (congrArg Prod.snd hg)
    · exact hfree.2.2 f hf (Sym2.mem_toFinset.mp hm)
    · exact hpair.2.1 eq
  have wf : w.1 ∉ matchingVerts U := eq ▸ free
  have ends {z : HalfEdge L} (hz : z ∈ p.support) (h2 : z.2 ≠ 2)
      (hf : z.1 ∉ matchingVerts U) : z = extHalf C i ∨ z = ent C (i+1) := by
    by_contra! h
    exact (hin z (mem_middle p hz h.1 h.2)).elim h2 hf
  have hn := next_ne i hN
  rcases ends hv v2 free with rfl | rfl <;> rcases ends hw w2 wf with rfl | rfl
  · exact e.ne rfl
  · exact hn (C.order.injective eq).symm
  · exact hn (C.order.injective eq)
  · exact e.ne rfl

/-- A free half-edge has only its original arc neighbor in the gap graph. -/
theorem free_leaf {v : HalfEdge L} (h2 : v.2 ≠ 2) (hf : v.1 ∉ matchingVerts U)
    {a b : HalfEdge L} (ha : (gapGraph σ U).Adj v a) (hb : (gapGraph σ U).Adj v b) :
    a = b := by
  have only {w : HalfEdge L} (hw : (gapGraph σ U).Adj v w) :
      w = (if v.2 = 0 then v.1-1 else v.1, 2) := by
    rcases hw.1.2 with arc | ⟨hn,hu | hm⟩
    · rcases arc with ⟨h,rfl⟩ | ⟨h,_⟩ | ⟨h,_⟩ | ⟨h,rfl⟩ <;> simp_all
    · exact (hw.2.elim (fun h => h hu.1) (fun h => h.elim hn.1 hn.2)).elim
    · exact (hf (Finset.mem_biUnion.mpr ⟨_,hm.1,Sym2.mem_toFinset.mpr (Sym2.mem_mk_left ..)⟩)).elim
  exact (only ha).trans (only hb).symm

theorem gap_thin (hm : IsMatching U) {v a b z : HalfEdge L}
    (ha : (gapGraph σ U).Adj v a) (hb : (gapGraph σ U).Adj v b) (hne : a ≠ b)
    (hz : (gapGraph σ U).Adj v z) : z = a ∨ z = b := by
  classical
  have sub : ({a,b} : Set (HalfEdge L)) ⊆ (switchedGraph σ U).neighborSet v := by
    rintro _ (rfl | h)
    · exact ha.1
    · simpa using h ▸ hb.1
  have eq := Set.eq_of_subset_of_ncard_le sub (by rw [Set.ncard_pair hne,switchedDegree σ U hm])
  have hmem : z ∈ ({a,b} : Set (HalfEdge L)) := eq.symm ▸ hz.1
  simpa using hmem

/-- In a graph of maximum degree two, the only leaves reachable from a given
leaf-to-leaf path are its two ends. -/
theorem third_leaf {V : Type*} {G : SimpleGraph V}
    (thin : ∀ {v a b z}, G.Adj v a → G.Adj v b → a ≠ b → G.Adj v z → z = a ∨ z = b)
    {u v z : V} (uv : u ≠ v) (path : G.Reachable u v) (reach : G.Reachable u z)
    (leafU : ∀ {a b}, G.Adj u a → G.Adj u b → a = b)
    (leafV : ∀ {a b}, G.Adj v a → G.Adj v b → a = b)
    (leafZ : ∀ {a b}, G.Adj z a → G.Adj z b → a = b) : z = u ∨ z = v := by
  obtain ⟨⟨p,hp⟩⟩ := path.elim_path (fun w => Nonempty.intro w)
  have hl : 0 < p.length := by
    cases p with
    | nil => exact (uv rfl).elim
    | cons => simp
  have adjacent {i : ℕ} (hi : 0 < i) (hj : i < p.length) :
      G.Adj (p.getVert i) (p.getVert (i-1)) ∧ G.Adj (p.getVert i) (p.getVert (i+1)) ∧
        p.getVert (i-1) ≠ p.getVert (i+1) := by
    have prev := p.adj_getVert_succ (i := i-1) (by omega)
    rw [show i-1+1 = i by omega] at prev
    exact ⟨prev.symm,p.adj_getVert_succ hj, fun e =>
      (show i-1 ≠ i+1 by omega) (hp.getVert_injOn (by change i-1 ≤ p.length; omega)
        (by change i+1 ≤ p.length; omega) e)⟩
  have closed {x w} (hx : x ∈ p.support) (e : G.Adj x w) : w ∈ p.support := by
    obtain ⟨i,he,hi⟩ := Walk.mem_support_iff_exists_getVert.mp hx
    subst x
    by_cases h0 : i = 0
    · subst i
      have e' := p.adj_getVert_succ (i := 0) hl
      rw [Walk.getVert_zero] at e e'
      exact leafU e' e ▸ p.getVert_mem_support 1
    by_cases hv : i = p.length
    · subst i
      have ee := p.adj_getVert_succ (i := p.length-1) (by omega)
      rw [show p.length-1+1 = p.length by omega,Walk.getVert_length] at ee
      rw [Walk.getVert_length] at e
      exact leafV ee.symm e ▸ p.getVert_mem_support (p.length-1)
    obtain ⟨a,b,n⟩ := adjacent (i := i) (by omega) (by omega)
    rcases thin a b n e with rfl | rfl <;> exact p.getVert_mem_support _
  have hz : z ∈ p.support := by
    obtain ⟨w⟩ := reach
    have walk_closed {a b} (q : G.Walk a b) (h : a ∈ p.support) : b ∈ p.support := by
      induction q with
      | nil => exact h
      | cons e _ ih => exact ih (closed h e)
    exact walk_closed w (Walk.start_mem_support _)
  obtain ⟨i,he,hi⟩ := Walk.mem_support_iff_exists_getVert.mp hz
  by_cases h0 : i = 0
  · left; simpa [h0] using he.symm
  by_cases hv : i = p.length
  · right; simpa [hv] using he.symm
  obtain ⟨a,b,ne⟩ := adjacent (i := i) (by omega) (by omega)
  rw [he] at a b
  exact (ne (leafZ a b)).elim

theorem gap_ends (C : SwitchedFreeCircle σ U N) (hN : 2 ≤ N) (hm : IsMatching U)
    (i : Fin N) {z : HalfEdge L} (h2 : z.2 ≠ 2) (hf : z.1 ∉ matchingVerts U)
    (hz : (gapGraph σ U).Reachable (extHalf C i) z) : z = extHalf C i ∨ z = ent C (i+1) := by
  apply third_leaf (fun a b n e => gap_thin hm a b n e) (entry_ne_exit C _ _).symm
    (step_reachable C hN i) hz
  · apply free_leaf
    · cases h : C.sign i <;> simp [extHalf,exitHalf,h]
    · exact (C.range_eq_free _).mp ⟨i,rfl⟩
  · apply free_leaf
    · cases h : C.sign (i+1) <;> simp [ent,entryHalf,h]
    · exact (C.range_eq_free _).mp ⟨i+1,rfl⟩
  · exact fun a b => free_leaf h2 hf a b

end Bermond.LocalTwo
