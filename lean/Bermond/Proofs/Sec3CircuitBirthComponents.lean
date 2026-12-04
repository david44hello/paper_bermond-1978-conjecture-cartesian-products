-- Copyright (C) Dave Goel 2026--now.
-- SPDX-License-Identifier: Apache-2.0
module

public import Bermond.Proofs.Sec3GreedyComponentSize
public import Bermond.Proofs.Sec3CircuitBirthBalls
public import Mathlib.Algebra.Order.Archimedean.Real.Basic

@[expose] public section

namespace Bermond.Greedy.CircuitBirth

open SimpleGraph Finset Classical

variable {V : Type*} [Fintype V] {G H : SimpleGraph V}

noncomputable def vertices (q : H.ConnectedComponent) :=
  univ.filter fun x => H.connectedComponentMk x = q

noncomputable def small (H : SimpleGraph V) (L : ℝ) : Finset H.ConnectedComponent := by
  classical
  letI := Fintype.ofFinite H.ConnectedComponent
  exact univ.filter fun q : H.ConnectedComponent => ((vertices q).card : ℝ) < L

def Closed (G : SimpleGraph V) (q : H.ConnectedComponent) :=
  ∀ ⦃x y⦄, x ∈ q.supp → G.Adj x y → y ∈ q.supp

omit [Fintype V] in
theorem closed_walk {q : H.ConnectedComponent} (hq : Closed G q)
    {x y : V} (p : G.Walk x y) (hx : x ∈ q.supp) : y ∈ q.supp := by
  induction p with
  | nil => exact hx
  | cons h _ ih => exact ih (hq hx h)

/-- Each small component closed under old edges contains an old small component.
Choosing one per component gives an injection. -/
theorem count_closed (G H : SimpleGraph V) (L : ℝ) :
    ((small H L).filter (Closed G)).card ≤ smallComponents G L := by
  let rep (q : H.ConnectedComponent) := q.nonempty_supp.choose
  have hm (q : H.ConnectedComponent) : rep q ∈ q.supp := q.nonempty_supp.choose_spec
  let f (q : H.ConnectedComponent) := G.connectedComponentMk (rep q)
  have inside {q} (hc : Closed G q) {x} (he : G.connectedComponentMk x = f q) : x ∈ q.supp :=
    (ConnectedComponent.exact he.symm).elim (fun p => closed_walk hc p (hm q))
  change _ ≤ (small G L).card
  apply card_le_card_of_injOn f
  · intro q hq
    obtain ⟨hs,hc⟩ := mem_filter.mp hq
    apply mem_filter.mpr
    refine ⟨@mem_univ _ (Fintype.ofFinite G.ConnectedComponent) _, lt_of_le_of_lt ?_ (mem_filter.mp hs).2⟩
    exact_mod_cast card_le_card (show vertices (f q) ⊆ vertices q by
      intro x hx
      exact mem_filter.mpr ⟨mem_univ _, inside hc (mem_filter.mp hx).2⟩)
  · intro p hp q _ heq
    have hh := inside (mem_filter.mp hp).2 (x := rep q) heq.symm
    exact hh.symm.trans (hm q)

structure Switch (G H : SimpleGraph V) (a b c d : V) : Prop where
  first : H.Adj a b
  second : H.Adj c d
  lost : ∀ x y, G.Adj x y → H.Adj x y ∨ s(x,y) = s(a,c) ∨ s(x,y) = s(b,d)
  gained : ∀ x y, H.Adj x y → G.Adj x y ∨ s(x,y) = s(a,b) ∨ s(x,y) = s(c,d)

theorem Switch.nonclosed {a b c d : V} (sw : Switch G H a b c d) (q : H.ConnectedComponent)
    (hn : ¬ Closed G q) :
    (a ∈ q.supp ∧ c ∉ q.supp) ∨ (c ∈ q.supp ∧ a ∉ q.supp) := by
  by_contra h
  have h1 := q.mem_supp_congr_adj sw.first
  have h2 := q.mem_supp_congr_adj sw.second
  apply hn
  intro x y hx he
  rcases sw.lost x y he with hxy | hxy | hxy
  · exact (q.mem_supp_congr_adj hxy).mp hx
  all_goals rcases Sym2.eq_iff.mp hxy with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> tauto

omit [Fintype V] in
theorem Switch.swap {a b c d : V} (sw : Switch G H a b c d) : Switch G H c d a b where
  first := sw.second
  second := sw.first
  lost x y h := by simpa only [Sym2.eq_swap (a := c) (b := a), Sym2.eq_swap (a := d) (b := b)]
                     using sw.lost x y h
  gained x y h := (sw.gained x y h).imp_right Or.symm

/-- After deleting one new cross edge, a small circuit still supplies a path
between its endpoints. If the other cross edge is outside this circuit,
every edge of this path already belonged to the old graph. -/
theorem Switch.old_path {a b c d : V} (sw : Switch G H a b c d) (hc : H.IsCycles)
    {q : H.ConnectedComponent} (ha : a ∈ q.supp) (hcut : c ∉ q.supp) :
    ∃ p : G.Walk a b, p.IsPath ∧ p.length < (vertices q).card := by
  classical
  let D := H.deleteEdges {s(a,b)}
  obtain ⟨p,hp⟩ := (hc.reachable_deleteEdges sw.first).exists_isPath
  have inside {v : V} (hv : v ∈ p.support) : v ∈ q.supp := by
    have r := ((p.takeUntil v hv).reachable).mono (H.deleteEdges_le _)
    exact (ConnectedComponent.sound r).symm.trans ha
  have retain : ∀ e ∈ p.edges, e ∈ G.edgeSet := by
    intro e he
    have hin := p.edges_subset_edgeSet he
    induction e using Sym2.ind with
    | _ x y =>
      obtain ⟨hxy,hn⟩ := (H.deleteEdges_adj ..).mp hin
      rcases sw.gained x y hxy with h | h | h
      · exact h
      · exact (hn (Set.mem_singleton_iff.mpr h)).elim
      · rw [h] at he
        exact (hcut (inside (p.fst_mem_support_of_mem_edges he))).elim
  refine ⟨p.transfer G retain, Walk.IsPath.mk' (by simpa using hp.support_nodup), ?_⟩
  have hle : p.support.toFinset.card ≤ (vertices q).card := by
    apply card_le_card
    intro v hv
    exact mem_filter.mpr ⟨mem_univ _, inside (List.mem_toFinset.mp hv)⟩
  rw [List.toFinset_card_of_nodup hp.support_nodup, p.length_support] at hle
  rw [Walk.length_transfer]
  omega

/-- If both new edges go between distinct old components, every new component
is closed under old edges, so a merger cannot increase the small count. -/
theorem Switch.separate_le {a b c d : V} (sw : Switch G H a b c d) (hc : H.IsCycles)
    (h₁ : ¬ G.Reachable a b) (h₂ : ¬ G.Reachable c d) (L : ℝ) :
    smallComponents H L ≤ smallComponents G L := by
  have hall (q : H.ConnectedComponent) : Closed G q := by
    by_contra hn
    rcases sw.nonclosed q hn with ⟨ha,hc'⟩ | ⟨hc',ha⟩
    · obtain ⟨p,_,_⟩ := sw.old_path hc ha hc'
      exact h₁ p.reachable
    · obtain ⟨p,_,_⟩ := sw.swap.old_path hc hc' ha
      exact h₂ p.reachable
  have h := count_closed G H L
  rw [filter_eq_self.mpr (fun q _ => hall q)] at h
  exact h

/-- Compare the two component counts and charge each positive change to a
short path in the old graph. -/
theorem switch_bound {N : ℕ} {G H : SimpleGraph (HalfEdge N)} {a b c d : HalfEdge N}
    (sw : Switch G H a b c d) (gc : G.IsCycles) (hc : H.IsCycles)
    (hca : c.1 = a.1) (hdb : d.1 = b.1) (L : ℝ) :
    smallComponents H L ≤ smallComponents G L +
      if s(a.1,b.1) ∈ badPairs G ⌈L⌉₊ then 2 else 0 := by
  classical
  let S := small H L
  let U := S.filter fun q => ¬ Closed G q
  have split : (S.filter (Closed G)).card + U.card = smallComponents H L :=
    card_filter_add_card_filter_not ..
  have hcl := count_closed G H L
  have hu : U ⊆ {H.connectedComponentMk a, H.connectedComponentMk c} := by
    intro q hq
    rcases sw.nonclosed q (mem_filter.mp hq).2 with h | h
    · exact mem_insert.mpr (Or.inl h.1.symm)
    · exact mem_insert.mpr (Or.inr (mem_singleton.mpr h.1.symm))
  have h2 : U.card ≤ 2 := (card_le_card hu).trans card_le_two
  by_cases h : s(a.1,b.1) ∈ badPairs G ⌈L⌉₊
  · rw [ite_eq_left h]
    change (S.filter (Closed G)).card ≤ _ at hcl
    omega
  · rw [ite_eq_right h, add_zero]
    have hempty : U = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro q hq
      obtain ⟨hsmall,hnc⟩ := mem_filter.mp hq
      have hmass : ((vertices q).card : ℝ) < L := (mem_filter.mp hsmall).2
      have hsize : (vertices q).card ≤ ⌈L⌉₊ := by
        exact_mod_cast (hmass.le.trans (Nat.le_ceil L))
      rcases sw.nonclosed q hnc with ⟨ha,hc'⟩ | ⟨hc',ha⟩
      · obtain ⟨p,hp,hk⟩ := sw.old_path hc ha hc'
        exact h (mem_badPairs G gc sw.first.ne p hp (hk.le.trans hsize))
      · obtain ⟨p,hp,hk⟩ := sw.swap.old_path hc hc' ha
        exact h (by simpa only [hca,hdb] using mem_badPairs G gc sw.second.ne p hp (hk.le.trans hsize))
    rw [hempty,card_empty,add_zero] at split
    exact split ▸ hcl

end Bermond.Greedy.CircuitBirth
