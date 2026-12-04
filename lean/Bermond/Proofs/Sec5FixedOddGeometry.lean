-- Copyright (C) Dave Goel 2026--now.
-- SPDX-License-Identifier: Apache-2.0
module

public import Bermond.Proofs.Sec5FixedOddStep

/-! # Intact top-cap paths throughout the ordered cut switches -/

@[expose] public section

namespace Bermond.FixedOdd

open SimpleGraph

def priority {m : ℕ} (h : Fin m) : ℕ :=
  if h.val = 0 then 0 else if h.val+1 = m then 1 else h.val+1

theorem priority_lt {m : ℕ} (hm : 3 ≤ m) (h : Fin m) : priority h < m := by
  have := h.isLt
  unfold priority
  split_ifs <;> omega

theorem priority_injective {m : ℕ} : Function.Injective (@priority m) := by
  intro h j e
  apply Fin.ext
  unfold priority at e
  split_ifs at e <;> omega

variable {m n : ℕ} [NeZero m]

def top (m : ℕ) [NeZero m] : Fin m := ⟨m-1,by have := NeZero.pos m; omega⟩

theorem top_next : top m + 1 = 0 := by
  apply Fin.ext
  have h : m-1+1=m := by have := NeZero.pos m; omega
  simp [top,Fin.val_add,Nat.add_mod_mod,h]

theorem next_val {i : Fin m} (h : i.val+1<m) : (i+1).val=i.val+1 := by
  simp [Fin.val_add,Nat.add_mod_mod,Nat.mod_eq_of_lt h]

def owner {hm : 3 ≤ m} {hn : 5 ≤ n} (W : BaseWiringWitness m n hm hn) (h : Fin m) :=
  if Blue h then W.blue else W.red

def owned (E : Fin m → Finset (Sym2 (Fin n))) (h : Fin m) : Fin m → SimpleGraph (Fin n) :=
  if Blue h then blueSchedule E else redSchedule E

abbrev current {hm : 3 ≤ m} {hn : 5 ≤ n} (W : BaseWiringWitness m n hm hn)
    (E : Fin m → Finset (Sym2 (Fin n))) (h : Fin m) := carrier (owner W h) (owned E h)

theorem empty_graph {V : Type*} [DecidableEq V] : graphOfEdges (∅ : Finset (Sym2 V)) = ⊥ := by
  ext; simp [graphOfEdges]

omit [NeZero m] in
theorem owned_empty {E : Fin m → Finset (Sym2 (Fin n))} {h j : Fin m} (emp : E j = ∅) :
    owned E h j = ⊥ := by
  unfold owned blueSchedule redSchedule; split <;> simp [emp,empty_graph]

private theorem cut_index {V : Type*} (hm : 3 ≤ m) {e h : Fin m} {x y : V}
    {S : SimpleGraph V} (adj : (verticalAt e S).Adj (h,x) (h+1,y)) : e = h := by
  apply SlabPorts.edge_index_inj hm id Function.injective_id
  change s(e,e+1) = s(h,h+1)
  rcases adj.2.2.2 with ⟨a,b⟩ | ⟨a,b⟩
  · exact Sym2.eq_iff.mpr (.inl ⟨a.symm,b.symm⟩)
  · exact Sym2.eq_iff.mpr (.inr ⟨a.symm,b.symm⟩)

theorem horiz_survives {B : SimpleGraph (Fin m × Fin n)} (S : Fin m → SimpleGraph (Fin n))
    {i : Fin m} {x y : Fin n} (edge : B.Adj (i,x) (i,y)) :
    (carrier B S).Adj (i,x) (i,y) := by
  left; refine ⟨edge,?_⟩
  intro h
  obtain ⟨j,hj⟩ := iSup_adj.mp h
  exact hj.1 rfl

theorem vert_survives (hm : 3 ≤ m) {B : SimpleGraph (Fin m × Fin n)}
    (S : Fin m → SimpleGraph (Fin n)) {j : Fin m} {x : Fin n}
    (edge : B.Adj (j,x) (j+1,x)) (emp : S j = ⊥) :
    (carrier B S).Adj (j,x) (j+1,x) := by
  left; refine ⟨edge,?_⟩
  intro h
  obtain ⟨k,hk⟩ := iSup_adj.mp h
  obtain rfl := cut_index hm hk
  have inc := hk.2.2.1
  rw [emp] at inc; simp at inc

theorem gap_horizontal (hm : 3 ≤ m) {B : SimpleGraph (Fin m × Fin n)} {h i : Fin m} {x y : Fin n}
    (edge : B.Adj (i,x) (i,y)) : (gaps B h).Adj (i,x) (i,y) := by
  refine ⟨edge,fun z eq => ?_⟩
  rcases Sym2.eq_iff.mp eq with ⟨a,b⟩ | ⟨a,b⟩
  · exact row_ne_next h (by omega) ((congrArg Prod.fst a).symm.trans (congrArg Prod.fst b))
  · exact row_ne_next h (by omega) ((congrArg Prod.fst b).symm.trans (congrArg Prod.fst a))

theorem gap_vertical (hm : 3 ≤ m) {B : SimpleGraph (Fin m × Fin n)} {h j : Fin m} {x : Fin n}
    (different : j ≠ h) (edge : B.Adj (j,x) (j+1,x)) : (gaps B h).Adj (j,x) (j+1,x) := by
  refine ⟨edge,fun z eq => different (SlabPorts.edge_index_inj hm id Function.injective_id ?_)⟩
  change s(j,j+1) = s(h,h+1)
  exact congrArg (Sym2.map Prod.fst) eq

private theorem base_vertical {hm : 3 ≤ m} {hn : 5 ≤ n} (W : BaseWiringWitness m n hm hn)
    (h : Fin m) (x : Col n) : (owner W h).Adj (h,x.val) (h+1,x.val) := by
  unfold owner
  by_cases hz : h.val = 0
  · rw [ite_eq_left (show Blue h from .inl hz)]
    have he : h = ⟨0,by omega⟩ := Fin.ext hz
    rw [he]
    have e : (⟨0,by omega⟩ : Fin m)+1 = ⟨1,by omega⟩ := Fin.ext (next_val (by dsimp; omega))
    rw [e]; exact W.blue_cut01 _ x.property
  by_cases ht : h.val+1=m
  · rw [ite_eq_left (show Blue h from .inr ht)]
    have he : h = top m := Fin.ext (by dsimp [top]; omega)
    subst h; rw [top_next]; exact W.blue_cutm0 _ x.property
  · rw [ite_eq_right (show ¬Blue h from fun a => a.elim hz ht)]
    have he : h.val+1<m := by have := h.isLt; omega
    have e : h+1 = ⟨h.val+1,he⟩ := Fin.ext (next_val he)
    rw [e]; exact W.red_interior h x.val (by omega) he x.property

theorem current_vertical {hm : 3 ≤ m} {hn : 5 ≤ n} (W : BaseWiringWitness m n hm hn)
    (E : Fin m → Finset (Sym2 (Fin n))) (h : Fin m) (emp : E h = ∅) (x : Col n) :
    (current W E h).Adj (low h x) (high h x) :=
  vert_survives hm _ (base_vertical W h x) (owned_empty emp)

private theorem climb {G : SimpleGraph (Fin m × Fin n)} {i : Fin m} (x : Fin n)
    (step : ∀ j : Fin m, i.val ≤ j.val → j.val+1<m → G.Adj (j,x) (j+1,x)) :
    G.Reachable (i,x) (top m,x) := by
  have run (k : ℕ) (h : i.val ≤ k) : ∀ hk : k < m, G.Reachable (i,x) (⟨k,hk⟩,x) := by
    induction k,h using Nat.le_induction with
    | base => intro _; rfl
    | succ k hk ih =>
      intro hlt
      let j : Fin m := ⟨k,by omega⟩
      have e : j+1 = ⟨k+1,hlt⟩ := Fin.ext (next_val hlt)
      have adj := step j hk hlt
      rw [e] at adj
      exact (ih j.isLt).trans adj.reachable
  exact run (m-1) (by have := i.isLt; omega) (top m).isLt

/-- Before cut `h`, a working column connects one end of its cut edge to the
top layer through surviving edges outside that cut. -/
private theorem to_top {hm : 3 ≤ m} {hn : 5 ≤ n} (W : BaseWiringWitness m n hm hn)
    (E : Fin m → Finset (Sym2 (Fin n))) (h : Fin m)
    (future : ∀ j, priority h ≤ priority j → E j = ∅) (x : Col n) :
    ∃ b : Bool, (gaps (current W E h) h).Reachable (if b then low h x else high h x) (top m,x.val) := by
  have topval : (top m).val = m-1 := rfl
  by_cases hz : h.val=0
  · refine ⟨true,?_⟩
    have he : h=0 := Fin.ext hz
    rw [he]
    have base : (owner W 0).Adj (top m,x.val) (top m+1,x.val) := by
      rw [top_next]; exact W.blue_cutm0 _ x.property
    have survive := vert_survives hm (owned E 0) base (owned_empty (future (top m) (by simp [he,priority])))
    have path := (gap_vertical (h := (0 : Fin m)) hm (j := top m) (by
      intro eq; have := congrArg Fin.val eq; simp [top] at this; omega) survive).reachable.symm
    simpa [top_next,low] using path
  by_cases ht : h.val+1=m
  · refine ⟨true,?_⟩
    obtain rfl : h=top m := Fin.ext (by dsimp [top]; omega)
    exact .refl _
  · have notblue : ¬Blue h := fun he => he.elim hz ht
    have hlt : h.val+1<m := by have := h.isLt; omega
    refine ⟨false,climb x.val ?_⟩
    intro j hj jp
    have v := next_val (i := h) hlt
    have hinc : h.val < j.val := by omega
    have jf : priority h ≤ priority j := by simp [priority,hz,ht,show j.val ≠ 0 by omega,show j.val+1≠m by omega]; omega
    have base : (owner W h).Adj (j,x.val) (j+1,x.val) := by
      rw [owner,ite_eq_right notblue, show j+1 = ⟨j.val+1,jp⟩ from Fin.ext (next_val jp)]
      exact W.red_interior j x.val (by omega) jp x.property
    exact gap_vertical hm (fun e => by subst j; omega)
      (vert_survives hm _ base (owned_empty (future j jf)))

theorem current_caps {hm : 3 ≤ m} {hn : 5 ≤ n} [NeZero n] (W : BaseWiringWitness m n hm hn)
    (E : Fin m → Finset (Sym2 (Fin n))) (h : Fin m)
    (future : ∀ j, priority h ≤ priority j → E j=∅) :
    CapPairs (current W E h) h (cycleGraph n) := by
  classical
  have source : ∃ S : Finset (Fin n), (∀ x ∈ S, 4 ≤ x.val ∧ ∃ hx : x.val+1<n,
      (owner W h).Adj (top m,x) (top m,⟨x.val+1,hx⟩)) ∧ (n-5)/2 ≤ S.card := by
    by_cases hb : Blue h
    · simpa only [owner,ite_eq_left hb,top] using W.blue_top_horiz
    · simpa only [owner,ite_eq_right hb,top] using W.red_top_horiz
  obtain ⟨S,hs,hcard⟩ := source
  let pair (x : Fin n) := s(x,x+1)
  refine ⟨S.image pair,?_,?_⟩
  · have inj : Function.Injective pair := SlabPorts.edge_index_inj (show 3 ≤ n by omega) id Function.injective_id
    rwa [Finset.card_image_of_injective S inj]
  · intro e he
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp he
    obtain ⟨hw,hl,hadj⟩ := hs x hx
    have eq : x+1 = ⟨x.val+1,hl⟩ := Fin.ext (next_val hl)
    rw [← eq] at hadj
    let y : Col n := ⟨x+1,by rw [next_val hl]; omega⟩
    obtain ⟨b,hb⟩ := to_top W E h future ⟨x,hw⟩
    obtain ⟨c,hc⟩ := to_top W E h future y
    refine ⟨⟨x,hw⟩,y,rfl,cycleGraph_adj'.mpr (Or.inr ?_),b,c,?_⟩
    · change ((x+1)-x).val = 1
      simp [Nat.mod_eq_of_lt (show 1<n by omega)]
    · exact hb.trans ((gap_horizontal hm (horiz_survives (owned E h) hadj)).reachable.trans hc.symm)

end Bermond.FixedOdd
