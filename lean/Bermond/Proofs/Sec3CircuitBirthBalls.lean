-- Copyright (C) Dave Goel 2026--now.
-- SPDX-License-Identifier: Apache-2.0
module

public import Bermond.Proofs.Sec2Degree
public import Mathlib.Combinatorics.SimpleGraph.Matching
public import Mathlib.Tactic.Ring

@[expose] public section

namespace Bermond.Greedy.CircuitBirth

open SimpleGraph Finset Classical

variable {V : Type*} [Fintype V] (G : SimpleGraph V)

noncomputable def onward (prev cur : V) :=
  if h : ∃ v, prev ≠ v ∧ G.Adj cur v then h.choose else prev

noncomputable def follow (prev cur : V) : ℕ → V
  | 0 => cur
  | k+1 => follow cur (onward G prev cur) k

theorem follow_path (hc : G.IsCycles) {u v : V} (p : G.Walk u v) (hp : p.IsPath)
    (prev : V) (hadj : G.Adj u prev) (hprev : prev ∉ p.support) :
    follow G prev u p.length = v := by
  induction p generalizing prev with
  | nil => rfl
  | @cons a b c hab tail ih =>
    obtain ⟨ht,ha⟩ := (Walk.cons_isPath_iff _ _).mp hp
    have hpb : prev ≠ b := by
      rintro rfl
      exact hprev (List.mem_cons_of_mem a tail.start_mem_support)
    have hex : ∃ v, prev ≠ v ∧ G.Adj a v := ⟨b,hpb,hab⟩
    have hnext : onward G prev a = b := by
      rw [onward, dite_eq_left hex]
      exact (hc.existsUnique_ne_adj hadj).unique hex.choose_spec ⟨hpb,hab⟩
    change follow G a (onward G prev a) tail.length = c
    rw [hnext]
    exact ih ht a hab.symm ha

/-- Destinations of nonempty simple paths of length at most k. For each first
neighbor and each remaining length, at most one destination is possible. -/
noncomputable def shortEnds (v : V) (k : ℕ) : Finset V :=
  (G.neighborSet v).toFinset.biUnion fun w => (range k).image (follow G v w)

theorem mem_shortEnds (hc : G.IsCycles) {v w : V} (p : G.Walk v w)
    (hp : p.IsPath) (hne : v ≠ w) {k : ℕ} (hk : p.length ≤ k) :
    w ∈ shortEnds G v k := by
  cases p with
  | nil => exact (hne rfl).elim
  | cons h tail =>
    obtain ⟨ht,hv⟩ := (Walk.cons_isPath_iff _ _).mp hp
    refine mem_biUnion.mpr ⟨_, Set.mem_toFinset.mpr h, mem_image.mpr ⟨tail.length, ?_, ?_⟩⟩
    · exact mem_range.mpr (Nat.lt_of_succ_le hk)
    · exact follow_path G hc tail ht _ h.symm hv

theorem card_shortEnds (v : V) (k : ℕ) :
    (shortEnds G v k).card ≤ (G.neighborSet v).ncard * k := by
  calc _ ≤ _ := card_biUnion_le
       _ ≤ ∑ _w ∈ (G.neighborSet v).toFinset, k := sum_le_sum fun w _ =>
         card_image_le.trans_eq (card_range k)
       _ = _ := by simp [Set.ncard_eq_toFinset_card']

/-- Radius-k balls in a union of cycles have at most 2k+1 vertices. -/
theorem card_pathBall (hc : G.IsCycles) (v : V) (hd : (G.neighborSet v).ncard ≤ 2) (k : ℕ) :
    (univ.filter fun w => ∃ p : G.Walk v w, p.IsPath ∧ p.length ≤ k).card ≤ 2*k+1 := by
  calc _ ≤ (insert v (shortEnds G v k)).card := by
           apply card_le_card
           intro w hw
           obtain ⟨p,hp,hk⟩ := (mem_filter.mp hw).2
           by_cases h : v = w
           · exact mem_insert.mpr (Or.inl h.symm)
           · exact mem_insert.mpr (Or.inr (mem_shortEnds G hc p hp h hk))
       _ ≤ _ := card_insert_le .. 
       _ ≤ _ := Nat.add_le_add_right ((card_shortEnds G v k).trans (Nat.mul_le_mul_right k hd)) 1

/-- The old-port pairs which can be linked by a nonempty short old path. -/
noncomputable def badPairs {N : ℕ} (G : SimpleGraph (HalfEdge N)) (k : ℕ) :
    Finset (Sym2 (Fin N)) :=
  univ.biUnion fun a : HalfEdge N => (shortEnds G a k).image fun b => s(a.1,b.1)

theorem mem_badPairs {N : ℕ} (G : SimpleGraph (HalfEdge N)) (hc : G.IsCycles)
    {a b : HalfEdge N} (hne : a ≠ b) (p : G.Walk a b) (hp : p.IsPath)
    {k : ℕ} (hk : p.length ≤ k) : s(a.1,b.1) ∈ badPairs G k :=
  mem_biUnion.mpr ⟨a, mem_univ _, mem_image_of_mem _ (mem_shortEnds G hc p hp hne hk)⟩

theorem card_badPairs {N : ℕ} (G : SimpleGraph (HalfEdge N))
    (hd : ∀ v, (G.neighborSet v).ncard = 2) (k : ℕ) :
    (badPairs G k).card ≤ 6*N*k := by
  calc _ ≤ _ := card_biUnion_le
       _ ≤ ∑ _a : HalfEdge N, 2*k := sum_le_sum fun a _ =>
         card_image_le.trans (by simpa only [hd] using card_shortEnds G a k)
       _ = _ := by simp [HalfEdge]; ring

end Bermond.Greedy.CircuitBirth
