-- Copyright (C) Dave Goel 2026--now.
-- SPDX-License-Identifier: Apache-2.0
module

public import Bermond.Proofs.Sec5FixedOddGeometry

/-! # Updating the cyclic schedule and counting previously chosen edges -/

@[expose] public section

namespace Bermond.FixedOdd

open SimpleGraph

variable {m n s : ℕ} [NeZero m]

@[simp] theorem horizontal_bot {V : Type*} (h : Fin m) : horizontalAt h (⊥ : SimpleGraph V) = ⊥ := by
  ext; simp [horizontalAt]

@[simp] theorem vertical_bot {V : Type*} (h : Fin m) : verticalAt h (⊥ : SimpleGraph V) = ⊥ := by
  ext; simp [verticalAt]

theorem carrier_empty {V : Type*} (B : SimpleGraph (Fin m × V)) :
    carrier B (fun _ => ⊥) = B := by simp [carrier]

omit [NeZero m] in
private theorem sup_update {V A : Type*} (f : Fin m → SimpleGraph V → SimpleGraph A)
    (zero : ∀ i, f i ⊥ = ⊥) (S : Fin m → SimpleGraph V) (h : Fin m) (G : SimpleGraph V)
    (unused : S h = ⊥) :
    (⨆ k, f k (Function.update S h G k)) = (⨆ k, f k (S k)) ⊔ f h G := by
  classical
  ext p q
  simp only [sup_adj,iSup_adj]
  constructor
  · rintro ⟨k,hk⟩
    by_cases e : k = h
    · subst k; exact .inr (by simpa using hk)
    · exact .inl ⟨k,by simpa [Function.update_of_ne e] using hk⟩
  · rintro (⟨k,hk⟩ | hg)
    · by_cases e : k = h
      · subst k; simp [unused,zero] at hk
      · exact ⟨k,by simpa [Function.update_of_ne e] using hk⟩
    · exact ⟨h,by simpa using hg⟩

theorem carrier_update {V : Type*} (B : SimpleGraph (Fin m × V)) (S : Fin m → SimpleGraph V)
    (h : Fin m) (A : SimpleGraph V) (emp : S h = ⊥) :
    carrier B (Function.update S h A) = (carrier B S \ verticalAt h A) ⊔ horizontalAt h A := by
  unfold carrier
  rw [sup_update verticalAt vertical_bot S h A emp, sup_update horizontalAt horizontal_bot S h A emp]
  ext p q
  have dis : (⨆ j, horizontalAt j (S j)).Adj p q → ¬(verticalAt h A).Adj p q := by
    intro hh hv
    obtain ⟨j,he⟩ := iSup_adj.mp hh
    exact hv.1 he.1
  simp only [sup_adj,sdiff_adj] at *
  tauto

omit [NeZero m] in
theorem blue_update (E : Fin m → Finset (Sym2 (Fin n))) (h : Fin m) (A : Finset (Sym2 (Fin n))) :
    blueSchedule (Function.update E h A) =
      if Blue h then Function.update (blueSchedule E) h (graphOfEdges A) else blueSchedule E := by
  funext k
  by_cases eq : k = h
  · subst k; by_cases b : Blue h <;> simp [blueSchedule,b]
  · by_cases b : Blue h <;> simp [blueSchedule,b,Function.update_of_ne eq]

omit [NeZero m] in
theorem red_update (E : Fin m → Finset (Sym2 (Fin n))) (h : Fin m) (A : Finset (Sym2 (Fin n))) :
    redSchedule (Function.update E h A) =
      if Blue h then redSchedule E else Function.update (redSchedule E) h (graphOfEdges A) := by
  funext k
  by_cases eq : k = h
  · subst k; by_cases b : Blue h <;> simp [redSchedule,b]
  · by_cases b : Blue h <;> simp [redSchedule,b,Function.update_of_ne eq]

def used (E : Fin m → Finset (Sym2 (Fin n))) := Finset.univ.biUnion E

omit [NeZero m] in
private theorem filtered_union (E : Fin m → Finset (Sym2 (Fin n))) (p : Sym2 (Fin n) → Prop)
    [DecidablePred p] (each : ∀ h, ((E h).filter p).card ≤ 1) :
    ((used E).filter p).card ≤ m := by
  have sub : (used E).filter p ⊆ Finset.univ.biUnion (fun h => (E h).filter p) := by
    intro e he
    obtain ⟨hx,ep⟩ := Finset.mem_filter.mp he
    obtain ⟨h,_,hh⟩ := Finset.mem_biUnion.mp hx
    exact Finset.mem_biUnion.mpr ⟨h,Finset.mem_univ _,Finset.mem_filter.mpr ⟨hh,ep⟩⟩
  calc
    _ ≤ _ := Finset.card_le_card sub
    _ ≤ ∑ h, ((E h).filter p).card := Finset.card_biUnion_le
    _ ≤ ∑ _h : Fin m, 1 := Finset.sum_le_sum fun h _ => each h
    _ = m := by simp

omit [NeZero m] in
theorem used_bounds {H : SimpleGraph (Fin n)} (D : HamiltonDecomp H s)
    (E : Fin m → Finset (Sym2 (Fin n))) (J : Fin m → Finset (Fin s))
    (valid : ∀ h, E h = ∅ ∨ IsRainbowMatching D.cycles (J h) (fun _ => 1) (workingCols n) (E h)) :
    maxDegOfEdges (used E) m ∧ ∀ j, forbCountInColor (D.cycles j) (used E) ≤ m := by
  classical
  constructor
  · intro x
    apply filtered_union
    intro h
    rcases valid h with he | he
    · simp [he]
    · apply Finset.card_le_one.mpr
      intro e a f b
      exact Classical.byContradiction fun ne => he.1.2 e (Finset.mem_filter.mp a).1 f
        (Finset.mem_filter.mp b).1 ne x (Finset.mem_filter.mp a).2 (Finset.mem_filter.mp b).2
  · intro j
    apply filtered_union
    intro h
    rcases valid h with he | he
    · simp [he]
    by_cases hj : j ∈ J h
    · obtain ⟨X,hX,card⟩ := he.2.2.2 j hj
      have eq : (E h).filter (fun e => e ∈ (D.cycles j).edgeSet) = X := by ext; simp [hX]
      rw [eq,card]
    · have emp : (E h).filter (fun e => e ∈ (D.cycles j).edgeSet) = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro e ee
        obtain ⟨ei,ej⟩ := Finset.mem_filter.mp ee
        obtain ⟨l,hl,el⟩ := he.2.2.1 e ei
        exact Set.disjoint_left.mp (SimpleGraph.disjoint_edgeSet.mpr
          (D.pairwiseDisjoint (show l ≠ j from fun eq => hj (eq ▸ hl)))) el ej
      simp [emp]

theorem current_horizontal {hm : 3 ≤ m} {hn : 5 ≤ n} (W : BaseWiringWitness m n hm hn)
    (E : Fin m → Finset (Sym2 (Fin n))) (h i : Fin m) (x y : Fin n)
    (e : (current W E h).Adj (i,x) (i,y)) : (cycleGraph n).Adj x y ∨ s(x,y) ∈ used E := by
  rcases e with base | add
  · have e' : (W.blue ⊔ W.red).Adj (i,x) (i,y) := by
      by_cases b : Blue h
      · exact .inl (by simpa only [owner,ite_eq_left b] using base.1)
      · exact .inr (by simpa only [owner,ite_eq_right b] using base.1)
    rw [W.sup_eq] at e'
    rcases e' with ⟨loop,_⟩ | ⟨adj,_⟩
    · exact (loop.ne rfl).elim
    · exact .inl adj
  · obtain ⟨r,er⟩ := iSup_adj.mp add
    have he := er.2.2
    change (owned E h r).Adj x y at he
    by_cases bh : Blue h <;> by_cases br : Blue r <;>
      simp only [owned,blueSchedule,redSchedule,bh,br,ite_true,ite_false,bot_adj] at he
    all_goals exact Or.inr (Finset.mem_biUnion.mpr ⟨r,Finset.mem_univ _,he.2⟩)

end Bermond.FixedOdd
