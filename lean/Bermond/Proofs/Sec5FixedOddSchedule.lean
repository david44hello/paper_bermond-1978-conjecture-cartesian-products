-- Copyright (C) Dave Goel 2026--now.
-- SPDX-License-Identifier: Apache-2.0
module

public import Bermond.Proofs.Sec5FixedOddUpdate

/-! # Sequential construction of the complete cut schedule -/

@[expose] public section

namespace Bermond.FixedOdd

open SimpleGraph

/-- For fixed odd `m`, the same Stage-1 threshold covers every intermediate
carrier. Each chosen physical matching is disjoint from every earlier one. -/
theorem construct_schedule (stage : Stage1Input) (m : ℕ) [NeZero m] (odd : Odd m) (hm : 3 ≤ m) :
    ∃ t : ℕ, ∀ {n k : ℕ} [NeZero n] (_ht : t ≤ k+1) (_lo : 2*(k+1)+1 ≤ n) (_hi : n ≤ 6*(k+1))
      (hn : 5 ≤ n) (H : SimpleGraph (Fin n)) (D : HamiltonDecomp H (k+1))
      (_ref : D.cycles 0 = cycleGraph n) (W : BaseWiringWitness m n hm hn),
      ∃ (skipCut : Fin k → Fin m) (E : Fin m → Finset (Sym2 (Fin n))),
        (∀ h, IsRainbowMatching D.cycles (participants skipCut h) (fun _ => 1) (workingCols n) (E h)) ∧
        Pairwise (fun h j => Disjoint (E h) (E j)) ∧
        IsHamiltonCycleGraph (carrier W.blue (blueSchedule E)) ∧
        IsHamiltonCycleGraph (carrier W.red (redSchedule E)) := by
  classical
  obtain ⟨t,step⟩ := single_cut stage m hm
  refine ⟨max t (60+12*m),?_⟩
  intro n k _ ht lo hi hn H D ref W
  obtain ⟨skipCut,hq⟩ := balanced_omissions m k n odd hm (by omega) lo hi
  let J := participants skipCut
  let RB (E : Fin m → Finset (Sym2 (Fin n))) (h : Fin m) :=
    IsRainbowMatching D.cycles (J h) (fun _ => 1) (workingCols n) (E h)
  have partialSchedule (r : ℕ) : ∃ E : Fin m → Finset (Sym2 (Fin n)),
      (∀ j, r ≤ priority j → E j = ∅) ∧ (∀ j, priority j < r → RB E j) ∧
      Pairwise (fun h j => Disjoint (E h) (E j)) ∧
      IsHamiltonCycleGraph (carrier W.blue (blueSchedule E)) ∧
      IsHamiltonCycleGraph (carrier W.red (redSchedule E)) := by
    induction r with
    | zero =>
      let E : Fin m → Finset (Sym2 (Fin n)) := fun _ => ∅
      have eb : blueSchedule E = fun _ => ⊥ := by funext j; simp [E,blueSchedule,empty_graph]
      have er : redSchedule E = fun _ => ⊥ := by funext j; simp [E,redSchedule,empty_graph]
      exact ⟨E,by simp [E],by simp,fun _ _ _ => by simp [E],
        by rw [eb,carrier_empty]; exact W.blue_isCycle,
        by rw [er,carrier_empty]; exact W.red_isCycle⟩
    | succ r ih =>
      obtain ⟨E,empty,done,pair,blue,red⟩ := ih
      by_cases ex : ∃ h : Fin m, priority h = r
      · obtain ⟨h,rank⟩ := ex
        have emp := empty h rank.ge
        have future j (hj : priority h ≤ priority j) := empty j (rank ▸ hj)
        obtain ⟨deg,col⟩ := used_bounds D E J (by
          intro j; by_cases old : priority j < r
          · exact .inr (done j old)
          · exact .inl (empty j (by omega)))
        have ham : IsHamiltonCycleGraph (current W E h) := by
          by_cases hb : Blue h
          · simpa [current,owner,owned,hb] using blue
          · simpa [current,owner,owned,hb] using red
        obtain ⟨par,quota,slack,_⟩ := hq h
        obtain ⟨A,ra,apart,new⟩ := step (by omega : t ≤ k+1) (by omega) lo hi (by omega) H D h
          (current W E h) (J h) (used E) (zero_not_participating skipCut h) par quota slack
          (fun j _ => col j) deg ham (current_vertical W E h emp)
          (by simpa only [show (⟨0,by omega⟩ : Fin (k+1)) = 0 from rfl,ref] using current_caps W E h future)
          (by simpa only [show (⟨0,by omega⟩ : Fin (k+1)) = 0 from rfl,ref] using current_horizontal W E h)
        let E' := Function.update E h A
        have apart' (j : Fin m) : Disjoint A (E j) := apart.mono_right
          (fun e he => Finset.mem_biUnion.mpr ⟨j,Finset.mem_univ _,he⟩)
        refine ⟨E',?_,?_,?_,?_,?_⟩
        · intro j hj
          have ne : j ≠ h := by rintro rfl; omega
          simpa [E',Function.update_of_ne ne] using empty j (by omega)
        · intro j hj
          by_cases ne : j = h
          · subst j; simpa [E',RB,J] using ra
          · have different : priority j ≠ priority h := fun e => ne (priority_injective e)
            simpa [E',RB,Function.update_of_ne ne] using done j (by omega)
        · intro i j ne
          by_cases ie : i=h
          · subst i; simpa [E',Function.update_of_ne ne.symm] using apart' j
          by_cases je : j=h
          · subst j; simpa [E',Function.update_of_ne ie] using (apart' i).symm
          · simpa [E',Function.update_of_ne ie,Function.update_of_ne je] using pair ne
        · dsimp only [E']; rw [blue_update]
          by_cases bh : Blue h
          · rw [ite_eq_left bh,carrier_update _ _ _ _ (by simp [blueSchedule,bh,emp,empty_graph])]
            simpa [current,owner,owned,bh] using new
          · simpa [bh] using blue
        · dsimp only [E']; rw [red_update]
          by_cases bh : Blue h
          · simpa [bh] using red
          · rw [ite_eq_right bh,carrier_update _ _ _ _ (by simp [redSchedule,bh,emp,empty_graph])]
            simpa [current,owner,owned,bh] using new
      · exact ⟨E,fun j hj => empty j (by omega),fun j hj => done j (by
          have hn : priority j ≠ r := fun he => ex ⟨j,he⟩
          exact lt_of_le_of_ne (Nat.le_of_lt_succ hj) hn),pair,blue,red⟩
  obtain ⟨E,_,done,pair,blue,red⟩ := partialSchedule m
  exact ⟨skipCut,E,fun j => done j (priority_lt hm j),pair,blue,red⟩

end Bermond.FixedOdd
