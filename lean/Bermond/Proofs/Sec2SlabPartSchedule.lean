-- Copyright (C) Dave Goel 2026--now.
-- SPDX-License-Identifier: Apache-2.0
module

public import Bermond.Proofs.Sec2SlabPartDefs
public import Bermond.Proofs.Sec2SlabColorsDegree

/-! # Cut hypotheses supplied by the frozen rainbow matchings -/

@[expose] public section

namespace Bermond.SlabPart

open SimpleGraph

variable {m n s : ℕ}

abbrev workingGraph (M : Finset (Sym2 (Fin (n-4)))) := graphOfEdges (liftWorkingMatching M)

structure CutFacts (m : ℕ) (C : Fin s → SimpleGraph (Fin n))
    (E O A : SimpleGraph (Fin n)) : Prop where
  colored {i} (hi : i < m) {x y} (h : (cutGraph E O A i).Adj x y) :
    ∃ j : Fin s, j.val ≠ 0 ∧ (C j).Adj x y
  working {i} (hi : i < m) {x y} (h : (cutGraph E O A i).Adj x y) : 4 ≤ x.val
  thin {i} (hi : i < m) : SlabColors.Thin (cutGraph E O A i)
  separate {i} (hi : i+1 < m) {x y} (h : (cutGraph E O A i).Adj x y) :
    ¬(cutGraph E O A (i+1)).Adj x y

private theorem lifted_disjoint {E O : Finset (Sym2 (Fin (n-4)))} (h : Disjoint E O) :
    Disjoint (liftWorkingMatching E) (liftWorkingMatching O) := by
  apply Finset.disjoint_left.mpr
  intro e he ho
  obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp he
  obtain ⟨b,hb,eq⟩ := Finset.mem_image.mp ho
  have inj : Function.Injective (workingColEquiv n) := by
    intro x y hxy
    have := congrArg Fin.val hxy
    dsimp [workingColEquiv] at this
    exact Fin.ext (by omega)
  have eq' : b = a := Sym2.map.injective inj eq
  exact Finset.disjoint_left.mp h ha (eq' ▸ hb)

private theorem cutGraph_cases {V : Type*} (E O A : SimpleGraph V) (i : ℕ) :
    cutGraph E O A i = if i = 0 then ⊥ else if i = 1 then E else
      if i % 2 = 0 then O else A := by
  cases i with
  | zero => simp [cutGraph,blueCut,redCut]
  | succ i => cases i <;> simp [cutGraph,blueCut,redCut]

theorem cutFacts_of_rainbow (hm_odd : Odd m) (hs : 0 < s)
    {C : Fin s → SimpleGraph (Fin n)} {colors : Finset (Fin s)} {k : Fin s → ℕ}
    (hC : colors = Finset.univ.erase ⟨0,hs⟩)
    {Me Mo Ma : Finset (Sym2 (Fin (n-4)))}
    (he : IsRainbowMatching C colors k (workingCols n) (liftWorkingMatching Me))
    (ho : IsRainbowMatching C colors k (workingCols n) (liftWorkingMatching Mo))
    (heo : Disjoint Me Mo)
    (ha : 5 ≤ m → IsRainbowMatching C colors k (workingCols n) (liftWorkingMatching Ma) ∧
      Disjoint (liftWorkingMatching Ma) (liftWorkingMatching Mo)) :
    CutFacts m C (workingGraph Me) (workingGraph Mo) (workingGraph Ma) := by
  let Good (G : SimpleGraph (Fin n)) : Prop :=
    (∀ ⦃x y⦄, G.Adj x y → ∃ j : Fin s, j.val ≠ 0 ∧ (C j).Adj x y) ∧
    (∀ ⦃x y⦄, G.Adj x y → 4 ≤ x.val) ∧ SlabColors.Thin G
  have good {T : Finset (Sym2 (Fin n))}
      (ht : IsRainbowMatching C colors k (workingCols n) T) : Good (graphOfEdges T) := by
    refine ⟨?_,?_,SlabColors.graphOfEdges_thin ht.1⟩
    · intro x y h
      obtain ⟨j,hj,hxy⟩ := ht.2.2.1 _ h.2
      exact ⟨j, fun hz => (Finset.mem_erase.mp (hC ▸ hj)).1 (Fin.ext hz), hxy⟩
    · intro x y h
      exact (Finset.mem_filter.mp (ht.2.1 _ h.2 x (by simp))).2
  have empty : Good ⊥ := ⟨fun _ _ h => h.elim, fun _ _ h => h.elim,fun _ _ _ h => h.elim⟩
  obtain ⟨r,hr⟩ := hm_odd
  have allGood {i} (hi : i < m) :
      Good (cutGraph (workingGraph Me) (workingGraph Mo) (workingGraph Ma) i) := by
    rw [cutGraph_cases]
    split
    · exact empty
    split
    · exact good he
    split
    · exact good ho
    · exact good (ha (by omega)).1
  refine ⟨?_,?_,fun hi => (allGood hi).2.2,?_⟩
  · intro i hi x y h
    exact (allGood hi).1 h
  · intro i hi x y h
    exact (allGood hi).2.1 h
  intro i hi x y h1 h2
  rw [cutGraph_cases] at h1 h2
  by_cases h0 : i = 0
  · simp [h0] at h1
  by_cases hOne : i = 1
  · subst i
    simp only [Nat.reduceEqDiff,ite_false,ite_true,Nat.reduceAdd,Nat.reduceMod] at h1 h2
    exact Finset.disjoint_left.mp (lifted_disjoint heo) h1.2 h2.2
  have ao := (ha (by omega)).2
  by_cases hEven : i % 2 = 0
  · have hOdd : (i+1)%2 ≠ 0 := by omega
    simp [h0,hOne,hEven,hOdd] at h1 h2
    exact Finset.disjoint_left.mp ao h2.2 h1.2
  · have hEven' : (i+1)%2 = 0 := by omega
    simp [h0,hOne,hEven,hEven'] at h1 h2
    exact Finset.disjoint_left.mp ao h1.2 h2.2

end Bermond.SlabPart
