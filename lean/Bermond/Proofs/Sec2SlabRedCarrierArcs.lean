-- Copyright (C) Dave Goel 2026--now.
-- SPDX-License-Identifier: Apache-2.0
module

public import Bermond.Proofs.Sec2SlabPortsBlue
public import Bermond.Proofs.Sec2SlabPortsBlocks

@[expose] public section

namespace Bermond.SlabRed

open SimpleGraph SlabPart SlabPorts

variable {m n : ℕ} {hm : 3 ≤ m} {hn : 5 ≤ n}

/-- Each deleted vertical edge is an internal step of one working column. -/
theorem removed_location (A O : Finset (Sym2 (Fin (n-4))))
    {p q : Fin m × Fin n} (hv : (vert m (redCut (graphOfEdges (liftWorkingMatching O))
      (graphOfEdges (liftWorkingMatching A)))).Adj p q) :
    ∃ (i : Fin (n-4)) (t : ℕ) (_ : 1 ≤ t) (hu : t+1 < m),
      s(p,q) = s((⟨t,by omega⟩,workingColEquiv n i), (⟨t+1,hu⟩,workingColEquiv n i)) := by
  have active (j : ℕ) (x : Fin n) (h : x ∈ (redCut (graphOfEdges (liftWorkingMatching O))
      (graphOfEdges (liftWorkingMatching A)) j).support) :
      2 ≤ j ∧ ∃ i, x = workingColEquiv n i := by
    by_cases hj : j < 2
    · simp [redCut,hj] at h
    · refine ⟨by omega,?_⟩
      by_cases hpar : j % 2 = 0
      · obtain ⟨i,he,_⟩ := SlabPorts.port_of_support (M := O) (by simpa [redCut,hj,hpar] using h)
        exact ⟨i,he⟩
      · obtain ⟨i,he,_⟩ := SlabPorts.port_of_support (M := A) (by simpa [redCut,hj,hpar] using h)
        exact ⟨i,he⟩
  rcases p with ⟨u,x⟩
  rcases q with ⟨v,y⟩
  rcases hv with ⟨rfl,⟨he,hs⟩ | ⟨he,hs⟩⟩
  · obtain ⟨hv, i,rfl⟩ := active v.val x hs
    change u.val+1 = v.val at he
    exact ⟨i,u.val,by omega,by have := v.isLt; omega,
      Sym2.eq_iff.mpr (.inl ⟨rfl,Prod.ext (Fin.ext he.symm) rfl⟩)⟩
  · obtain ⟨hu, i,rfl⟩ := active u.val x hs
    change v.val+1 = u.val at he
    exact ⟨i,v.val,by omega,by have := u.isLt; omega,
      Sym2.eq_iff.mpr (.inr ⟨Prod.ext (Fin.ext he.symm) rfl,rfl⟩)⟩

theorem is_block_edge [NeZero (m*n)] (B : BaseWiringWitness m n hm hn)
    (pos : Fin (n-4) → Fin (m*n)) (sgn : Fin (n-4) → Bool)
    (val : ∀ i d (hd : d ≤ m-2), B.red_orient (blockIndex pos i d) =
      ((if sgn i then ⟨1+d,by omega⟩ else ⟨m-1-d,by omega⟩),workingColEquiv n i))
    (i : Fin (n-4)) (t : ℕ) (ht : 1 ≤ t) (hu : t+1 < m) :
    ∃ d < m-2, s(B.red_orient (blockIndex pos i d), B.red_orient (blockIndex pos i d+1)) =
      s((⟨t,by omega⟩,workingColEquiv n i),(⟨t+1,hu⟩,workingColEquiv n i)) := by
  cases h : sgn i
  · let d := m-1-(t+1)
    have hd : d < m-2 := by dsimp [d]; omega
    refine ⟨d,hd,?_⟩
    rw [← blockIndex_succ, val i d hd.le, val i (d+1) (by omega)]
    simp only [h,Bool.false_eq_true,ite_false]
    apply Sym2.eq_iff.mpr
    exact Or.inr ⟨Prod.ext (Fin.ext (by dsimp [d]; omega)) rfl,
      Prod.ext (Fin.ext (by dsimp [d]; omega)) rfl⟩
  · let d := t-1
    have hd : d < m-2 := by dsimp [d]; omega
    refine ⟨d,hd,?_⟩
    rw [← blockIndex_succ, val i d hd.le, val i (d+1) (by omega)]
    simp only [h,ite_true]
    apply Sym2.eq_iff.mpr
    exact Or.inl ⟨Prod.ext (Fin.ext (by dsimp [d]; omega)) rfl,
      Prod.ext (Fin.ext (by dsimp [d]; omega)) rfl⟩

end Bermond.SlabRed
