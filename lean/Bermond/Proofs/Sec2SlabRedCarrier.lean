-- Copyright (C) Dave Goel 2026--now.
-- SPDX-License-Identifier: Apache-2.0
module

public import Bermond.Proofs.Sec2SlabRedCarrierArcs
public import Bermond.Proofs.Sec2SlabRedForest

@[expose] public section

namespace Bermond.SlabRed

open SimpleGraph SlabPart SlabPorts

variable {m n : ℕ} {hm : 3 ≤ m} {hn : 5 ≤ n}

/-- The red carrier stays connected after all interior switches. -/
theorem redGraph_preconnected (B : BaseWiringWitness m n hm hn) (odd : Odd m)
    (MO MA : Finset (Sym2 (Fin (n-4)))) (hO : IsMatching (liftWorkingMatching MO))
    (det : (signedCrossingMatrix (altPortSign n) MO).det = 1)
    (forest : 5 ≤ m → IsEvenPathForest (liftWorkingMatching MA) (liftWorkingMatching MO)) :
    (physical B (liftWorkingMatching MA) (liftWorkingMatching MO)).Preconnected := by
  let : NeZero (n-4) := ⟨by omega⟩
  have hL : 3 ≤ m*n := hm.trans (Nat.le_mul_of_pos_right m (by omega))
  let : NeZero (m*n) := ⟨by omega⟩
  let lo (i : Fin (n-4)) : Fin m × Fin n := (⟨1,by omega⟩,workingColEquiv n i)
  let hi (i : Fin (n-4)) : Fin m × Fin n := (⟨m-1,by omega⟩,workingColEquiv n i)
  let σ (i : Fin (n-4)) := xor B.b_red (altPortSign n i)
  let G := physical B (liftWorkingMatching MA) (liftWorkingMatching MO)
  have large_or_three : 5 ≤ m ∨ m = 3 := by obtain ⟨k,h⟩ := odd; omega
  obtain ⟨pos,hpos,hdis,val⟩ := red_block_order B
  have supp : (switchedGraph σ MO).Preconnected := by
    rw [show switchedGraph σ MO = _ from switchedGraph_xor ..]
    exact switched_preconnected_of_det_one _ _ (SlabPorts.matching_of_lift hO) det
  apply (connected_of_ordered_blocks G B.red_orient B.red_orient.surjective pos hpos
    (K := m-2) (by omega) hdis lo hi σ MO ?_ supp ?_ ?_ ?_ ?_).preconnected
  · intro i
    have start := val i 0 (by omega)
    have finish := val i (m-2) le_rfl
    have hdown : m - 1 - (m - 2) = 1 := by omega
    have hup : 1 + (m - 2) = m - 1 := by omega
    cases hs : xor B.b_red (altPortSign n i) <;>
      simp [σ,side,lo,hi,hs,hdown,hup] at start finish ⊢ <;> exact ⟨start,finish⟩
  · intro k hk
    apply Adj.reachable
    apply Or.inl
    constructor
    · apply B.red_orient.toHom.map_rel'
      exact cycleGraph_adj'.mpr (Or.inr (by simp [Nat.mod_eq_of_lt (show 1 < m*n by omega)]))
    · intro hv
      obtain ⟨i,t,ht,hu,hp⟩ := removed_location MA MO hv
      obtain ⟨d,hd,he⟩ := is_block_edge B pos σ val i t ht hu
      exact hk ⟨i,d,hd,SlabPorts.edge_index_inj hL B.red_orient B.red_orient.injective (he.trans hp.symm)⟩
  · intro i free
    rcases large_or_three with large | three
    · exact (working_forest_compression B MA MO large odd (forest large)).1 i free
    · have h := vertical_edge B (liftWorkingMatching MA) (liftWorkingMatching MO)
          (i := 1) (by decide) (by omega) (workingColEquiv n i) (by dsimp [workingColEquiv]; omega) (by
            simp only [redCut,show ¬ 1+1 < 2 by decide,ite_false,show (1+1)%2=0 by decide,ite_true]
            intro h
            obtain ⟨j,he,e,hem,hje⟩ := SlabPorts.port_of_support h
            have hij : i = j := Fin.ext (Nat.add_right_cancel (congrArg Fin.val he))
            exact free e hem (hij ▸ hje))
      have hh : (⟨1+1,by omega⟩ : Fin m) = ⟨m-1,by omega⟩ := Fin.ext (by dsimp; omega)
      change G.Reachable (⟨1,_⟩,_) (⟨m-1,_⟩,_)
      rw [← hh]
      exact h.reachable
  · intro i j hij b
    have he : (graphOfEdges (liftWorkingMatching MO)).Adj (workingColEquiv n i) (workingColEquiv n j) := by
      constructor
      · intro eq
        have h : i = j := Fin.ext (Nat.add_right_cancel (congrArg Fin.val eq))
        exact (SlabPorts.matching_of_lift hO).1 _ hij (by rw [h]; rfl)
      · exact Finset.mem_image_of_mem (Sym2.map (workingColEquiv n)) hij
    have caps := cap_edges B (liftWorkingMatching MA) (liftWorkingMatching MO) odd he
    cases b
    · exact caps.2.reachable
    · exact caps.1.reachable
  · intro i d hd hu
    have large : 5 ≤ m := large_or_three.resolve_right (by omega)
    let r : Fin m := if σ i then ⟨1+d,by omega⟩ else ⟨m-1-d,by omega⟩
    have hlo : 2 ≤ r.val := by dsimp [r]; split <;> dsimp <;> omega
    have hhi : r.val+1 < m := by dsimp [r]; split <;> dsimp <;> omega
    obtain ⟨j,_,reach⟩ := (working_forest_compression B MA MO large odd (forest large)).2 r i hlo hhi
    refine ⟨j,true,?_⟩
    rw [val i d hu.le]
    exact reach

end Bermond.SlabRed
