-- Copyright (C) Dave Goel 2026--now.
-- SPDX-License-Identifier: Apache-2.0
module

public import Bermond.Proofs.Sec3GreedyPools
public import Bermond.Proofs.Sec2SlabColorsDegree

/-! # Cycle sizes, the restricted arc, and its exact contribution to the pool loss -/

@[expose] public section

namespace Bermond.Greedy

open SimpleGraph
open scoped Fin.CommRing

theorem degree_two {V : Type*} [Fintype V] (C : SimpleGraph V) [DecidableRel C.Adj]
    (hC : IsHamiltonCycleGraph C) (x : V) : C.degree x = 2 := by
  simpa [← Set.toFinset_card,SimpleGraph.degree,SimpleGraph.neighborFinset] using
    SlabColors.cycle_neighbor_count hC x

theorem card_edges {n : ℕ} (C : SimpleGraph (Fin n)) [DecidableRel C.Adj] (hC : IsHamiltonCycleGraph C) :
    C.edgeFinset.card = n := by
  classical
  have h := C.sum_degrees_eq_twice_card_edges
  simp only [degree_two C hC,Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul] at h
  omega

private theorem cyclePair_injective {n : ℕ} [NeZero n] (hn : 3 ≤ n) :
    Function.Injective (fun i : Fin n => s(i,i+1)) := by
  intro i j h
  rcases Sym2.eq_iff.mp h with h | ⟨hij,hji⟩
  · exact h.1
  · have hz : (2 : Fin n) = 0 := by
      apply add_left_cancel (a := j)
      calc
        j+2 = (j+1)+1 := by ring
        _ = j := by rw [← hij,hji]
        _ = j+0 := by simp
    have hv := congrArg Fin.val hz
    simp [Nat.mod_eq_of_lt (show 2 < n by omega)] at hv

theorem arc_missing_le {n c : ℕ} [NeZero n] (hn : 3 ≤ n) {C : SimpleGraph (Fin n)}
    [DecidableRel C.Adj] (hC : IsHamiltonCycleGraph C) {I : Finset (Sym2 (Fin n))}
    (arc : IsLargeArcOfCycle C I c) : (C.edgeFinset \ I).card ≤ c := by
  classical
  obtain ⟨φ,start,len,hlen,hle,mem⟩ := arc
  let atRow (t : ℕ) : Fin n := ⟨(start+t)%n,Nat.mod_lt _ (NeZero.pos n)⟩
  let edge (t : ℕ) := s(φ (atRow t),φ (atRow t+1))
  have at_eq (t : ℕ) : atRow t = (start : Fin n) + (t : Fin n) := by
    apply Fin.ext
    simp [atRow,Fin.val_add,Nat.add_mod]
  have inj : Set.InjOn edge (Finset.range len : Set ℕ) := by
    intro i hi j hj h
    change Sym2.map (φ : Fin n → Fin n) s(atRow i,atRow i+1) =
      Sym2.map (φ : Fin n → Fin n) s(atRow j,atRow j+1) at h
    have eq := cyclePair_injective hn (Sym2.map.injective φ.injective h)
    rw [at_eq,at_eq] at eq
    have eq' := congrArg Fin.val (add_left_cancel eq)
    have hi' := Finset.mem_range.mp hi
    have hj' := Finset.mem_range.mp hj
    simpa [Fin.val_natCast,Nat.mod_eq_of_lt (show i < n by omega),
      Nat.mod_eq_of_lt (show j < n by omega)] using eq'
  have adj (i : Fin n) : (cycleGraph n).Adj i (i+1) := by
    obtain ⟨k,rfl⟩ : ∃ k, n = k+2 := ⟨n-2,by omega⟩
    change i+1 ∈ (cycleGraph _).neighborSet i
    rw [cycleGraph_neighborSet]
    simp
  have sub : (Finset.range len).image edge ⊆ C.edgeFinset ∩ I := by
    intro e he
    obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp he
    exact Finset.mem_inter.mpr ⟨(C.mem_edgeFinset).mpr (φ.map_rel_iff.mpr (adj (atRow t))),
      (mem _).mpr ⟨t,Finset.mem_range.mp ht,rfl⟩⟩
  have hl := Finset.card_le_card sub
  rw [Finset.card_image_of_injOn inj,Finset.card_range] at hl
  have hsum := Finset.card_sdiff_add_card_inter C.edgeFinset I
  rw [card_edges C hC] at hsum
  omega

variable {n s C_forb : ℕ} [NeZero n] {c₁ f_min κ : ℝ}
variable (st : Stage1Setup n s c₁ f_min κ C_forb)

theorem misses_bound {j : Fin s} (hj : j ∈ st.C_colors) : (misses st j).card ≤ C_forb := by
  classical
  by_cases h : st.k j = 2 ∧ st.M₀.card = 2
  · have arc : IsLargeArcOfCycle (st.decomp.cycles j) st.I₂ C_forb := by
      rcases st.hM₀_cases with ⟨ones,_⟩ | ⟨d,hd,hk,hdc⟩
      · have := ones j hj
        omega
      · obtain rfl := st.hk_at_most_one_two j hj d hd h.1 hk
        rcases hdc with ⟨h4,_⟩ | ⟨_,_,harc⟩
        · omega
        · exact harc
    have eq : (Finset.univ.filter fun g => g ∈ (st.decomp.cycles j).edgeSet) =
        (st.decomp.cycles j).edgeFinset := by ext e; simp
    simp only [misses,ite_eq_left h,eq]
    exact arc_missing_le (by have := st.hW_pos; omega) (st.decomp.isCycle j) arc
  · simp [misses,h]

theorem choice_approx {M : State n} {j : Fin s} (hj : j ∈ active st M) :
    inducedEdgeCount (st.decomp.cycles j) (free st M) ≤ (choices st M j).card + 2*C_forb := by
  have h := (choice_loss st hj).2
  have := misses_bound st (Finset.mem_filter.mp hj).1
  omega

end Bermond.Greedy
