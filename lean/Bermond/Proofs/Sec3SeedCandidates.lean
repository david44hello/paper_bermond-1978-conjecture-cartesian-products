-- Copyright (C) Dave Goel 2026--now.
-- SPDX-License-Identifier: Apache-2.0
module

public import Bermond.Proofs.Sec3SeedWindows

@[expose] public section

namespace Bermond
namespace SeedWindows

abbrev physical (n : ℕ) := Sym2.map (workingColEquiv n)

theorem physical_inj (n : ℕ) : Function.Injective (physical n) := by
  apply Sym2.map.injective
  intro i j h
  have eq := congrArg Fin.val h
  apply Fin.ext
  change i.val+4 = j.val+4 at eq
  omega

private theorem cycle_next {n : ℕ} [NeZero n] (hn : 3 ≤ n) (i : Fin n) :
    (SimpleGraph.cycleGraph n).Adj i (i+1) := by
  obtain ⟨k,rfl⟩ : ∃ k, n=k+2 := ⟨n-2,by omega⟩
  rw [SimpleGraph.cycleGraph_adj]
  right
  simp

private theorem next_val {n : ℕ} [NeZero n] (i : Fin n) :
    (i+1).val = (i.val+1)%n := by simp [Fin.val_add, Nat.add_mod_mod]

theorem edgeAt_mem {n : ℕ} [NeZero n] (hn : 3 ≤ n) {C : SimpleGraph (Fin n)}
    (φ : SimpleGraph.cycleGraph n ≃g C) (start t : ℕ) :
    edgeAt φ start t ∈ C.edgeSet := by
  apply φ.map_rel_iff.mpr
  let i : Fin n := ⟨(start+t)%n, Nat.mod_lt _ (NeZero.pos _)⟩
  convert cycle_next hn i using 2
  rw [next_val]
  simp [i, Nat.mod_add_mod, Nat.add_assoc]

theorem nonperimeter {n : ℕ} [NeZero n] [NeZero (n-4)] (hn : 8 ≤ n)
    {e : Sym2 (Fin (n-4))} (hz : 0 ∉ e)
    (hphys : physical n e ∉ (SimpleGraph.cycleGraph n).edgeSet) : ¬IsPerimeterEdge id e := by
  rintro ⟨i,rfl⟩
  have hi : i.val+1 < n-4 := by
    by_contra! h
    have hh : i.val+1 = n-4 := by have := i.isLt; omega
    have hz' : (i+1 : Fin (n-4)) = 0 := Fin.ext (by rw [next_val, hh]; simp)
    apply hz
    exact Sym2.mem_iff.mpr (Or.inr hz'.symm)
  apply hphys
  have he : workingColEquiv n (i+1) = workingColEquiv n i + 1 := by
    apply Fin.ext
    change (i+1).val + 4 = _
    rw [next_val, Nat.mod_eq_of_lt hi, next_val]
    change i.val+1+4 = (i.val+4+1)%n
    rw [Nat.mod_eq_of_lt (by omega)]
  change (SimpleGraph.cycleGraph n).Adj (workingColEquiv n i) (workingColEquiv n (i+1))
  rw [he]
  exact cycle_next (by omega) _

theorem matching_incidence_le {V : Type*} [DecidableEq V] {C : Finset (Sym2 V)}
    (hm : IsMatching C) (v : V) : (C.filter fun e => v ∈ e).card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro a ha b hb
  obtain ⟨ha,hva⟩ := Finset.mem_filter.mp ha
  obtain ⟨hb,hvb⟩ := Finset.mem_filter.mp hb
  exact Classical.byContradiction fun hn => hm.2 a ha b hb hn v hva hvb

/-- Delete candidates meeting a forbidden site or mapping to a forbidden physical edge.
Each deleted site or edge costs at most one member of this matching. -/
theorem prune {n : ℕ} (C : Finset (Sym2 (Fin (n-4)))) (hC : IsMatching C)
    (Y : Finset (Fin (n-4))) (B : Finset (Sym2 (Fin n))) :
    ∃ E ⊆ C, C.card ≤ E.card+Y.card+B.card ∧
      ∀ e ∈ E, (∀ v ∈ e, v ∉ Y) ∧ physical n e ∉ B := by
  classical
  let I := Y.biUnion fun v => C.filter fun e => v ∈ e
  let J := C.filter fun e => physical n e ∈ B
  have hI : I.card ≤ Y.card := calc
    I.card ≤ ∑ v ∈ Y, (C.filter fun e => v ∈ e).card := Finset.card_biUnion_le
    _ ≤ ∑ _v ∈ Y, 1 := Finset.sum_le_sum fun v _ => matching_incidence_le hC v
    _ = Y.card := by simp
  have hJ : J.card ≤ B.card := by
    apply Finset.card_le_card_of_injOn (physical n)
    · exact fun _ h => (Finset.mem_filter.mp h).2
    · exact (physical_inj n).injOn
  refine ⟨C \ (I ∪ J), Finset.sdiff_subset, ?_, ?_⟩
  · have h := Finset.card_le_card_sdiff_add_card (s := C) (t := I ∪ J)
    have hu := Finset.card_union_le I J
    omega
  · intro e he
    obtain ⟨he, hn⟩ := Finset.mem_sdiff.mp he
    refine ⟨fun v hv hy => hn (Finset.mem_union_left _ ?_), fun hb => ?_⟩
    · exact Finset.mem_biUnion.mpr ⟨v,hy,Finset.mem_filter.mpr ⟨he,hv⟩⟩
    · exact hn (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨he,hb⟩))

end SeedWindows
end Bermond
