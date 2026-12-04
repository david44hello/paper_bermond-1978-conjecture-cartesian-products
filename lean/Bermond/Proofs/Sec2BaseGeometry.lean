-- Copyright (C) Dave Goel 2026--now.
-- SPDX-License-Identifier: Apache-2.0
module

public import Bermond.Proofs.Sec2BaseGraph
public import Bermond.Proofs.Sec2BaseGeomRanks

@[expose] public section

namespace Bermond.BaseWiring

open SimpleGraph
open scoped Fin.CommRing

variable {m n : ℕ} [NeZero m] [NeZero n]

namespace Geometry

theorem adjOfStep (hp : 3 ≤ m*n) (r : ℤ → ℤ → ℤ → ℤ → ℤ)
    (v w : Fin m × Fin n)
    (h : r m n v.1.val v.2.val + 1 = r m n w.1.val w.2.val ∨
      r m n w.1.val w.2.val + 1 = r m n v.1.val v.2.val) :
    (rankGraph r).Adj v w := by
  have nextAdj {p : ℕ} [NeZero p] (hp : 3 ≤ p) (a b : Fin p) (he : a + 1 = b) :
      (cycleGraph p).Adj a b := by
    subst b
    obtain ⟨q, rfl⟩ : ∃ q, p = q + 2 := ⟨p - 2, by omega⟩
    change a + 1 ∈ (cycleGraph _).neighborSet a
    rw [cycleGraph_neighborSet]
    simp
  change (cycleGraph (m*n)).Adj (rankAt r v) (rankAt r w)
  rcases h with h | h
  · apply nextAdj hp
    simpa [rankAt] using congrArg (fun z : ℤ => (z : Fin (m*n))) h
  · apply SimpleGraph.Adj.symm
    apply nextAdj hp
    simpa [rankAt] using congrArg (fun z : ℤ => (z : Fin (m*n))) h

theorem orientNat (r : ℤ → ℤ → ℤ → ℤ → ℤ)
    (hr : Function.Bijective (rankAt (m := m) (n := n) r))
    (idx : Fin (m*n)) (v : Fin m × Fin n) (k : ℕ)
    (h : r m n v.1.val v.2.val = (k : ℤ)) (hi : idx.val = k % (m*n)) :
    rankOrient r hr idx = v := by
  apply (rankOrient r hr).symm.injective
  rw [RelIso.symm_apply_apply]
  change idx = ((r m n v.1.val v.2.val : ℤ) : Fin (m*n))
  rw [h, Int.cast_natCast]
  exact Fin.ext hi

theorem orientHere (r : ℤ → ℤ → ℤ → ℤ → ℤ)
    (hr : Function.Bijective (rankAt (m := m) (n := n) r))
    (idx : Fin (m*n)) (v : Fin m × Fin n)
    (h : r m n v.1.val v.2.val = (idx.val : ℤ)) :
    rankOrient r hr idx = v :=
  orientNat r hr idx v idx.val h (Nat.mod_eq_of_lt idx.isLt).symm

theorem orientLater (r : ℤ → ℤ → ℤ → ℤ → ℤ)
    (hr : Function.Bijective (rankAt (m := m) (n := n) r))
    (idx : Fin (m*n)) (v : Fin m × Fin n) (k : ℕ)
    (h : r m n v.1.val v.2.val = ((idx.val + k : ℕ) : ℤ)) :
    rankOrient r hr ⟨(idx.val + k) % (m*n), Nat.mod_lt _ (NeZero.pos _)⟩ = v :=
  orientNat r hr _ v _ h rfl

def bluePos (hm : 3 ≤ m) (offset : Fin (n-4) → ℕ) (ho : ∀ i, offset i ≤ 1)
    (i : Fin (n-4)) : Fin (m*n) :=
  ⟨blueStart (i.val + 4) + offset i, by
    have := Nat.mul_le_mul_right n hm
    have := ho i
    unfold blueStart
    omega⟩

omit [NeZero m] [NeZero n] in
theorem bluePosMono (hm : 3 ≤ m) (offset : Fin (n-4) → ℕ) (ho : ∀ i, offset i ≤ 1) :
    StrictMono (bluePos hm offset ho) := by
  intro i j hij
  change i.val < j.val at hij
  change blueStart (i.val+4) + offset i < blueStart (j.val+4) + offset j
  have := ho i
  unfold blueStart
  omega

def redPos (hm : 3 ≤ m) (i : Fin (n-4)) : Fin (m*n) :=
  ⟨redStart m (i.val+4), by
    have hn : 0 < n := by have := i.isLt; omega
    calc
      _ ≤ n * (m-1) := Nat.mul_le_mul_right _ (by have := i.isLt; omega)
      _ < n * m := Nat.mul_lt_mul_of_pos_left (by omega) hn
      _ = m*n := Nat.mul_comm ..⟩

omit [NeZero m] [NeZero n] in
theorem redPosMono (hm : 3 ≤ m) : StrictMono (redPos (n := n) hm) := by
  intro i j hij
  change i.val < j.val at hij
  apply Nat.mul_lt_mul_of_pos_right _ (by omega : 0 < m-1)
  omega

omit [NeZero m] [NeZero n] in
theorem horizontalSet (hm : 3 ≤ m) (G : SimpleGraph (Fin m × Fin n))
    (shift : ℕ) (hs : shift ≤ 1)
    (edges : ∀ (x : Fin n) (_ : 4 ≤ x.val) (hnx : x.val+1 < n), x.val % 2 = shift →
      G.Adj (⟨m-1, by omega⟩, x) (⟨m-1, by omega⟩, ⟨x.val+1, hnx⟩)) :
    ∃ S : Finset (Fin n), (∀ x ∈ S, 4 ≤ x.val ∧ ∃ hx : x.val+1 < n,
      G.Adj (⟨m-1, by omega⟩, x) (⟨m-1, by omega⟩, ⟨x.val+1, hx⟩)) ∧
      (n-5)/2 ≤ S.card := by
  let sel : Fin ((n-5)/2) ↪ Fin n := {
    toFun := fun j => ⟨4+2*j.val+shift, by have := j.isLt; omega⟩
    inj' := by
      intro j k h
      have he := congrArg Fin.val h
      apply Fin.ext
      dsimp only at he
      omega }
  refine ⟨Finset.univ.map sel, ?_, by simp⟩
  intro x hx
  obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hx
  have hj := j.isLt
  have hsel : (sel j).val = 4+2*j.val+shift := rfl
  have hlo : 4 ≤ (sel j).val := by omega
  have hhi : (sel j).val+1 < n := by omega
  exact ⟨hlo, hhi, edges _ hlo hhi (by omega)⟩

theorem redStartSucc (m : ℕ) {x : ℕ} (hx : 4 ≤ x) :
    redStart m (x+1) = redStart m x + (m-1) := by
  unfold redStart
  rw [show x+1-3 = (x-3)+1 by omega, Nat.succ_mul]

end Geometry

open Geometry

/-- The rank partition, equipped with the ordered working ports and the surviving
horizontal edges of the two tours. -/
noncomputable def witnessOfRanks (hm : 3 ≤ m) (hn : 5 ≤ n)
    (hb : Function.Bijective (rankAt (m := m) (n := n) blueRank))
    (hr : Function.Bijective (rankAt (m := m) (n := n) redRank))
    (hd : Disjoint (rankGraph (m := m) (n := n) blueRank) (rankGraph redRank))
    (hu : rankGraph blueRank ⊔ rankGraph redRank = cycleGraph m □ cycleGraph n) :
    BaseWiringWitness m n hm hn := by
  have hp : 3 ≤ m*n := by have := Nat.mul_le_mul hm hn; omega
  refine {
    blue := rankGraph blueRank
    red := rankGraph redRank
    blue_isCycle := rankCycle hp hb
    red_isCycle := rankCycle hp hr
    disjoint := hd
    sup_eq := hu
    blue_cut01 := ?_
    blue_cutm0 := ?_
    red_interior := ?_
    b_blue01 := decide (Even n)
    b_bluem0 := decide (Even n)
    b_red := decide (Even n)
    blue_orient := rankOrient blueRank hb
    red_orient := rankOrient redRank hr
    blue_cut01_order := ?_
    blue_cutm0_order := ?_
    red_W_order := ?_
    blue_top_horiz := ?_
    red_top_horiz := ?_ }
  · intro x hx
    apply adjOfStep hp
    dsimp only
    simp only [Nat.cast_zero, Nat.cast_one, blueZeroRank hx, blueOneRank hx x.isLt.le]
    split <;> omega
  · intro x hx
    apply adjOfStep hp
    dsimp only
    simp only [Nat.cast_zero, blueTopRank hm hx x.isLt.le, blueZeroRank hx]
    split <;> omega
  · intro h x hh hhm hx
    apply adjOfStep hp
    dsimp only
    rw [redStripRank hx x.isLt.le hh h.isLt, redStripRank hx x.isLt.le (by omega) hhm]
    split <;> omega
  · let off := fun i : Fin (n-4) => if climbs n (i.val+4) then 1 else 0
    have ho (i) : off i ≤ 1 := by dsimp [off]; split <;> decide
    refine ⟨bluePos hm off ho, bluePosMono hm off ho, ?_⟩
    intro i
    have hx : 4 ≤ i.val+4 := by omega
    have hxn : i.val+4 ≤ n := by have := i.isLt; omega
    dsimp only
    simp only [phase_eq_climbs]
    split <;> rename_i hq
    · constructor
      · apply orientHere
        dsimp only [workingColEquiv, bluePos]
        simp only [Nat.cast_zero, blueZeroRank hx]
        simp [off, hq]
      · apply orientLater
        dsimp only [workingColEquiv, bluePos]
        simp only [Nat.cast_one, blueOneRank hx hxn]
        simp [off]; omega
    · constructor
      · apply orientHere
        dsimp only [workingColEquiv, bluePos]
        simp only [Nat.cast_one, blueOneRank hx hxn]
        simp [off, hq]
      · apply orientLater
        dsimp only [workingColEquiv, bluePos]
        simp only [Nat.cast_zero, blueZeroRank hx]
        simp [off, hq]
  · let off := fun i : Fin (n-4) => if climbs n (i.val+4) then 0 else 1
    have ho (i) : off i ≤ 1 := by dsimp [off]; split <;> decide
    refine ⟨bluePos hm off ho, bluePosMono hm off ho, ?_⟩
    intro i
    have hx : 4 ≤ i.val+4 := by omega
    have hxn : i.val+4 ≤ n := by have := i.isLt; omega
    dsimp only
    simp only [phase_eq_climbs]
    split <;> rename_i hq
    · constructor
      · apply orientHere
        dsimp only [workingColEquiv, bluePos]
        rw [blueTopRank hm hx hxn]
        simp only [off, ite_eq_left hq]
      · apply orientLater
        dsimp only [workingColEquiv, bluePos]
        simp only [Nat.cast_zero, blueZeroRank hx]
        simp [off, hq]
    · constructor
      · apply orientHere
        dsimp only [workingColEquiv, bluePos]
        simp only [Nat.cast_zero, blueZeroRank hx]
        simp [off, hq]
      · apply orientLater
        dsimp only [workingColEquiv, bluePos]
        rw [blueTopRank hm hx hxn]
        simp [off, hq]; omega
  · refine ⟨redPos hm, redPosMono hm, ?_⟩
    intro i k hk
    have hx : 4 ≤ i.val+4 := by omega
    have hxn : i.val+4 ≤ n := by have := i.isLt; omega
    dsimp only
    simp only [phase_eq_climbs]
    split <;> rename_i hq <;> apply orientLater <;>
      dsimp only [redPos, workingColEquiv] <;>
      rw [redStripRank hx hxn (by omega) (by omega)] <;> simp [hq]; omega
  · apply horizontalSet hm _ (n%2) (by omega)
    intro x hx hnext hpar
    apply adjOfStep hp
    dsimp only
    rw [blueTopRank hm hx x.isLt.le, blueTopRank hm (by omega) hnext.le]
    have hq : ¬ climbs n x.val := by unfold climbs; omega
    have hq' : climbs n (x.val+1) := by unfold climbs; omega
    simp [hq, blueStart]; omega
  · apply horizontalSet hm _ (1-n%2) (by omega)
    intro x hx hnext hpar
    apply adjOfStep hp
    dsimp only
    rw [redStripRank hx x.isLt.le (by omega) (by omega),
      redStripRank (by omega) hnext.le (by omega) (by omega), redStartSucc m hx]
    have hq : climbs n x.val := by unfold climbs; omega
    have hq' : ¬ climbs n (x.val+1) := by unfold climbs; omega
    simp [hq']; omega

end Bermond.BaseWiring
