-- Copyright (C) Dave Goel 2026--now.
-- SPDX-License-Identifier: Apache-2.0
module

public import Bermond.Proofs.Sec2SlabPorts

/-! # Port blocks of arbitrary length in the cyclic carrier order -/

@[expose] public section

namespace Bermond
namespace SlabPorts

open SimpleGraph Fin.NatCast

variable {N L : ℕ} [NeZero L] {V : Type*}

/-- The vertex at offset `d` in the block starting at port `i`, modulo tour length. -/
def blockIndex (pos : Fin N → Fin L) (i : Fin N) (d : ℕ) : Fin L := pos i + (d : Fin L)

@[simp] theorem blockIndex_zero (pos : Fin N → Fin L) (i : Fin N) :
    blockIndex pos i 0 = pos i := by simp [blockIndex]

theorem blockIndex_succ (pos : Fin N → Fin L) (i : Fin N) (d : ℕ) :
    blockIndex pos i (d+1) = blockIndex pos i d + 1 := by simp [blockIndex,add_assoc]

/-- The `K+1` vertices of each block occur once, with no vertex shared by two blocks. -/
def DisjointBlocks (pos : Fin N → Fin L) (K : ℕ) : Prop :=
  Function.Injective (fun p : Fin N × Fin (K+1) => blockIndex pos p.1 p.2.val)

/-- A forward edge lies inside a block exactly when it starts at offset below `K`. -/
def BlockStep (pos : Fin N → Fin L) (K : ℕ) (k : Fin L) : Prop :=
  ∃ i d, d < K ∧ blockIndex pos i d = k

variable [NeZero N]

/-- Retaining the tour steps outside the blocks connects the end of each block
to the next block start. A block or the intervening arc may wrap through zero. -/
theorem ordered_block_arcs (G : SimpleGraph V) (tour : Fin L → V)
    (pos : Fin N → Fin L) (mono : StrictMono pos) {K : ℕ} (hK : 0 < K)
    (disj : DisjointBlocks pos K)
    (keep : ∀ k, ¬ BlockStep pos K k → G.Reachable (tour k) (tour (k+1))) (i : Fin N) :
    G.Reachable (tour (blockIndex pos i K)) (tour (pos (i+1))) := by
  classical
  let interior (k : Fin L) (j : Fin N) := ∃ d, 0 < d ∧ d ≤ K ∧ blockIndex pos j d = k
  let collapse (k : Fin L) := if h : ∃ j, interior k j then tour (blockIndex pos h.choose K)
    else tour k
  have unique {a b : Fin N} {d e : ℕ} (hd : d ≤ K) (he : e ≤ K)
      (h : blockIndex pos a d = blockIndex pos b e) : a = b ∧ d = e := by
    have hp := @disj (a,⟨d,by omega⟩) (b,⟨e,by omega⟩) h
    exact ⟨congrArg Prod.fst hp,congrArg (fun p : Fin N × Fin (K+1) => p.2.val) hp⟩
  have inside (j : Fin N) {d : ℕ} (hd : 0 < d) (hdk : d ≤ K) :
      collapse (blockIndex pos j d) = tour (blockIndex pos j K) := by
    have hex : ∃ t, interior (blockIndex pos j d) t := ⟨j,d,hd,hdk,rfl⟩
    dsimp only [collapse]
    rw [dite_eq_left hex]
    obtain ⟨e,_,he,h⟩ := hex.choose_spec
    rw [(unique he hdk h).1]
  have start (j : Fin N) : collapse (pos j) = tour (pos j) := by
    apply dite_eq_right
    rintro ⟨t,d,hd,hdk,h⟩
    have eq := (unique hdk (Nat.zero_le K) (h.trans (blockIndex_zero pos j).symm)).2
    omega
  have forward : ∀ k, (∀ j, pos j ≠ k) → G.Reachable (collapse k) (collapse (k+1)) := by
    intro k ns
    by_cases hb : BlockStep pos K k
    · obtain ⟨j,d,hd,rfl⟩ := hb
      have hp : 0 < d := by
        by_contra! h
        have : d = 0 := by omega
        exact ns j (by simp [this])
      rw [← blockIndex_succ, inside j hp hd.le, inside j (d := d+1) (by omega) (by omega)]
    · have leftEq : collapse k = tour k := by
        dsimp only [collapse]
        split
        next hex =>
          obtain ⟨d,_,hd,eq⟩ := hex.choose_spec
          have h : d = K := by
            by_contra h
            exact hb ⟨_,d,by omega,eq⟩
          subst d
          rw [eq]
        next => rfl
      have rightEq : collapse (k+1) = tour (k+1) := by
        apply dite_eq_right
        rintro ⟨j,d,hd,hdk,eq⟩
        obtain ⟨e,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hd)
        rw [blockIndex_succ] at eq
        exact hb ⟨j,e,by omega,add_right_cancel eq⟩
      rw [leftEq,rightEq]
      exact keep k hb
  have h := ordered_arcs G collapse pos mono forward i
  have one : blockIndex pos i 1 = pos i + 1 := by simp [blockIndex]
  rw [← one,inside i (d := 1) (by decide) hK, start] at h
  exact h

/-- The only extra coverage needed after reconnection is for the strict
interior vertices of the modified blocks. Each may reach any physical end. -/
theorem connected_of_ordered_blocks (G : SimpleGraph V) (tour : Fin L → V)
    (onto : Function.Surjective tour) (pos : Fin N → Fin L) (mono : StrictMono pos)
    {K : ℕ} (hK : 0 < K) (disj : DisjointBlocks pos K)
    (lower upper : Fin N → V) (σ : Fin N → Bool) (M : Finset (Sym2 (Fin N)))
    (orientation : ∀ i, tour (pos i) = side lower upper i (σ i) ∧
      tour (blockIndex pos i K) = side lower upper i (!(σ i)))
    (support : (switchedGraph σ M).Preconnected)
    (keep : ∀ k, ¬ BlockStep pos K k → G.Reachable (tour k) (tour (k+1)))
    (intact : ∀ i, (∀ e ∈ M, i ∉ e) → G.Reachable (lower i) (upper i))
    (join : ∀ i j, s(i,j) ∈ M → ∀ b, G.Reachable (side lower upper i b)
      (side lower upper j b))
    (interior : ∀ i d, 0 < d → d < K → ∃ j b,
      G.Reachable (tour (blockIndex pos i d)) (side lower upper j b)) : G.Connected := by
  have ends := ends_reachable G lower upper σ M support (by
    intro i
    rw [← (orientation i).2, ← (orientation (i+1)).1]
    exact ordered_block_arcs G tour pos mono hK disj keep i) intact join
  have covered (i : Fin N) (d : ℕ) (hd : d ≤ K) :
      ∃ j b, G.Reachable (tour (blockIndex pos i d)) (side lower upper j b) := by
    by_cases hz : d = 0
    · subst d
      exact ⟨i, σ i, by simp only [blockIndex_zero,(orientation i).1, Reachable.rfl]⟩
    by_cases he : d = K
    · subst d
      exact ⟨i, !(σ i), by simp only [(orientation i).2, Reachable.rfl]⟩
    exact interior i d (by omega) (by omega)
  have step (k : Fin L) : G.Reachable (tour k) (tour (k+1)) := by
    by_cases h : BlockStep pos K k
    · obtain ⟨i,d,hd,rfl⟩ := h
      obtain ⟨j,b,hb⟩ := covered i d hd.le
      obtain ⟨j',b',hb'⟩ := covered i (d+1) hd
      rw [← blockIndex_succ]
      exact hb.trans ((ends j j' b b').trans hb'.symm)
    · exact keep k h
  have root (k : Fin L) : G.Reachable (tour 0) (tour k) := by
    have h (t : ℕ) : G.Reachable (tour 0) (tour (t : Fin L)) := by
      induction t with
      | zero => simp
      | succ t ih => exact ih.trans (by simpa using step (t : Fin L))
    simpa using h k.val
  let : Nonempty V := ⟨tour 0⟩
  refine ⟨?_⟩
  intro v w
  obtain ⟨k,rfl⟩ := onto v
  obtain ⟨j,rfl⟩ := onto w
  exact (root k).symm.trans (root j)

/-- The frozen red traversal already certifies the block disjointness required
above. The common block length is the number of steps from row one to the top. -/
theorem red_block_order {m n : ℕ} [NeZero (n-4)] [NeZero (m*n)] {hm : 3 ≤ m} {hn : 5 ≤ n}
    (B : BaseWiringWitness m n hm hn) :
    ∃ pos : Fin (n-4) → Fin (m*n), StrictMono pos ∧ DisjointBlocks pos (m-2) ∧
      ∀ i d (hd : d ≤ m-2),
        B.red_orient (blockIndex pos i d) =
          ((if xor B.b_red (altPortSign n i) then ⟨1+d, by omega⟩
            else ⟨m-1-d,by omega⟩), workingColEquiv n i) := by
  obtain ⟨pos,hmono,hp⟩ := B.red_W_order
  have phys (i) (d) (hd : d ≤ m-2) :
      B.red_orient (blockIndex pos i d) =
        ((if xor B.b_red (altPortSign n i) then ⟨1+d, by omega⟩
          else ⟨m-1-d,by omega⟩), workingColEquiv n i) := by
    have h := hp i d hd
    dsimp only at h
    have hindex : blockIndex pos i d =
        ⟨((pos i).val+d) % (m*n),Nat.mod_lt _ (Nat.mul_pos (by omega) (by omega))⟩ := by
      apply Fin.ext
      simp [blockIndex,Fin.val_add,Nat.add_mod_mod]
    rw [hindex]
    cases hs : xor B.b_red (altPortSign n i) <;> simpa [hs] using h
  refine ⟨pos,hmono,?_,phys⟩
  rintro ⟨i,d⟩ ⟨j,e⟩ eq
  have eq' := congrArg B.red_orient eq
  change B.red_orient (blockIndex pos i d.val) = B.red_orient (blockIndex pos j e.val) at eq'
  rw [phys i d.val (by have := d.isLt; omega), phys j e.val (by have := e.isLt; omega)] at eq'
  have hij : i = j := Fin.ext (Nat.add_right_cancel (congrArg (fun p : Fin m × Fin n => p.2.val) eq'))
  subst j
  apply congrArg (Prod.mk i)
  apply Fin.ext
  have hh := congrArg (fun p : Fin m × Fin n => p.1.val) eq'
  cases hs : xor B.b_red (altPortSign n i) <;> simp [hs] at hh <;>
    have := d.isLt <;> have := e.isLt <;> omega

end SlabPorts
end Bermond
