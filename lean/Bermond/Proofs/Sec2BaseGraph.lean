-- Copyright (C) Dave Goel 2026--now.
-- SPDX-License-Identifier: Apache-2.0
module

public import Bermond.Proofs.Sec2BaseRanks

@[expose] public section

namespace Bermond.BaseWiring

open SimpleGraph
open scoped Fin.CommRing

variable {m n : ℕ} [NeZero m] [NeZero n]

/-- Cyclic successors and predecessors in the two product coordinates. -/
def neighbor (v : Fin m × Fin n) : Dir → Fin m × Fin n
  | .up => (v.1 + 1, v.2)
  | .down => (v.1 - 1, v.2)
  | .right => (v.1, v.2 + 1)
  | .left => (v.1, v.2 - 1)

private theorem cycle_iff {p : ℕ} [NeZero p] (hp : 2 ≤ p) (x y : Fin p) :
    (cycleGraph p).Adj x y ↔ y = x + 1 ∨ y = x - 1 := by
  obtain ⟨q,rfl⟩ : ∃ q, p = q+2 := ⟨p-2,by omega⟩
  change y ∈ (cycleGraph _).neighborSet x ↔ _
  rw [cycleGraph_neighborSet]
  simp [or_comm]

private theorem move_coords (v : Fin m × Fin n) (d : Dir) :
    move m n v.1.val v.2.val d =
      (((neighbor v d).1.val : ℤ), ((neighbor v d).2.val : ℤ)) := by
  have hnex {p : ℕ} [NeZero p] (i : Fin p) :
      next p i.val = ((i+1).val : ℤ) := by
    rw [Fin.val_add, Fin.val_one', Nat.add_mod_mod]
    by_cases h : i.val + 1 = p
    · rw [h, Nat.mod_self]; simp only [next, ite_eq_left (by omega : (i.val:ℤ)+1 = p)]; rfl
    · have hlt : i.val + 1 < p := by omega
      rw [Nat.mod_eq_of_lt hlt]; simp [next, show (i.val:ℤ)+1 ≠ p by omega]
  have hprev {p : ℕ} [NeZero p] (i : Fin p) :
      prev p i.val = ((i-1).val : ℤ) := by
    by_cases h : i = 0
    · subst i
      obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne p)
      cases k <;> simp [prev, Fin.val_neg]
    · have hi : i.val ≠ 0 := fun hh => h (Fin.ext hh)
      simp [prev, hi, Fin.val_sub_one_of_ne_zero h, Int.ofNat_sub (by omega : 1 ≤ i.val)]
  cases d <;> simp [move, neighbor, hnex, hprev]

def rankAt (r : ℤ → ℤ → ℤ → ℤ → ℤ) (v : Fin m × Fin n) : Fin (m*n) :=
  (r m n v.1.val v.2.val : ℤ)

private theorem castStep {p : ℕ} [NeZero p] {a b : ℤ} (h : step p a b) :
    (b : Fin p) = (a : Fin p) + 1 := by
  rcases h with h | h
  · rw [← h]; simp
  · have h' := congrArg (fun z : ℤ => (z : Fin p)) h
    simpa using h'.symm

private theorem torus_iff (hm : 3 ≤ m) (hn : 5 ≤ n) (v w : Fin m × Fin n) :
    (cycleGraph m □ cycleGraph n).Adj v w ↔ ∃ d, w = neighbor v d := by
  rw [boxProd_adj, cycle_iff (by omega : 2 ≤ m), cycle_iff (by omega : 2 ≤ n)]
  constructor
  · rintro (⟨(h | h),he⟩ | ⟨(h | h),he⟩)
    · exact ⟨.up,Prod.ext h he.symm⟩
    · exact ⟨.down,Prod.ext h he.symm⟩
    · exact ⟨.right,Prod.ext he.symm h⟩
    · exact ⟨.left,Prod.ext he.symm h⟩
  · rintro ⟨d,rfl⟩
    cases d <;> simp [neighbor]

private theorem neighbors_inj (hm : 3 ≤ m) (hn : 5 ≤ n) (v : Fin m × Fin n) :
    Function.Injective (neighbor v) := by
  have nofix {p : ℕ} [NeZero p] (hp : 3 ≤ p) (i : Fin p) :
      i + 1 ≠ i ∧ i - 1 ≠ i ∧ i + 1 ≠ i - 1 := by
    have ho : (1 : Fin p) ≠ 0 := by
      intro h; have := congrArg Fin.val h
      simp [Nat.mod_eq_of_lt (by omega : 1 < p)] at this
    have ht : (2 : Fin p) ≠ 0 := by
      intro h; have := congrArg Fin.val h
      simp [Nat.mod_eq_of_lt (by omega : 2 < p)] at this
    refine ⟨fun h => ho (add_left_cancel (a := i) (b := 1) (c := 0) (by simpa using h)), ?_, ?_⟩
    · intro h
      exact ho ((sub_eq_self.mp h))
    · intro h
      apply ht
      have hh := congrArg (fun x => x+1) h
      have he : i + (1 + 1) = i + 0 := by simpa [add_assoc] using hh
      simpa only [one_add_one_eq_two] using add_left_cancel he
  have a := nofix hm v.1
  have b := nofix (by omega : 3 ≤ n) v.2
  intro d e h
  cases d <;> cases e <;> simp_all [neighbor,eq_comm]

/-- The four local rank changes encoded by an integer certificate. -/
theorem certifiedRanks (v : Fin m × Fin n) (hc : certified m n v.1.val v.2.val) :
    ∃ f : Dir → Dir, Function.Bijective f ∧
      rankAt blueRank (neighbor v (f .up)) = rankAt blueRank v + 1 ∧
      rankAt blueRank (neighbor v (f .down)) + 1 = rankAt blueRank v ∧
      rankAt redRank (neighbor v (f .right)) = rankAt redRank v + 1 ∧
      rankAt redRank (neighbor v (f .left)) + 1 = rankAt redRank v := by
  obtain ⟨f,hf,hu,hd,hr,hl⟩ := hc
  refine ⟨f,hf,?_,?_,?_,?_⟩
  all_goals simp only [move_coords, Function.uncurry_apply_pair] at hu hd hr hl
  all_goals first
    | exact castStep (by simpa using hu)
    | exact (castStep (by simpa using hd)).symm
    | exact castStep (by simpa using hr)
    | exact (castStep (by simpa using hl)).symm

/-- A rank whose successor is always represented on an equally large finite set
is a bijection: its image contains the whole cyclic orbit of any one value. -/
theorem rank_bijective {V : Type*} [Fintype V] [Nonempty V] {p : ℕ} [NeZero p]
    (r : V → Fin p) (hc : Fintype.card V = p) (hs : ∀ v, ∃ w, r w = r v + 1) :
    Function.Bijective r := by
  apply (Fintype.bijective_iff_surjective_and_card r).2
  refine ⟨?_,by simpa using hc⟩
  let v₀ : V := Classical.choice inferInstance
  have reach : ∀ k : ℕ, ∃ w, r w = r v₀ + (k : Fin p) := by
    intro k
    induction k with
    | zero => exact ⟨v₀,by simp⟩
    | succ k ih =>
      obtain ⟨v,hv⟩ := ih
      obtain ⟨w,hw⟩ := hs v
      exact ⟨w,by simp [hw,hv,add_assoc]⟩
  intro z
  simpa using reach (z - r v₀).val

/-- A graph determined by consecutive cyclic ranks. -/
def rankGraph (r : ℤ → ℤ → ℤ → ℤ → ℤ) : SimpleGraph (Fin m × Fin n) :=
  (cycleGraph (m*n)).comap (rankAt r)

/-- For a bijective rank, consecutive ranks define a Hamilton tour of the product vertices. -/
noncomputable def rankOrient (r : ℤ → ℤ → ℤ → ℤ → ℤ)
    (hr : Function.Bijective (rankAt (m := m) (n := n) r)) :
    cycleGraph (m*n) ≃g rankGraph (m := m) (n := n) r :=
  (SimpleGraph.Iso.comap (Equiv.ofBijective (rankAt r) hr) (cycleGraph (m*n))).symm


private theorem adjacent_rank_iff {V : Type*} {p : ℕ} [NeZero p] (hp : 3 ≤ p)
    (r : V → Fin p) (hinj : Function.Injective r) (v vp vm w : V)
    (hplus : r vp = r v + 1) (hminus : r vm + 1 = r v) :
    (cycleGraph p).Adj (r v) (r w) ↔ w = vp ∨ w = vm := by
  rw [cycle_iff (by omega) _ _, ← hplus, ← eq_sub_iff_add_eq.mpr hminus]
  simp [hinj.eq_iff]

/-- Local forward and backward steps give two disjoint Hamiltonian cyclic
rankings whose graph union is the full torus. -/
theorem ranked_partition (hm : 3 ≤ m) (hn : 5 ≤ n)
    (hc : ∀ v : Fin m × Fin n, certified m n v.1.val v.2.val) :
    Function.Bijective (rankAt (m := m) (n := n) blueRank) ∧
    Function.Bijective (rankAt (m := m) (n := n) redRank) ∧
    Disjoint (rankGraph (m := m) (n := n) blueRank) (rankGraph redRank) ∧
    rankGraph blueRank ⊔ rankGraph redRank = cycleGraph m □ cycleGraph n := by
  have hp : 3 ≤ m * n := hm.trans (Nat.le_mul_of_pos_right m (by omega))
  have cert := fun v => certifiedRanks v (hc v)
  have blue : Function.Bijective (rankAt (m := m) (n := n) blueRank) := by
    apply rank_bijective _ (by simp)
    intro v
    obtain ⟨f,_,h,_⟩ := cert v
    exact ⟨_,h⟩
  have red : Function.Bijective (rankAt (m := m) (n := n) redRank) := by
    apply rank_bijective _ (by simp)
    intro v
    obtain ⟨f,_,_,_,h,_⟩ := cert v
    exact ⟨_,h⟩
  refine ⟨blue,red,?_,?_⟩
  · apply SimpleGraph.disjoint_left.mpr
    intro v w hb hr
    obtain ⟨f,hf,hu,hd,hri,hle⟩ := cert v
    have bb := (adjacent_rank_iff hp _ blue.1 _ _ _ w hu hd).mp hb
    have rr := (adjacent_rank_iff hp _ red.1 _ _ _ w hri hle).mp hr
    have hi := (neighbors_inj hm hn v).comp hf.1
    rcases bb with hb | hb <;> rcases rr with hr | hr <;>
      have hh := hi (hb.symm.trans hr) <;> cases hh
  · ext v w
    obtain ⟨f,hf,hu,hd,hri,hle⟩ := cert v
    change ( (cycleGraph _).Adj (rankAt blueRank v) (rankAt blueRank w) ∨
             (cycleGraph _).Adj (rankAt redRank v) (rankAt redRank w)) ↔ _
    rw [adjacent_rank_iff hp _ blue.1 _ _ _ w hu hd,
      adjacent_rank_iff hp _ red.1 _ _ _ w hri hle, torus_iff hm hn]
    constructor
    · rintro ((h | h) | (h | h)) <;> exact ⟨_,h⟩
    · rintro ⟨d,hd⟩
      obtain ⟨i,rfl⟩ := hf.2 d
      cases i <;> simp [hd]

theorem rankCycle {r : ℤ → ℤ → ℤ → ℤ → ℤ} (hp : 3 ≤ m*n)
    (hr : Function.Bijective (rankAt (m := m) (n := n) r)) :
    IsHamiltonCycleGraph (rankGraph (m := m) (n := n) r) := by
  constructor
  · simpa using hp
  · rw [show Fintype.card (Fin m × Fin n) = m*n by simp]
    exact (show Nonempty (cycleGraph (m*n) ≃g rankGraph (m := m) (n := n) r) from
      ⟨rankOrient r hr⟩)

end Bermond.BaseWiring
