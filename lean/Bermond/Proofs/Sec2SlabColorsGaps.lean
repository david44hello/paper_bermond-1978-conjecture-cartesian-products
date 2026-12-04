-- Copyright (C) Dave Goel 2026--now.
-- SPDX-License-Identifier: Apache-2.0
module

public import Bermond.Proofs.Sec2SlabColorsDegree

/-! # Gap covering from the single-edge quota or frozen cyclic alternation -/

@[expose] public section

namespace Bermond
namespace SlabColors

open SimpleGraph Fin.NatCast

variable {V : Type*} [Fintype V] {C : SimpleGraph V}

theorem cycle_preconnected (hc : IsHamiltonCycleGraph C) : C.Preconnected := by
  obtain ⟨_,⟨e⟩⟩ := hc
  exact e.preconnected_iff.mp preconnected_cycleGraph

theorem gapCover_singleton [DecidableEq V] (hc : IsHamiltonCycleGraph C) {S O : Finset (Sym2 V)}
    (hs : S.card = 1) (sub : ∀ e ∈ S, e ∈ C.edgeSet)
    (pin : (graphOfEdges O).support.Nonempty) : GapCover C (graphOfEdges S) (graphOfEdges O) := by
  obtain ⟨⟨a,b⟩,rfl⟩ := Finset.card_eq_one.mp hs
  have ha : C.Adj a b := sub _ (Finset.mem_singleton_self _)
  have cycs : C.IsCycles := fun {x} _ => cycle_neighbor_count hc x
  have nb : ¬ C.IsBridge s(a,b) := fun h =>
    (isBridge_iff.mp h) (cycs.reachable_deleteEdges ha)
  intro P hpin step v
  obtain ⟨x,hx⟩ := pin
  obtain ⟨p⟩ := ((cycle_preconnected hc) x v).reachable_deleteEdges_of_not_isBridge nb
  have aux {y z} (w : (C.deleteEdges {s(a,b)}).Walk y z) : P y → P z := by
    induction w with
    | nil => exact id
    | cons hadj _ ih =>
      obtain ⟨h,hne⟩ := deleteEdges_adj.mp hadj
      apply (ih ∘ ·)
      exact step _ _ h (fun he => hne (by simpa using he.2))
  exact aux p (hpin x hx)

private theorem pinned_interval (P : ℕ → Prop) {l u : ℕ}
    (step : ∀ k, l ≤ k → k < u → (P k ↔ P (k+1))) :
    ∀ a, l ≤ a → a ≤ u → ∀ b, l ≤ b → b ≤ u → P a → P b := by
  have hl : ∀ k, l ≤ k → k ≤ u → (P l ↔ P k) := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => exact fun _ => Iff.rfl
    | succ k hk ih => exact fun h => (ih (by omega)).trans (step k hk (by omega))
  exact fun a ha hau b hb hbu => ((hl a ha hau).symm.trans (hl b hb hbu)).mp

private theorem step_adj {n : ℕ} [NeZero n] (hn : 3 ≤ n) (i : Fin n) :
    (cycleGraph n).Adj i (i+1) := by
  obtain ⟨k,rfl⟩ : ∃ k, n = k+3 := ⟨n-3,by omega⟩
  exact cycleGraph_adj.mpr (Or.inr (by simp))

private theorem step_injective {n : ℕ} [NeZero n] (hn : 3 ≤ n)
    {C : SimpleGraph (Fin n)} (e : cycleGraph n ≃g C) :
    Function.Injective (fun i : Fin n => s(e i,e (i+1))) := by
  intro i j h
  rcases Sym2.eq_iff.mp h with ⟨h,_⟩ | ⟨h,k⟩
  · exact e.injective h
  · have h₁ := e.injective h
    have h₂ := e.injective k
    have h₃ : (1+1 : Fin n) = 0 := by
      apply add_left_cancel (a := j)
      calc
        j + (1 + 1) = (j+1)+1 := (add_assoc ..).symm
        _ = j := by rw [← h₁,h₂]
        _ = j + 0 := (add_zero j).symm
    have hval := congrArg Fin.val h₃
    simp only [Fin.val_add,Fin.val_one',Nat.mod_eq_of_lt (show 1 < n by omega),
      Nat.mod_eq_of_lt (show 1+1 < n by omega), Fin.val_zero] at hval
    omega

theorem alternates_swap {n : ℕ} [NeZero n] {C : SimpleGraph (Fin n)} {S O}
    (h : CyclicallyAlternatesOnCycle C S O) : CyclicallyAlternatesOnCycle C O S := by
  obtain ⟨e,i,j,a,b,hij,hab,hor,hs,ho⟩ := h
  exact ⟨e,a,b,i,j,hab,hij,hor.symm,ho,hs⟩

theorem gapCover_alternates {n : ℕ} [NeZero n] (hn : 3 ≤ n) {C : SimpleGraph (Fin n)} {S O}
    (h : CyclicallyAlternatesOnCycle C S O) : GapCover C (graphOfEdges S) (graphOfEdges O) := by
  obtain ⟨e,i,j,a,b,hij,hab,order,rfl,rfl⟩ := h
  intro P pin step v
  let Q := fun k : ℕ => P (e (k : Fin n))
  have pin_a : P (e a) := pin _ ⟨e (a+1), (e.map_rel_iff.mpr (step_adj hn a)).ne, by simp⟩
  have pin_b : P (e b) := pin _ ⟨e (b+1), (e.map_rel_iff.mpr (step_adj hn b)).ne, by simp⟩
  have cross (k : ℕ) (hki : k % n ≠ i.val) (hkj : k % n ≠ j.val) : Q k ↔ Q (k+1) := by
    let z : Fin n := k
    have hc := e.map_rel_iff.mpr (step_adj hn z)
    have hs : ¬ (graphOfEdges {s(e i,e (i+1)),s(e j,e (j+1))}).Adj (e z) (e (z+1)) := by
      rintro ⟨_,hmem⟩
      simp only [Finset.mem_insert,Finset.mem_singleton] at hmem
      rcases hmem with h | h
      · exact hki (congrArg Fin.val (step_injective hn e h))
      · exact hkj (congrArg Fin.val (step_injective hn e h))
    have eq : ((k+1 : ℕ) : Fin n) = z+1 := by simp [z]
    simp only [Q,eq]
    exact ⟨step _ _ hc hs,step _ _ hc.symm (fun ha => hs ha.symm)⟩
  have middle := pinned_interval Q (l := i.val+1) (u := j.val) (by
    intro k hl hu
    exact cross k (by rw [Nat.mod_eq_of_lt (by omega)]; omega)
      (by rw [Nat.mod_eq_of_lt (by omega)]; omega))
  have outer := pinned_interval Q (l := j.val+1) (u := i.val+n) (by
    intro k hl hu
    by_cases hk : k < n
    · exact cross k (by rw [Nat.mod_eq_of_lt hk]; omega) (by rw [Nat.mod_eq_of_lt hk]; omega)
    · have hr : k%n = k-n := by
        rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)]
      exact cross k (by omega) (by omega))
  have base (z : Fin n) : Q z.val ↔ P (e z) := by simp [Q]
  have wrap (z : Fin n) : Q (z.val+n) ↔ P (e z) := by simp [Q]
  have allmid : ∀ k, i.val < k → k ≤ j.val → Q k := by
    intro k hl hu
    rcases order with ⟨_,_,_⟩ | ⟨_,_,_⟩
    · exact middle a.val (by omega) (by omega) k hl hu ((base a).mpr pin_a)
    · exact middle b.val (by omega) (by omega) k hl hu ((base b).mpr pin_b)
  have allout : ∀ k, j.val < k → k ≤ i.val+n → Q k := by
    intro k hl hu
    rcases order with ⟨_,_,_⟩ | ⟨_,_,_⟩
    · exact outer b.val (by omega) (by omega) k hl hu ((base b).mpr pin_b)
    · exact outer (a.val+n) (by omega) (by omega) k hl hu ((wrap a).mpr pin_a)
  obtain ⟨z,rfl⟩ := e.surjective v
  by_cases hi : z.val ≤ i.val
  · exact (wrap z).mp (allout (z.val+n) (by omega) (by omega))
  by_cases hj : z.val ≤ j.val
  · exact (base z).mp (allmid _ (by omega) hj)
  · exact (base z).mp (allout z.val (by omega) (by omega))

end SlabColors
end Bermond

