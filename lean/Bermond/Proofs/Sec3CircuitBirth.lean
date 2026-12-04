-- Copyright (C) Dave Goel 2026--now.
-- SPDX-License-Identifier: Apache-2.0
module

public import Bermond.Proofs.Sec3CircuitBirthSwitch
public import Mathlib.Tactic.Linarith

@[expose] public section

namespace Bermond.Greedy

open Finset SimpleGraph Classical CircuitBirth

variable {N : ℕ} [NeZero N]

/-- The small-component increase of a single insertion is at most two, and is
zero unless its ports are joined by a short path in the old graph. -/
theorem circuitBirth_one_le (σ : Fin N → Bool) (M : Finset (Sym2 (Fin N)))
    (hm : IsMatching M) (e : Sym2 (Fin N)) (he : IsMatching (insert e M)) (L : ℝ) :
    smallComponents (switchedGraph σ (insert e M)) L ≤ smallComponents (switchedGraph σ M) L +
      if e ∈ badPairs (switchedGraph σ M) ⌈L⌉₊ then 2 else 0 := by
  induction e using Sym2.ind with
  | _ u v =>
    have huv : u ≠ v := fun h => he.1 _ (mem_insert_self ..) (Sym2.mk_isDiag_iff.mpr h)
    exact switch_bound (insertion_switch σ M huv) (fun {_} _ => switchedDegree σ M hm _)
      (fun {_} _ => switchedDegree σ _ he _) rfl rfl L

/-- Inserting an eligible edge between different old circuits cannot increase
the number of small circuits at any real cutoff. -/
theorem circuitBirth_merge_le (σ : Fin N → Bool) (M : Finset (Sym2 (Fin N)))
    (u v : Fin N) (hnew : s(u,v) ∉ M) (he : IsMatching (insert s(u,v) M))
    (hsep : ¬ (switchedGraph σ M).Reachable (u,0) (v,0)) (L : ℝ) :
    smallComponents (switchedGraph σ (insert s(u,v) M)) L ≤ smallComponents (switchedGraph σ M) L := by
  have huv : u ≠ v := fun h => he.1 _ (mem_insert_self ..) (Sym2.mk_isDiag_iff.mpr h)
  have port {x : Fin N} (hx : x ∈ s(u,v)) : (switchedGraph σ M).Reachable (x,0) (x,1) := by
    apply Adj.reachable
    refine ⟨fun h => (by decide : (0 : Fin 3) ≠ 1) (congrArg Prod.snd h),
      Or.inr ⟨⟨(by decide : (0:Fin 3) ≠ 2),(by decide : (1:Fin 3) ≠ 2)⟩,
        Or.inl ⟨rfl,(by decide : (0:Fin 3) ≠ 1),?_⟩⟩⟩
    intro f hf
    exact he.2 _ (mem_insert_self ..) _ (mem_insert_of_mem hf) (fun eq => hnew (eq ▸ hf)) x hx
  have hu := port (Sym2.mem_mk_left u v)
  have hv := port (Sym2.mem_mk_right u v)
  apply (insertion_switch σ M huv).separate_le (fun {_} _ => switchedDegree σ _ he _)
  · by_cases h : σ u = σ v
    · simpa [dest,h] using hsep
    · simpa [dest,h] using (show ¬ (switchedGraph σ M).Reachable (u,0) (v,1)
        from fun r => hsep (r.trans hv.symm))
  · by_cases h : σ u = σ v
    · simpa [dest,h] using (show ¬ (switchedGraph σ M).Reachable (u,1) (v,1)
        from fun r => hsep ((hu.trans r).trans hv.symm))
    · simpa [dest,h] using (show ¬ (switchedGraph σ M).Reachable (u,1) (v,0)
        from fun r => hsep (hu.trans r))

/-- Aggregate budget for positive changes across any finite set of allowed
insertions. Natural subtraction discards all decreases before summing. -/
theorem circuitBirth_sum_le (σ : Fin N → Bool) (M E : Finset (Sym2 (Fin N)))
    (hm : IsMatching M) (hE : ∀ e ∈ E, IsMatching (insert e M)) (L : ℝ) (hL : 1 ≤ L) :
    (∑ e ∈ E, ((smallComponents (switchedGraph σ (insert e M)) L -
      smallComponents (switchedGraph σ M) L : ℕ) : ℝ)) ≤ 12 * (N : ℝ) * (L+1) := by
  classical
  let G := switchedGraph σ M
  let B := badPairs G ⌈L⌉₊
  let delta := fun e => smallComponents (switchedGraph σ (insert e M)) L - smallComponents G L
  have bounded : ∑ e ∈ E, delta e ≤ 12*N*⌈L⌉₊ := by
    calc _ ≤ ∑ e ∈ E, if e ∈ B then 2 else 0 := by
           apply sum_le_sum
           intro e he
           have h := circuitBirth_one_le σ M hm e (hE e he) L
           change delta e ≤ _
           exact Nat.sub_le_of_le_add (by simpa [B,G,add_comm] using h)
         _ = (E.filter (· ∈ B)).card*2 := by rw [← sum_filter]; simp
         _ ≤ B.card*2 := Nat.mul_le_mul_right _ (card_le_card fun _ h => (mem_filter.mp h).2)
         _ ≤ (6*N*⌈L⌉₊)*2 := Nat.mul_le_mul_right _ (card_badPairs G (switchedDegree σ M hm) _)
         _ = _ := by ring
  have hcast : (∑ e ∈ E, (delta e : ℝ)) ≤ 12*(N:ℝ)*(⌈L⌉₊ : ℝ) := by exact_mod_cast bounded
  exact hcast.trans (mul_le_mul_of_nonneg_left (Nat.ceil_lt_add_one (by linarith : 0 ≤ L)).le
    (by positivity))

/-- The uniform one-step mean, including the empty eligible set. -/
theorem circuitBirth_mean_le (σ : Fin N → Bool) (M E : Finset (Sym2 (Fin N)))
    (hm : IsMatching M) (hE : ∀ e ∈ E, IsMatching (insert e M)) (L : ℝ) (hL : 1 ≤ L) :
    (∑ e ∈ E, (smallComponents (switchedGraph σ (insert e M)) L : ℝ)) / E.card ≤
      smallComponents (switchedGraph σ M) L + 12*(N:ℝ)*(L+1)/E.card := by
  classical
  by_cases h : E.Nonempty
  · have hpos : (0:ℝ) < E.card := by exact_mod_cast card_pos.mpr h
    let before := smallComponents (switchedGraph σ M) L
    let after e := smallComponents (switchedGraph σ (insert e M)) L
    have total : (∑ e ∈ E, (after e : ℝ)) ≤ E.card * (before : ℝ) + 12*(N:ℝ)*(L+1) := by
      calc _ ≤ ∑ e ∈ E, ((before : ℝ) + ((after e - before : ℕ) : ℝ)) := by
               apply sum_le_sum
               intro e _
               exact_mod_cast (show after e ≤ before + (after e - before) by omega)
           _ = E.card*(before:ℝ) + ∑ e ∈ E, ((after e - before : ℕ):ℝ) := by
               rw [sum_add_distrib]; simp
           _ ≤ _ := add_le_add le_rfl (circuitBirth_sum_le σ M E hm hE L hL)
    have hd := div_le_div_of_nonneg_right total hpos.le
    simpa only [add_div, mul_div_cancel_left₀ _ hpos.ne'] using hd
  · rw [not_nonempty_iff_eq_empty.mp h]
    simp

end Bermond.Greedy
