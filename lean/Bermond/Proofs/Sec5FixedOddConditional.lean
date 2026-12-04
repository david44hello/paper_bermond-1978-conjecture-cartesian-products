-- Copyright (C) Dave Goel 2026--now.
-- SPDX-License-Identifier: Apache-2.0
module

public import Bermond.Proofs.Sec5FixedOddReduction
public import Bermond.Proofs.Sec5FixedOddSchedule
public import Bermond.Proofs.Sec5OrdinaryPartition
public import Bermond.Proofs.Sec2BaseWiring

/-! # The fixed odd cycle theorem from the exact Stage-1 input -/

@[expose] public section

namespace Bermond.FixedOdd

open SimpleGraph

/-- The normalized remaining case of Theorem 1.4, in the range below Stong. -/
theorem remaining_fin_of_stage (stage : Stage1Input) (m : ℕ) (odd : Odd m) (hm : 3 ≤ m) :
    ∃ t, ∀ (n s : ℕ) [NeZero n], t ≤ s → 2*s+1 ≤ n → n ≤ 6*s-4 →
      ∀ (H : SimpleGraph (Fin n)) (D : HamiltonDecomp H s) (hs : 0 < s),
        D.cycles ⟨0,hs⟩ = cycleGraph n → IsHamiltonDecomposable (cycleGraph m □ H) (s+1) := by
  let : NeZero m := ⟨by omega⟩
  obtain ⟨t,run⟩ := construct_schedule stage m odd hm
  refine ⟨max 3 t,?_⟩
  intro n s _ ht lo hi H D hs ref
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hs.ne'
  have hn : 5 ≤ n := by omega
  obtain ⟨W⟩ := lem_2_1_base_wiring_proved m n odd hm hn
  obtain ⟨skip,E,rain,apart,blue,red⟩ := run (by omega) lo (by omega) hn H D ref W
  exact decomposable_of_schedule W D ref skip E rain apart blue red

/-- All finite vertex types and orders, with the exact Stage-1 statement as the
only temporary argument. Stong remains the published input of Theorem 1.4. -/
theorem fixed_odd_of_stage (stage : Stage1Input) (stong : Stong1991Hypothesis) :
    ∀ m : ℕ, Odd m → 3 ≤ m →
      ∃ s₃ : ℕ, ∀ (s : ℕ) {W : Type} [Fintype W] (H : SimpleGraph W),
        s₃ ≤ s → 2*s+1 ≤ Fintype.card W → IsHamiltonDecomposable H s →
        IsHamiltonDecomposable (cycleGraph m □ H) (s+1) := by
  intro m odd hm
  apply reduce_fixed_m stong m hm
  obtain ⟨t,run⟩ := remaining_fin_of_stage stage m odd hm
  exact ⟨t,fun n k _ ht lo hi H D ref => run n (k+1) ht lo hi H D (by omega) ref⟩

end Bermond.FixedOdd
