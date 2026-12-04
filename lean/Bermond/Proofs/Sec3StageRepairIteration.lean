-- Copyright (C) Dave Goel 2026--now.
-- SPDX-License-Identifier: Apache-2.0
module

public import Bermond.Proofs.Sec3StageRepairEven
public import Bermond.Proofs.Sec3StageRepairAugment
public import Bermond.Proofs.Sec3StageRepairRaw

/-! # Deterministic Stage 1 rank repair -/

@[expose] public section

namespace Bermond
namespace StageRepair

/-- Iterate six-edit augmentations from the extracted even seed. The entire
trajectory stays within three edits per initially missing slot of its start. -/
theorem finish_by_pairs {N : ℕ} {q : ℕ} (start : Edges N) (P : Edges N → Prop)
    (eqpar : Even (q-start.card)) (leq : start.card ≤ q) (hP : P start)
    (step : ∀ U, P U → U.card < q → symmDiffCard start U ≤ 3*(U.card-start.card) →
      ∃ T, P T ∧ T.card = U.card+2 ∧ symmDiffCard U T ≤ 6) :
    ∃ M, P M ∧ M.card = q ∧ symmDiffCard start M ≤ 3*(q-start.card) := by
  obtain ⟨k,hk⟩ := eqpar
  have build : ∀ t ≤ k, ∃ U, P U ∧ U.card = start.card+2*t ∧ symmDiffCard start U ≤ 6*t := by
    intro t
    induction t with
    | zero => exact fun _ => ⟨start,hP,by omega,by simp [symmDiffCard]⟩
    | succ t ih =>
      intro ht
      obtain ⟨U,hU,hc,hnear⟩ := ih (by omega)
      obtain ⟨T,hT,hTc,hd⟩ := step U hU (by omega) (by omega)
      exact ⟨T,hT,by omega,(edit_triangle start U T).trans (by omega)⟩
  obtain ⟨U,hU,hc,hd⟩ := build k le_rfl
  exact ⟨U,hU,by omega,by omega⟩

end StageRepair
end Bermond

