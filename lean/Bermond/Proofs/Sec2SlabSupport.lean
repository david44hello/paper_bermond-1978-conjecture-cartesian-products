-- Copyright (C) Dave Goel 2026--now.
-- SPDX-License-Identifier: Apache-2.0
module

public import Bermond.Proofs.Sec2Nullity
public import Mathlib.LinearAlgebra.Matrix.Nondegenerate

@[expose] public section

namespace Bermond

/-- An invertible signed-crossing matrix leaves just one circuit. -/
theorem switched_preconnected_of_det_one {N : ℕ} [NeZero N]
    (σ : Fin N → Bool) (M : Finset (Sym2 (Fin N))) (hm : IsMatching M)
    (hd : (signedCrossingMatrix σ M).det = 1) : (switchedGraph σ M).Preconnected := by
  let A := signedCrossingMatrix σ M
  have hinj : Function.Injective A.mulVec := Matrix.mulVec_injective_of_det_ne_zero (hd ▸ one_ne_zero)
  have hker : A.mulVecLin.ker = ⊥ := LinearMap.ker_eq_bot.mpr hinj
  have hz : f2Nullity A = 0 := by simp [f2Nullity, hker]
  have hc := (lem_2_2_signed_circuit_nullity_proved σ M hm).2
  change Nat.card (switchedGraph σ M).ConnectedComponent = 1 + f2Nullity A at hc
  rw [hz,add_zero] at hc
  have hsub := (Nat.card_eq_one_iff_unique.mp hc).1
  intro x y
  exact SimpleGraph.ConnectedComponent.exact (hsub.elim _ _)

end Bermond
