-- Copyright (C) Dave Goel 2026--now.
-- SPDX-License-Identifier: Apache-2.0
module

public import Bermond.Proofs.Sec2Degree
public import Bermond.Proofs.Sec2Intervals
public import Bermond.Proofs.Sec2KernelLabels

@[expose] public section

namespace Bermond

/-- Integrate every matched-endpoint jump around the original cycle. -/
noncomputable def signedChordIntegral {N : ℕ} [NeZero N] (σ : Fin N → Bool)
    (M : Finset (Sym2 (Fin N))) (hM : IsMatching M) : ChordIntegral σ M where
  val := prefixBit
  start := prefixBit_zero
  free t i hi := by
    classical
    rw [prefixBit_add_one hM]
    simp [jumpBit, fun (e : {e // e ∈ M}) => hi e.val e.property]
  incident t i e hi := by
    classical
    rw [prefixBit_add_one hM]
    congr 1
    unfold jumpBit
    rw [Finset.sum_eq_single e]
    · simp [hi]
    · intro f _ hfe
      have hne : f.val ≠ e.val := fun h => hfe (Subtype.ext h)
      have hnot : i ∉ f.val := hM.2 e.val e.property f.val f.property hne.symm i hi
      simp [hnot]
    · simp
  row t a b he hab := signedCrossingMatrix_mulVec_eq_prefixBit σ hM t hab he

/-- A signed switch preserves degree two. Component bits are in bijection with
one initial bit and one vector in the kernel of the signed crossing matrix. -/
theorem lem_2_2_signed_circuit_nullity_proved {N : ℕ} [NeZero N]
    (σ : Fin N → Bool) (M : Finset (Sym2 (Fin N))) (hM : IsMatching M) :
    (∀ v : HalfEdge N, ((switchedGraph σ M).neighborSet v).ncard = 2) ∧
    Nat.card (switchedGraph σ M).ConnectedComponent =
      1 + f2Nullity (signedCrossingMatrix σ M) :=
  ⟨switchedDegree σ M hM, count_from_integral (signedChordIntegral σ M hM) hM⟩

end Bermond
