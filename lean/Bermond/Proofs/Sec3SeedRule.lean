-- Copyright (C) Dave Goel 2026--now.
-- SPDX-License-Identifier: Apache-2.0
module

public import Bermond.Proofs.Sec3SeedDet

@[expose] public section

namespace Bermond
namespace SeedDet

abbrev Features := Bit × Bit × Bit

/-- A test on a proposed pair of chords. Once the first chord's three bits and
the second chord are fixed, toggling interlacement toggles the test result. -/
structure Rule (N : ℕ) where
  features : Chord N → Features
  eval : Features → Chord N → Bit → Bit
  toggle : ∀ t g, eval t g 1 = eval t g 0 + 1

variable {N : ℕ}

noncomputable def code : Features ≃ Fin 8 :=
  Fintype.equivOfCardEq (by simp [Features, Bit, ZMod.card])

noncomputable def Rule.score (R : Rule N) (e g : Chord N) :=
  R.eval (R.features e) g (cross e g)

private theorem zero_of_ne_one {v : Bit} (hv : v ≠ 1) : v = 0 := by
  exact (by decide : ∀ x : ZMod 2, x ≠ 1 → x = 0) v hv

theorem Rule.common_failure (R : Rule N) {e f g : Chord N}
    (hcode : code (R.features e) = code (R.features f))
    (he : R.score e g ≠ 1) (hf : R.score f g ≠ 1) : pairInterlace e g ↔ pairInterlace f g := by
  classical
  have eqv := code.injective hcode
  have h₁ := zero_of_ne_one he
  have h₂ := zero_of_ne_one hf
  unfold score at h₁ h₂
  rw [eqv] at h₁
  by_cases a : pairInterlace e g <;> by_cases b : pairInterlace f g <;> simp_all [cross, R.toggle]

noncomputable def initial (σ : Fin N → Bool) : Rule N where
  features e := (diag σ e,0,0)
  eval t g z := (two t.1 (diag σ g) z).det
  toggle t g := two_toggle t.1 (diag σ g)

theorem initial_score (σ : Fin N → Bool) {e g : Chord N} (h : e ≠ g) :
    (signedCrossingMatrix σ {e,g}).det = (initial σ).score e g := det_two σ h

/-- Profile after locking two chords: raw diagonal, and the crossing with each lock chord. -/
noncomputable def locked (σ : Fin N → Bool) (a b : Chord N) (hab : a ≠ b)
    (hdet : (signedCrossingMatrix σ {a,b}).det = 1) : Rule N where
  features e := (diag σ e, cross a e, cross b e)
  eval t g z := (four (diag σ a) (diag σ b) t.1 (diag σ g) (cross a b)
    t.2.1 (cross a g) t.2.2 (cross b g) z).det
  toggle t g := by rw [four_toggle, ← det_two σ hab, hdet]

theorem locked_score (σ : Fin N → Bool) {a b e g : Chord N} (hab : a ≠ b)
    (hdet : (signedCrossingMatrix σ {a,b}).det = 1)
    (hae : a ≠ e) (hag : a ≠ g) (hbe : b ≠ e) (hbg : b ≠ g) (heg : e ≠ g) :
    (signedCrossingMatrix σ {a,b,e,g}).det = (locked σ a b hab hdet).score e g :=
  det_four σ hab hae hag hbe hbg heg

end SeedDet
end Bermond
