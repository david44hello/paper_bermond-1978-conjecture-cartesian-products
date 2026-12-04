-- Copyright (C) Dave Goel 2026--now.
-- SPDX-License-Identifier: Apache-2.0
module

public import Bermond.Defs.SignedSwitch
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Ring

@[expose] public section

namespace Bermond
namespace SeedDet

set_option maxHeartbeats 1000000

variable {N : ℕ}
abbrev Chord (N : ℕ) := Sym2 (Fin N)
abbrev Bit := ZMod 2

noncomputable def diag (σ : Fin N → Bool) (e : Chord N) : Bit := by
  classical exact if samePortSign σ e then 1 else 0

noncomputable def cross (e f : Chord N) : Bit := by
  classical exact if pairInterlace e f then 1 else 0

theorem cross_comm (e f : Chord N) : cross e f = cross f e := by
  classical
  have sym {a b : Chord N} : pairInterlace a b → pairInterlace b a := by
    rintro ⟨u,v,w,x,ha,hb,hu,hw,h⟩
    exact ⟨w,x,u,v,hb,ha,hw,hu,h.symm⟩
  simp only [cross, show pairInterlace e f ↔ pairInterlace f e from ⟨sym,sym⟩]

/-- Rank a set of distinct chords by any enumeration, including the literal orders
used in the two- and four-edge determinants below. -/
private theorem det_enum {k : ℕ} (σ : Fin N → Bool) (v : Fin k → Chord N)
    (hv : Function.Injective v) :
    (signedCrossingMatrix σ (Finset.univ.image v)).det =
    Matrix.det (fun i j : Fin k => if i=j then diag σ (v i) else cross (v i) (v j)) := by
  classical
  let toSite (i : Fin k) : {e // e ∈ Finset.univ.image v} := ⟨v i, by simp⟩
  let eqv := Equiv.ofBijective toSite (show Function.Bijective toSite from
    ⟨fun _ _ h => hv (congrArg Subtype.val h), by
      rintro ⟨e, he⟩
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp he
      exact ⟨i,rfl⟩⟩)
  rw [← Matrix.det_submatrix_equiv_self eqv]
  apply congrArg Matrix.det
  ext i j
  change (if toSite i = toSite j then diag σ (v i) else cross (v i) (v j)) = _
  simp [toSite, hv.eq_iff]

def two (a b u : Bit) : Matrix (Fin 2) (Fin 2) Bit := !![a,u;u,b]

def four (a b c d u v w x y z : Bit) : Matrix (Fin 4) (Fin 4) Bit :=
  !![a,u,v,w; u,b,x,y; v,x,c,z; w,y,z,d]

theorem det_two (σ : Fin N → Bool) {e g : Chord N} (h : e ≠ g) :
    (signedCrossingMatrix σ {e,g}).det = (two (diag σ e) (diag σ g) (cross e g)).det := by
  classical
  let v : Fin 2 → Chord N := ![e,g]
  have inj : Function.Injective v := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [v]
  have hs : Finset.univ.image v = {e,g} := by ext z; simp [Fin.exists_fin_two, v, eq_comm]
  rw [← hs, det_enum σ v inj]
  apply congrArg Matrix.det
  ext i j
  fin_cases i <;> fin_cases j <;> simp [v,two,cross_comm g e]

theorem det_four (σ : Fin N → Bool) {a b e g : Chord N}
    (hab : a ≠ b) (hae : a ≠ e) (hag : a ≠ g) (hbe : b ≠ e) (hbg : b ≠ g) (heg : e ≠ g) :
    (signedCrossingMatrix σ {a,b,e,g}).det =
    (four (diag σ a) (diag σ b) (diag σ e) (diag σ g) (cross a b)
      (cross a e) (cross a g) (cross b e) (cross b g) (cross e g)).det := by
  classical
  let v : Fin 4 → Chord N := ![a,b,e,g]
  have inj : Function.Injective v := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [v]
  have hs : Finset.univ.image v = {a,b,e,g} := by
    ext z
    simp [Fin.exists_fin_succ, v, eq_comm]
  rw [← hs, det_enum σ v inj]
  apply congrArg Matrix.det
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [four,v,cross_comm b a,cross_comm e a,cross_comm g a,cross_comm e b,cross_comm g b,
      cross_comm g e]

/-- Changing just the last crossing bit toggles the determinant precisely when
the first two edges are invertible. This is the binary two-edge Schur update. -/
theorem four_toggle (a b c d u v w x y : Bit) :
    (four a b c d u v w x y 1).det =
      (four a b c d u v w x y 0).det + (two a b u).det := by
  rw [Matrix.det_succ_row_zero, Matrix.det_succ_row_zero (four _ _ _ _ _ _ _ _ _ 0)]
  simp only [Fin.sum_univ_four, Matrix.det_fin_three, Matrix.det_fin_two, Matrix.submatrix_apply]
  dsimp [four, two, Fin.succAbove]
  simp [Matrix.cons_val, sub_eq_add_neg, ZMod.neg_eq_self_mod_two]
  ring_nf
  simp [show (2 : Bit) = 0 by decide]

theorem two_toggle (a b : Bit) :
    (two a b 1).det = (two a b 0).det + 1 := by
  rw [Matrix.det_fin_two, Matrix.det_fin_two]
  simp [two, sub_eq_add_neg, ZMod.neg_eq_self_mod_two]

end SeedDet
end Bermond
