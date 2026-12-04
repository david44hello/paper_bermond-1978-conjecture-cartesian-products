-- Copyright (C) Dave Goel 2026--now.
-- SPDX-License-Identifier: Apache-2.0
module

public import Bermond.Defs.SignedSwitch

/-!
# Incoming arc bits for a cyclic chord matching

A chord with ordered endpoints `a < b` contributes its bit to the incoming
arcs at precisely the ports in `(a, b]`.
-/

@[expose] public section

namespace Bermond

variable {N : ℕ} {M : Finset (Sym2 (Fin N))}

/-- Weight of a chord on the arc immediately preceding port `i`. -/
def incomingIndicator (f : Sym2 (Fin N)) (i : Fin N) : ZMod 2 :=
  Sym2.lift ⟨fun (a b : Fin N) => if min a b < i ∧ i ≤ max a b then (1 : ZMod 2) else 0,
    fun a b => by simp only [min_comm a b, max_comm a b]⟩ f

theorem incomingIndicator_mk_of_lt {a b : Fin N} (hab : a < b) (i : Fin N) :
    incomingIndicator s(a, b) i = if a < i ∧ i ≤ b then 1 else 0 := by
  simp only [incomingIndicator, Sym2.lift_mk, min_eq_left hab.le, max_eq_right hab.le]

/-- Sum of the chord bits on the incoming arc at `i`, with base arc bit zero. -/
def prefixBit (t : {e // e ∈ M} → ZMod 2) (i : Fin N) : ZMod 2 :=
  ∑ f, incomingIndicator f.val i * t f

/-- Sum of the bits of the chords incident to port `i`. -/
def jumpBit (t : {e // e ∈ M} → ZMod 2) (i : Fin N) : ZMod 2 :=
  ∑ f, if i ∈ f.val then t f else 0

@[simp] theorem prefixBit_zero [NeZero N] (t : {e // e ∈ M} → ZMod 2) :
    prefixBit t 0 = 0 := by
  apply Finset.sum_eq_zero
  intro f _
  have hz (g : Sym2 (Fin N)) : incomingIndicator g 0 = 0 := by
    induction g using Sym2.inductionOn with
    | _ a b => simp [incomingIndicator]
  simp [hz]

private theorem exists_ordered_pair (f : Sym2 (Fin N)) (hf : ¬f.IsDiag) :
    ∃ a b : Fin N, a < b ∧ f = s(a, b) := by
  induction f using Sym2.inductionOn with
  | _ a b =>
    rcases lt_or_gt_of_ne (fun h => hf (Sym2.mk_isDiag_iff.mpr h)) with hab | hba
    · exact ⟨a, b, hab, rfl⟩
    · exact ⟨b, a, hba, Sym2.eq_swap⟩

private theorem incomingIndicator_step [NeZero N] (f : Sym2 (Fin N))
    (hf : ¬f.IsDiag) (i : Fin N) :
    incomingIndicator f (i + 1) =
      incomingIndicator f i + (if i ∈ f then 1 else 0) := by
  obtain ⟨a, b, hab, rfl⟩ := exists_ordered_pair f hf
  have hmod : (i + 1).val = (i.val + 1) % N := by
    change (i.val + 1 % N) % N = _
    simp
  have hnext : (i + 1).val = i.val + 1 ∨
      ((i + 1).val = 0 ∧ i.val + 1 = N) := by
    by_cases h : i.val + 1 < N
    · exact Or.inl (hmod.trans (Nat.mod_eq_of_lt h))
    · have hlast : i.val + 1 = N := by omega
      exact Or.inr ⟨by simp [hmod, hlast], hlast⟩
  simp only [incomingIndicator_mk_of_lt hab, Sym2.mem_iff]
  split_ifs <;> first | decide | omega

/-- Advancing across a port adds exactly its incident jump, including at the wrap. -/
theorem prefixBit_add_one [NeZero N] (hM : IsMatching M)
    (t : {e // e ∈ M} → ZMod 2) (i : Fin N) :
    prefixBit t (i + 1) = prefixBit t i + jumpBit t i := by
  unfold prefixBit jumpBit
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro f _
  rw [incomingIndicator_step f.val (hM.1 _ f.property), add_mul]
  by_cases hi : i ∈ f.val <;> simp [hi]

private theorem ordered_pair_inj {a b c d : Fin N} (hab : a < b) (hcd : c < d)
    (h : s(a, b) = s(c, d)) : a = c ∧ b = d := by
  rcases Sym2.eq_iff.mp h with h | ⟨rfl, rfl⟩
  · exact h
  · exact False.elim ((lt_asymm hab) hcd)

private theorem pairInterlace_ordered {a b c d : Fin N} (hab : a < b) (hcd : c < d) :
    pairInterlace s(a, b) s(c, d) ↔
      (a < c ∧ c < b ∧ b < d) ∨ (c < a ∧ a < d ∧ d < b) := by
  constructor
  · rintro ⟨x, y, z, w, hxy, hzw, h₁, h₂, h⟩
    obtain ⟨rfl, rfl⟩ := ordered_pair_inj hab h₁ hxy
    obtain ⟨rfl, rfl⟩ := ordered_pair_inj hcd h₂ hzw
    exact h
  · exact fun h => ⟨a, b, c, d, rfl, rfl, hab, hcd, h⟩

open Classical in
private theorem crossingBit_eq_indicators {a b : Fin N} (hab : a < b)
    (f : Sym2 (Fin N)) (hf : ¬f.IsDiag) (ha : a ∉ f) (hb : b ∉ f) :
    (if pairInterlace s(a, b) f then (1 : ZMod 2) else 0) =
      incomingIndicator f a + incomingIndicator f b := by
  classical
  obtain ⟨c, d, hcd, rfl⟩ := exists_ordered_pair f hf
  simp only [Sym2.mem_iff, not_or] at ha hb
  simp only [pairInterlace_ordered hab hcd, incomingIndicator_mk_of_lt hcd]
  split_ifs <;> first | decide | omega

private theorem samePortSign_ordered (σ : Fin N → Bool) {a b : Fin N} (hab : a < b) :
    samePortSign σ s(a, b) ↔ σ a = σ b := by
  constructor
  · rintro ⟨x, y, h, _, hσ⟩
    rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hσ
    · exact hσ.symm
  · exact fun h => ⟨a, b, rfl, hab.ne, h⟩

/-- Row evaluation in terms of the two incoming bits and the opposite-sign correction. -/
theorem signedCrossingMatrix_mulVec_eq_prefixBit (σ : Fin N → Bool)
    (hM : IsMatching M) (t : {e // e ∈ M} → ZMod 2)
    {a b : Fin N} (hab : a < b) (he : s(a, b) ∈ M) :
    (signedCrossingMatrix σ M).mulVec t ⟨s(a, b), he⟩ =
      prefixBit t a + prefixBit t b +
        (if σ a = σ b then 0 else t ⟨s(a, b), he⟩) := by
  classical
  let e : {e // e ∈ M} := ⟨s(a, b), he⟩
  let correction : ZMod 2 := if σ a = σ b then 0 else t e
  change (∑ f, signedCrossingMatrix σ M e f * t f) = prefixBit t a + prefixBit t b + correction
  calc
    _ = ∑ f, (incomingIndicator f.val a * t f + incomingIndicator f.val b * t f +
        (if e = f then correction else 0)) := by
      apply Finset.sum_congr rfl
      intro f _
      by_cases hef : e = f
      · subst f
        by_cases hs : σ a = σ b <;>
          simp [signedCrossingMatrix, e, correction, samePortSign_ordered σ hab,
            hs, incomingIndicator_mk_of_lt hab, hab, ZModModule.add_self]
      · have hne : s(a, b) ≠ f.val := fun h => hef (Subtype.ext h)
        have hsep := hM.2 _ he _ f.property hne
        have hoff := crossingBit_eq_indicators hab f.val (hM.1 _ f.property)
          (hsep a (Sym2.mem_iff.mpr (Or.inl rfl))) (hsep b (Sym2.mem_iff.mpr (Or.inr rfl)))
        simp only [signedCrossingMatrix, ite_eq_right hef, add_zero]
        rw [show e.val = s(a, b) from rfl, hoff, add_mul]
    _ = _ := by simp [Finset.sum_add_distrib, prefixBit]

end Bermond
