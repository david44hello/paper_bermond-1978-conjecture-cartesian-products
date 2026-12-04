-- Copyright (C) Dave Goel 2026--now.
-- SPDX-License-Identifier: Apache-2.0
module

public import Bermond.Proofs.Sec2CircuitLabels
public import Mathlib.FieldTheory.Finiteness
public import Mathlib.Algebra.Field.ZMod

@[expose] public section

namespace Bermond

open scoped CharTwo

variable {N : ℕ} [NeZero N] {σ : Fin N → Bool} {M : Finset (Sym2 (Fin N))}

abbrev ChordVec (M : Finset (Sym2 (Fin N))) := {e // e ∈ M} → ZMod 2

/-- A normalized cyclic integral of the chord jumps, with its endpoint equation. -/
structure ChordIntegral (σ : Fin N → Bool) (M : Finset (Sym2 (Fin N))) where
  val : ChordVec M → Fin N → ZMod 2
  start : ∀ t, val t 0 = 0
  free : ∀ t i, (∀ e ∈ M, i ∉ e) → val t (i+1) = val t i
  incident : ∀ t i (e : {e // e ∈ M}), i ∈ e.val → val t (i+1) = val t i + t e
  row : ∀ t (a b : Fin N) (he : s(a,b) ∈ M), a < b →
    (signedCrossingMatrix σ M).mulVec t ⟨s(a,b),he⟩ =
      val t a + val t b + (if σ a = σ b then 0 else t ⟨s(a,b),he⟩)

/-- The bit change at one end of a chord. Both ends give the same value. -/
noncomputable def readJump (x : Fin N → ZMod 2) (e : {e // e ∈ M}) : ZMod 2 :=
  x e.val.out.1 + x (e.val.out.1 + 1)

theorem readJump_at {x : Fin N → ZMod 2} (hx : RespectsPorts σ M x)
    (e : {e // e ∈ M}) {i : Fin N} (hi : i ∈ e.val) :
    readJump x e = x i + x (i+1) := by
  let a := e.val.out.1
  let b := e.val.out.2
  have he : s(a,b) = e.val := Sym2.mk_fst_out_snd_out _
  have hi' : i = a ∨ i = b := Sym2.mem_iff.mp (he.symm ▸ hi)
  rcases hi' with rfl | rfl
  · rfl
  change x a + x (a+1) = x b + x (b+1)
  rcases lt_trichotomy a b with hab | hab | hba
  · have h := hx.2 a b (he ▸ e.property) hab
    split at h <;> obtain ⟨h₁,h₂⟩ := h <;> (rw [h₁,h₂]; try ac_rfl)
  · rw [hab]
  · have he' : s(b,a) ∈ M := by rw [Sym2.eq_swap, he]; exact e.property
    have h := hx.2 b a he' hba
    split at h <;> obtain ⟨h₁,h₂⟩ := h <;> (rw [h₁,h₂]; try ac_rfl)

/-- Induct along the incoming arcs, starting at port zero. -/
theorem reconstructArc (I : ChordIntegral σ M) {x : Fin N → ZMod 2}
    (hx : RespectsPorts σ M x) (i : Fin N) :
    x i = x 0 + I.val (readJump x) i := by
  let P (j : Fin N) := x j = x 0 + I.val (readJump x) j
  have hz : P 0 := by simp [P, I.start]
  have hs (j : Fin N) (hj : P j) : P (j + 1) := by
    change x j = x 0 + I.val (readJump x) j at hj
    change x (j+1) = x 0 + I.val (readJump x) (j+1)
    by_cases hm : ∃ e ∈ M, j ∈ e
    · obtain ⟨e,hem,hje⟩ := hm
      rw [I.incident _ _ ⟨e,hem⟩ hje, ← add_assoc, ← hj, readJump_at hx _ hje]
      simp
    · push Not at hm
      rw [hx.1 j hm, I.free _ _ hm, hj]
  have hall (k : ℕ) (hk : k < N) : P ⟨k,hk⟩ := by
    induction k with
    | zero => simpa using hz
    | succ k ih =>
      let j : Fin N := ⟨k, by omega⟩
      have hstep : j + 1 = (⟨k+1,hk⟩ : Fin N) := by
        apply Fin.ext
        simp [Fin.val_add, j, Nat.add_mod_mod, Nat.mod_eq_of_lt hk]
      exact hstep ▸ hs j (ih j.isLt)
  exact hall i.val i.isLt

omit [NeZero N] in
theorem orderedChord (hM : IsMatching M) (e : {e // e ∈ M}) :
    ∃ a b : Fin N, a < b ∧ s(a,b) = e.val := by
  let a := e.val.out.1
  let b := e.val.out.2
  have he : s(a,b) = e.val := Sym2.mk_fst_out_snd_out _
  rcases lt_trichotomy a b with hab | hab | hba
  · exact ⟨_,_,hab,he⟩
  · exact False.elim (hM.1 _ e.property (by rw [← he, hab]; rfl))
  · exact ⟨_,_,hba, (Sym2.eq_swap).trans he⟩

theorem readJump_kernel (I : ChordIntegral σ M) (hM : IsMatching M)
    {x : Fin N → ZMod 2} (hx : RespectsPorts σ M x) :
    readJump x ∈ LinearMap.ker (Matrix.mulVecLin (signedCrossingMatrix σ M)) := by
  apply (LinearMap.mem_ker).mpr
  funext e
  obtain ⟨a,b,hab,he⟩ := orderedChord hM e
  have hm : s(a,b) ∈ M := he ▸ e.property
  have heq : (⟨s(a,b),hm⟩ : {e // e ∈ M}) = e := Subtype.ext he
  change (signedCrossingMatrix σ M).mulVec (readJump x) e = 0
  rw [← heq, I.row _ a b hm hab]
  have vp (i : Fin N) : I.val (readJump x) i = x 0 + x i := by
    rw [reconstructArc I hx i, CharTwo.add_cancel_left]
  rw [vp a, vp b, add_add_add_comm, CharTwo.add_self_eq_zero, zero_add]
  have hp := hx.2 a b hm hab
  by_cases hσ : σ a = σ b
  · simp only [ite_eq_left hσ] at hp ⊢
    simp [hp.1]
  · simp only [ite_eq_right hσ] at hp ⊢
    rw [readJump_at hx ⟨s(a,b),hm⟩ (Sym2.mem_mk_left a b), hp.2]
    simp

theorem integrated_respects (I : ChordIntegral σ M) (c : ZMod 2)
    (t : LinearMap.ker (Matrix.mulVecLin (signedCrossingMatrix σ M))) :
    RespectsPorts σ M (fun i => c + I.val t i) := by
  constructor
  · intro i hfree
    dsimp only
    rw [I.free _ _ hfree]
  · intro a b he hab
    let e : {e // e ∈ M} := ⟨s(a,b),he⟩
    have h0 := congrFun (LinearMap.mem_ker.mp t.property) e
    change (signedCrossingMatrix σ M).mulVec t.val e = 0 at h0
    rw [I.row _ a b he hab] at h0
    dsimp only
    rw [I.incident _ _ e (Sym2.mem_mk_left a b), I.incident _ _ e (Sym2.mem_mk_right a b)]
    by_cases hσ : σ a = σ b
    · simp only [ite_eq_left hσ, add_zero, CharTwo.add_eq_zero] at h0 ⊢
      simp [h0]
    · simp only [ite_eq_right hσ] at h0 ⊢
      have hu : I.val t a + I.val t b = t.val e := CharTwo.add_eq_zero.mp h0
      have hv := CharTwo.add_eq_iff_eq_add.mp hu
      rw [hv]
      simp [add_comm (t.val e) (I.val t b)]

noncomputable def stateKernelEquiv (I : ChordIntegral σ M) (hM : IsMatching M) :
    {x // RespectsPorts σ M x} ≃
      ZMod 2 × LinearMap.ker (Matrix.mulVecLin (signedCrossingMatrix σ M)) where
  toFun x := (x.val 0, ⟨readJump x.val, readJump_kernel I hM x.property⟩)
  invFun p := ⟨fun i => p.1 + I.val p.2 i, integrated_respects I p.1 p.2⟩
  left_inv x := Subtype.ext (funext fun i => (reconstructArc I x.property i).symm)
  right_inv p := by
    apply Prod.ext
    · simp [I.start]
    · apply Subtype.ext
      funext e
      change (p.1 + I.val p.2 e.val.out.1) + (p.1 + I.val p.2 (e.val.out.1+1)) = p.2.val e
      rw [I.incident _ _ e (Sym2.out_fst_mem _), add_add_add_comm]
      simp

theorem count_from_integral (I : ChordIntegral σ M) (hM : IsMatching M) :
    Nat.card (switchedGraph σ M).ConnectedComponent =
      1 + f2Nullity (signedCrossingMatrix σ M) := by
  have eqv := (componentBitEquiv σ M).trans (stateKernelEquiv I hM)
  have h := Nat.card_congr eqv
  rw [Nat.card_fun, Nat.card_prod, Module.natCard_eq_pow_finrank (K := ZMod 2)
    (V := ↥(signedCrossingMatrix σ M).mulVecLin.ker),
    Nat.card_zmod] at h
  apply Nat.pow_right_injective (a := 2) (by decide)
  simpa [pow_add, f2Nullity] using h

end Bermond
