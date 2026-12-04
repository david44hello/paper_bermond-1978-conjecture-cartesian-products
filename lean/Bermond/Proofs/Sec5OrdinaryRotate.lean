-- Copyright (C) Dave Goel 2026--now.
-- SPDX-License-Identifier: Apache-2.0
module

public import Bermond.Proofs.Sec5FixedOddDefs
public import Bermond.Proofs.Sec2SlabColorsTiles

@[expose] public section

namespace Bermond.FixedOdd

open SimpleGraph
open scoped Fin.CommRing
variable {m : ℕ} [NeZero m] {V : Type*}

/-- Cyclic row translation taking linear row zero to the row after the omitted cut. -/
def rowsAfter (miss : Fin m) : Fin m ≃ Fin m where
  toFun i := miss + (i+1)
  invFun i := i - miss - 1
  left_inv i := by simp
  right_inv i := by simp

/-- The cut immediately below linear row t. -/
def cutsAfter (E : Fin m → SimpleGraph V) (miss : Fin m) (t : ℕ) := E (miss+(t : Fin m))

private theorem ordinary_adj (hm : 2 ≤ m) (C : SimpleGraph V) (E : Fin m → SimpleGraph V)
    (i j : Fin m) (x y : V) :
    (ordinary C E).Adj (i,x) (j,y) ↔
      (i=j ∧ C.Adj x y ∧ ¬(E (i-1)).Adj x y ∧ ¬(E i).Adj x y) ∨
      (x=y ∧ ((j=i+1 ∧ x∈(E i).support) ∨ (i=j+1 ∧ x∈(E j).support))) := by
  have ne (k : Fin m) : k ≠ k+1 := by
    intro h
    have eq := add_left_cancel (a := k) (b := 0) (c := 1) (by simpa using h)
    have := congrArg Fin.val eq
    simp [Nat.mod_eq_of_lt (by omega : 1 < m)] at this
  simp only [ordinary, sup_adj,sdiff_adj,boxProd_adj,bot_adj,false_and,false_or,iSup_adj]
  apply or_congr
  · constructor
    · rintro ⟨⟨hc,hr⟩,ha⟩
      refine ⟨hr,hc,fun e => ha ⟨i-1,hr,.inr (by simp),e⟩,fun e => ha ⟨i,hr,.inl rfl,e⟩⟩
    · rintro ⟨hr,hc,h₁,h₂⟩
      refine ⟨⟨hc,hr⟩,?_⟩
      rintro ⟨h,_,e|e,ha⟩
      · change i = h at e
        exact h₂ (e.symm ▸ ha)
      · change i = h+1 at e
        have eq : i-1=h := by rw [e]; simp
        exact h₁ (eq.symm ▸ ha)
  · constructor
    · rintro ⟨h,_,hc,hs,(⟨rfl,e⟩|⟨rfl,e⟩)⟩
      · exact ⟨hc,.inl ⟨e,hs⟩⟩
      · exact ⟨hc,.inr ⟨e,hs⟩⟩
    · rintro ⟨hc,(⟨rfl,hs⟩|⟨rfl,hs⟩)⟩
      · exact ⟨_,ne _,hc,hs,.inl ⟨rfl,rfl⟩⟩
      · exact ⟨_,(ne _).symm,hc,hs,.inr ⟨rfl,rfl⟩⟩

private theorem last_row (miss i : Fin m) (hi : ¬i.val+1 < m) : rowsAfter miss i = miss := by
  have h : i.val+1=m := by have := i.isLt; omega
  have eq : i+1=0 := Fin.ext (by simp [Fin.val_add,Nat.add_mod_mod,h])
  change miss+(i+1)=miss
  rw [eq,add_zero]

private theorem rotated_step (E : Fin m → SimpleGraph V) (miss : Fin m) (empty : E miss = ⊥)
    (i j : Fin m) (x : V) :
    (rowsAfter miss j=rowsAfter miss i+1 ∧ x∈(E (rowsAfter miss i)).support) ↔
      (i.val+1=j.val ∧ x∈(cutsAfter E miss j.val).support) := by
  have add (k : Fin m) : rowsAfter miss (k+1) = rowsAfter miss k+1 := by
    change miss+((k+1)+1) = (miss+(k+1))+1
    abel
  constructor
  · rintro ⟨he,hs⟩
    have eq : j=i+1 := (rowsAfter miss).injective (he.trans (add i).symm)
    have hl : i.val+1<m := by
      by_contra h
      simp [last_row miss i h, empty] at hs
    subst j
    refine ⟨by simp [Fin.val_add,Nat.add_mod_mod,Nat.mod_eq_of_lt hl],?_⟩
    simpa [cutsAfter,rowsAfter] using hs
  · rintro ⟨he,hs⟩
    have hl : i.val+1<m := he ▸ j.isLt
    have eq : j=i+1 := Fin.ext (by simpa [Fin.val_add,Nat.add_mod_mod,Nat.mod_eq_of_lt hl] using he.symm)
    subst j
    exact ⟨add i,by simpa [cutsAfter,rowsAfter] using hs⟩

/-- Rotation identifies the wrap-aware switched graph with the actual open strip.
A vertical crossing of the omitted cut has empty support. -/
def ordinaryStripIso (hm : 2 ≤ m) (C : SimpleGraph V) (E : Fin m → SimpleGraph V)
    (miss : Fin m) (empty : E miss = ⊥) :
    SlabColors.stripGraph m C (cutsAfter E miss) ≃g ordinary C E where
  toEquiv := (rowsAfter miss).prodCongr (Equiv.refl V)
  map_rel_iff' := by
    rintro ⟨i,x⟩ ⟨j,y⟩
    change (ordinary C E).Adj (rowsAfter miss i,x) (rowsAfter miss j,y) ↔ _
    rw [ordinary_adj hm, rotated_step E miss empty, rotated_step E miss empty]
    change _ ↔ (i=j ∧ SlabColors.Horizontal m C (cutsAfter E miss) i.val x y) ∨ _
    apply or_congr _ Iff.rfl
    rw [(rowsAfter miss).injective.eq_iff]
    apply and_congr_right
    intro _
    have prev : rowsAfter miss i-1 = miss+i := by change miss+(i+1)-1 = miss+i; abel
    simp only [SlabColors.Horizontal,cutsAfter,Fin.cast_val_eq_self,Nat.cast_add,Nat.cast_one,prev]
    change (C.Adj x y ∧ ¬(E (miss+i)).Adj x y ∧ ¬(E (rowsAfter miss i)).Adj x y) ↔
      (C.Adj x y ∧ ¬(E (miss+i)).Adj x y ∧ (i.val+1<m → ¬(E (rowsAfter miss i)).Adj x y))
    by_cases hk : i.val+1<m
    · simp [hk]
    · simp [hk,last_row miss i hk,empty]

end Bermond.FixedOdd
