-- Copyright (C) Dave Goel 2026--now.
-- SPDX-License-Identifier: Apache-2.0
module

public import Bermond.Defs.SignedSwitch
public import Mathlib.Algebra.CharP.Two
public import Mathlib.Tactic.FinCases

@[expose] public section

namespace Bermond

variable {N : ℕ} [NeZero N] (σ : Fin N → Bool) (M : Finset (Sym2 (Fin N)))

/-- Values on incoming arcs determine the bit on each vertex of the subdivided tour. -/
def arcLabel (x : Fin N → ZMod 2) (v : HalfEdge N) : ZMod 2 :=
  if v.2 = 0 then x v.1 else x (v.1 + 1)

/-- An incoming-arc labeling descends through every port reconnection. -/
def RespectsPorts (x : Fin N → ZMod 2) : Prop :=
  (∀ i, (∀ e ∈ M, i ∉ e) → x (i + 1) = x i) ∧
  ∀ a b : Fin N, s(a,b) ∈ M → a < b →
    if σ a = σ b then x a = x b ∧ x (a+1) = x (b+1)
    else x a = x (b+1) ∧ x (a+1) = x b

private theorem label_arc {x : Fin N → ZMod 2} {a b : HalfEdge N}
    (h : arcAdj a b) : arcLabel x a = arcLabel x b := by
  rcases h with ⟨h,rfl⟩ | ⟨h,rfl⟩ | ⟨h,rfl⟩ | ⟨h,rfl⟩ <;> simp [arcLabel, h]

private theorem port_conditions_both {x : Fin N → ZMod 2} (hx : RespectsPorts σ M x)
    {a b : Fin N} (he : s(a,b) ∈ M) (hne : a ≠ b) :
    if σ a = σ b then x a = x b ∧ x (a+1) = x (b+1)
    else x a = x (b+1) ∧ x (a+1) = x b := by
  rcases lt_or_gt_of_ne hne with hab | hba
  · exact hx.2 a b he hab
  · have h := hx.2 b a (by simpa only [Sym2.eq_swap] using he) hba
    by_cases hs : σ a = σ b
    · simpa [hs, eq_comm] using h
    · simp only [ite_eq_right hs, ite_eq_right (Ne.symm hs)] at h ⊢
      exact ⟨h.2.symm, h.1.symm⟩

private theorem label_port {x : Fin N → ZMod 2} (hx : RespectsPorts σ M x)
    {a b : HalfEdge N} (h : portAdj σ M a b) : arcLabel x a = arcLabel x b := by
  rcases a with ⟨a,i⟩
  rcases b with ⟨b,j⟩
  rcases h with ⟨⟨hi,hj⟩,⟨hab, hij, hfree⟩ | ⟨he, hab, hs⟩⟩
  · change a = b at hab
    subst b
    have hh := hx.1 a hfree
    fin_cases i <;> fin_cases j <;> simp_all [arcLabel]
  · have hr := port_conditions_both σ M hx he hab
    rcases hs with ⟨hσ, hij⟩ | ⟨hσ, hij⟩
    · simp only [ite_eq_left hσ] at hr
      fin_cases i <;> fin_cases j <;> simp_all [arcLabel]
    · simp only [ite_eq_right hσ] at hr
      fin_cases i <;> fin_cases j <;> simp_all [arcLabel]

theorem label_walk {x : Fin N → ZMod 2} (hx : RespectsPorts σ M x) {a b : HalfEdge N}
    (p : (switchedGraph σ M).Walk a b) : arcLabel x a = arcLabel x b := by
  induction p with
  | nil => rfl
  | cons h _ ih => exact ((h.2.elim label_arc (label_port σ M hx))).trans ih

def compLabel (x : {x // RespectsPorts σ M x}) :
    (switchedGraph σ M).ConnectedComponent → ZMod 2 :=
  SimpleGraph.ConnectedComponent.lift (arcLabel x.1) fun _ _ p _ => label_walk σ M x.2 p

def pulled (f : (switchedGraph σ M).ConnectedComponent → ZMod 2)
    (v : HalfEdge N) : ZMod 2 := f ((switchedGraph σ M).connectedComponentMk v)

private theorem pull_adj (f : (switchedGraph σ M).ConnectedComponent → ZMod 2)
    {a b : HalfEdge N} (h : (switchedGraph σ M).Adj a b) :
    pulled σ M f a = pulled σ M f b :=
  congrArg f (SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj h)

private theorem pull_arc (f : (switchedGraph σ M).ConnectedComponent → ZMod 2)
    (v : HalfEdge N) :
    pulled σ M f v = arcLabel (fun i => pulled σ M f (i,0)) v := by
  rcases v with ⟨i,j⟩
  have hm : pulled σ M f (i,2) = pulled σ M f (i+1,0) :=
    pull_adj σ M f ⟨by simp, Or.inl (Or.inr (Or.inr (Or.inl ⟨rfl,rfl⟩)))⟩
  have ho : pulled σ M f (i,1) = pulled σ M f (i,2) :=
    pull_adj σ M f ⟨by simp, Or.inl (Or.inl ⟨rfl,rfl⟩)⟩
  fin_cases j <;> simp_all [arcLabel]

theorem pull_respects (f : (switchedGraph σ M).ConnectedComponent → ZMod 2) :
    RespectsPorts σ M (fun i => pulled σ M f (i,0)) := by
  have glue (a b : Fin N) (u v : Fin 3) (hne : (a,u) ≠ (b,v))
      (hp : portAdj σ M (a,u) (b,v)) :=
    (pull_arc σ M f (a,u)).symm.trans
      ((pull_adj σ M f ⟨hne, Or.inr hp⟩).trans (pull_arc σ M f (b,v)))
  constructor
  · intro i hi
    simpa [arcLabel] using glue i i 1 0 (by simp)
      ⟨⟨by simp,by simp⟩, Or.inl ⟨rfl, by simp, hi⟩⟩
  · intro a b he hab
    have hd : a ≠ b := hab.ne
    by_cases hs : σ a = σ b
    · simp only [ite_eq_left hs]
      constructor
      · simpa [arcLabel] using glue a b 0 0 (by simp [hd])
          ⟨⟨by simp,by simp⟩, Or.inr ⟨he,hd,Or.inl ⟨hs,rfl⟩⟩⟩
      · simpa [arcLabel] using glue a b 1 1 (by simp [hd])
          ⟨⟨by simp,by simp⟩, Or.inr ⟨he,hd,Or.inl ⟨hs,rfl⟩⟩⟩
    · simp only [ite_eq_right hs]
      constructor
      · simpa [arcLabel] using glue a b 0 1 (by simp [hd])
          ⟨⟨by simp,by simp⟩, Or.inr ⟨he,hd,Or.inr ⟨hs, by simp⟩⟩⟩
      · simpa [arcLabel] using glue a b 1 0 (by simp [hd])
          ⟨⟨by simp,by simp⟩, Or.inr ⟨he,hd,Or.inr ⟨hs, by simp⟩⟩⟩

/-- Component bits correspond exactly to incoming-arc bits satisfying the port equations. -/
def componentBitEquiv : ((switchedGraph σ M).ConnectedComponent → ZMod 2) ≃
    {x // RespectsPorts σ M x} where
  toFun f := ⟨_, pull_respects σ M f⟩
  invFun := compLabel σ M
  left_inv f := by
    funext c
    refine SimpleGraph.ConnectedComponent.ind (fun v => ?_) c
    exact (pull_arc σ M f v).symm
  right_inv x := by
    apply Subtype.ext
    funext i
    simp [pulled, compLabel, arcLabel]

end Bermond
