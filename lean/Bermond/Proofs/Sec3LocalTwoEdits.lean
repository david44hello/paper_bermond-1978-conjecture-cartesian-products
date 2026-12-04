-- Copyright (C) Dave Goel 2026--now.
-- SPDX-License-Identifier: Apache-2.0
module

public import Bermond.Proofs.Sec3LocalTwoGaps
public import Bermond.Defs.External

/-! # Locating the few broken steps of the switched free circle -/

@[expose] public section

namespace Bermond.LocalTwo

open SimpleGraph LocalOne

variable {L N K : ℕ} [NeZero L] [NeZero N] [NeZero K] {σ : Fin L → Bool}
variable {U V : Finset (Sym2 (Fin L))}

noncomputable def gapOf (C : SwitchedFreeCircle σ U N) (z : HalfEdge L) : Fin N := by
  classical
  exact if h : ∃ i, (gapGraph σ U).Reachable (extHalf C i) z then h.choose else 0

theorem gapOf_eq (C : SwitchedFreeCircle σ U N) (hm : IsMatching U) (hN : 2 ≤ N)
    {i : Fin N} {z : HalfEdge L} (hz : (gapGraph σ U).Reachable (extHalf C i) z) :
    gapOf C z = i := by
  have h : ∃ i, (gapGraph σ U).Reachable (extHalf C i) z := ⟨_,hz⟩
  rw [gapOf,dite_eq_left h]
  have he := gap_ends C hN hm i (z := extHalf C h.choose)
    (by dsimp [extHalf,exitHalf]; split <;> decide)
    ((C.range_eq_free _).mp ⟨_,rfl⟩) (hz.trans h.choose_spec.symm)
  rcases he with he | he
  · exact C.order.injective (congrArg Prod.fst he)
  · exact (entry_ne_exit C _ _ he.symm).elim

/-- Each deleted chord has two joins; record the gap of each half of one end. -/
noncomputable def broken (C : SwitchedFreeCircle σ U N) (V : Finset (Sym2 (Fin L))) :
    Finset (Fin N) :=
  (U \ V).biUnion fun e => {gapOf C (e.out.1,0), gapOf C (e.out.1,1)}

theorem card_broken (C : SwitchedFreeCircle σ U N) :
    (broken C V).card ≤ (U \ V).card * 2 := by
  unfold broken
  exact (Finset.card_biUnion_le).trans (by
    calc
      _ ≤ ∑ _e ∈ U \ V, 2 := Finset.sum_le_sum fun _ _ => Finset.card_le_two
      _ = _ := by simp)

theorem gap_step_transfer (C : SwitchedFreeCircle σ U N) (hm : IsMatching U) (hN : 2 ≤ N)
    {i : Fin N} (good : i ∉ broken C V) :
    (gapGraph σ V).Reachable (extHalf C i) (ent C (i+1)) := by
  have step {x y : HalfEdge L} (rx : (gapGraph σ U).Reachable (extHalf C i) x)
      (e : (gapGraph σ U).Adj x y) : (gapGraph σ V).Adj x y := by
    refine ⟨⟨e.1.1,?_⟩,e.2⟩
    rcases e.1.2 with ha | ⟨hn,hu | hmch⟩
    · exact Or.inl ha
    · exact (e.2.elim (fun h => h hu.1) (fun h => h.elim hn.1 hn.2)).elim
    · by_cases hv : s(x.1,y.1) ∈ V
      · exact Or.inr ⟨hn,Or.inr ⟨hv,hmch.2⟩⟩
      let f := s(x.1,y.1)
      have hd : f ∈ U \ V := Finset.mem_sdiff.mpr ⟨hmch.1,hv⟩
      have avoid (z : HalfEdge L) (r : (gapGraph σ U).Reachable (extHalf C i) z)
          (eq : z.1 = f.out.1) (ne : z.2 ≠ 2) : False := by
        have hi := gapOf_eq C hm hN r
        apply good
        apply Finset.mem_biUnion.mpr
        refine ⟨f,hd,?_⟩
        have hs : z.2 = 0 ∨ z.2 = 1 := by omega
        rcases hs with hz | hz
        · have ez : z = (f.out.1,0) := Prod.ext eq hz
          simp [← ez,hi]
        · have ez : z = (f.out.1,1) := Prod.ext eq hz
          simp [← ez,hi]
      have mem : f.out.1 ∈ s(x.1,y.1) := Sym2.out_fst_mem _
      rcases Sym2.mem_iff.mp mem with he | he
      · exact (avoid x rx he.symm hn.1).elim
      · exact (avoid y (rx.trans e.reachable) he.symm hn.2).elim
  have lift {a b} (p : (gapGraph σ U).Walk a b) (r : (gapGraph σ U).Reachable (extHalf C i) a) :
      (gapGraph σ V).Reachable a b := by
    induction p with
    | nil => exact Reachable.refl _
    | cons e _ ih => exact (step r e).reachable.trans (ih (r.trans e.reachable))
  obtain ⟨p⟩ := step_reachable C hN i
  exact lift p .rfl

/-- Omit newly occupied sites and the linear-order origin of the second circle. -/
noncomputable def excluded (C : SwitchedFreeCircle σ U N) (D : SwitchedFreeCircle σ V K) :=
  Finset.univ.filter fun i : Fin N => C.order i ∈ insert (D.order 0) (matchingVerts (V \ U))

theorem card_excluded (C : SwitchedFreeCircle σ U N) (D : SwitchedFreeCircle σ V K) :
    (excluded C D).card ≤ (V \ U).card * 2 + 1 := by
  have sub : (excluded C D).image C.order ⊆ insert (D.order 0) (matchingVerts (V \ U)) := by
    rintro _ h
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp h
    exact (Finset.mem_filter.mp hi).2
  have le := Finset.card_le_card sub
  rw [Finset.card_image_of_injective _ C.order.injective] at le
  apply le.trans
  apply (Finset.card_insert_le ..).trans
  apply Nat.add_le_add_right
  unfold matchingVerts
  apply Finset.card_biUnion_le.trans
  calc
    _ ≤ ∑ _e ∈ V \ U, 2 := Finset.sum_le_sum fun e _ => by rw [Sym2.card_toFinset]; split <;> decide
    _ = _ := by simp

noncomputable def position (C : SwitchedFreeCircle σ U N) (D : SwitchedFreeCircle σ V K)
    (i : Fin N) : Fin K := by
  classical
  exact if h : ∃ j, D.order j = C.order i then h.choose else 0

theorem position_spec (C : SwitchedFreeCircle σ U N) (D : SwitchedFreeCircle σ V K)
    {i : Fin N} (hi : i ∉ excluded C D) :
    D.order (position C D i) = C.order i ∧ position C D i ≠ 0 := by
  have he : C.order i ∉ insert (D.order 0) (matchingVerts (V \ U)) := by
    intro h; exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
  have old := (C.range_eq_free _).mp ⟨i,rfl⟩
  have hv : C.order i ∉ matchingVerts V := by
    intro h
    obtain ⟨e,heV,hm⟩ := Finset.mem_biUnion.mp h
    by_cases hU : e ∈ U
    · exact old (Finset.mem_biUnion.mpr ⟨_,hU,hm⟩)
    · exact he (Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr
        ⟨_,Finset.mem_sdiff.mpr ⟨heV,hU⟩,hm⟩))
  obtain hh := (D.range_eq_free _).mpr hv
  have eq : D.order (position C D i) = C.order i := by
    simpa only [position,dite_eq_left hh] using hh.choose_spec
  exact ⟨eq,fun e => he (Finset.mem_insert.mpr (Or.inl (eq.symm.trans (congrArg D.order e))))⟩

noncomputable def flipAt (C : SwitchedFreeCircle σ U N) (D : SwitchedFreeCircle σ V K) (i : Fin N) :=
  xor (C.sign i) (D.sign (position C D i))

theorem port_sign_position (C : SwitchedFreeCircle σ U N) (D : SwitchedFreeCircle σ V K)
    {i : Fin N} (hi : i ∉ excluded C D) :
    D.portSign (position C D i) = xor (C.portSign i) (flipAt C D i) := by
  simp only [SwitchedFreeCircle.portSign, (position_spec C D hi).1,flipAt]
  cases C.sign i <;> cases D.sign (position C D i) <;> cases σ (C.order i) <;> rfl

/-- On every surviving step, the second order moves one position in the
indicated direction, and the orientation change persists to the next site. -/
theorem preserved_step (C : SwitchedFreeCircle σ U N) (D : SwitchedFreeCircle σ V K)
    (hU : IsMatching U) (hV : IsMatching V) (hN : 2 ≤ N) (hK : 2 ≤ K) {i : Fin N}
    (hi : i ∉ excluded C D) (hj : i+1 ∉ excluded C D) (hb : i ∉ broken C V) :
    flipAt C D (i+1) = flipAt C D i ∧
      position C D (i+1) = if flipAt C D i then position C D i - 1 else position C D i + 1 := by
  let p := position C D i
  let q := position C D (i+1)
  have ep : D.order p = C.order i := (position_spec C D hi).1
  have eq : D.order q = C.order (i+1) := (position_spec C D hj).1
  have ne : C.order (i+1) ≠ C.order i := fun e => next_ne i hN (C.order.injective e)
  have run := gap_step_transfer C hU hN hb
  have free : (ent C (i+1)).1 ∉ matchingVerts V :=
    (D.range_eq_free _).mp ⟨q,eq⟩
  have h2 : (ent C (i+1)).2 ≠ 2 := by cases h : C.sign (i+1) <;> simp [ent,entryHalf,h]
  by_cases es : C.sign i = D.sign p
  · have ee : extHalf C i = extHalf D p := by simp only [extHalf,← ep,es]
    rw [ee] at run
    rcases gap_ends D hK hV p h2 free run with h | h
    · exact (ne ((congrArg Prod.fst h).trans ep)).elim
    · have pq : q = p+1 := D.order.injective (eq.trans (congrArg Prod.fst h))
      have s := congrArg Prod.snd h
      change (if C.sign (i+1) then (0 : Fin 3) else 1) =
        (if D.sign (p+1) then 0 else 1) at s
      have ej : C.sign (i+1) = D.sign q := by rw [pq]; cases u : C.sign (i+1) <;> cases v : D.sign (p+1) <;> simp_all
      change xor (C.sign (i+1)) (D.sign q) = xor (C.sign i) (D.sign p) ∧
        q = if xor (C.sign i) (D.sign p) then p-1 else p+1
      simp [es,ej,pq]
  · have ee : extHalf C i = ent D p := by
      change (C.order i, if C.sign i then (1 : Fin 3) else 0) =
        (D.order p, if D.sign p then 0 else 1)
      rw [ep]; cases u : C.sign i <;> cases v : D.sign p <;> simp_all
    rw [ee] at run
    have start := step_reachable D hK (p-1)
    rw [sub_add_cancel] at start
    rcases gap_ends D hK hV (p-1) h2 free (start.trans run) with h | h
    · have pq : q = p-1 := D.order.injective (eq.trans (congrArg Prod.fst h))
      have s := congrArg Prod.snd h
      change (if C.sign (i+1) then (0 : Fin 3) else 1) =
        (if D.sign (p-1) then 1 else 0) at s
      have ej : C.sign (i+1) ≠ D.sign q := by rw [pq]; cases u : C.sign (i+1) <;> cases v : D.sign (p-1) <;> simp_all
      change xor (C.sign (i+1)) (D.sign q) = xor (C.sign i) (D.sign p) ∧
        q = if xor (C.sign i) (D.sign p) then p-1 else p+1
      have toggled (a b : Bool) (h : a ≠ b) : xor a b = true := by cases a <;> cases b <;> simp_all
      rw [toggled _ _ es, toggled _ _ ej]
      exact ⟨rfl,pq⟩
    · rw [sub_add_cancel] at h
      exact (ne ((congrArg Prod.fst h).trans ep)).elim

end Bermond.LocalTwo
