-- Copyright (C) Dave Goel 2026--now.
-- SPDX-License-Identifier: Apache-2.0
module

public import Bermond.Proofs.Sec3LocalTwoRules

/-! # Interval labels from a partially preserved sequence of successor steps -/

@[expose] public section

namespace Bermond.LocalTwo

variable {N K : ℕ}

def label17 (B : Finset (Fin N)) (i : Fin N) : Fin 17 :=
  ⟨min 16 (B.filter (· < i)).card,by omega⟩

theorem label_mono (B : Finset (Fin N)) : Monotone (label17 B) := by
  intro i j ij
  apply Fin.le_def.mpr
  apply min_le_min_left
  exact Finset.card_le_card (fun _ h => Finset.mem_filter.mpr
    ⟨(Finset.mem_filter.mp h).1,lt_of_lt_of_le (Finset.mem_filter.mp h).2 ij⟩)

private theorem missing_between {B : Finset (Fin N)} (hB : B.card ≤ 16)
    {x y : Fin N} (eq : label17 B x = label17 B y) {i : Fin N} (lo : x ≤ i) (hi : i < y) :
    i ∉ B := by
  intro he
  have sub : B.filter (· < x) ⊆ B.filter (· < y) := by
    intro z hz
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hz).1,
      lt_trans (Finset.mem_filter.mp hz).2 (lt_of_le_of_lt lo hi)⟩
  have ne : B.filter (· < x) ≠ B.filter (· < y) := by
    intro e
    have mem : i ∈ B.filter (· < y) := Finset.mem_filter.mpr ⟨he,hi⟩
    rw [← e] at mem
    exact (not_lt_of_ge lo) (Finset.mem_filter.mp mem).2
  have lt := Finset.card_lt_card (ssubset_of_subset_of_ne sub ne)
  have ex := congrArg Fin.val eq
  have bound (z : Fin N) : (B.filter (· < z)).card ≤ 16 :=
    (Finset.card_filter_le ..).trans hB
  simp only [label17,min_eq_right (bound _)] at ex
  omega

/-- Equality propagates between any two retained sites of one label. The
step may also use the fact that both sites carry that label. -/
private theorem propagate {B E : Finset (Fin N)} (hB : B.card ≤ 16) (sub : E ⊆ B)
    {T : Type*} (f : Fin N → T) (l : Fin 17)
    (step : ∀ i j : Fin N, i.val+1 = j.val → i ∉ B → j ∉ E →
      label17 B i = l → label17 B j = l → f i = f j)
    {x y : Fin N} (hx : x ∉ E) (hy : y ∉ E) (ex : label17 B x = l) (ey : label17 B y = l) :
    f x = f y := by
  wlog xy : x ≤ y generalizing x y
  · exact (this hy hx ey ex (le_of_not_ge xy)).symm
  have between {z : Fin N} (xz : x ≤ z) (zy : z ≤ y) : label17 B z = l := by
    have hl := label_mono B xz
    have hr := label_mono B zy
    rw [ex] at hl; rw [ey] at hr
    exact le_antisymm hr hl
  have run (t : ℕ) (xl : x.val ≤ t) (ty : t ≤ y.val) : f x = f ⟨t,by have := y.isLt; omega⟩ := by
    induction t, xl using Nat.le_induction with
    | base => rfl
    | succ t xl ih =>
      let i : Fin N := ⟨t,by have := y.isLt; omega⟩
      let j : Fin N := ⟨t+1,by have := y.isLt; omega⟩
      have xi : x ≤ i := xl
      have iy : i < y := ty
      have jle : j ≤ y := ty
      have xj : x ≤ j := Fin.le_def.mpr (by dsimp [j]; omega)
      have nj : j ∉ E := by
        rcases lt_or_eq_of_le jle with hj | je
        · exact fun hj' => missing_between hB (ex.trans ey.symm) xj hj (sub hj')
        · exact fun he => hy (je ▸ he)
      exact (ih (by omega)).trans (step i j rfl (missing_between hB (ex.trans ey.symm) xi iy)
        nj (between xi iy.le) (between xj jle))
  exact run y.val xy le_rfl

/-- An injective position map advances by one, forward or backward, on each
retained step. Its orientation and all comparisons between distinct intervals
therefore factor through the interval labels. -/
theorem interval_charts [NeZero N] {B E : Finset (Fin N)} (hB : B.card ≤ 16) (sub : E ⊆ B)
    (pos : Fin N → Fin K) (flip : Fin N → Bool)
    (inj : ∀ x ∉ E, ∀ y ∉ E, pos x = pos y → x = y)
    (step : ∀ i j : Fin N, i.val+1 = j.val → i ∉ B → j ∉ E →
      flip j = flip i ∧
      (if flip i then (pos j).val + 1 = (pos i).val else (pos i).val+1 = (pos j).val)) :
    ∃ rev : Fin 17 → Bool, ∃ precedes : Fin 17 → Fin 17 → Bool,
      (∀ x ∉ E, rev (label17 B x) = flip x) ∧
      ∀ x ∉ E, ∀ y ∉ E, x ≠ y →
        cmp (pos x) (pos y) = cmp x y + cmpShift rev precedes (label17 B x) (label17 B y) := by
  classical
  let rep (l : Fin 17) := if h : ∃ z : Fin N, z ∉ E ∧ label17 B z = l then h.choose else 0
  have rep_ok {x : Fin N} (hx : x ∉ E) :
      rep (label17 B x) ∉ E ∧ label17 B (rep (label17 B x)) = label17 B x := by
    have h : ∃ z : Fin N, z ∉ E ∧ label17 B z = label17 B x := ⟨x,hx,rfl⟩
    simpa only [rep,dite_eq_left h] using h.choose_spec
  let rev (l : Fin 17) := flip (rep l)
  let before (l m : Fin 17) := decide (pos (rep l) < pos (rep m))
  have orient {x y : Fin N} (hx : x ∉ E) (hy : y ∉ E) (eq : label17 B x = label17 B y) :
      flip x = flip y :=
    propagate hB sub flip _ (fun i j ij ni nj _ _ => (step i j ij ni nj).1.symm) hx hy eq rfl
  have factor {x : Fin N} (hx : x ∉ E) : rev (label17 B x) = flip x :=
    orient (rep_ok hx).1 hx (rep_ok hx).2
  refine ⟨rev,before,fun _ hx => factor hx,?_⟩
  intro x hx y hy ne
  apply cmp_shift (label17 B) pos rev before ne
  · intro diff
    exact ⟨fun h => lt_of_le_of_ne (label_mono B h.le) diff,
      fun h => lt_of_not_ge (fun e => h.not_ge (label_mono B e))⟩
  · intro same
    let offset (i : Fin N) : ℤ :=
      (if flip i then -((pos i).val : ℤ) else ((pos i).val : ℤ)) - (i.val : ℤ)
    have he : offset x = offset y := by
      apply propagate hB sub offset _ _ hx hy same rfl
      intro i j eq hi hj _ _
      obtain ⟨ef,ep⟩ := step i j eq hi hj
      dsimp [offset]
      rw [ef]
      cases e : flip i <;> simp [e] at ep ⊢ <;> omega
    have ori := orient hx hy same
    rw [factor hx]
    change ((pos x).val < (pos y).val) ↔ _
    cases e : flip x <;> simp [offset,← ori,e] at he ⊢ <;> omega
  · intro diff
    have side {a b z : Fin N} (ha : a ∉ E) (hb : b ∉ E) (hz : z ∉ E)
        (eq : label17 B a = label17 B b) (sep : label17 B a ≠ label17 B z) :
        (pos a < pos z ↔ pos b < pos z) := by
      let test (v : Fin N) := decide (pos v < pos z)
      have e : test a = test b := by
        apply propagate hB sub test (label17 B a) _ ha hb rfl eq.symm
        intro i j ij hi hj li lj
        have ni : pos i ≠ pos z := fun h => sep (li.symm.trans (congrArg _ (inj i (fun he => hi (sub he)) z hz h)))
        have nj : pos j ≠ pos z := fun h => sep (lj.symm.trans (congrArg _ (inj j hj z hz h)))
        have ep := (step i j ij hi hj).2
        change decide ((pos i).val < (pos z).val) = decide ((pos j).val < (pos z).val)
        apply decide_eq_decide.mpr
        split at ep <;> omega
      exact decide_eq_decide.mp e
    obtain ⟨ha,ea⟩ := rep_ok hx
    obtain ⟨hb,eb⟩ := rep_ok hy
    have left := side hx ha hy ea.symm diff
    have right := side hy hb ha eb.symm (by rw [ea]; exact Ne.symm diff)
    have ny : pos y ≠ pos (rep (label17 B x)) := fun h =>
      diff (ea.symm.trans (congrArg _ (inj _ hy _ ha h).symm))
    have nb : pos (rep (label17 B x)) ≠ pos (rep (label17 B y)) := fun h =>
      diff (ea.symm.trans ((congrArg _ (inj _ ha _ hb h)).trans eb))
    simp only [before,decide_eq_true_eq]
    omega

end Bermond.LocalTwo
