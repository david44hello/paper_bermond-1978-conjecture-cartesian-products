-- Copyright (C) Dave Goel 2026--now.
-- SPDX-License-Identifier: Apache-2.0
module

public import Bermond.Defs.NearComplete
public import Bermond.Proofs.Sec1Prelims
public import Bermond.Proofs.Sec6Harvest
public import Mathlib.Data.List.Nodup
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.Tactic.Linarith

/-!
# Section 6.1: Reversible Pair Lift (`lem_6_1_reversible_pair_lift`)

Unconditional proof (zero external hypotheses) of Lemma 6.1 (`lem:rev-lift`):
given a Hamilton decomposition of `C_{m₀} □ H` whose Row `0` is an unmodified
pure row realizing `(S₀, F₀)`, inserting a reversible pair of rows `(Row 1, Row 2)`
after Row `0` yields a Hamilton decomposition of `C_{m₀ + 2} □ H` whose Row `0`
still realizes `(S₀, F₀)`. Iterating `b` times gives `C_{m₀ + 2b} □ H`.
-/

@[expose] public section

namespace Bermond

/-! ## Elementary Helpers: `cycleGraph` Adjacency, `StepAdj`, and Cyclic Splicing -/

private lemma fin_val_one_of_gt {n : ℕ} [NeZero n] (hn : 1 < n) : (1 : Fin n).1 = 1 := by
  change 1 % n = 1
  exact Nat.mod_eq_of_lt hn

private lemma cycleGraph_adj_iff_val {n : ℕ} (hn : 3 ≤ n) (a b : Fin n) :
    (SimpleGraph.cycleGraph n).Adj a b ↔
      (a.1 + 1 = b.1 ∨ b.1 + 1 = a.1 ∨
       (a.1 = 0 ∧ b.1 = n - 1) ∨ (a.1 = n - 1 ∧ b.1 = 0)) := by
  obtain ⟨k, hk⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  have hsub : ∀ {m : ℕ} (hm : m = k + 2) (x y : Fin m),
      (SimpleGraph.cycleGraph m).Adj x y ↔
        (x.1 + 1 = y.1 ∨ y.1 + 1 = x.1 ∨
         (x.1 = 0 ∧ y.1 = m - 1) ∨ (x.1 = m - 1 ∧ y.1 = 0)) := by
    intro m hm
    subst hm
    intro x y
    rw [SimpleGraph.cycleGraph_adj]
    have h1 : (1 : Fin (k + 2)).1 = 1 := fin_val_one_of_gt (by omega)
    have hdiff : ∀ u v : Fin (k + 2), u - v = 1 ↔ (v.1 + 1 = u.1 ∨ (u.1 = 0 ∧ v.1 = k + 1)) := by
      intro u v
      have hu : u.1 < k + 2 := u.2
      have hv : v.1 < k + 2 := v.2
      constructor
      · intro h
        have hval : (u - v).1 = 1 := (congrArg Fin.val h).trans h1
        rw [Fin.val_sub] at hval
        by_cases huv : v.1 ≤ u.1
        · left
          have hmod : (k + 2 - v.1 + u.1) % (k + 2) = u.1 - v.1 := by
            have heq : k + 2 - v.1 + u.1 = (u.1 - v.1) + (k + 2) := by omega
            rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          omega
        · right
          have hmod : (k + 2 - v.1 + u.1) % (k + 2) = k + 2 - v.1 + u.1 :=
            Nat.mod_eq_of_lt (by omega)
          omega
      · intro h
        apply Fin.ext
        rw [Fin.val_sub, h1]
        rcases h with hvu | ⟨hu0, hvk⟩
        · have heq : k + 2 - v.1 + u.1 = 1 + (k + 2) := by omega
          rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        · rw [hu0, hvk]
          have : k + 2 - (k + 1) + 0 = 1 := by omega
          rw [this, Nat.mod_eq_of_lt (by omega)]
    rw [hdiff x y, hdiff y x]
    have hsub1 : k + 2 - 1 = k + 1 := by omega
    rw [hsub1]
    tauto
  exact hsub hk a b

/-- Every consecutive pair `(L[i], L[i+1])` of `L` satisfies relation `R`. -/
private def StepAdj {β : Type*} (R : β → β → Prop) (L : List β) : Prop :=
  ∀ (i : ℕ) (h : i + 1 < L.length), R (L[i]'(by omega)) (L[i + 1]'h)

private lemma stepAdj_nil {β : Type*} (R : β → β → Prop) : StepAdj R [] := by
  intro i h; simp at h

private lemma stepAdj_singleton {β : Type*} (R : β → β → Prop) (a : β) : StepAdj R [a] := by
  intro i h; simp at h

private lemma stepAdj_cons {β : Type*} {R : β → β → Prop} {a : β} {l : List β}
    (hhead : ∀ hl : l ≠ [], R a (l.head hl)) (hl : StepAdj R l) :
    StepAdj R (a :: l) := by
  intro i hi
  cases i with
  | zero =>
    have hne : l ≠ [] := by
      intro hemp; subst hemp; simp at hi
    simpa [List.head_eq_getElem] using hhead hne
  | succ j =>
    exact hl j (by simpa using hi)

private lemma stepAdj_append {β : Type*} {R : β → β → Prop} {l₁ l₂ : List β}
    (h1 : StepAdj R l₁) (h2 : StepAdj R l₂)
    (hjoin : ∀ (hne1 : l₁ ≠ []) (hne2 : l₂ ≠ []), R (l₁.getLast hne1) (l₂.head hne2)) :
    StepAdj R (l₁ ++ l₂) := by
  intro i hi
  rw [List.length_append] at hi
  by_cases hlt : i + 1 < l₁.length
  · rw [List.getElem_append_left (by omega), List.getElem_append_left hlt]
    exact h1 i hlt
  · by_cases heq : i + 1 = l₁.length
    · have hne1 : l₁ ≠ [] := by intro h; subst h; simp at heq
      have hne2 : l₂ ≠ [] := by intro h; subst h; simp at hi; omega
      have hL : (l₁ ++ l₂)[i]'(by rw [List.length_append]; omega) = l₁.getLast hne1 := by
        rw [List.getElem_append_left (by omega), List.getLast_eq_getElem]
        congr 1; omega
      have hR : (l₁ ++ l₂)[i + 1]'(by rw [List.length_append]; omega) = l₂.head hne2 := by
        rw [List.getElem_append_right (by omega), List.head_eq_getElem]
        congr 1; omega
      rw [hL, hR]
      exact hjoin hne1 hne2
    · have hge : l₁.length ≤ i := by omega
      rw [List.getElem_append_right hge, List.getElem_append_right (by omega)]
      have hstep := h2 (i - l₁.length) (by omega)
      convert hstep using 2
      omega

private lemma stepAdj_reverse {β : Type*} {R : β → β → Prop}
    (hsym : ∀ x y, R x y → R y x) {l : List β} (hl : StepAdj R l) :
    StepAdj R l.reverse := by
  intro i hi
  rw [List.length_reverse] at hi
  rw [List.getElem_reverse, List.getElem_reverse]
  have hstep := hl (l.length - 1 - (i + 1)) (by omega)
  apply hsym
  convert hstep using 2
  omega

private lemma stepAdj_map {α β : Type*} {R : β → β → Prop} {f : α → β} {l : List α}
    (h : StepAdj (fun x y => R (f x) (f y)) l) :
    StepAdj R (l.map f) := by
  intro i hi
  rw [List.length_map] at hi
  rw [List.getElem_map, List.getElem_map]
  exact h i hi

private lemma list_flatMap_eq_flatten_map {α β : Type*} (l : List α) (f : α → List β) :
    l.flatMap f = (l.map f).flatten := by
  induction l with
  | nil => rfl
  | cons a t ih => simp [ih]

private lemma flatten_ne_nil_of_all_ne_nil {β : Type*} {Bs : List (List β)}
    (hne : Bs ≠ []) (hall : ∀ b ∈ Bs, b ≠ []) : Bs.flatten ≠ [] := by
  cases Bs with
  | nil => exact absurd rfl hne
  | cons b bs =>
    have hb : b ≠ [] := hall b (List.mem_cons_self ..)
    simp [hb]

private lemma head_flatten_of_all_ne_nil {β : Type*} {Bs : List (List β)}
    (hne : Bs ≠ []) (hall : ∀ b ∈ Bs, b ≠ []) :
    Bs.flatten.head (flatten_ne_nil_of_all_ne_nil hne hall) =
      (Bs.head hne).head (hall _ (List.head_mem hne)) := by
  cases Bs with
  | nil => exact absurd rfl hne
  | cons b bs =>
    have hb : b ≠ [] := hall b (List.mem_cons_self ..)
    simp only [List.flatten_cons, List.head_cons]
    exact List.head_append_of_ne_nil hb

private lemma getLast_flatten_of_all_ne_nil {β : Type*} {Bs : List (List β)}
    (hne : Bs ≠ []) (hall : ∀ b ∈ Bs, b ≠ []) :
    Bs.flatten.getLast (flatten_ne_nil_of_all_ne_nil hne hall) =
      (Bs.getLast hne).getLast (hall _ (List.getLast_mem hne)) := by
  induction Bs with
  | nil => exact absurd rfl hne
  | cons b bs ih =>
    cases bs with
    | nil => simp
    | cons b' bs' =>
      have hne' : b' :: bs' ≠ [] := List.cons_ne_nil b' bs'
      have hall' : ∀ x ∈ b' :: bs', x ≠ [] := fun x hx => hall x (List.mem_cons_of_mem _ hx)
      have hflat' : (b' :: bs').flatten ≠ [] := flatten_ne_nil_of_all_ne_nil hne' hall'
      have h1 : (b :: b' :: bs').flatten = b ++ (b' :: bs').flatten := rfl
      have h2 : (b :: b' :: bs').getLast hne = (b' :: bs').getLast hne' := List.getLast_cons hne'
      simp only [h1, h2]
      rw [List.getLast_append_of_ne_nil _ hflat']
      exact ih hne' hall'

private lemma stepAdj_flatten {β : Type*} (R : β → β → Prop) (Bs : List (List β))
    (hall : ∀ b ∈ Bs, b ≠ [])
    (hstep : ∀ b ∈ Bs, StepAdj R b)
    (hlink : ∀ (i : ℕ) (hi : i + 1 < Bs.length),
      R ((Bs[i]'(by omega)).getLast (hall _ (List.getElem_mem ..)))
        ((Bs[i + 1]'hi).head (hall _ (List.getElem_mem ..)))) :
    StepAdj R Bs.flatten := by
  induction Bs with
  | nil => exact stepAdj_nil R
  | cons b bs ih =>
    simp only [List.flatten_cons]
    apply stepAdj_append (hstep b (List.mem_cons_self ..))
    · apply ih (fun x hx => hall x (List.mem_cons_of_mem _ hx))
        (fun x hx => hstep x (List.mem_cons_of_mem _ hx))
      intro i hi
      exact hlink (i + 1) (by simpa using hi)
    · intro hb hflat
      have hbs_ne : bs ≠ [] := by intro h; subst h; simp at hflat
      have hall' : ∀ x ∈ bs, x ≠ [] := fun x hx => hall x (List.mem_cons_of_mem _ hx)
      rw [head_flatten_of_all_ne_nil hbs_ne hall']
      have h0 := hlink 0 (by
        cases bs with
        | nil => exact absurd rfl hbs_ne
        | cons _ _ => simp)
      simpa [List.head_eq_getElem] using h0

/-- Cyclic adjacency on a `flatMap` of nonempty blocks over `Fin N` (`1 ≤ N`). -/
private lemma flatMap_cyclic_adj {β : Type*} {N : ℕ} [NeZero N] {R : β → β → Prop}
    (blocks : Fin N → List β)
    (hne : ∀ k : Fin N, blocks k ≠ [])
    (hstep : ∀ k : Fin N, StepAdj R (blocks k))
    (hlink : ∀ k : Fin N, R ((blocks k).getLast (hne k)) ((blocks (k + 1)).head (hne (k + 1)))) :
    let L := (List.finRange N).flatMap blocks
    ∀ i : Fin L.length,
      haveI : NeZero L.length := ⟨by
        have hpos : 0 < N := NeZero.pos N
        have hmem : blocks ⟨0, hpos⟩ ≠ [] := hne ⟨0, hpos⟩
        intro h0
        have hemp : L = [] := List.eq_nil_of_length_eq_zero h0
        have hsub : blocks ⟨0, hpos⟩ = [] := by
          have hnil : ∀ x, x ∉ blocks ⟨0, hpos⟩ := by
            intro x hx
            have : x ∈ L := List.mem_flatMap.mpr ⟨⟨0, hpos⟩, List.mem_finRange _, hx⟩
            rw [hemp] at this
            exact List.not_mem_nil this
          exact List.eq_nil_iff_forall_not_mem.mpr hnil
        exact hmem hsub⟩
      R (L.get i) (L.get (i + 1)) := by
  intro L i
  have hNpos : 0 < N := NeZero.pos N
  let Bs : List (List β) := (List.finRange N).map blocks
  have hL_eq : L = Bs.flatten := list_flatMap_eq_flatten_map (List.finRange N) blocks
  have hBs_ne : Bs ≠ [] := by
    intro h
    have : Bs.length = 0 := by rw [h]; rfl
    simp [Bs] at this
    omega
  have hBs_all : ∀ b ∈ Bs, b ≠ [] := by
    intro b hb
    rcases List.mem_map.mp hb with ⟨k, _, rfl⟩
    exact hne k
  have hL_ne : L ≠ [] := by
    rw [hL_eq]
    exact flatten_ne_nil_of_all_ne_nil hBs_ne hBs_all
  have hL_pos : 0 < L.length := List.length_pos_iff.mpr hL_ne
  have hL_step : StepAdj R L := by
    rw [hL_eq]
    apply stepAdj_flatten R Bs hBs_all
    · intro b hb
      rcases List.mem_map.mp hb with ⟨k, _, rfl⟩
      exact hstep k
    · intro j hj
      have hjN : j + 1 < N := by simpa [Bs] using hj
      have h1 : Bs[j]'(by simp [Bs]; omega) = blocks ⟨j, by omega⟩ := by simp [Bs]
      have h2 : Bs[j + 1]'hj = blocks ⟨j + 1, hjN⟩ := by simp [Bs]
      have hsucc : (⟨j, by omega⟩ : Fin N) + 1 = ⟨j + 1, hjN⟩ := by
        apply Fin.ext
        rw [Fin.val_add, fin_val_one_of_gt (by omega)]
        exact Nat.mod_eq_of_lt hjN
      have hl := hlink ⟨j, by omega⟩
      rw [hsucc] at hl
      convert hl using 2
  have _ : NeZero L.length := ⟨Nat.pos_iff_ne_zero.mp hL_pos⟩
  by_cases hlt : i.1 + 1 < L.length
  · have hsucc : (i + 1).1 = i.1 + 1 := by
      rw [Fin.val_add, fin_val_one_of_gt (by omega)]
      exact Nat.mod_eq_of_lt hlt
    have hget1 : L.get i = L[i.1]'i.2 := rfl
    have hget2 : L.get (i + 1) = L[i.1 + 1]'hlt := by
      simp [List.get_eq_getElem, hsucc]
    rw [hget1, hget2]
    exact hL_step i.1 hlt
  · have hi_last : i.1 = L.length - 1 := by omega
    have hsucc0 : (i + 1).1 = 0 := by
      by_cases hL1 : L.length = 1
      · have hlt1 : (i + 1).1 < 1 := Nat.lt_of_lt_of_eq (i + 1).2 hL1
        exact Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hlt1)
      · rw [Fin.val_add, fin_val_one_of_gt (by omega)]
        have : i.1 + 1 = L.length := by omega
        rw [this, Nat.mod_self]
    have hget1 : L.get i = L.getLast hL_ne := by
      rw [List.get_eq_getElem, List.getLast_eq_getElem]
      congr 1
    have hget2 : L.get (i + 1) = L.head hL_ne := by
      rw [List.get_eq_getElem, List.head_eq_getElem]
      congr 1
    rw [hget1, hget2]
    have hlast_eq : L.getLast hL_ne = (blocks ⟨N - 1, by omega⟩).getLast (hne _) := by
      have hflat_ne : Bs.flatten ≠ [] := flatten_ne_nil_of_all_ne_nil hBs_ne hBs_all
      have h0 : L.getLast hL_ne = Bs.flatten.getLast hflat_ne := by
        cases hL_eq; rfl
      rw [h0, getLast_flatten_of_all_ne_nil hBs_ne hBs_all]
      have h2 : Bs.getLast hBs_ne = blocks ⟨N - 1, by omega⟩ := by
        rw [List.getLast_eq_getElem]
        simp [Bs]
      simp [h2]
    have hhead_eq : L.head hL_ne = (blocks ⟨0, hNpos⟩).head (hne _) := by
      have hflat_ne : Bs.flatten ≠ [] := flatten_ne_nil_of_all_ne_nil hBs_ne hBs_all
      have h0 : L.head hL_ne = Bs.flatten.head hflat_ne := by
        cases hL_eq; rfl
      rw [h0, head_flatten_of_all_ne_nil hBs_ne hBs_all]
      have h2 : Bs.head hBs_ne = blocks ⟨0, hNpos⟩ := by
        rw [List.head_eq_getElem]
        simp [Bs]
      simp [h2]
    rw [hlast_eq, hhead_eq]
    have hwrap : (⟨N - 1, by omega⟩ : Fin N) + 1 = ⟨0, hNpos⟩ := by
      apply Fin.ext
      by_cases hN1 : N = 1
      · have hlt1 : ((⟨N - 1, by omega⟩ : Fin N) + 1).1 < 1 :=
          Nat.lt_of_lt_of_eq ((⟨N - 1, by omega⟩ : Fin N) + 1).2 hN1
        exact Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hlt1)
      · rw [Fin.val_add, fin_val_one_of_gt (by omega)]
        have : N - 1 + 1 = N := by omega
        rw [this, Nat.mod_self]
    have hl := hlink ⟨N - 1, by omega⟩
    rwa [hwrap] at hl

/-- In `cycleGraph N` (`N ≥ 3`), an edge `{a, b}` appears as a consecutive cyclic
pair `(k, k + 1)` in either direction for a unique `k : Fin N`. -/
private lemma cycleGraph_unique_step {N : ℕ} (hN : 3 ≤ N) (a b : Fin N)
    (hab : (SimpleGraph.cycleGraph N).Adj a b) :
    let _ : NeZero N := ⟨by omega⟩
    ∃! k : Fin N, (k = a ∧ k + 1 = b) ∨ (k = b ∧ k + 1 = a) := by
  let _ : NeZero N := ⟨by omega⟩
  have hval := (cycleGraph_adj_iff_val hN a b).mp hab
  have h1_lt : 1 < N := by omega
  have hsucc_iff : ∀ x y : Fin N, x + 1 = y ↔ (x.1 + 1 = y.1 ∨ (x.1 = N - 1 ∧ y.1 = 0)) := by
    intro x y
    constructor
    · intro h
      have hv := congrArg Fin.val h
      rw [Fin.val_add, fin_val_one_of_gt h1_lt] at hv
      by_cases hx : x.1 + 1 < N
      · left; rw [Nat.mod_eq_of_lt hx] at hv; exact hv
      · right
        have hxlast : x.1 = N - 1 := by omega
        rw [hxlast] at hv
        have : N - 1 + 1 = N := by omega
        rw [this, Nat.mod_self] at hv
        exact ⟨hxlast, hv.symm⟩
    · intro h
      apply Fin.ext
      rw [Fin.val_add, fin_val_one_of_gt h1_lt]
      rcases h with h1 | ⟨hx, hy⟩
      · rw [h1, Nat.mod_eq_of_lt y.2]
      · rw [hx, hy]
        have : N - 1 + 1 = N := by omega
        rw [this, Nat.mod_self]
  have hnot_both : ¬ (a + 1 = b ∧ b + 1 = a) := by
    rintro ⟨h1, h2⟩
    have h1' := (hsucc_iff a b).mp h1
    have h2' := (hsucc_iff b a).mp h2
    omega
  rcases hval with h1 | h2 | ⟨ha0, hbN⟩ | ⟨haN, hb0⟩
  · have hab' : a + 1 = b := (hsucc_iff a b).mpr (Or.inl h1)
    refine ⟨a, Or.inl ⟨rfl, hab'⟩, ?_⟩
    rintro k (⟨hk, _⟩ | ⟨hk, hba⟩)
    · exact hk
    · rw [hk] at hba; exact absurd ⟨hab', hba⟩ hnot_both
  · have hba' : b + 1 = a := (hsucc_iff b a).mpr (Or.inl h2)
    refine ⟨b, Or.inr ⟨rfl, hba'⟩, ?_⟩
    rintro k (⟨hk, hab'⟩ | ⟨hk, _⟩)
    · rw [hk] at hab'; exact absurd ⟨hab', hba'⟩ hnot_both
    · exact hk
  · have hba' : b + 1 = a := (hsucc_iff b a).mpr (Or.inr ⟨hbN, ha0⟩)
    refine ⟨b, Or.inr ⟨rfl, hba'⟩, ?_⟩
    rintro k (⟨hk, hab'⟩ | ⟨hk, _⟩)
    · rw [hk] at hab'; exact absurd ⟨hab', hba'⟩ hnot_both
    · exact hk
  · have hab' : a + 1 = b := (hsucc_iff a b).mpr (Or.inr ⟨haN, hb0⟩)
    refine ⟨a, Or.inl ⟨rfl, hab'⟩, ?_⟩
    rintro k (⟨hk, _⟩ | ⟨hk, hba⟩)
    · exact hk
    · rw [hk] at hba; exact absurd ⟨hab', hba⟩ hnot_both

/-! ## Row-Pair Collapse Map & Lifted Cycles -/

/-- Map a row of `Fin (m + 2)` to its base row in `Fin m` (`0, 1, 2 ↦ 0`, `r ≥ 3 ↦ r - 2`). -/
private def baseRow {m : ℕ} (hm : 3 ≤ m) (r : Fin (m + 2)) : Fin m :=
  if r.1 ≤ 2 then ⟨0, by omega⟩ else ⟨r.1 - 2, by omega⟩

/-- Shift an old row of `Fin m` into `Fin (m + 2)` (`0 ↦ 0`, `r ≥ 1 ↦ r + 2`). -/
private def shiftRow {m : ℕ} (r : Fin m) : Fin (m + 2) :=
  if r.1 = 0 then ⟨0, by omega⟩ else ⟨r.1 + 2, by omega⟩

private lemma shiftRow_injective {m : ℕ} : Function.Injective (@shiftRow m) := by
  intro r₁ r₂ h
  unfold shiftRow at h
  apply Fin.ext
  split_ifs at h with h1 h2 h2
  · omega
  · have := congrArg Fin.val h; simp at this
  · have := congrArg Fin.val h; simp at this
  · have := congrArg Fin.val h; simp at this; omega

/-- Collapse a row pair in `Fin (m + 2)` to the corresponding row pair in `Fin m`
used to color all edges of `C_{m + 2} □ H` from `C_m □ H`. -/
private def mapRowPair {m : ℕ} (hm : 3 ≤ m) (r₁ r₂ : Fin (m + 2)) : Fin m × Fin m :=
  if r₁.1 = r₂.1 then
    (baseRow hm r₁, baseRow hm r₁)
  else if (r₁.1 = 0 ∧ r₂.1 = 1) ∨ (r₁.1 = 2 ∧ r₂.1 = 3) then
    (⟨0, by omega⟩, ⟨1, by omega⟩)
  else if (r₁.1 = 1 ∧ r₂.1 = 0) ∨ (r₁.1 = 3 ∧ r₂.1 = 2) then
    (⟨1, by omega⟩, ⟨0, by omega⟩)
  else if (r₁.1 = 1 ∧ r₂.1 = 2) ∨ (r₁.1 = m + 1 ∧ r₂.1 = 0) then
    (⟨m - 1, by omega⟩, ⟨0, by omega⟩)
  else if (r₁.1 = 2 ∧ r₂.1 = 1) ∨ (r₁.1 = 0 ∧ r₂.1 = m + 1) then
    (⟨0, by omega⟩, ⟨m - 1, by omega⟩)
  else
    (⟨r₁.1 - 2, by omega⟩, ⟨r₂.1 - 2, by omega⟩)

private lemma mapRowPair_self {m : ℕ} (hm : 3 ≤ m) (r : Fin (m + 2)) :
    mapRowPair hm r r = (baseRow hm r, baseRow hm r) := by
  unfold mapRowPair; simp

private lemma mapRowPair_of_01 {m : ℕ} (hm : 3 ≤ m) {r₁ r₂ : Fin (m + 2)}
    (h : (r₁.1 = 0 ∧ r₂.1 = 1) ∨ (r₁.1 = 2 ∧ r₂.1 = 3)) :
    mapRowPair hm r₁ r₂ = (⟨0, by omega⟩, ⟨1, by omega⟩) := by
  unfold mapRowPair
  have hne : r₁.1 ≠ r₂.1 := by omega
  simp only [hne, h, ↓reduceIte]

private lemma mapRowPair_of_10 {m : ℕ} (hm : 3 ≤ m) {r₁ r₂ : Fin (m + 2)}
    (h : (r₁.1 = 1 ∧ r₂.1 = 0) ∨ (r₁.1 = 3 ∧ r₂.1 = 2)) :
    mapRowPair hm r₁ r₂ = (⟨1, by omega⟩, ⟨0, by omega⟩) := by
  unfold mapRowPair
  have hne : r₁.1 ≠ r₂.1 := by omega
  have h1 : ¬ ((r₁.1 = 0 ∧ r₂.1 = 1) ∨ (r₁.1 = 2 ∧ r₂.1 = 3)) := by omega
  simp only [hne, h1, h, ↓reduceIte]

private lemma mapRowPair_of_12 {m : ℕ} (hm : 3 ≤ m) {r₁ r₂ : Fin (m + 2)}
    (h : (r₁.1 = 1 ∧ r₂.1 = 2) ∨ (r₁.1 = m + 1 ∧ r₂.1 = 0)) :
    mapRowPair hm r₁ r₂ = (⟨m - 1, by omega⟩, ⟨0, by omega⟩) := by
  unfold mapRowPair
  have hne : r₁.1 ≠ r₂.1 := by omega
  have h1 : ¬ ((r₁.1 = 0 ∧ r₂.1 = 1) ∨ (r₁.1 = 2 ∧ r₂.1 = 3)) := by omega
  have h2 : ¬ ((r₁.1 = 1 ∧ r₂.1 = 0) ∨ (r₁.1 = 3 ∧ r₂.1 = 2)) := by omega
  simp only [hne, h1, h2, h, ↓reduceIte]

private lemma mapRowPair_of_21 {m : ℕ} (hm : 3 ≤ m) {r₁ r₂ : Fin (m + 2)}
    (h : (r₁.1 = 2 ∧ r₂.1 = 1) ∨ (r₁.1 = 0 ∧ r₂.1 = m + 1)) :
    mapRowPair hm r₁ r₂ = (⟨0, by omega⟩, ⟨m - 1, by omega⟩) := by
  unfold mapRowPair
  have hne : r₁.1 ≠ r₂.1 := by omega
  have h1 : ¬ ((r₁.1 = 0 ∧ r₂.1 = 1) ∨ (r₁.1 = 2 ∧ r₂.1 = 3)) := by omega
  have h2 : ¬ ((r₁.1 = 1 ∧ r₂.1 = 0) ∨ (r₁.1 = 3 ∧ r₂.1 = 2)) := by omega
  have h3 : ¬ ((r₁.1 = 1 ∧ r₂.1 = 2) ∨ (r₁.1 = m + 1 ∧ r₂.1 = 0)) := by omega
  simp only [hne, h1, h2, h3, h, ↓reduceIte]

private lemma mapRowPair_of_ge3 {m : ℕ} (hm : 3 ≤ m) {r₁ r₂ : Fin (m + 2)}
    (hne : r₁.1 ≠ r₂.1) (h1 : 3 ≤ r₁.1) (h2 : 3 ≤ r₂.1) :
    mapRowPair hm r₁ r₂ = (⟨r₁.1 - 2, by omega⟩, ⟨r₂.1 - 2, by omega⟩) := by
  unfold mapRowPair
  have c1 : ¬ ((r₁.1 = 0 ∧ r₂.1 = 1) ∨ (r₁.1 = 2 ∧ r₂.1 = 3)) := by omega
  have c2 : ¬ ((r₁.1 = 1 ∧ r₂.1 = 0) ∨ (r₁.1 = 3 ∧ r₂.1 = 2)) := by omega
  have c3 : ¬ ((r₁.1 = 1 ∧ r₂.1 = 2) ∨ (r₁.1 = m + 1 ∧ r₂.1 = 0)) := by omega
  have c4 : ¬ ((r₁.1 = 2 ∧ r₂.1 = 1) ∨ (r₁.1 = 0 ∧ r₂.1 = m + 1)) := by omega
  simp only [hne, c1, c2, c3, c4, ↓reduceIte]

private lemma mapRowPair_swap {m : ℕ} (hm : 3 ≤ m) (r₁ r₂ : Fin (m + 2)) :
    mapRowPair hm r₂ r₁ = (mapRowPair hm r₁ r₂).swap := by
  by_cases heq : r₁.1 = r₂.1
  · have h : r₁ = r₂ := Fin.ext heq
    subst h
    rw [mapRowPair_self]; rfl
  · by_cases c1 : (r₁.1 = 0 ∧ r₂.1 = 1) ∨ (r₁.1 = 2 ∧ r₂.1 = 3)
    · rw [mapRowPair_of_01 hm c1, mapRowPair_of_10 hm (by omega)]; rfl
    · by_cases c2 : (r₁.1 = 1 ∧ r₂.1 = 0) ∨ (r₁.1 = 3 ∧ r₂.1 = 2)
      · rw [mapRowPair_of_10 hm c2, mapRowPair_of_01 hm (by omega)]; rfl
      · by_cases c3 : (r₁.1 = 1 ∧ r₂.1 = 2) ∨ (r₁.1 = m + 1 ∧ r₂.1 = 0)
        · rw [mapRowPair_of_12 hm c3, mapRowPair_of_21 hm (by omega)]; rfl
        · by_cases c4 : (r₁.1 = 2 ∧ r₂.1 = 1) ∨ (r₁.1 = 0 ∧ r₂.1 = m + 1)
          · rw [mapRowPair_of_21 hm c4, mapRowPair_of_12 hm (by omega)]; rfl
          · have hne' : r₂.1 ≠ r₁.1 := Ne.symm heq
            have d1 : ¬ ((r₂.1 = 0 ∧ r₁.1 = 1) ∨ (r₂.1 = 2 ∧ r₁.1 = 3)) := by omega
            have d2 : ¬ ((r₂.1 = 1 ∧ r₁.1 = 0) ∨ (r₂.1 = 3 ∧ r₁.1 = 2)) := by omega
            have d3 : ¬ ((r₂.1 = 1 ∧ r₁.1 = 2) ∨ (r₂.1 = m + 1 ∧ r₁.1 = 0)) := by omega
            have d4 : ¬ ((r₂.1 = 2 ∧ r₁.1 = 1) ∨ (r₂.1 = 0 ∧ r₁.1 = m + 1)) := by omega
            unfold mapRowPair
            simp only [heq, hne', c1, c2, c3, c4, d1, d2, d3, d4, ↓reduceIte]
            rfl

private lemma mapRowPair_boxProd_adj {V : Type*} {m : ℕ} (hm : 3 ≤ m)
    {H : SimpleGraph V} {a b : Fin (m + 2) × V}
    (hadj : (SimpleGraph.cycleGraph (m + 2) □ H).Adj a b) :
    (SimpleGraph.cycleGraph m □ H).Adj ((mapRowPair hm a.1 b.1).1, a.2) ((mapRowPair hm a.1 b.1).2, b.2) := by
  rcases a with ⟨r₁, u⟩
  rcases b with ⟨r₂, v⟩
  simp only [SimpleGraph.boxProd_adj] at hadj ⊢
  rcases hadj with ⟨hcyc, rfl⟩ | ⟨hH, rfl⟩
  · left
    refine ⟨?_, rfl⟩
    have hval := (cycleGraph_adj_iff_val (by omega) r₁ r₂).mp hcyc
    have hne : r₁.1 ≠ r₂.1 := fun h => (SimpleGraph.cycleGraph (m + 2)).ne_of_adj hcyc (Fin.ext h)
    have hr1_lt := r₁.2
    have hr2_lt := r₂.2
    rw [cycleGraph_adj_iff_val hm]
    by_cases c1 : (r₁.1 = 0 ∧ r₂.1 = 1) ∨ (r₁.1 = 2 ∧ r₂.1 = 3)
    · rw [mapRowPair_of_01 hm c1]; left; rfl
    · by_cases c2 : (r₁.1 = 1 ∧ r₂.1 = 0) ∨ (r₁.1 = 3 ∧ r₂.1 = 2)
      · rw [mapRowPair_of_10 hm c2]; right; left; rfl
      · by_cases c3 : (r₁.1 = 1 ∧ r₂.1 = 2) ∨ (r₁.1 = m + 1 ∧ r₂.1 = 0)
        · rw [mapRowPair_of_12 hm c3]; right; right; right; exact ⟨rfl, rfl⟩
        · by_cases c4 : (r₁.1 = 2 ∧ r₂.1 = 1) ∨ (r₁.1 = 0 ∧ r₂.1 = m + 1)
          · rw [mapRowPair_of_21 hm c4]; right; right; left; exact ⟨rfl, rfl⟩
          · have hge1 : 3 ≤ r₁.1 := by omega
            have hge2 : 3 ≤ r₂.1 := by omega
            rw [mapRowPair_of_ge3 hm hne hge1 hge2]
            dsimp only
            rcases hval with h | h | ⟨h1, _⟩ | ⟨_, h2⟩
            · left; omega
            · right; left; omega
            · omega
            · omega
  · right
    rw [mapRowPair_self]
    exact ⟨hH, rfl⟩

/-- Local neighbor-row correspondence between `r : Fin (m + 2)` and `baseRow hm r : Fin m`. -/
private def liftNbrRow {m : ℕ} (hm : 3 ≤ m) (r : Fin (m + 2)) (q : Fin m) : Fin (m + 2) :=
  if r.1 = 0 then
    if q.1 = 0 then ⟨0, by omega⟩
    else if q.1 = 1 then ⟨1, by omega⟩
    else ⟨m + 1, by omega⟩
  else if r.1 = 1 then
    if q.1 = 0 then ⟨1, by omega⟩
    else if q.1 = 1 then ⟨0, by omega⟩
    else ⟨2, by omega⟩
  else if r.1 = 2 then
    if q.1 = 0 then ⟨2, by omega⟩
    else if q.1 = 1 then ⟨3, by omega⟩
    else ⟨1, by omega⟩
  else if r.1 = 3 then
    if q.1 = 0 then ⟨2, by omega⟩
    else ⟨q.1 + 2, by omega⟩
  else if r.1 = m + 1 then
    if q.1 = 0 then ⟨0, by omega⟩
    else ⟨q.1 + 2, by omega⟩
  else
    ⟨q.1 + 2, by omega⟩

private def projNbrRow {m : ℕ} (hm : 3 ≤ m) (r r' : Fin (m + 2)) : Fin m :=
  if r'.1 = r.1 then baseRow hm r
  else if (r.1 = 0 ∧ r'.1 = 1) ∨ (r.1 = 1 ∧ r'.1 = 0) ∨ (r.1 = 2 ∧ r'.1 = 3) then
    ⟨1, by omega⟩
  else if (r.1 = 0 ∧ r'.1 = m + 1) ∨ (r.1 = 1 ∧ r'.1 = 2) ∨ (r.1 = 2 ∧ r'.1 = 1) then
    ⟨m - 1, by omega⟩
  else if (r.1 = 3 ∧ r'.1 = 2) ∨ (r.1 = m + 1 ∧ r'.1 = 0) then
    ⟨0, by omega⟩
  else
    ⟨r'.1 - 2, by omega⟩

private lemma liftNbrRow_baseRow {m : ℕ} (hm : 3 ≤ m) (r : Fin (m + 2)) :
    liftNbrRow hm r (baseRow hm r) = r := by
  apply Fin.ext
  unfold liftNbrRow baseRow
  by_cases hr0 : r.1 = 0
  · have hle : r.1 ≤ 2 := by omega
    simp only [hle, ↓reduceIte]
    simp only [hr0, ↓reduceIte]
  · by_cases hr1 : r.1 = 1
    · have hle : r.1 ≤ 2 := by omega
      simp only [hle, ↓reduceIte]
      simp only [hr0, ↓reduceIte]
      simp only [hr1, ↓reduceIte]
    · by_cases hr2 : r.1 = 2
      · have hle : r.1 ≤ 2 := by omega
        simp only [hle, ↓reduceIte]
        simp only [hr0, hr1, ↓reduceIte]
        simp only [hr2, ↓reduceIte]
      · by_cases hr3 : r.1 = 3
        · have hnot : ¬ (r.1 ≤ 2) := by omega
          simp only [hnot, ↓reduceIte]
          simp only [hr0, hr1, hr2, ↓reduceIte]
          simp only [hr3, ↓reduceIte]
          have hne0 : ¬ (3 - 2 = 0) := by omega
          simp only [hne0, ↓reduceIte]
        · by_cases hrm : r.1 = m + 1
          · have hnot : ¬ (r.1 ≤ 2) := by omega
            simp only [hnot, ↓reduceIte]
            simp only [hr0, hr1, hr2, hr3, ↓reduceIte]
            simp only [hrm, ↓reduceIte]
            have hne0 : ¬ (m + 1 - 2 = 0) := by omega
            simp only [hne0, ↓reduceIte]
            omega
          · have hnot : ¬ (r.1 ≤ 2) := by omega
            simp only [hnot, ↓reduceIte]
            simp only [hr0, hr1, hr2, hr3, hrm, ↓reduceIte]
            omega

private lemma projNbrRow_self {m : ℕ} (hm : 3 ≤ m) (r : Fin (m + 2)) :
    projNbrRow hm r r = baseRow hm r := by
  unfold projNbrRow; simp only [↓reduceIte]

private lemma projNbrRow_of_1 {m : ℕ} (hm : 3 ≤ m) {r r' : Fin (m + 2)}
    (h : (r.1 = 0 ∧ r'.1 = 1) ∨ (r.1 = 1 ∧ r'.1 = 0) ∨ (r.1 = 2 ∧ r'.1 = 3)) :
    projNbrRow hm r r' = ⟨1, by omega⟩ := by
  unfold projNbrRow
  have hne : r'.1 ≠ r.1 := by omega
  simp only [hne, h, ↓reduceIte]

private lemma projNbrRow_of_m1 {m : ℕ} (hm : 3 ≤ m) {r r' : Fin (m + 2)}
    (h : (r.1 = 0 ∧ r'.1 = m + 1) ∨ (r.1 = 1 ∧ r'.1 = 2) ∨ (r.1 = 2 ∧ r'.1 = 1)) :
    projNbrRow hm r r' = ⟨m - 1, by omega⟩ := by
  unfold projNbrRow
  have hne : r'.1 ≠ r.1 := by omega
  have c1 : ¬ ((r.1 = 0 ∧ r'.1 = 1) ∨ (r.1 = 1 ∧ r'.1 = 0) ∨ (r.1 = 2 ∧ r'.1 = 3)) := by omega
  simp only [hne, c1, h, ↓reduceIte]

private lemma projNbrRow_of_0 {m : ℕ} (hm : 3 ≤ m) {r r' : Fin (m + 2)}
    (h : (r.1 = 3 ∧ r'.1 = 2) ∨ (r.1 = m + 1 ∧ r'.1 = 0)) :
    projNbrRow hm r r' = ⟨0, by omega⟩ := by
  unfold projNbrRow
  have hne : r'.1 ≠ r.1 := by omega
  have c1 : ¬ ((r.1 = 0 ∧ r'.1 = 1) ∨ (r.1 = 1 ∧ r'.1 = 0) ∨ (r.1 = 2 ∧ r'.1 = 3)) := by omega
  have c2 : ¬ ((r.1 = 0 ∧ r'.1 = m + 1) ∨ (r.1 = 1 ∧ r'.1 = 2) ∨ (r.1 = 2 ∧ r'.1 = 1)) := by omega
  simp only [hne, c1, c2, h, ↓reduceIte]

private lemma projNbrRow_of_ge3 {m : ℕ} (hm : 3 ≤ m) {r r' : Fin (m + 2)}
    (hne : r'.1 ≠ r.1) (h1 : 3 ≤ r.1) (h2 : 3 ≤ r'.1) :
    projNbrRow hm r r' = ⟨r'.1 - 2, by omega⟩ := by
  unfold projNbrRow
  have c1 : ¬ ((r.1 = 0 ∧ r'.1 = 1) ∨ (r.1 = 1 ∧ r'.1 = 0) ∨ (r.1 = 2 ∧ r'.1 = 3)) := by omega
  have c2 : ¬ ((r.1 = 0 ∧ r'.1 = m + 1) ∨ (r.1 = 1 ∧ r'.1 = 2) ∨ (r.1 = 2 ∧ r'.1 = 1)) := by omega
  have c3 : ¬ ((r.1 = 3 ∧ r'.1 = 2) ∨ (r.1 = m + 1 ∧ r'.1 = 0)) := by omega
  simp only [hne, c1, c2, c3, ↓reduceIte]

private lemma vert_fwd_spec {m : ℕ} (hm : 3 ≤ m) (r r' : Fin (m + 2))
    (hcyc : (SimpleGraph.cycleGraph (m + 2)).Adj r r') :
    liftNbrRow hm r (projNbrRow hm r r') = r' ∧
    (r.1 ≠ 1 → mapRowPair hm r r' = (baseRow hm r, projNbrRow hm r r')) := by
  have hval := (cycleGraph_adj_iff_val (by omega) r r').mp hcyc
  have hne : r'.1 ≠ r.1 := fun h => (SimpleGraph.cycleGraph (m + 2)).ne_of_adj hcyc (Fin.ext h.symm)
  have hr_lt := r.2
  have hr'_lt := r'.2
  have hm1_ne0 : m - 1 ≠ 0 := by omega
  have hm1_ne1 : m - 1 ≠ 1 := by omega
  by_cases hr0 : r.1 = 0
  · have hle : r.1 ≤ 2 := by omega
    rcases hval with h1 | h2 | ⟨_, h4⟩ | ⟨h3, _⟩
    · have hr'1 : r'.1 = 1 := by omega
      rw [projNbrRow_of_1 hm (Or.inl ⟨hr0, hr'1⟩)]
      refine ⟨Fin.ext (by unfold liftNbrRow; simp only [hr0, ↓reduceIte]; exact hr'1.symm),
        fun _ => by rw [mapRowPair_of_01 hm (Or.inl ⟨hr0, hr'1⟩)]; unfold baseRow; simp only [hle, ↓reduceIte]⟩
    · omega
    · have hr'm : r'.1 = m + 1 := by omega
      rw [projNbrRow_of_m1 hm (Or.inl ⟨hr0, hr'm⟩)]
      refine ⟨Fin.ext (by
        unfold liftNbrRow; simp only [hr0, hm1_ne0, hm1_ne1, ↓reduceIte]; exact hr'm.symm),
        fun _ => by rw [mapRowPair_of_21 hm (Or.inr ⟨hr0, hr'm⟩)]; unfold baseRow; simp only [hle, ↓reduceIte]⟩
    · omega
  · by_cases hr1 : r.1 = 1
    · rcases hval with h1 | h2 | ⟨h3, _⟩ | ⟨h3, _⟩
      · have hr'2 : r'.1 = 2 := by omega
        rw [projNbrRow_of_m1 hm (Or.inr (Or.inl ⟨hr1, hr'2⟩))]
        exact ⟨Fin.ext (by
          unfold liftNbrRow; simp only [hr1, hm1_ne0, hm1_ne1, ↓reduceIte]; exact hr'2.symm),
          fun h => absurd hr1 h⟩
      · have hr'0 : r'.1 = 0 := by omega
        rw [projNbrRow_of_1 hm (Or.inr (Or.inl ⟨hr1, hr'0⟩))]
        exact ⟨Fin.ext (by
          unfold liftNbrRow; simp only [hr1, ↓reduceIte]; exact hr'0.symm),
          fun h => absurd hr1 h⟩
      · omega
      · omega
    · by_cases hr2 : r.1 = 2
      · have hle : r.1 ≤ 2 := by omega
        rcases hval with h1 | h2 | ⟨h3, _⟩ | ⟨h3, _⟩
        · have hr'3 : r'.1 = 3 := by omega
          rw [projNbrRow_of_1 hm (Or.inr (Or.inr ⟨hr2, hr'3⟩))]
          refine ⟨Fin.ext (by
            unfold liftNbrRow; simp only [hr2, ↓reduceIte]; exact hr'3.symm),
            fun _ => by rw [mapRowPair_of_01 hm (Or.inr ⟨hr2, hr'3⟩)]; unfold baseRow; simp only [hle, ↓reduceIte]⟩
        · have hr'1 : r'.1 = 1 := by omega
          rw [projNbrRow_of_m1 hm (Or.inr (Or.inr ⟨hr2, hr'1⟩))]
          refine ⟨Fin.ext (by
            unfold liftNbrRow; simp only [hr2, hm1_ne0, hm1_ne1, ↓reduceIte]; exact hr'1.symm),
            fun _ => by rw [mapRowPair_of_21 hm (Or.inl ⟨hr2, hr'1⟩)]; unfold baseRow; simp only [hle, ↓reduceIte]⟩
        · omega
        · omega
      · by_cases hr3 : r.1 = 3
        · have hnot : ¬ (r.1 ≤ 2) := by omega
          rcases hval with h1 | h2 | ⟨h3, _⟩ | ⟨h3, _⟩
          · have hr'4 : r'.1 = 4 := by omega
            have hne0 : r'.1 - 2 ≠ 0 := by omega
            rw [projNbrRow_of_ge3 hm hne (by omega) (by omega)]
            refine ⟨Fin.ext (by
              unfold liftNbrRow; simp only [hr3, hne0, ↓reduceIte]
              change (r'.1 - 2) + 2 = r'.1; omega), fun _ => ?_⟩
            rw [mapRowPair_of_ge3 hm hne.symm (by omega) (by omega)]
            unfold baseRow; simp only [hnot, ↓reduceIte]
          · have hr'2 : r'.1 = 2 := by omega
            rw [projNbrRow_of_0 hm (Or.inl ⟨hr3, hr'2⟩)]
            refine ⟨Fin.ext (by
              unfold liftNbrRow; simp only [hr3, ↓reduceIte]; exact hr'2.symm), fun _ => ?_⟩
            rw [mapRowPair_of_10 hm (Or.inr ⟨hr3, hr'2⟩)]
            unfold baseRow; simp only [hnot, ↓reduceIte]
            exact Prod.ext (Fin.ext (by change 1 = r.1 - 2; omega)) rfl
          · omega
          · omega
        · by_cases hrm : r.1 = m + 1
          · have hnot : ¬ (r.1 ≤ 2) := by omega
            rcases hval with h1 | h2 | ⟨h3, _⟩ | ⟨_, h4⟩
            · omega
            · have hr'm : r'.1 = m := by omega
              have hne0 : r'.1 - 2 ≠ 0 := by omega
              rw [projNbrRow_of_ge3 hm hne (by omega) (by omega)]
              refine ⟨Fin.ext (by
                unfold liftNbrRow; simp only [hr0, hr1, hr2, hr3, ↓reduceIte]; simp only [hrm, hne0, ↓reduceIte]
                omega), fun _ => ?_⟩
              rw [mapRowPair_of_ge3 hm hne.symm (by omega) (by omega)]
              unfold baseRow; simp only [hnot, ↓reduceIte]
            · omega
            · have hr'0 : r'.1 = 0 := by omega
              rw [projNbrRow_of_0 hm (Or.inr ⟨hrm, hr'0⟩)]
              refine ⟨Fin.ext (by
                unfold liftNbrRow; simp only [hr0, hr1, hr2, hr3, ↓reduceIte]; simp only [hrm, ↓reduceIte]; exact hr'0.symm),
                fun _ => ?_⟩
              rw [mapRowPair_of_12 hm (Or.inr ⟨hrm, hr'0⟩)]
              unfold baseRow; simp only [hnot, ↓reduceIte]
              exact Prod.ext (Fin.ext (by dsimp only; omega)) rfl
          · have hnot : ¬ (r.1 ≤ 2) := by omega
            have hrge : 4 ≤ r.1 ∧ r.1 ≤ m := by omega
            have hr'ge : 3 ≤ r'.1 := by omega
            rw [projNbrRow_of_ge3 hm hne (by omega) hr'ge]
            refine ⟨Fin.ext (by
              unfold liftNbrRow; simp only [hr0, hr1, hr2, hr3, hrm, ↓reduceIte]
              omega), fun _ => ?_⟩
            rw [mapRowPair_of_ge3 hm hne.symm (by omega) hr'ge]
            unfold baseRow; simp only [hnot, ↓reduceIte]

private lemma vert_bwd_spec {m : ℕ} (hm : 3 ≤ m) (r : Fin (m + 2)) (q : Fin m)
    (hcyc : (SimpleGraph.cycleGraph m).Adj (baseRow hm r) q) :
    (SimpleGraph.cycleGraph (m + 2)).Adj r (liftNbrRow hm r q) ∧
    projNbrRow hm r (liftNbrRow hm r q) = q ∧
    (r.1 ≠ 1 → mapRowPair hm r (liftNbrRow hm r q) = (baseRow hm r, q)) := by
  have hval := (cycleGraph_adj_iff_val hm (baseRow hm r) q).mp hcyc
  have hr_lt := r.2
  have hq_lt := q.2
  have hstep : ∀ (r' : Fin (m + 2)),
      liftNbrRow hm r q = r' →
      (SimpleGraph.cycleGraph (m + 2)).Adj r r' →
      projNbrRow hm r r' = q →
      (SimpleGraph.cycleGraph (m + 2)).Adj r (liftNbrRow hm r q) ∧
      projNbrRow hm r (liftNbrRow hm r q) = q ∧
      (r.1 ≠ 1 → mapRowPair hm r (liftNbrRow hm r q) = (baseRow hm r, q)) := by
    intro r' hl hadj hp
    rw [hl]
    refine ⟨hadj, hp, fun hne1 => ?_⟩
    rw [(vert_fwd_spec hm r r' hadj).2 hne1, hp]
  by_cases hr0 : r.1 = 0
  · have hle : r.1 ≤ 2 := by omega
    have hb : (baseRow hm r).1 = 0 := by unfold baseRow; simp only [hle, ↓reduceIte]
    rcases hval with h1 | h2 | ⟨_, h4⟩ | ⟨h3, _⟩
    · have hq1 : q.1 = 1 := by omega
      have hq0 : q.1 ≠ 0 := by omega
      exact hstep ⟨1, by omega⟩
        (by unfold liftNbrRow; simp only [hr0, hq0, ↓reduceIte]; simp only [hq1, ↓reduceIte])
        ((cycleGraph_adj_iff_val (by omega) ..).mpr (Or.inl (by change r.1 + 1 = 1; omega)))
        (by rw [projNbrRow_of_1 hm (Or.inl ⟨hr0, rfl⟩)]; exact Fin.ext hq1.symm)
    · omega
    · have hqm : q.1 = m - 1 := by omega
      have hq0 : q.1 ≠ 0 := by omega
      have hq1 : q.1 ≠ 1 := by omega
      exact hstep ⟨m + 1, by omega⟩
        (by unfold liftNbrRow; simp only [hr0, hq0, hq1, ↓reduceIte])
        ((cycleGraph_adj_iff_val (by omega) ..).mpr (Or.inr (Or.inr (Or.inl ⟨hr0, by change m + 1 = m + 2 - 1; omega⟩))))
        (by rw [projNbrRow_of_m1 hm (Or.inl ⟨hr0, rfl⟩)]; exact Fin.ext hqm.symm)
    · omega
  · by_cases hr1 : r.1 = 1
    · have hle : r.1 ≤ 2 := by omega
      have hb : (baseRow hm r).1 = 0 := by unfold baseRow; simp only [hle, ↓reduceIte]
      rcases hval with h1 | h2 | ⟨_, h4⟩ | ⟨h3, _⟩
      · have hq1 : q.1 = 1 := by omega
        have hq0 : q.1 ≠ 0 := by omega
        exact hstep ⟨0, by omega⟩
          (by unfold liftNbrRow; simp only [hr0, ↓reduceIte]; simp only [hr1, hq0, ↓reduceIte]; simp only [hq1, ↓reduceIte])
          ((cycleGraph_adj_iff_val (by omega) ..).mpr (Or.inr (Or.inl (by change 0 + 1 = r.1; omega))))
          (by rw [projNbrRow_of_1 hm (Or.inr (Or.inl ⟨hr1, rfl⟩))]; exact Fin.ext hq1.symm)
      · omega
      · have hqm : q.1 = m - 1 := by omega
        have hq0 : q.1 ≠ 0 := by omega
        have hq1 : q.1 ≠ 1 := by omega
        exact hstep ⟨2, by omega⟩
          (by unfold liftNbrRow; simp only [hr0, ↓reduceIte]; simp only [hr1, hq0, hq1, ↓reduceIte])
          ((cycleGraph_adj_iff_val (by omega) ..).mpr (Or.inl (by change r.1 + 1 = 2; omega)))
          (by rw [projNbrRow_of_m1 hm (Or.inr (Or.inl ⟨hr1, rfl⟩))]; exact Fin.ext hqm.symm)
      · omega
    · by_cases hr2 : r.1 = 2
      · have hle : r.1 ≤ 2 := by omega
        have hb : (baseRow hm r).1 = 0 := by unfold baseRow; simp only [hle, ↓reduceIte]
        rcases hval with h1 | h2 | ⟨_, h4⟩ | ⟨h3, _⟩
        · have hq1 : q.1 = 1 := by omega
          have hq0 : q.1 ≠ 0 := by omega
          exact hstep ⟨3, by omega⟩
            (by unfold liftNbrRow; simp only [hr0, hr1, ↓reduceIte]; simp only [hr2, hq0, ↓reduceIte]; simp only [hq1, ↓reduceIte])
            ((cycleGraph_adj_iff_val (by omega) ..).mpr (Or.inl (by change r.1 + 1 = 3; omega)))
            (by rw [projNbrRow_of_1 hm (Or.inr (Or.inr ⟨hr2, rfl⟩))]; exact Fin.ext hq1.symm)
        · omega
        · have hqm : q.1 = m - 1 := by omega
          have hq0 : q.1 ≠ 0 := by omega
          have hq1 : q.1 ≠ 1 := by omega
          exact hstep ⟨1, by omega⟩
            (by unfold liftNbrRow; simp only [hr0, hr1, ↓reduceIte]; simp only [hr2, hq0, hq1, ↓reduceIte])
            ((cycleGraph_adj_iff_val (by omega) ..).mpr (Or.inr (Or.inl (by change 1 + 1 = r.1; omega))))
            (by rw [projNbrRow_of_m1 hm (Or.inr (Or.inr ⟨hr2, rfl⟩))]; exact Fin.ext hqm.symm)
        · omega
      · by_cases hr3 : r.1 = 3
        · have hnot : ¬ (r.1 ≤ 2) := by omega
          have hb : (baseRow hm r).1 = 1 := by unfold baseRow; simp only [hnot, ↓reduceIte]; omega
          rcases hval with h1 | h2 | ⟨h3, _⟩ | ⟨h3, _⟩
          · have hq2 : q.1 = 2 := by omega
            have hq0 : q.1 ≠ 0 := by omega
            exact hstep ⟨4, by omega⟩
              (Fin.ext (by unfold liftNbrRow; simp only [hr0, hr1, hr2, ↓reduceIte]; simp only [hr3, hq0, ↓reduceIte]; omega))
              ((cycleGraph_adj_iff_val (by omega) ..).mpr (Or.inl (by change r.1 + 1 = 4; omega)))
              (by rw [projNbrRow_of_ge3 hm (by change 4 ≠ r.1; omega) (by omega) (by simp)]; exact Fin.ext (by change 4 - 2 = q.1; omega))
          · have hq0 : q.1 = 0 := by omega
            exact hstep ⟨2, by omega⟩
              (by unfold liftNbrRow; simp only [hr0, hr1, hr2, ↓reduceIte]; simp only [hr3, hq0, ↓reduceIte])
              ((cycleGraph_adj_iff_val (by omega) ..).mpr (Or.inr (Or.inl (by change 2 + 1 = r.1; omega))))
              (by rw [projNbrRow_of_0 hm (Or.inl ⟨hr3, rfl⟩)]; exact Fin.ext hq0.symm)
          · omega
          · omega
        · by_cases hrm : r.1 = m + 1
          · have hnot : ¬ (r.1 ≤ 2) := by omega
            have hb : (baseRow hm r).1 = m - 1 := by
              unfold baseRow; simp only [hnot, ↓reduceIte]; omega
            rcases hval with h1 | h2 | ⟨h3, _⟩ | ⟨_, h4⟩
            · omega
            · have hqm : q.1 = m - 2 := by omega
              have hq0 : q.1 ≠ 0 := by omega
              exact hstep ⟨m, by omega⟩
                (Fin.ext (by unfold liftNbrRow; simp only [hr0, hr1, hr2, hr3, ↓reduceIte]; simp only [hrm, hq0, ↓reduceIte]; omega))
                ((cycleGraph_adj_iff_val (by omega) ..).mpr (Or.inr (Or.inl (by change m + 1 = r.1; omega))))
                (by rw [projNbrRow_of_ge3 hm (by change m ≠ r.1; omega) (by omega) (by omega)]; exact Fin.ext (by change m - 2 = q.1; omega))
            · omega
            · have hq0 : q.1 = 0 := by omega
              exact hstep ⟨0, by omega⟩
                (by unfold liftNbrRow; simp only [hr0, hr1, hr2, hr3, ↓reduceIte]; simp only [hrm, hq0, ↓reduceIte])
                ((cycleGraph_adj_iff_val (by omega) ..).mpr (Or.inr (Or.inr (Or.inr ⟨by omega, rfl⟩))))
                (by rw [projNbrRow_of_0 hm (Or.inr ⟨hrm, rfl⟩)]; exact Fin.ext hq0.symm)
          · have hnot : ¬ (r.1 ≤ 2) := by omega
            have hb : (baseRow hm r).1 = r.1 - 2 := by unfold baseRow; simp only [hnot, ↓reduceIte]
            have hqge : 1 ≤ q.1 := by omega
            exact hstep ⟨q.1 + 2, by omega⟩
              (by unfold liftNbrRow; simp only [hr0, hr1, hr2, hr3, hrm, ↓reduceIte])
              ((cycleGraph_adj_iff_val (by omega) ..).mpr (by dsimp only; omega))
              (by rw [projNbrRow_of_ge3 hm (by dsimp only; omega) (by omega) (by dsimp only; omega)]; exact Fin.ext (by dsimp only; omega))

/-- The lifted cycle subgraph on `C_{m + 2} □ H` for color `c : Fin (s + 1)`. -/
private def liftedCycle {V : Type*} [Fintype V] {m s : ℕ} (hm : 3 ≤ m)
    {H : SimpleGraph V} {S₀ : Finset V} {F₀ : Equiv.Perm V}
    (hrow : PureRow0ProductDecomp m s hm H S₀ F₀) (c : Fin (s + 1)) :
    SimpleGraph (Fin (m + 2) × V) where
  Adj a b :=
    (SimpleGraph.cycleGraph (m + 2) □ H).Adj a b ∧
    let p := mapRowPair hm a.1 b.1
    (hrow.decomp.cycles c).Adj (p.1, a.2) (p.2, b.2)
  symm := ⟨fun a b ⟨hG, hC⟩ => by
    refine ⟨hG.symm, ?_⟩
    rw [mapRowPair_swap hm a.1 b.1]
    exact hC.symm⟩
  loopless := ⟨fun a ⟨hG, _⟩ => (SimpleGraph.cycleGraph (m + 2) □ H).loopless.irrefl a hG⟩

private lemma cycle_le_boxProd {V : Type*} [Fintype V] {m s : ℕ} (hm : 3 ≤ m)
    {H : SimpleGraph V} {S₀ : Finset V} {F₀ : Equiv.Perm V}
    (hrow : PureRow0ProductDecomp m s hm H S₀ F₀) (c : Fin (s + 1)) :
    hrow.decomp.cycles c ≤ SimpleGraph.cycleGraph m □ H := by
  have hle : hrow.decomp.cycles c ≤ ⨆ c', hrow.decomp.cycles c' := le_iSup hrow.decomp.cycles c
  rwa [hrow.decomp.iSup_eq] at hle

/-- Every vertex `(r, u)` in `liftedCycle hrow c` has exact degree `2` via local
covering bijection with `(baseRow hm r, u)` in `hrow.decomp.cycles c`. -/
private lemma liftedCycle_neighborSet_ncard {V : Type*} [Fintype V] {m s : ℕ} (hm : 3 ≤ m)
    {H : SimpleGraph V} {S₀ : Finset V} {F₀ : Equiv.Perm V}
    (hrow : PureRow0ProductDecomp m s hm H S₀ F₀) (c : Fin (s + 1))
    (a : Fin (m + 2) × V) :
    ((liftedCycle hm hrow c).neighborSet a).ncard = 2 := by
  rcases a with ⟨r, u⟩
  let r₀ := baseRow hm r
  let fwd : Fin (m + 2) × V → Fin m × V := fun b => (projNbrRow hm r b.1, b.2)
  let bwd : Fin m × V → Fin (m + 2) × V := fun x => (liftNbrRow hm r x.1, x.2)
  have hmap_fwd : ∀ b ∈ (liftedCycle hm hrow c).neighborSet (r, u),
      fwd b ∈ (hrow.decomp.cycles c).neighborSet (r₀, u) := by
    rintro ⟨r', v⟩ ⟨hG, hC⟩
    change (hrow.decomp.cycles c).Adj (r₀, u) (projNbrRow hm r r', v)
    simp only [SimpleGraph.boxProd_adj] at hG
    rcases hG with ⟨hcyc, rfl⟩ | ⟨_, rfl⟩
    · change (hrow.decomp.cycles c).Adj ((mapRowPair hm r r').1, u) ((mapRowPair hm r r').2, u) at hC
      by_cases hr1 : r.1 = 1
      · have hle : r.1 ≤ 2 := by omega
        have hr0 : r₀ = ⟨0, by omega⟩ := by unfold r₀ baseRow; simp only [hle, ↓reduceIte]
        have hval := (cycleGraph_adj_iff_val (by omega) r r').mp hcyc
        rw [hr0]
        rcases hval with h1 | h2 | ⟨h3, _⟩ | ⟨h3, _⟩
        · have hr'2 : r'.1 = 2 := by omega
          rw [projNbrRow_of_m1 hm (Or.inr (Or.inl ⟨hr1, hr'2⟩))]
          rw [mapRowPair_of_12 hm (Or.inl ⟨hr1, hr'2⟩)] at hC; exact hC.symm
        · have hr'0 : r'.1 = 0 := by omega
          rw [projNbrRow_of_1 hm (Or.inr (Or.inl ⟨hr1, hr'0⟩))]
          rw [mapRowPair_of_10 hm (Or.inl ⟨hr1, hr'0⟩)] at hC; exact hC.symm
        · omega
        · omega
      · rw [(vert_fwd_spec hm r r' hcyc).2 hr1] at hC
        exact hC
    · rw [projNbrRow_self]
      rw [mapRowPair_self] at hC
      exact hC
  have hmap_bwd : ∀ x ∈ (hrow.decomp.cycles c).neighborSet (r₀, u),
      bwd x ∈ (liftedCycle hm hrow c).neighborSet (r, u) := by
    rintro ⟨q, v⟩ hCx
    change (hrow.decomp.cycles c).Adj (r₀, u) (q, v) at hCx
    have hGx : (SimpleGraph.cycleGraph m □ H).Adj (r₀, u) (q, v) :=
      cycle_le_boxProd hm hrow c hCx
    simp only [SimpleGraph.boxProd_adj] at hGx
    rcases hGx with ⟨hcyc, rfl⟩ | ⟨hH, hq⟩
    · obtain ⟨hcyc', _, hmp_ne1⟩ := vert_bwd_spec hm r q hcyc
      refine ⟨Or.inl ⟨hcyc', rfl⟩, ?_⟩
      by_cases hr1 : r.1 = 1
      · have hle : r.1 ≤ 2 := by omega
        have hr0 : r₀ = ⟨0, by omega⟩ := by unfold r₀ baseRow; simp only [hle, ↓reduceIte]
        have hcyc0 : (SimpleGraph.cycleGraph m).Adj ⟨0, by omega⟩ q := by rwa [← hr0]
        have hval := (cycleGraph_adj_iff_val hm ⟨0, by omega⟩ q).mp hcyc0
        have hq_lt := q.2
        have hr0_ne : r.1 ≠ 0 := by omega
        rcases hval with h1 | h2 | ⟨_, h4⟩ | ⟨h3, _⟩
        · have hq1_val : q.1 = 1 := by change 0 + 1 = q.1 at h1; omega
          have hq1 : q = ⟨1, by omega⟩ := Fin.ext hq1_val
          have hq0 : q.1 ≠ 0 := by omega
          have hl : liftNbrRow hm r q = ⟨0, by omega⟩ := by
            unfold liftNbrRow; simp only [hr0_ne, ↓reduceIte]; simp only [hr1, hq0, ↓reduceIte]; simp only [hq1_val, ↓reduceIte]
          dsimp only [bwd]
          rw [hl, mapRowPair_of_10 hm (Or.inl ⟨hr1, rfl⟩)]
          rw [hr0, hq1] at hCx; exact hCx.symm
        · change q.1 + 1 = 0 at h2; omega
        · have hqm : q = ⟨m - 1, by omega⟩ := Fin.ext h4
          have hq0 : q.1 ≠ 0 := by omega
          have hq1_ne : q.1 ≠ 1 := by omega
          have hl : liftNbrRow hm r q = ⟨2, by omega⟩ := by
            unfold liftNbrRow; simp only [hr0_ne, ↓reduceIte]; simp only [hr1, hq0, hq1_ne, ↓reduceIte]
          dsimp only [bwd]
          rw [hl, mapRowPair_of_12 hm (Or.inl ⟨hr1, rfl⟩)]
          rw [hr0, hqm] at hCx; exact hCx.symm
        · change 0 = m - 1 at h3; omega
      · rw [hmp_ne1 hr1]
        exact hCx
    · have hq' : q = r₀ := hq.symm
      subst hq'
      have hl : liftNbrRow hm r r₀ = r := liftNbrRow_baseRow hm r
      refine ⟨by simpa [bwd, hl] using (Or.inr ⟨hH, rfl⟩ :
        (SimpleGraph.cycleGraph (m + 2) □ H).Adj (r, u) (r, v)), ?_⟩
      simpa [bwd, hl, mapRowPair_self] using hCx
  have hleft_inv : ∀ b ∈ (liftedCycle hm hrow c).neighborSet (r, u), bwd (fwd b) = b := by
    rintro ⟨r', v⟩ ⟨hG, _⟩
    simp only [bwd, fwd, Prod.mk.injEq, and_true]
    simp only [SimpleGraph.boxProd_adj] at hG
    rcases hG with ⟨hcyc, _⟩ | ⟨_, rfl⟩
    · exact (vert_fwd_spec hm r r' hcyc).1
    · rw [projNbrRow_self, liftNbrRow_baseRow]
  have hright_inv : ∀ x ∈ (hrow.decomp.cycles c).neighborSet (r₀, u), fwd (bwd x) = x := by
    rintro ⟨q, v⟩ hx
    simp only [fwd, bwd, Prod.mk.injEq, and_true]
    have hGx : (SimpleGraph.cycleGraph m □ H).Adj (r₀, u) (q, v) :=
      cycle_le_boxProd hm hrow c hx
    simp only [SimpleGraph.boxProd_adj] at hGx
    rcases hGx with ⟨hcyc, _⟩ | ⟨_, hq⟩
    · exact (vert_bwd_spec hm r q hcyc).2.1
    · have hq' : q = r₀ := hq.symm
      subst hq'
      rw [liftNbrRow_baseRow, projNbrRow_self]
  have hnc : ((liftedCycle hm hrow c).neighborSet (r, u)).ncard =
      ((hrow.decomp.cycles c).neighborSet (r₀, u)).ncard := by
    apply Set.ncard_congr (fun b _ => fwd b)
    · exact hmap_fwd
    · intro b₁ b₂ hb₁ hb₂ heq
      rw [← hleft_inv b₁ hb₁, ← hleft_inv b₂ hb₂, heq]
    · intro x hx
      exact ⟨bwd x, hmap_bwd x hx, hright_inv x hx⟩
  rw [hnc]
  exact isHamiltonCycleGraph_neighborSet_ncard (hrow.decomp.isCycle c) (r₀, u)

/-! ## `F₀`-Orbit Lists for Pure-Row Permutations -/

private lemma exists_pos_pow_eq {V : Type*} [Fintype V] (F : Equiv.Perm V) (u : V) :
    ∃ k : ℕ, 1 ≤ k ∧ (F ^ k) u = u := by
  classical
  have hfin : IsOfFinOrder F := isOfFinOrder_of_finite F
  refine ⟨orderOf F, Nat.succ_le_of_lt (orderOf_pos_iff.mpr hfin), ?_⟩
  rw [pow_orderOf_eq_one, Equiv.Perm.one_apply]

private noncomputable def orbitLen {V : Type*} [Fintype V] [DecidableEq V]
    (F : Equiv.Perm V) (u : V) : ℕ :=
  Nat.find (exists_pos_pow_eq F u)

private lemma orbitLen_pos {V : Type*} [Fintype V] [DecidableEq V]
    (F : Equiv.Perm V) (u : V) :
    1 ≤ orbitLen F u :=
  (Nat.find_spec (exists_pos_pow_eq F u)).1

private lemma pow_orbitLen {V : Type*} [Fintype V] [DecidableEq V]
    (F : Equiv.Perm V) (u : V) :
    (F ^ orbitLen F u) u = u :=
  (Nat.find_spec (exists_pos_pow_eq F u)).2

private lemma pow_ne_of_lt_orbitLen {V : Type*} [Fintype V] [DecidableEq V]
    (F : Equiv.Perm V) (u : V)
    {k : ℕ} (hk1 : 1 ≤ k) (hk2 : k < orbitLen F u) : (F ^ k) u ≠ u := by
  intro h
  exact Nat.find_min (exists_pos_pow_eq F u) hk2 ⟨hk1, h⟩

private noncomputable def orbitList {V : Type*} [Fintype V] [DecidableEq V]
    (F : Equiv.Perm V) (u : V) : List V :=
  (List.range (orbitLen F u)).map fun j => (F ^ j) u

private lemma orbitList_ne_nil {V : Type*} [Fintype V] [DecidableEq V]
    (F : Equiv.Perm V) (u : V) :
    orbitList F u ≠ [] := by
  have hpos := orbitLen_pos F u
  intro h
  have := congrArg List.length h
  simp [orbitList] at this
  omega

private lemma orbitList_head {V : Type*} [Fintype V] [DecidableEq V]
    (F : Equiv.Perm V) (u : V) :
    (orbitList F u).head (orbitList_ne_nil F u) = u := by
  rw [List.head_eq_getElem]
  simp [orbitList]

private lemma orbitList_getLast {V : Type*} [Fintype V] [DecidableEq V]
    (F : Equiv.Perm V) (u : V) :
    (orbitList F u).getLast (orbitList_ne_nil F u) = F.symm u := by
  have hpos := orbitLen_pos F u
  rw [List.getLast_eq_getElem]
  have hlen : (orbitList F u).length = orbitLen F u := by simp [orbitList]
  have hval : (orbitList F u)[(orbitList F u).length - 1]'(by omega) =
      (F ^ (orbitLen F u - 1)) u := by
    simp [orbitList]
  rw [hval]
  apply F.injective
  have h1 : F ((F ^ (orbitLen F u - 1)) u) = (F ^ orbitLen F u) u := by
    have : orbitLen F u = (orbitLen F u - 1) + 1 := by omega
    conv_rhs => rw [this, pow_succ', Equiv.Perm.mul_apply]
  rw [h1, pow_orbitLen, Equiv.apply_symm_apply]

private lemma orbitList_nodup {V : Type*} [Fintype V] [DecidableEq V]
    (F : Equiv.Perm V) (u : V) :
    (orbitList F u).Nodup := by
  unfold orbitList
  rw [List.nodup_map_iff_inj_on List.nodup_range]
  intro i hi j hj hij
  rw [List.mem_range] at hi hj
  by_contra hne
  wlog hlt : i < j generalizing i j
  · exact this j hj i hi hij.symm (Ne.symm hne) (by omega)
  have hsub : (F ^ (j - i)) u = u := by
    apply (F ^ i).injective
    rw [← Equiv.Perm.mul_apply, ← pow_add]
    have : i + (j - i) = j := by omega
    rw [this, hij]
  exact pow_ne_of_lt_orbitLen F u (by omega) (by omega) hsub

private lemma mem_orbitList_iff_sameCycle {V : Type*} [Fintype V] [DecidableEq V]
    (F : Equiv.Perm V) (u w : V) :
    w ∈ orbitList F u ↔ F.SameCycle u w := by
  have hk_pos := orbitLen_pos F u
  have hpow := pow_orbitLen F u
  constructor
  · intro hw
    rcases List.mem_map.mp hw with ⟨j, _, rfl⟩
    exact ⟨(j : ℤ), by simp⟩
  · rintro ⟨z, rfl⟩
    have hzm : ∀ q : ℤ, (F ^ ((orbitLen F u : ℤ) * q)) u = u := by
      intro q
      induction q using Int.induction_on with
      | zero => simp
      | succ n ih =>
        have : (orbitLen F u : ℤ) * ((n : ℤ) + 1) =
            (orbitLen F u : ℤ) * (n : ℤ) + (orbitLen F u : ℤ) := by ring
        rw [this, zpow_add, Equiv.Perm.mul_apply, zpow_natCast, hpow, ih]
      | pred n ih =>
        have : (orbitLen F u : ℤ) * (-(n : ℤ) - 1) =
            (orbitLen F u : ℤ) * (-(n : ℤ)) - (orbitLen F u : ℤ) := by ring
        rw [this, zpow_sub, Equiv.Perm.mul_apply]
        have hinv : ((F ^ (orbitLen F u : ℤ))⁻¹ : Equiv.Perm V) u = u := by
          rw [zpow_natCast]
          have h' := congrArg (fun x => ((F ^ orbitLen F u)⁻¹ : Equiv.Perm V) x) hpow
          simpa using h'.symm
        rw [hinv, ih]
    have hposZ : (0 : ℤ) < (orbitLen F u : ℤ) := by exact_mod_cast (by omega : 0 < orbitLen F u)
    have hmod_eq : z = (orbitLen F u : ℤ) * (z / (orbitLen F u : ℤ)) +
        ((z.natMod (orbitLen F u) : ℕ) : ℤ) := by
      have h1 : z % (orbitLen F u : ℤ) = ((z.natMod (orbitLen F u) : ℕ) : ℤ) := by
        rw [Int.natMod]
        exact (Int.toNat_of_nonneg (Int.emod_nonneg z (ne_of_gt hposZ))).symm
      rw [← h1]
      linarith [Int.emod_add_mul_ediv z (orbitLen F u : ℤ)]
    have hlt : z.natMod (orbitLen F u) < orbitLen F u := by
      have h1 : z % (orbitLen F u : ℤ) < (orbitLen F u : ℤ) := Int.emod_lt_of_pos z hposZ
      have h2 : 0 ≤ z % (orbitLen F u : ℤ) := Int.emod_nonneg z (ne_of_gt hposZ)
      rw [Int.natMod]; omega
    have hz_eq : (F ^ z) u = (F ^ (z.natMod (orbitLen F u))) u := by
      conv_lhs => rw [hmod_eq, add_comm, zpow_add, Equiv.Perm.mul_apply, hzm, zpow_natCast]
    rw [hz_eq]
    exact List.mem_map.mpr ⟨z.natMod (orbitLen F u), List.mem_range.mpr hlt, rfl⟩

private lemma orbitList_stepAdj_harvested {V : Type*} [Fintype V] [DecidableEq V]
    {S : Finset V} {F : Equiv.Perm V} (hF : IsPureRowPermutation S F)
    {u : V} (hu_not : F.symm u ∉ S) :
    StepAdj (harvestedGraph S F).Adj (orbitList F u) := by
  intro i hi
  have hi' : i + 1 < orbitLen F u := by simpa [orbitList] using hi
  have h1 : (orbitList F u)[i]'(by omega) = (F ^ i) u := by simp [orbitList]
  have h2 : (orbitList F u)[i + 1]'hi = (F ^ (i + 1)) u := by simp [orbitList]
  rw [h1, h2]
  have hFu_ne : F u ≠ u := by
    have := pow_ne_of_lt_orbitLen F u (k := 1) (le_refl 1) (by omega)
    simpa using this
  have hmemS : (F ^ i) u ∈ S := by
    by_contra hnotS
    obtain ⟨y, _, hyuniq⟩ := hF.2 u hFu_ne
    have hsym_same : F.SameCycle u (F.symm u) := ⟨-1, by simp⟩
    have hi_same : F.SameCycle u ((F ^ i) u) := ⟨(i : ℤ), by simp⟩
    have heq1 : F.symm u = y := hyuniq (F.symm u) ⟨hu_not, hsym_same⟩
    have heq2 : (F ^ i) u = y := hyuniq ((F ^ i) u) ⟨hnotS, hi_same⟩
    have hEq : (F ^ i) u = F.symm u := heq2.trans heq1.symm
    have hpow' : (F ^ (i + 1)) u = u := by
      rw [pow_succ', Equiv.Perm.mul_apply, hEq, Equiv.apply_symm_apply]
    exact pow_ne_of_lt_orbitLen F u (by omega) hi' hpow'
  have hnext : (F ^ (i + 1)) u = F ((F ^ i) u) := by
    rw [pow_succ', Equiv.Perm.mul_apply]
  refine ⟨?_, Or.inl ⟨hmemS, hnext⟩⟩
  rw [hnext]
  exact (hF.1 _ hmemS).symm

private lemma unique_entry_of_pureRow {V : Type*} [Fintype V] [DecidableEq V]
    {S : Finset V} {F : Equiv.Perm V} (hF : IsPureRowPermutation S F) (w : V) :
    ∃! u : V, F.symm u ∉ S ∧ w ∈ orbitList F u := by
  by_cases hfix : F w = w
  · have hw_not : w ∉ S := fun hS => hF.1 w hS hfix
    have hsym_w : F.symm w = w := F.symm_apply_eq.mpr hfix.symm
    refine ⟨w, ⟨by rwa [hsym_w], (mem_orbitList_iff_sameCycle F w w).mpr (Equiv.Perm.SameCycle.refl F w)⟩, ?_⟩
    rintro u ⟨_, hmem⟩
    have hsc := (mem_orbitList_iff_sameCycle F u w).mp hmem
    rcases hsc with ⟨z, hz⟩
    have hpow_fix : ∀ t : ℤ, (F ^ t) w = w := by
      intro t
      induction t using Int.induction_on with
      | zero => simp
      | succ n ih => rw [zpow_add, Equiv.Perm.mul_apply, zpow_one, hfix, ih]
      | pred n ih =>
        rw [zpow_sub, zpow_one, Equiv.Perm.mul_apply]
        have : (F⁻¹ : Equiv.Perm V) w = w := hsym_w
        rw [this, ih]
    have hinv : u = (F ^ (-z)) w := by
      have h1 : ((F ^ (-z)) * (F ^ z)) u = (F ^ (-z)) w := by
        rw [Equiv.Perm.mul_apply, hz]
      rw [← zpow_add, neg_add_cancel, zpow_zero, Equiv.Perm.one_apply] at h1
      exact h1
    exact hinv.trans (hpow_fix (-z))
  · obtain ⟨y, ⟨hy_not, hy_sc⟩, hy_uniq⟩ := hF.2 w hfix
    refine ⟨F y, ⟨by simpa using hy_not, ?_⟩, ?_⟩
    · rw [mem_orbitList_iff_sameCycle]
      have h1 : F.SameCycle (F y) y := ⟨-1, by simp⟩
      exact h1.trans hy_sc.symm
    · rintro u ⟨hu_not, hmem⟩
      have hsc_uw : F.SameCycle u w := (mem_orbitList_iff_sameCycle F u w).mp hmem
      have hsc_u_sym : F.SameCycle u (F.symm u) := ⟨-1, by simp⟩
      have hsc_w_sym : F.SameCycle w (F.symm u) := hsc_uw.symm.trans hsc_u_sym
      have hEq : F.symm u = y := hy_uniq (F.symm u) ⟨hu_not, hsc_w_sym⟩
      exact (F.symm_apply_eq.mp hEq)

/-! ## Single Reversible Pair Step (`m → m + 2`) -/

private lemma cut_in_dark_iff {V : Type*} [Fintype V] {m s : ℕ} (hm : 3 ≤ m)
    {H : SimpleGraph V} {S₀ : Finset V} {F₀ : Equiv.Perm V}
    (hrow : PureRow0ProductDecomp m s hm H S₀ F₀) (u : V) :
    (hrow.decomp.cycles (Fin.last s)).Adj (⟨m - 1, by omega⟩, u) (⟨0, by omega⟩, u) ↔ u ∉ S₀ := by
  have hG : (SimpleGraph.cycleGraph m □ H).Adj (⟨m - 1, by omega⟩, u) (⟨0, by omega⟩, u) := by
    left; refine ⟨?_, rfl⟩
    rw [cycleGraph_adj_iff_val hm]; right; right; right; simp
  constructor
  · intro hdark huS
    let i : Fin s := hrow.lightEquiv.symm ⟨u, huS⟩
    have hlight : (hrow.decomp.cycles i.castSucc).Adj (⟨m - 1, by omega⟩, u) (⟨0, by omega⟩, u) :=
      (hrow.cut_in_light i u).mpr (by simp [i])
    have hne : i.castSucc ≠ Fin.last s := Fin.castSucc_ne_last i
    have hinf : (hrow.decomp.cycles i.castSucc ⊓ hrow.decomp.cycles (Fin.last s)).Adj
        (⟨m - 1, by omega⟩, u) (⟨0, by omega⟩, u) := ⟨hlight, hdark⟩
    rw [disjoint_iff.mp (hrow.decomp.pairwiseDisjoint hne)] at hinf
    exact hinf
  · intro hu_not
    rcases (hamiltonDecomp_adj_iff hrow.decomp _ _).mp hG with ⟨c, hc⟩
    cases c using Fin.lastCases with
    | last => exact hc
    | cast i =>
      have heq := (hrow.cut_in_light i u).mp hc
      exact absurd (heq ▸ (hrow.lightEquiv i).2) hu_not

private lemma cut_out_dark_iff {V : Type*} [Fintype V] {m s : ℕ} (hm : 3 ≤ m)
    {H : SimpleGraph V} {S₀ : Finset V} {F₀ : Equiv.Perm V}
    (hrow : PureRow0ProductDecomp m s hm H S₀ F₀) (u : V) :
    (hrow.decomp.cycles (Fin.last s)).Adj (⟨0, by omega⟩, u) (⟨1, by omega⟩, u) ↔
      F₀.symm u ∉ S₀ := by
  have hG : (SimpleGraph.cycleGraph m □ H).Adj (⟨0, by omega⟩, u) (⟨1, by omega⟩, u) := by
    left; refine ⟨?_, rfl⟩
    rw [cycleGraph_adj_iff_val hm]; left; simp
  constructor
  · intro hdark hsymS
    let i : Fin s := hrow.lightEquiv.symm ⟨F₀.symm u, hsymS⟩
    have hlight : (hrow.decomp.cycles i.castSucc).Adj (⟨0, by omega⟩, u) (⟨1, by omega⟩, u) :=
      (hrow.cut_out_light i u).mpr (by simp [i])
    have hne : i.castSucc ≠ Fin.last s := Fin.castSucc_ne_last i
    have hinf : (hrow.decomp.cycles i.castSucc ⊓ hrow.decomp.cycles (Fin.last s)).Adj
        (⟨0, by omega⟩, u) (⟨1, by omega⟩, u) := ⟨hlight, hdark⟩
    rw [disjoint_iff.mp (hrow.decomp.pairwiseDisjoint hne)] at hinf
    exact hinf
  · intro hsym_not
    rcases (hamiltonDecomp_adj_iff hrow.decomp _ _).mp hG with ⟨c, hc⟩
    cases c using Fin.lastCases with
    | last => exact hc
    | cast i =>
      have heq := (hrow.cut_out_light i u).mp hc
      have hsym : F₀.symm u = (hrow.lightEquiv i).1 := by
        rw [heq, Equiv.symm_apply_apply]
      exact absurd (hsym ▸ (hrow.lightEquiv i).2) hsym_not

/-- Common splicing engine: given a Hamilton cycle `C` on `Fin m × V` and a valid
detour list `det u` (living strictly in `{1, 2} × V`, non-empty, joining `(0, u)`
to `(3, u)`) for every Cut-`(0, 1)` edge `((0, u), (1, u))` of `C`, splicing `det u`
at every forward crossing and `(det u).reverse` at every backward crossing proves
`IsHamiltonCycleGraph (liftedCycle hm hrow c)`. -/
private lemma liftedCycle_isHamilton_of_detours {V : Type*} [Fintype V] [DecidableEq V]
    {m s : ℕ} (hm : 3 ≤ m)
    {H : SimpleGraph V} {S₀ : Finset V} {F₀ : Equiv.Perm V}
    (hrow : PureRow0ProductDecomp m s hm H S₀ F₀) (c : Fin (s + 1))
    (det : V → List (Fin (m + 2) × V))
    (hdet_ne : ∀ u, (hrow.decomp.cycles c).Adj (⟨0, by omega⟩, u) (⟨1, by omega⟩, u) →
      det u ≠ [])
    (hdet_nodup : ∀ u, (hrow.decomp.cycles c).Adj (⟨0, by omega⟩, u) (⟨1, by omega⟩, u) →
      (det u).Nodup)
    (hdet_rows : ∀ u, (hrow.decomp.cycles c).Adj (⟨0, by omega⟩, u) (⟨1, by omega⟩, u) →
      ∀ p ∈ det u, p.1.1 = 1 ∨ p.1.1 = 2)
    (hdet_head : ∀ u (hu : (hrow.decomp.cycles c).Adj (⟨0, by omega⟩, u) (⟨1, by omega⟩, u)),
      (liftedCycle hm hrow c).Adj (⟨0, by omega⟩, u) ((det u).head (hdet_ne u hu)))
    (hdet_last : ∀ u (hu : (hrow.decomp.cycles c).Adj (⟨0, by omega⟩, u) (⟨1, by omega⟩, u)),
      (liftedCycle hm hrow c).Adj ((det u).getLast (hdet_ne u hu)) (⟨3, by omega⟩, u))
    (hdet_step : ∀ u, (hrow.decomp.cycles c).Adj (⟨0, by omega⟩, u) (⟨1, by omega⟩, u) →
      StepAdj (liftedCycle hm hrow c).Adj (det u))
    (hdet_part : ∀ (r : Fin (m + 2)) (w : V), (r.1 = 1 ∨ r.1 = 2) →
      ∃! u : V, (hrow.decomp.cycles c).Adj (⟨0, by omega⟩, u) (⟨1, by omega⟩, u) ∧
        (r, w) ∈ det u) :
    IsHamiltonCycleGraph (liftedCycle hm hrow c) := by
  classical
  obtain ⟨hcardN, ⟨e⟩⟩ := hrow.decomp.isCycle c
  set N := Fintype.card (Fin m × V)
  have _ : NeZero N := ⟨by omega⟩
  have hcard_new : 3 ≤ Fintype.card (Fin (m + 2) × V) := by
    have hcardN' : 3 ≤ m * Fintype.card V := by
      simpa [N, Fintype.card_prod, Fintype.card_fin] using hcardN
    simp only [Fintype.card_prod, Fintype.card_fin]
    exact Nat.le_trans hcardN' (Nat.mul_le_mul_right (Fintype.card V) (by omega))
  let f : Fin m × V → Fin (m + 2) × V := fun p => (shiftRow p.1, p.2)
  have hf_inj : Function.Injective f := by
    intro ⟨r₁, u₁⟩ ⟨r₂, u₂⟩ h
    simp only [f, Prod.mk.injEq] at h
    exact Prod.ext (shiftRow_injective h.1) h.2
  have hshift_not12 : ∀ r : Fin m, (shiftRow r).1 ≠ 1 ∧ (shiftRow r).1 ≠ 2 := by
    intro r
    by_cases h0 : r.1 = 0
    · unfold shiftRow; simp only [h0, ↓reduceIte]
      exact ⟨by omega, by omega⟩
    · unfold shiftRow; simp only [h0, ↓reduceIte]
      exact ⟨by omega, by omega⟩
  let ins : Fin m × V → Fin m × V → List (Fin (m + 2) × V) := fun a b =>
    if a.1.1 = 0 ∧ b.1.1 = 1 ∧ a.2 = b.2 then det a.2
    else if a.1.1 = 1 ∧ b.1.1 = 0 ∧ a.2 = b.2 then (det a.2).reverse
    else []
  let blocks : Fin N → List (Fin (m + 2) × V) := fun k =>
    f (e k) :: ins (e k) (e (k + 1))
  let L' : List (Fin (m + 2) × V) := (List.finRange N).flatMap blocks
  have hstep_old : ∀ k : Fin N, (hrow.decomp.cycles c).Adj (e k) (e (k + 1)) := by
    intro k
    rw [e.map_rel_iff]
    rw [cycleGraph_adj_iff_val hcardN]
    by_cases hk : k.1 + 1 < N
    · left
      rw [Fin.val_add, fin_val_one_of_gt (by omega), Nat.mod_eq_of_lt hk]
    · right; right; right
      have hklast : k.1 = N - 1 := by omega
      refine ⟨hklast, ?_⟩
      rw [Fin.val_add, fin_val_one_of_gt (by omega), hklast]
      have : N - 1 + 1 = N := by omega
      rw [this, Nat.mod_self]
  -- Non-cut-(0,1) edge of `C` lifts directly via `f`:
  have hf_adj_of_noncut : ∀ a b : Fin m × V,
      (hrow.decomp.cycles c).Adj a b →
      ¬ (a.1.1 = 0 ∧ b.1.1 = 1 ∧ a.2 = b.2) →
      ¬ (a.1.1 = 1 ∧ b.1.1 = 0 ∧ a.2 = b.2) →
      (liftedCycle hm hrow c).Adj (f a) (f b) := by
    rintro ⟨r₁, u⟩ ⟨r₂, v⟩ hC hnot1 hnot2
    have hG : (SimpleGraph.cycleGraph m □ H).Adj (r₁, u) (r₂, v) :=
      cycle_le_boxProd hm hrow c hC
    simp only [SimpleGraph.boxProd_adj] at hG
    rcases hG with ⟨hcyc, rfl⟩ | ⟨hH, rfl⟩
    · have hval := (cycleGraph_adj_iff_val hm r₁ r₂).mp hcyc
      have hne : r₁ ≠ r₂ := (SimpleGraph.cycleGraph m).ne_of_adj hcyc
      have hne_val : r₁.1 ≠ r₂.1 := fun h => hne (Fin.ext h)
      have hr1_lt := r₁.2
      have hr2_lt := r₂.2
      have hG' : (SimpleGraph.cycleGraph (m + 2) □ H).Adj (shiftRow r₁, u) (shiftRow r₂, u) := by
        left; refine ⟨?_, rfl⟩
        rw [cycleGraph_adj_iff_val (by omega)]
        by_cases h1 : r₁.1 = 0
        · have h2 : r₂.1 ≠ 0 := by omega
          have hr2 : r₂.1 = m - 1 := by
            rcases hval with h | h | ⟨_, h⟩ | ⟨h, _⟩
            · exact absurd ⟨h1, show r₂.1 = 1 by omega, rfl⟩ hnot1
            · omega
            · exact h
            · omega
          right; right; left
          refine ⟨by unfold shiftRow; simp only [h1, ↓reduceIte], ?_⟩
          unfold shiftRow; simp only [h2, ↓reduceIte]; omega
        · by_cases h2 : r₂.1 = 0
          · have hr1 : r₁.1 = m - 1 := by
              rcases hval with h | h | ⟨h, _⟩ | ⟨h, _⟩
              · omega
              · exact absurd ⟨show r₁.1 = 1 by omega, h2, rfl⟩ hnot2
              · omega
              · exact h
            right; right; right
            refine ⟨?_, by unfold shiftRow; simp only [h2, ↓reduceIte]⟩
            unfold shiftRow; simp only [h1, ↓reduceIte]; omega
          · have hsr1 : (shiftRow r₁).1 = r₁.1 + 2 := by unfold shiftRow; simp only [h1, ↓reduceIte]
            have hsr2 : (shiftRow r₂).1 = r₂.1 + 2 := by unfold shiftRow; simp only [h2, ↓reduceIte]
            rw [hsr1, hsr2]; omega
      have hmp : mapRowPair hm (shiftRow r₁) (shiftRow r₂) = (r₁, r₂) := by
        by_cases h1 : r₁.1 = 0
        · have h2 : r₂.1 ≠ 0 := by omega
          have hr2 : r₂.1 = m - 1 := by
            rcases hval with h | h | ⟨_, h⟩ | ⟨h, _⟩
            · exact absurd ⟨h1, show r₂.1 = 1 by omega, rfl⟩ hnot1
            · omega
            · exact h
            · omega
          have hsr1 : (shiftRow r₁).1 = 0 := by unfold shiftRow; simp only [h1, ↓reduceIte]
          have hsr2 : (shiftRow r₂).1 = m + 1 := by unfold shiftRow; simp only [h2, ↓reduceIte]; omega
          rw [mapRowPair_of_21 hm (Or.inr ⟨hsr1, hsr2⟩)]
          exact Prod.ext (Fin.ext h1.symm) (Fin.ext hr2.symm)
        · by_cases h2 : r₂.1 = 0
          · have hr1 : r₁.1 = m - 1 := by
              rcases hval with h | h | ⟨h, _⟩ | ⟨h, _⟩
              · omega
              · exact absurd ⟨show r₁.1 = 1 by omega, h2, rfl⟩ hnot2
              · omega
              · exact h
            have hsr1 : (shiftRow r₁).1 = m + 1 := by unfold shiftRow; simp only [h1, ↓reduceIte]; omega
            have hsr2 : (shiftRow r₂).1 = 0 := by unfold shiftRow; simp only [h2, ↓reduceIte]
            rw [mapRowPair_of_12 hm (Or.inr ⟨hsr1, hsr2⟩)]
            exact Prod.ext (Fin.ext hr1.symm) (Fin.ext h2.symm)
          · have hsr1 : (shiftRow r₁).1 = r₁.1 + 2 := by unfold shiftRow; simp only [h1, ↓reduceIte]
            have hsr2 : (shiftRow r₂).1 = r₂.1 + 2 := by unfold shiftRow; simp only [h2, ↓reduceIte]
            rw [mapRowPair_of_ge3 hm (by omega) (by omega) (by omega)]
            exact Prod.ext (Fin.ext (by simp [hsr1])) (Fin.ext (by simp [hsr2]))
      exact ⟨hG', by rw [hmp]; exact hC⟩
    · have hG' : (SimpleGraph.cycleGraph (m + 2) □ H).Adj (shiftRow r₁, u) (shiftRow r₁, v) :=
        Or.inr ⟨hH, rfl⟩
      have hmp : mapRowPair hm (shiftRow r₁) (shiftRow r₁) = (r₁, r₁) := by
        rw [mapRowPair_self]
        have hb : baseRow hm (shiftRow r₁) = r₁ := by
          apply Fin.ext
          by_cases h1 : r₁.1 = 0
          · simp [baseRow, shiftRow, h1]
          · have hnot2 : ¬ (r₁.1 + 2 ≤ 2) := by omega
            simp [baseRow, shiftRow, h1, hnot2]
        rw [hb]
      exact ⟨hG', by rw [hmp]; exact hC⟩
  -- Every block is nonempty and satisfies `StepAdj` and cyclic linking:
  have hblk_ne : ∀ k : Fin N, blocks k ≠ [] := fun _ => List.cons_ne_nil _ _
  have hblk_step : ∀ k : Fin N, StepAdj (liftedCycle hm hrow c).Adj (blocks k) := by
    intro k
    have hC := hstep_old k
    rcases hek : e k with ⟨r₁, u⟩
    rcases hek1 : e (k + 1) with ⟨r₂, v⟩
    rw [hek, hek1] at hC
    simp only [blocks, hek, hek1, ins]
    split_ifs with h1 h2
    · rcases h1 with ⟨hr1, hr2, rfl⟩
      have hr1' : r₁ = ⟨0, by omega⟩ := Fin.ext hr1
      have hr2' : r₂ = ⟨1, by omega⟩ := Fin.ext hr2
      have hu : (hrow.decomp.cycles c).Adj (⟨0, by omega⟩, u) (⟨1, by omega⟩, u) := by
        rwa [hr1', hr2'] at hC
      have hfa : f (r₁, u) = (⟨0, by omega⟩, u) := by simp [f, shiftRow, hr1]
      rw [hfa]
      exact stepAdj_cons (fun _ => hdet_head u hu) (hdet_step u hu)
    · rcases h2 with ⟨hr1, hr2, rfl⟩
      have hr1' : r₁ = ⟨1, by omega⟩ := Fin.ext hr1
      have hr2' : r₂ = ⟨0, by omega⟩ := Fin.ext hr2
      have hu : (hrow.decomp.cycles c).Adj (⟨0, by omega⟩, u) (⟨1, by omega⟩, u) := by
        rw [hr1', hr2'] at hC; exact hC.symm
      have hfa : f (r₁, u) = (⟨3, by omega⟩, u) := by simp [f, shiftRow, hr1]
      rw [hfa]
      apply stepAdj_cons
      · intro hne_rev
        rw [List.head_reverse]
        exact (hdet_last u hu).symm
      · exact stepAdj_reverse (fun _ _ h => h.symm) (hdet_step u hu)
    · exact stepAdj_singleton _ _
  have hblk_link : ∀ k : Fin N,
      (liftedCycle hm hrow c).Adj ((blocks k).getLast (hblk_ne k))
        ((blocks (k + 1)).head (hblk_ne (k + 1))) := by
    intro k
    have hC := hstep_old k
    rcases hek : e k with ⟨r₁, u⟩
    rcases hek1 : e (k + 1) with ⟨r₂, v⟩
    rw [hek, hek1] at hC
    simp only [blocks, hek, hek1, ins, List.head_cons]
    split_ifs with h1 h2
    · rcases h1 with ⟨hr1, hr2, rfl⟩
      have hr1' : r₁ = ⟨0, by omega⟩ := Fin.ext hr1
      have hr2' : r₂ = ⟨1, by omega⟩ := Fin.ext hr2
      have hu : (hrow.decomp.cycles c).Adj (⟨0, by omega⟩, u) (⟨1, by omega⟩, u) := by
        rwa [hr1', hr2'] at hC
      have hne := hdet_ne u hu
      have hfb : f (r₂, u) = (⟨3, by omega⟩, u) := by simp [f, shiftRow, hr2]
      rw [List.getLast_cons hne, hfb]
      exact hdet_last u hu
    · rcases h2 with ⟨hr1, hr2, rfl⟩
      have hr1' : r₁ = ⟨1, by omega⟩ := Fin.ext hr1
      have hr2' : r₂ = ⟨0, by omega⟩ := Fin.ext hr2
      have hu : (hrow.decomp.cycles c).Adj (⟨0, by omega⟩, u) (⟨1, by omega⟩, u) := by
        rw [hr1', hr2'] at hC; exact hC.symm
      have hne := hdet_ne u hu
      have hne_rev : (det u).reverse ≠ [] := by simp [hne]
      have hfb : f (r₂, u) = (⟨0, by omega⟩, u) := by simp [f, shiftRow, hr2]
      rw [List.getLast_cons hne_rev, List.getLast_reverse, hfb]
      exact (hdet_head u hu).symm
    · simp only [List.getLast_singleton]
      exact hf_adj_of_noncut (r₁, u) (r₂, v) hC h1 h2
  -- Helper: unique `k : Fin N` realizing a Cut-`(0, 1)` crossing at `u`:
  have hcross_unique : ∀ u, (hrow.decomp.cycles c).Adj (⟨0, by omega⟩, u) (⟨1, by omega⟩, u) →
      ∃! k : Fin N,
        (e k = (⟨0, by omega⟩, u) ∧ e (k + 1) = (⟨1, by omega⟩, u)) ∨
        (e k = (⟨1, by omega⟩, u) ∧ e (k + 1) = (⟨0, by omega⟩, u)) := by
    intro u hu
    let a : Fin N := e.symm (⟨0, by omega⟩, u)
    let b : Fin N := e.symm (⟨1, by omega⟩, u)
    have hab : (SimpleGraph.cycleGraph N).Adj a b := by
      rw [← e.map_rel_iff]; simpa [a, b] using hu
    obtain ⟨k, hk, huniq⟩ := cycleGraph_unique_step hcardN a b hab
    refine ⟨k, ?_, ?_⟩
    · rcases hk with ⟨hk1, hk2⟩ | ⟨hk1, hk2⟩
      · left; exact ⟨by rw [hk1]; simp [a], by rw [hk2]; simp [b]⟩
      · right; exact ⟨by rw [hk1]; simp [b], by rw [hk2]; simp [a]⟩
    · rintro k' (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact huniq k' (Or.inl ⟨e.injective (by simpa [a] using h1), e.injective (by simpa [b] using h2)⟩)
      · exact huniq k' (Or.inr ⟨e.injective (by simpa [b] using h1), e.injective (by simpa [a] using h2)⟩)
  -- Membership of `p` in `ins (e k) (e (k + 1))`:
  have hmem_ins_iff : ∀ k p, p ∈ ins (e k) (e (k + 1)) ↔
      ∃ u, (hrow.decomp.cycles c).Adj (⟨0, by omega⟩, u) (⟨1, by omega⟩, u) ∧
        ((e k = (⟨0, by omega⟩, u) ∧ e (k + 1) = (⟨1, by omega⟩, u)) ∨
         (e k = (⟨1, by omega⟩, u) ∧ e (k + 1) = (⟨0, by omega⟩, u))) ∧
        p ∈ det u := by
    intro k p
    have hC := hstep_old k
    rcases hek : e k with ⟨r₁, u₁⟩
    rcases hek1 : e (k + 1) with ⟨r₂, u₂⟩
    rw [hek, hek1] at hC
    simp only [ins]
    constructor
    · intro hp
      split_ifs at hp with h1 h2
      · rcases h1 with ⟨hr1, hr2, rfl⟩
        have hr1' : r₁ = ⟨0, by omega⟩ := Fin.ext hr1
        have hr2' : r₂ = ⟨1, by omega⟩ := Fin.ext hr2
        rw [hr1', hr2'] at hC
        exact ⟨u₁, hC, Or.inl ⟨by rw [hr1'], by rw [hr2']⟩, hp⟩
      · rcases h2 with ⟨hr1, hr2, rfl⟩
        have hr1' : r₁ = ⟨1, by omega⟩ := Fin.ext hr1
        have hr2' : r₂ = ⟨0, by omega⟩ := Fin.ext hr2
        rw [hr1', hr2'] at hC
        exact ⟨u₁, hC.symm, Or.inr ⟨by rw [hr1'], by rw [hr2']⟩, List.mem_reverse.mp hp⟩
      · simp at hp
    · rintro ⟨u, _, (⟨h1, h2⟩ | ⟨h1, h2⟩), hp⟩
      · rcases Prod.mk.inj h1 with ⟨rfl, rfl⟩
        rcases Prod.mk.inj h2 with ⟨rfl, rfl⟩
        simp [hp]
      · rcases Prod.mk.inj h1 with ⟨rfl, rfl⟩
        rcases Prod.mk.inj h2 with ⟨rfl, rfl⟩
        simp [List.mem_reverse.mpr hp]
  -- Every vertex of `Fin (m + 2) × V` belongs to `L'`:
  have hmem_all : ∀ p : Fin (m + 2) × V, p ∈ L' := by
    rintro ⟨r, w⟩
    by_cases hmid : r.1 = 1 ∨ r.1 = 2
    · obtain ⟨u, ⟨hu, hmem⟩, _⟩ := hdet_part r w hmid
      obtain ⟨k, hk, _⟩ := hcross_unique u hu
      exact List.mem_flatMap.mpr ⟨k, List.mem_finRange k,
        List.mem_cons_of_mem _ ((hmem_ins_iff k (r, w)).mpr ⟨u, hu, hk, hmem⟩)⟩
    · let r₀ : Fin m := if r.1 = 0 then ⟨0, by omega⟩ else ⟨r.1 - 2, by omega⟩
      have hsr : shiftRow r₀ = r := by
        apply Fin.ext
        by_cases h0 : r.1 = 0
        · simp [shiftRow, r₀, h0]
        · have hne0 : r.1 - 2 ≠ 0 := by omega
          simp [shiftRow, r₀, h0, hne0]; omega
      let k : Fin N := e.symm (r₀, w)
      refine List.mem_flatMap.mpr ⟨k, List.mem_finRange k, List.mem_cons.mpr (Or.inl ?_)⟩
      simp [f, k, hsr]
  -- `L'` is nodup:
  have hnodup : L'.Nodup := by
    rw [List.nodup_flatMap]
    refine ⟨?_, ?_⟩
    · intro k _
      rw [List.nodup_cons]
      refine ⟨?_, ?_⟩
      · intro hmem
        rcases (hmem_ins_iff k (f (e k))).mp hmem with ⟨u, hu, _, hdet⟩
        have hrows := hdet_rows u hu (f (e k)) hdet
        have hsr := hshift_not12 (e k).1
        exact hrows.elim hsr.1 hsr.2
      · have hC := hstep_old k
        rcases hek : e k with ⟨r₁, u₁⟩
        rcases hek1 : e (k + 1) with ⟨r₂, u₂⟩
        rw [hek, hek1] at hC
        simp only [ins]
        split_ifs with h1 h2
        · rcases h1 with ⟨hr1, hr2, rfl⟩
          have hr1' : r₁ = ⟨0, by omega⟩ := Fin.ext hr1
          have hr2' : r₂ = ⟨1, by omega⟩ := Fin.ext hr2
          rw [hr1', hr2'] at hC
          exact hdet_nodup u₁ hC
        · rcases h2 with ⟨hr1, hr2, rfl⟩
          have hr1' : r₁ = ⟨1, by omega⟩ := Fin.ext hr1
          have hr2' : r₂ = ⟨0, by omega⟩ := Fin.ext hr2
          rw [hr1', hr2'] at hC
          rw [List.nodup_reverse]
          exact hdet_nodup u₁ hC.symm
        · exact List.nodup_nil
    · apply List.Pairwise.imp _ (List.nodup_finRange N)
      intro k₁ k₂ hne p hp₁ hp₂
      rcases List.mem_cons.mp hp₁ with rfl | hins₁ <;>
      rcases List.mem_cons.mp hp₂ with heq | hins₂
      · exact hne (e.injective (hf_inj heq))
      · rcases (hmem_ins_iff k₂ (f (e k₁))).mp hins₂ with ⟨u, hu, _, hdet⟩
        have hrows := hdet_rows u hu (f (e k₁)) hdet
        have hsr := hshift_not12 (e k₁).1
        exact hrows.elim hsr.1 hsr.2
      · rw [heq] at hins₁
        rcases (hmem_ins_iff k₁ (f (e k₂))).mp hins₁ with ⟨u, hu, _, hdet⟩
        have hrows := hdet_rows u hu (f (e k₂)) hdet
        have hsr := hshift_not12 (e k₂).1
        exact hrows.elim hsr.1 hsr.2
      · rcases (hmem_ins_iff k₁ p).mp hins₁ with ⟨u₁, hu₁, hk₁, hdet₁⟩
        rcases (hmem_ins_iff k₂ p).mp hins₂ with ⟨u₂, hu₂, hk₂, hdet₂⟩
        have hrows := hdet_rows u₁ hu₁ p hdet₁
        obtain ⟨u₀, _, hu_uniq⟩ := hdet_part p.1 p.2 hrows
        have hu_eq : u₁ = u₂ :=
          (hu_uniq u₁ ⟨hu₁, hdet₁⟩).trans (hu_uniq u₂ ⟨hu₂, hdet₂⟩).symm
        subst hu_eq
        obtain ⟨k₀, _, hk_uniq⟩ := hcross_unique u₁ hu₁
        exact hne ((hk_uniq k₁ hk₁).trans (hk_uniq k₂ hk₂).symm)
  exact isHamiltonCycleGraph_of_list_deg2 L' hcard_new
    (liftedCycle_neighborSet_ncard hm hrow c) hnodup hmem_all
    (flatMap_cyclic_adj blocks hblk_ne hblk_step hblk_link)

/-- Single reversible pair lift: `m → m + 2`, preserving `PureRow0ProductDecomp`. -/
private noncomputable def reversible_pair_step {V : Type} [Fintype V]
    (m s : ℕ) (hm : 3 ≤ m)
    (H : SimpleGraph V) (S₀ : Finset V) (F₀ : Equiv.Perm V)
    (hrow : PureRow0ProductDecomp m s hm H S₀ F₀) :
    PureRow0ProductDecomp (m + 2) s (by omega) H S₀ F₀ := by
  classical
  have hisCycle : ∀ c : Fin (s + 1), IsHamiltonCycleGraph (liftedCycle hm hrow c) := by
    intro c
    refine Fin.lastCases ?_ ?_ c
    · -- Dark cycle `Fin.last s`: detours are `F₀`-orbit pairs on Rows `1` and `2`.
      let det : V → List (Fin (m + 2) × V) := fun u =>
        (orbitList F₀ u).map (fun v => (⟨1, by omega⟩, v)) ++
        (orbitList F₀ u).reverse.map (fun v => (⟨2, by omega⟩, v))
      refine liftedCycle_isHamilton_of_detours hm hrow (Fin.last s) det ?_ ?_ ?_ ?_ ?_ ?_ ?_
      · intro u _
        exact List.append_ne_nil_of_left_ne_nil (by simp [orbitList_ne_nil]) _
      · intro u _
        rw [List.nodup_append]
        refine ⟨(orbitList_nodup F₀ u).map (fun _ _ h => (Prod.mk.inj h).2),
          (List.nodup_reverse.mpr (orbitList_nodup F₀ u)).map (fun _ _ h => (Prod.mk.inj h).2), ?_⟩
        intro a ha b hb heq
        rcases List.mem_map.mp ha with ⟨_, _, rfl⟩
        rcases List.mem_map.mp hb with ⟨_, _, rfl⟩
        have := congrArg (fun p => p.1.1) heq
        simp at this
      · intro u _ p hp
        rcases List.mem_append.mp hp with h1 | h2
        · rcases List.mem_map.mp h1 with ⟨_, _, rfl⟩; left; rfl
        · rcases List.mem_map.mp h2 with ⟨_, _, rfl⟩; right; rfl
      · intro u hu
        have hne1 : (orbitList F₀ u).map (fun v => ((⟨1, by omega⟩ : Fin (m + 2)), v)) ≠ [] := by
          simp [orbitList_ne_nil]
        have hhd : (det u).head (List.append_ne_nil_of_left_ne_nil hne1 _) =
            (⟨1, by omega⟩, u) := by
          simp only [det, List.head_append_of_ne_nil hne1, List.head_map, orbitList_head]
        rw [hhd]
        have hG' : (SimpleGraph.cycleGraph (m + 2) □ H).Adj (⟨0, by omega⟩, u) (⟨1, by omega⟩, u) := by
          left; refine ⟨?_, rfl⟩; rw [cycleGraph_adj_iff_val (by omega)]; left; simp
        have hmp := mapRowPair_of_01 hm (r₁ := ⟨0, by omega⟩) (r₂ := ⟨1, by omega⟩) (Or.inl ⟨rfl, rfl⟩)
        exact ⟨hG', by rw [hmp]; exact hu⟩
      · intro u hu
        have hne2 : (orbitList F₀ u).reverse.map (fun v => ((⟨2, by omega⟩ : Fin (m + 2)), v)) ≠ [] := by
          simp [orbitList_ne_nil]
        have hlst : (det u).getLast (List.append_ne_nil_of_right_ne_nil _ hne2) =
            (⟨2, by omega⟩, u) := by
          simp only [det, List.getLast_append_of_ne_nil _ hne2, List.getLast_map,
            List.getLast_reverse, orbitList_head]
        rw [hlst]
        have hG' : (SimpleGraph.cycleGraph (m + 2) □ H).Adj (⟨2, by omega⟩, u) (⟨3, by omega⟩, u) := by
          left; refine ⟨?_, rfl⟩; rw [cycleGraph_adj_iff_val (by omega)]; left; simp
        have hmp := mapRowPair_of_01 hm (r₁ := ⟨2, by omega⟩) (r₂ := ⟨3, by omega⟩) (Or.inr ⟨rfl, rfl⟩)
        exact ⟨hG', by rw [hmp]; exact hu⟩
      · intro u hu
        have hsym_not : F₀.symm u ∉ S₀ := (cut_out_dark_iff hm hrow u).mp hu
        have horb_step := orbitList_stepAdj_harvested hrow.row0.validPerm hsym_not
        have hrow_adj : ∀ (r : Fin (m + 2)), r.1 ≤ 2 → ∀ x y : V,
            (harvestedGraph S₀ F₀).Adj x y →
            (liftedCycle hm hrow (Fin.last s)).Adj (r, x) (r, y) := by
          intro r hr x y hxy
          have hG' : (SimpleGraph.cycleGraph (m + 2) □ H).Adj (r, x) (r, y) :=
            Or.inr ⟨hrow.row0.harvested_le hxy, rfl⟩
          have hmp : mapRowPair hm r r = (⟨0, by omega⟩, ⟨0, by omega⟩) := by
            rw [mapRowPair_self]; simp [baseRow, hr]
          exact ⟨hG', by rw [hmp]; exact (hrow.row0_dark_horiz x y).mpr hxy⟩
        apply stepAdj_append
        · exact stepAdj_map (fun i hi => hrow_adj ⟨1, by omega⟩ (by simp) _ _ (horb_step i hi))
        · exact stepAdj_map (stepAdj_reverse (fun _ _ h => h.symm)
            (fun i hi => hrow_adj ⟨2, by omega⟩ (by simp) _ _ (horb_step i hi)))
        · intro hne1 hne2
          have hlast1 : ((orbitList F₀ u).map fun v => ((⟨1, by omega⟩ : Fin (m + 2)), v)).getLast hne1 =
              (⟨1, by omega⟩, F₀.symm u) := by
            simp [orbitList_getLast]
          have hhead2 : ((orbitList F₀ u).reverse.map fun v => ((⟨2, by omega⟩ : Fin (m + 2)), v)).head hne2 =
              (⟨2, by omega⟩, F₀.symm u) := by
            simp [List.head_reverse, orbitList_getLast]
          rw [hlast1, hhead2]
          have hG' : (SimpleGraph.cycleGraph (m + 2) □ H).Adj
              (⟨1, by omega⟩, F₀.symm u) (⟨2, by omega⟩, F₀.symm u) := by
            left; refine ⟨?_, rfl⟩; rw [cycleGraph_adj_iff_val (by omega)]; left; simp
          have hmp := mapRowPair_of_12 hm (r₁ := ⟨1, by omega⟩) (r₂ := ⟨2, by omega⟩) (Or.inl ⟨rfl, rfl⟩)
          exact ⟨hG', by rw [hmp]; exact (cut_in_dark_iff hm hrow (F₀.symm u)).mpr hsym_not⟩
      · intro r w hmid
        obtain ⟨u, ⟨hu_not, hw_mem⟩, hu_uniq⟩ := unique_entry_of_pureRow hrow.row0.validPerm w
        refine ⟨u, ⟨(cut_out_dark_iff hm hrow u).mpr hu_not, ?_⟩, ?_⟩
        · rcases hmid with hr1 | hr2
          · have hr : r = ⟨1, by omega⟩ := Fin.ext hr1
            rw [hr]
            exact List.mem_append_left _ (List.mem_map.mpr ⟨w, hw_mem, rfl⟩)
          · have hr : r = ⟨2, by omega⟩ := Fin.ext hr2
            rw [hr]
            exact List.mem_append_right _
              (List.mem_map.mpr ⟨w, List.mem_reverse.mpr hw_mem, rfl⟩)
        · rintro u' ⟨hu'_adj, hp'⟩
          have hu'_not := (cut_out_dark_iff hm hrow u').mp hu'_adj
          have hw' : w ∈ orbitList F₀ u' := by
            rcases List.mem_append.mp hp' with h1 | h2
            · rcases List.mem_map.mp h1 with ⟨v, hv, hEq⟩
              exact (Prod.mk.inj hEq).2 ▸ hv
            · rcases List.mem_map.mp h2 with ⟨v, hv, hEq⟩
              exact (Prod.mk.inj hEq).2 ▸ List.mem_reverse.mp hv
          exact hu_uniq u' ⟨hu'_not, hw'⟩
    · -- Light cycle `i.castSucc`: unique crossing at `u₀ = F₀ (lightEquiv i).1`,
      -- detour traverses `row0.paths (lightEquiv i)` reversed on Row `1` then forward on Row `2`.
      intro i
      let x := hrow.lightEquiv i
      let u₀ : V := F₀ x.1
      obtain ⟨ep, hnV, hep0, hepLast, hepAdj⟩ := hrow.row0.isPath x
      let pathList : List V := (List.finRange (Fintype.card V)).map ep
      have hpath_ne : pathList ≠ [] := by
        intro h; have := congrArg List.length h; simp [pathList] at this; omega
      have hpath_nodup : pathList.Nodup := List.Nodup.map ep.injective (List.nodup_finRange (Fintype.card V))
      have hpath_mem : ∀ w : V, w ∈ pathList := fun w =>
        List.mem_map.mpr ⟨ep.symm w, List.mem_finRange _, ep.apply_symm_apply w⟩
      have hpath_head : pathList.head hpath_ne = x.1 := by
        rw [List.head_eq_getElem]; simp [pathList, hep0]
      have hpath_last : pathList.getLast hpath_ne = u₀ := by
        rw [List.getLast_eq_getElem]
        have hlen : pathList.length = Fintype.card V := by simp [pathList]
        have hget : pathList[pathList.length - 1]'(by omega) =
            ep ⟨Fintype.card V - 1, by omega⟩ := by
          simp [pathList]
        rw [hget, hepLast]
      have hpath_step : StepAdj (hrow.row0.paths x).Adj pathList := by
        intro j hj
        have hj' : j + 1 < Fintype.card V := by simpa [pathList] using hj
        have h1 : pathList[j]'(by omega) = ep ⟨j, by omega⟩ := by simp [pathList]
        have h2 : pathList[j + 1]'hj = ep ⟨j + 1, hj'⟩ := by simp [pathList]
        rw [h1, h2, hepAdj]
        left; rfl
      let det : V → List (Fin (m + 2) × V) := fun _ =>
        pathList.reverse.map (fun v => (⟨1, by omega⟩, v)) ++
        pathList.map (fun v => (⟨2, by omega⟩, v))
      refine liftedCycle_isHamilton_of_detours hm hrow i.castSucc det ?_ ?_ ?_ ?_ ?_ ?_ ?_
      · intro _ _
        exact List.append_ne_nil_of_left_ne_nil (by simp [hpath_ne]) _
      · intro _ _
        rw [List.nodup_append]
        refine ⟨(List.nodup_reverse.mpr hpath_nodup).map (fun _ _ h => (Prod.mk.inj h).2),
          hpath_nodup.map (fun _ _ h => (Prod.mk.inj h).2), ?_⟩
        intro a ha b hb heq
        rcases List.mem_map.mp ha with ⟨_, _, rfl⟩
        rcases List.mem_map.mp hb with ⟨_, _, rfl⟩
        have := congrArg (fun p => p.1.1) heq
        simp at this
      · intro _ _ p hp
        rcases List.mem_append.mp hp with h1 | h2
        · rcases List.mem_map.mp h1 with ⟨_, _, rfl⟩; left; rfl
        · rcases List.mem_map.mp h2 with ⟨_, _, rfl⟩; right; rfl
      · intro u hu
        have hu_eq : u = u₀ := (hrow.cut_out_light i u).mp hu
        subst hu_eq
        have hne1 : pathList.reverse.map (fun v => ((⟨1, by omega⟩ : Fin (m + 2)), v)) ≠ [] := by
          simp [hpath_ne]
        have hhd : (det u₀).head (List.append_ne_nil_of_left_ne_nil hne1 _) =
            (⟨1, by omega⟩, u₀) := by
          simp only [det, List.head_append_of_ne_nil hne1, List.head_map,
            List.head_reverse, hpath_last]
        rw [hhd]
        have hG' : (SimpleGraph.cycleGraph (m + 2) □ H).Adj (⟨0, by omega⟩, u₀) (⟨1, by omega⟩, u₀) := by
          left; refine ⟨?_, rfl⟩; rw [cycleGraph_adj_iff_val (by omega)]; left; simp
        have hmp := mapRowPair_of_01 hm (r₁ := ⟨0, by omega⟩) (r₂ := ⟨1, by omega⟩) (Or.inl ⟨rfl, rfl⟩)
        exact ⟨hG', by rw [hmp]; exact hu⟩
      · intro u hu
        have hu_eq : u = u₀ := (hrow.cut_out_light i u).mp hu
        subst hu_eq
        have hne2 : pathList.map (fun v => ((⟨2, by omega⟩ : Fin (m + 2)), v)) ≠ [] := by
          simp [hpath_ne]
        have hlst : (det u₀).getLast (List.append_ne_nil_of_right_ne_nil _ hne2) =
            (⟨2, by omega⟩, u₀) := by
          simp only [det, List.getLast_append_of_ne_nil _ hne2, List.getLast_map, hpath_last]
        rw [hlst]
        have hG' : (SimpleGraph.cycleGraph (m + 2) □ H).Adj (⟨2, by omega⟩, u₀) (⟨3, by omega⟩, u₀) := by
          left; refine ⟨?_, rfl⟩; rw [cycleGraph_adj_iff_val (by omega)]; left; simp
        have hmp := mapRowPair_of_01 hm (r₁ := ⟨2, by omega⟩) (r₂ := ⟨3, by omega⟩) (Or.inr ⟨rfl, rfl⟩)
        exact ⟨hG', by rw [hmp]; exact hu⟩
      · intro _ _
        have hrow_adj : ∀ (r : Fin (m + 2)), r.1 ≤ 2 → ∀ a b : V,
            (hrow.row0.paths x).Adj a b →
            (liftedCycle hm hrow i.castSucc).Adj (r, a) (r, b) := by
          intro r hr a b hab
          have hH : H.Adj a b := by
            rw [← hrow.row0.partition_eq]
            exact Or.inr ((SimpleGraph.iSup_adj ..).mpr ⟨x, hab⟩)
          have hG' : (SimpleGraph.cycleGraph (m + 2) □ H).Adj (r, a) (r, b) :=
            Or.inr ⟨hH, rfl⟩
          have hmp : mapRowPair hm r r = (⟨0, by omega⟩, ⟨0, by omega⟩) := by
            rw [mapRowPair_self]; simp [baseRow, hr]
          exact ⟨hG', by rw [hmp]; exact (hrow.row0_light_horiz i a b).mpr hab⟩
        apply stepAdj_append
        · exact stepAdj_map (stepAdj_reverse (fun _ _ h => h.symm)
            (fun j hj => hrow_adj ⟨1, by omega⟩ (by simp) _ _ (hpath_step j hj)))
        · exact stepAdj_map (fun j hj => hrow_adj ⟨2, by omega⟩ (by simp) _ _ (hpath_step j hj))
        · intro hne1 hne2
          have hlast1 : (pathList.reverse.map fun v => ((⟨1, by omega⟩ : Fin (m + 2)), v)).getLast hne1 =
              (⟨1, by omega⟩, x.1) := by
            simp [List.getLast_reverse, hpath_head]
          have hhead2 : (pathList.map fun v => ((⟨2, by omega⟩ : Fin (m + 2)), v)).head hne2 =
              (⟨2, by omega⟩, x.1) := by
            simp [hpath_head]
          rw [hlast1, hhead2]
          have hG' : (SimpleGraph.cycleGraph (m + 2) □ H).Adj
              (⟨1, by omega⟩, x.1) (⟨2, by omega⟩, x.1) := by
            left; refine ⟨?_, rfl⟩; rw [cycleGraph_adj_iff_val (by omega)]; left; simp
          have hmp := mapRowPair_of_12 hm (r₁ := ⟨1, by omega⟩) (r₂ := ⟨2, by omega⟩) (Or.inl ⟨rfl, rfl⟩)
          exact ⟨hG', by rw [hmp]; exact (hrow.cut_in_light i x.1).mpr rfl⟩
      · intro r w hmid
        refine ⟨u₀, ⟨(hrow.cut_out_light i u₀).mpr rfl, ?_⟩, ?_⟩
        · rcases hmid with hr1 | hr2
          · have hr : r = ⟨1, by omega⟩ := Fin.ext hr1
            rw [hr]
            exact List.mem_append_left _
              (List.mem_map.mpr ⟨w, List.mem_reverse.mpr (hpath_mem w), rfl⟩)
          · have hr : r = ⟨2, by omega⟩ := Fin.ext hr2
            rw [hr]
            exact List.mem_append_right _ (List.mem_map.mpr ⟨w, hpath_mem w, rfl⟩)
        · rintro u' ⟨hu', _⟩
          exact (hrow.cut_out_light i u').mp hu'
  have hdisj : Pairwise fun c₁ c₂ => Disjoint (liftedCycle hm hrow c₁) (liftedCycle hm hrow c₂) := by
    intro c₁ c₂ hne
    rw [disjoint_iff]
    ext a b
    simp only [SimpleGraph.inf_adj, SimpleGraph.bot_adj, iff_false, not_and]
    intro ⟨_, h1⟩ ⟨_, h2⟩
    have hinf : (hrow.decomp.cycles c₁ ⊓ hrow.decomp.cycles c₂).Adj
        ((mapRowPair hm a.1 b.1).1, a.2) ((mapRowPair hm a.1 b.1).2, b.2) := ⟨h1, h2⟩
    rw [disjoint_iff.mp (hrow.decomp.pairwiseDisjoint hne)] at hinf
    exact hinf
  have hiSup : (⨆ c, liftedCycle hm hrow c) = SimpleGraph.cycleGraph (m + 2) □ H := by
    ext a b
    simp only [SimpleGraph.iSup_adj, liftedCycle]
    constructor
    · rintro ⟨_, hG, _⟩; exact hG
    · intro hG
      have hGold := mapRowPair_boxProd_adj hm hG
      rcases (hamiltonDecomp_adj_iff hrow.decomp _ _).mp hGold with ⟨c, hc⟩
      exact ⟨c, hG, hc⟩
  exact {
    hcardS := hrow.hcardS
    row0 := hrow.row0
    decomp := {
      cycles := liftedCycle hm hrow
      isCycle := hisCycle
      pairwiseDisjoint := hdisj
      iSup_eq := hiSup
    }
    lightEquiv := hrow.lightEquiv
    row0_light_horiz := fun i u v => by
      have hmp : mapRowPair hm ⟨0, by omega⟩ ⟨0, by omega⟩ = (⟨0, by omega⟩, ⟨0, by omega⟩) := by
        rw [mapRowPair_self]; simp [baseRow]
      constructor
      · rintro ⟨_, hC⟩
        rw [hmp] at hC
        exact (hrow.row0_light_horiz i u v).mp hC
      · intro hp
        have hH : H.Adj u v := by
          rw [← hrow.row0.partition_eq]
          exact Or.inr ((SimpleGraph.iSup_adj ..).mpr ⟨hrow.lightEquiv i, hp⟩)
        exact ⟨Or.inr ⟨hH, rfl⟩, by rw [hmp]; exact (hrow.row0_light_horiz i u v).mpr hp⟩
    row0_dark_horiz := fun u v => by
      have hmp : mapRowPair hm ⟨0, by omega⟩ ⟨0, by omega⟩ = (⟨0, by omega⟩, ⟨0, by omega⟩) := by
        rw [mapRowPair_self]; simp [baseRow]
      constructor
      · rintro ⟨_, hC⟩
        rw [hmp] at hC
        exact (hrow.row0_dark_horiz u v).mp hC
      · intro hp
        exact ⟨Or.inr ⟨hrow.row0.harvested_le hp, rfl⟩,
          by rw [hmp]; exact (hrow.row0_dark_horiz u v).mpr hp⟩
    cut_in_light := fun i u => by
      have hmp := mapRowPair_of_12 hm
        (r₁ := ⟨m + 2 - 1, by omega⟩) (r₂ := ⟨0, by omega⟩) (Or.inr ⟨by simp, rfl⟩)
      constructor
      · rintro ⟨_, hC⟩
        rw [hmp] at hC
        exact (hrow.cut_in_light i u).mp hC
      · intro hu
        have hG' : (SimpleGraph.cycleGraph (m + 2) □ H).Adj
            (⟨m + 2 - 1, by omega⟩, u) (⟨0, by omega⟩, u) := by
          left; refine ⟨?_, rfl⟩
          rw [cycleGraph_adj_iff_val (by omega)]; right; right; right; simp
        exact ⟨hG', by rw [hmp]; exact (hrow.cut_in_light i u).mpr hu⟩
    cut_out_light := fun i u => by
      have hmp := mapRowPair_of_01 hm
        (r₁ := ⟨0, by omega⟩) (r₂ := ⟨1, by omega⟩) (Or.inl ⟨rfl, rfl⟩)
      constructor
      · rintro ⟨_, hC⟩
        rw [hmp] at hC
        exact (hrow.cut_out_light i u).mp hC
      · intro hu
        have hG' : (SimpleGraph.cycleGraph (m + 2) □ H).Adj
            (⟨0, by omega⟩, u) (⟨1, by omega⟩, u) := by
          left; refine ⟨?_, rfl⟩
          rw [cycleGraph_adj_iff_val (by omega)]; left; simp
        exact ⟨hG', by rw [hmp]; exact (hrow.cut_out_light i u).mpr hu⟩
  }

private def castPureRow0 {V : Type} [Fintype V] {m₁ m₂ s : ℕ}
    (heq : m₁ = m₂) (hm₁ : 3 ≤ m₁) (hm₂ : 3 ≤ m₂)
    {H : SimpleGraph V} {S₀ : Finset V} {F₀ : Equiv.Perm V}
    (h : PureRow0ProductDecomp m₁ s hm₁ H S₀ F₀) :
    PureRow0ProductDecomp m₂ s hm₂ H S₀ F₀ := by
  subst heq
  exact h

/-! ## Proof of `lem_6_1_reversible_pair_lift` -/

/-- Proof of Lemma 6.1 (`lem:rev-lift`): reversible pair lift from `C_{m₀} □ H` to
`C_{m₀ + 2b} □ H` for all `b ≥ 0`. -/
theorem lem_6_1_reversible_pair_lift_proved {V : Type} [Fintype V]
    (m₀ s : ℕ) (_hm₀_odd : Odd m₀) (hm₀ : 3 ≤ m₀)
    (H : SimpleGraph V) (S₀ : Finset V) (F₀ : Equiv.Perm V)
    (hrow : PureRow0ProductDecomp m₀ s hm₀ H S₀ F₀) (b : ℕ) :
    IsHamiltonDecomposable (SimpleGraph.cycleGraph (m₀ + 2 * b) □ H) (s + 1) := by
  have hlift : ∀ k : ℕ,
      Nonempty (PureRow0ProductDecomp (m₀ + 2 * k) s (by omega) H S₀ F₀) := by
    intro k
    induction k with
    | zero => exact ⟨hrow⟩
    | succ k ih =>
      rcases ih with ⟨hk⟩
      exact ⟨castPureRow0 (by omega) (by omega) (by omega)
        (reversible_pair_step (m₀ + 2 * k) s (by omega) H S₀ F₀ hk)⟩
  rcases hlift b with ⟨hb⟩
  exact ⟨hb.decomp⟩

end Bermond
