-- Copyright (C) Dave Goel 2026--now.
-- SPDX-License-Identifier: Apache-2.0
module

public import Bermond.Defs.Stage1

@[expose] public section

namespace Bermond.Visibility

open Finset Classical
variable {N : ℕ}

noncomputable def lo (e : Sym2 (Fin N)) := min e.out.1 e.out.2
noncomputable def hi (e : Sym2 (Fin N)) := max e.out.1 e.out.2

theorem endpoints (e : Sym2 (Fin N)) : s(lo e, hi e) = e := by
  rcases le_total e.out.1 e.out.2 with h|h
  · simpa only [lo, hi, min_eq_left h, max_eq_right h] using Sym2.mk_fst_out_snd_out e
  · rw [lo, hi, min_eq_right h, max_eq_left h, Sym2.eq_swap]
    exact Sym2.mk_fst_out_snd_out e

theorem ordered {e : Sym2 (Fin N)} (h : ¬ e.IsDiag) : lo e < hi e := by
  have hle : lo e ≤ hi e := (min_le_left ..).trans (le_max_left ..)
  apply lt_of_le_of_ne hle
  intro he
  apply h
  rw [← endpoints e, he]
  exact Sym2.mk_isDiag_iff.mpr rfl

theorem lo_mem (e : Sym2 (Fin N)) : lo e ∈ e :=
  Eq.mp (congrArg (fun p => lo e ∈ p) (endpoints e)) (Sym2.mem_mk_left (lo e) (hi e))

theorem hi_mem (e : Sym2 (Fin N)) : hi e ∈ e :=
  Eq.mp (congrArg (fun p => hi e ∈ p) (endpoints e)) (Sym2.mem_mk_right (lo e) (hi e))

noncomputable def flank [NeZero N] (e : Sym2 (Fin N)) := lo e + 1

theorem strict_flank [NeZero N] {n : ℕ} (C : Fin N ↪ Fin n) {e : Sym2 (Fin N)}
    (h : ¬ e.IsDiag) (hp : ¬ IsPerimeterEdge C (Sym2.map C e)) :
    (flank e).val = (lo e).val + 1 ∧ flank e < hi e := by
  have ho := ordered h
  have hv : (lo e).val+1 < N := by have := (hi e).isLt; omega
  have hv' : (flank e).val = (lo e).val+1 := Fin.val_add_one_of_lt' hv
  refine ⟨hv', ?_⟩
  by_contra hn
  have he : hi e = flank e := Fin.ext (by omega)
  apply hp
  refine ⟨lo e, ?_⟩
  conv_lhs => rw [← endpoints e, he]
  rfl

theorem crossing_sides {a b z w : Fin N} (hab : a < b)
    (hza : z ≠ a) (hzb : z ≠ b) (hwa : w ≠ a) (hwb : w ≠ b) :
    pairInterlace s(a,b) s(z,w) ↔ ((a < z ∧ z < b) ↔ ¬ (a < w ∧ w < b)) := by
  constructor
  · rintro ⟨a',b',z',w',hp,hy,hab',_,hc⟩
    rcases Sym2.eq_iff.mp hp with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
      rcases Sym2.eq_iff.mp hy with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> omega
  · intro hc
    by_cases hzw : z < w
    · exact ⟨a,b,z,w,rfl,rfl,hab,hzw,by omega⟩
    · exact ⟨a,b,w,z,rfl,Sym2.eq_swap,hab,by omega,by omega⟩

/-- A destination with a constant crossing bit on all disjoint obstacles. -/
def uniformAt (A : Finset (Sym2 (Fin N))) (z w : Fin N) (bit : Bool) : Prop :=
  ∀ e ∈ A, z ∉ e → w ∉ e → (pairInterlace e s(z,w) ↔ bit = true)

/-- Distinct successor flanks of equal parity give different crossing bits at
the later obstacle, for every origin away from its endpoints. -/
theorem flank_conflict [NeZero N] {A : Finset (Sym2 (Fin N))} {e : Sym2 (Fin N)}
    {z v w : Fin N} {bit : Bool} (he : e ∈ A) (hz : z ∉ e)
    (hv : v < w) (hpar : v.val % 2 = w.val % 2)
    (hlo : w.val = (lo e).val+1) (hhi : w < hi e)
    (h₁ : uniformAt A z v bit) (h₂ : uniformAt A z w bit) : False := by
  have hva : v < lo e := by omega
  have haw : lo e < w := by omega
  have hab := haw.trans hhi
  have hz' : z ≠ lo e ∧ z ≠ hi e := by
    rw [← endpoints e, Sym2.mem_iff] at hz
    tauto
  have hv' : v ∉ e := by
    rw [← endpoints e, Sym2.mem_iff]
    omega
  have hw' : w ∉ e := by
    rw [← endpoints e, Sym2.mem_iff]
    omega
  have hh := (h₁ e he hz hv').trans (h₂ e he hz hw').symm
  rw [← endpoints e, crossing_sides hab hz'.1 hz'.2 (by omega) (by omega),
    crossing_sides hab hz'.1 hz'.2 (by omega) (by omega)] at hh
  omega

/-- Sum the sizes of fibers to bound a finite domain. -/
theorem fiber_bound {α β : Type*} [DecidableEq β]
    (s : Finset α) (t : Finset β) (f : α → β) (d : ℕ) (hm : ∀ a ∈ s, f a ∈ t)
    (h : ∀ b ∈ t, (s.filter fun a => f a = b).card ≤ d) :
    s.card ≤ t.card * d := by
  calc s.card = _ := card_eq_sum_card_fiberwise hm
       _ ≤ ∑ _b ∈ t, d := sum_le_sum h
       _ = _ := by simp

theorem large_fiber {α β : Type*} [Fintype β] [Nonempty β] [DecidableEq β]
    (s : Finset α) (f : α → β) :
    ∃ b, s.card ≤ Fintype.card β * (s.filter fun a => f a = b).card := by
  classical
  let size := fun b => (s.filter fun a => f a = b).card
  obtain ⟨b, _, hb⟩ := exists_max_image univ size univ_nonempty
  exact ⟨b, by simpa using fiber_bound s univ f (size b) (by simp) hb⟩

theorem flank_bound [NeZero N] (A : Finset (Sym2 (Fin N))) (z : Fin N)
    (hd : (A.filter fun e => z ∈ e).card ≤ 2)
    (hs : ∀ e ∈ A, (flank e).val = (lo e).val+1 ∧ flank e < hi e) :
    ((A.image flank).filter fun w => ∃ bit, uniformAt A z w bit).card ≤ 6 := by
  classical
  let W := (A.image flank).filter fun w => ∃ bit, uniformAt A z w bit
  let bad := (A.filter fun e => z ∈ e).image flank
  have hbad : bad.card ≤ 2 := card_image_le.trans hd
  let f (w : Fin N) : Bool × Fin 2 :=
    (if h : ∃ bit, uniformAt A z w bit then h.choose else false, ⟨w.val % 2, by omega⟩)
  have hf {w : Fin N} (hw : w ∈ W) : uniformAt A z w (f w).1 := by
    have h := (mem_filter.mp hw).2
    simpa [f, h] using h.choose_spec
  have hinj : ((W \ bad : Finset _) : Set _).InjOn f := by
    intro u hu v hv heq
    obtain ⟨hu, hub⟩ := mem_sdiff.mp hu
    obtain ⟨hv, hvb⟩ := mem_sdiff.mp hv
    have bits := congrArg Prod.fst heq
    have par := congrArg (fun p : Bool × Fin 2 => p.2.val) heq
    change u.val % 2 = v.val % 2 at par
    have aux {a b : Fin N} (hlt : a < b) (ha : a ∈ W) (hb : b ∈ W) (hbad' : b ∉ bad)
        (hp : a.val % 2 = b.val % 2) (hb' : (f a).1 = (f b).1) : False := by
      obtain ⟨e, he, rfl⟩ := mem_image.mp (mem_filter.mp hb).1
      have hz : z ∉ e := fun hz => hbad' (mem_image_of_mem _ (mem_filter.mpr ⟨he,hz⟩))
      exact flank_conflict he hz hlt hp (hs _ he).1 (hs _ he).2 (hb' ▸ hf ha) (hf hb)
    rcases lt_trichotomy u v with h|h|h
    · exact (aux h hu hv hvb par bits).elim
    · exact h
    · exact (aux h hv hu hub par.symm bits.symm).elim
  have hgood : (W \ bad).card ≤ 4 := by
    simpa using card_le_card_of_injOn (t := univ) f (by simp [Set.MapsTo]) hinj
  change W.card ≤ 6
  have hle := card_le_card (show W ⊆ (W \ bad) ∪ bad by intro x hx; by_cases h : x ∈ bad <;> simp [hx,h])
  have hle' := card_union_le (W \ bad) bad
  omega

end Bermond.Visibility
