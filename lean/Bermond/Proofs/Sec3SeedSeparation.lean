-- Copyright (C) Dave Goel 2026--now.
-- SPDX-License-Identifier: Apache-2.0
module

public import Bermond.Defs.Stage1
public import Mathlib.Tactic.IntervalCases

@[expose] public section

namespace Bermond.SeedBounds

variable {N : ℕ}

noncomputable def low (e : Sym2 (Fin N)) := min e.out.1 e.out.2
noncomputable def high (e : Sym2 (Fin N)) := max e.out.1 e.out.2

theorem ends (e : Sym2 (Fin N)) : s(low e,high e) = e := by
  rcases le_total e.out.1 e.out.2 with h | h
  · simpa [low,high,min_eq_left h,max_eq_right h] using Sym2.mk_fst_out_snd_out e
  · simpa [low,high,min_eq_right h,max_eq_left h,Sym2.eq_swap] using Sym2.mk_fst_out_snd_out e

theorem low_lt_high (e : Sym2 (Fin N)) (he : ¬ e.IsDiag) : low e < high e := by
  refine lt_of_le_of_ne (le_trans (min_le_left ..) (le_max_left ..)) ?_
  intro h
  exact he (by rw [← ends e,h]; rfl)

def Inside (e : Sym2 (Fin N)) (x : Fin N) : Prop := low e < x ∧ x < high e

private theorem pair_ord {a b c d : Fin N} (h : s(a,b) = s(c,d)) (h1 : a < b) (h2 : c < d) :
    a = c ∧ b = d := by
  rcases Sym2.eq_iff.mp h with h | ⟨rfl,rfl⟩
  · exact h
  · exact False.elim ((lt_asymm h1) h2)

private theorem cross_ord {a b c d : Fin N} (hab : a < b) (hcd : c < d) :
    pairInterlace s(a,b) s(c,d) ↔ (a<c ∧ c<b ∧ b<d) ∨ (c<a ∧ a<d ∧ d<b) := by
  constructor
  · rintro ⟨u,v,x,y,he,hf,hu,hx,h⟩
    obtain ⟨rfl,rfl⟩ := pair_ord he hab hu
    obtain ⟨rfl,rfl⟩ := pair_ord hf hcd hx
    exact h
  · exact fun h => ⟨a,b,c,d,rfl,rfl,hab,hcd,h⟩

theorem cross_iff {e : Sym2 (Fin N)} {z w : Fin N} (he : ¬e.IsDiag) (hwz : z ≠ w)
    (hz : z ∉ e) (hw : w ∉ e) :
    pairInterlace e s(z,w) ↔ ¬ (Inside e z ↔ Inside e w) := by
  have key {x y : Fin N} (hxy : x < y) (hx : x ∉ e) (hy : y ∉ e) :
      pairInterlace e s(x,y) ↔ ¬ (Inside e x ↔ Inside e y) := by
    have hab := low_lt_high e he
    have h₁ : x ≠ low e ∧ x ≠ high e := by
      rwa [← ends e, Sym2.mem_iff,not_or] at hx
    have h₂ : y ≠ low e ∧ y ≠ high e := by
      rwa [← ends e, Sym2.mem_iff,not_or] at hy
    calc pairInterlace e s(x,y) ↔ pairInterlace s(low e,high e) s(x,y) := by rw [ends]
         _ ↔ _ := by rw [cross_ord hab hxy]; unfold Inside; omega
  rcases lt_or_gt_of_ne hwz with h | h
  · exact key h hz hw
  · simpa only [Sym2.eq_swap (a := w) (b := z), iff_comm (a := Inside e w) (b := Inside e z)] using key h hw hz

def width (N : ℕ) := (N+15)/16

theorem width_pos (hN : 4 ≤ N) : 0 < width N := by unfold width; omega

def bin (hN : 4 ≤ N) (x : Fin N) : Fin 16 :=
  ⟨x.val / width N, (Nat.div_lt_iff_lt_mul (width_pos hN)).mpr (by
    have : N ≤ 16 * width N := by unfold width; omega
    omega)⟩

private def sites (hN : 4 ≤ N) (i : Fin 16) := Finset.univ.filter fun x => bin hN x = i

private theorem sites_card (hN : 4 ≤ N) (i : Fin 16) : (sites hN i).card ≤ width N := by
  rw [← Finset.card_range (width N)]
  apply Finset.card_le_card_of_injOn (fun x : Fin N => x.val % width N)
  · intro x _
    exact Finset.mem_range.mpr (Nat.mod_lt _ (width_pos hN))
  · intro x hx y hy h
    have eq := (Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm
    change x.val % width N = y.val % width N at h
    have eq' := congrArg Fin.val eq
    change x.val / width N = y.val / width N at eq'
    apply Fin.ext
    calc x.val = x.val % width N + width N * (x.val / width N) := (Nat.mod_add_div ..).symm
         _ = y.val % width N + width N * (y.val / width N) := by rw [h,eq']
         _ = y.val := Nat.mod_add_div ..

private theorem bin_mono (hN : 4 ≤ N) : Monotone (bin hN) :=
  fun _ _ h => Nat.div_le_div_right (Fin.le_def.mp h)

private theorem outside_bins (hN : 4 ≤ N) {e f : Sym2 (Fin N)} {w : Fin N}
    (hl : bin hN (low e) = bin hN (low f)) (hh : bin hN (high e) = bin hN (high f))
    (nl : bin hN w ≠ bin hN (low e)) (nh : bin hN w ≠ bin hN (high e)) :
    Inside e w ↔ Inside f w := by
  have cmp {a b : Fin N} (ha : bin hN a = bin hN b) (hn : bin hN w ≠ bin hN a) :
      (a < w ↔ b < w) ∧ (w < a ↔ w < b) := by
    rcases lt_or_gt_of_ne hn with h | h
    · have h₁ := (bin_mono hN).reflect_lt h
      have h₂ := (bin_mono hN).reflect_lt (ha ▸ h)
      omega
    · have h₁ := (bin_mono hN).reflect_lt h
      have h₂ := (bin_mono hN).reflect_lt (ha ▸ h)
      omega
  exact and_congr (cmp hl nl).1 (cmp hh nh).2

/-- Dense auxiliary edges detect every disagreement of two open chord intervals
with the same endpoint bins, except at their endpoints or the excluded sites. -/
theorem side_congruence (hN : 4 ≤ N) (A : SimpleGraph (Fin N)) (X : Finset (Fin N))
    {e f : Sym2 (Fin N)} (he : ¬e.IsDiag) (hf : ¬f.IsDiag)
    (hl : bin hN (low e) = bin hN (low f)) (hh : bin hN (high e) = bin hN (high f))
    (hdense : ∀ z ∉ X, 2 * width N + X.card + 4 < (A.neighborSet z).ncard)
    (heq : ∀ z ∉ X, ∀ w ∉ X, A.Adj z w → z ∉ e → w ∉ e → z ∉ f → w ∉ f →
      (pairInterlace e s(z,w) ↔ pairInterlace f s(z,w))) (z : Fin N)
    (hzx : z ∉ X) (hze : z ∉ e) (hzf : z ∉ f) : Inside e z ↔ Inside f z := by
  classical
  let S := sites hN (bin hN (low e)) ∪ sites hN (bin hN (high e)) ∪ X ∪ e.toFinset ∪ f.toFinset
  have count : S.card ≤ 2 * width N + X.card + 4 := by
    dsimp only [S]
    calc _ ≤ (sites hN (bin hN (low e))).card + (sites hN (bin hN (high e))).card +
          X.card + e.toFinset.card + f.toFinset.card := by
            grw [Finset.card_union_le,Finset.card_union_le,Finset.card_union_le,Finset.card_union_le]
         _ ≤ _ := by
           rw [Sym2.card_toFinset_of_not_isDiag e he,Sym2.card_toFinset_of_not_isDiag f hf]
           have := sites_card hN (bin hN (low e))
           have := sites_card hN (bin hN (high e))
           omega
  have ex : ∃ w, A.Adj z w ∧ w ∉ S := by
    by_contra! h
    have hsub : A.neighborSet z ⊆ (S : Set (Fin N)) := h
    have hc := Set.ncard_le_ncard hsub
    rw [Set.ncard_coe_finset] at hc
    have := hdense z hzx
    omega
  obtain ⟨w,hw,hS⟩ := ex
  simp only [S, Finset.mem_union, sites,Finset.mem_filter, Finset.mem_univ,true_and,
    Sym2.mem_toFinset,not_or] at hS
  obtain ⟨⟨⟨⟨hbl,hbh⟩,hwx⟩,hwe⟩,hwf⟩ := hS
  have hwSame := outside_bins hN hl hh hbl hbh
  have eq := heq z hzx w hwx hw hze hwe hzf hwf
  rw [cross_iff he hw.ne hze hwe,cross_iff hf hw.ne hzf hwf] at eq
  tauto

end Bermond.SeedBounds
