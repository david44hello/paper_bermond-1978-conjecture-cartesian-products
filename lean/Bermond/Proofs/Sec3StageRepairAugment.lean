-- Copyright (C) Dave Goel 2026--now.
-- SPDX-License-Identifier: Apache-2.0
module

public import Bermond.Proofs.Sec3StageRepairCount
public import Bermond.Defs.External
public import Mathlib.Data.Finset.SymmDiff

/-! # Two-stage deterministic exchange on actual chord matchings -/

@[expose] public section

namespace Bermond
namespace StageRepair

variable {N : ℕ}
abbrev Edges (N : ℕ) := Finset (Sym2 (Fin N))

theorem matching_mono {α : Type*} [DecidableEq α] {a b : Finset (Sym2 α)}
    (h : a ⊆ b) (hb : IsMatching b) : IsMatching a :=
  ⟨fun e he => hb.1 e (h he),fun x hx y hy => hb.2 x (h hx) y (h hy)⟩

theorem edit_triangle {α : Type*} [DecidableEq α] (A B C : Finset α) :
    symmDiffCard A C ≤ symmDiffCard A B + symmDiffCard B C :=
  (Finset.card_le_card (symmDiff_triangle A B C)).trans (Finset.card_union_le ..)

theorem edit_erase {α : Type*} [DecidableEq α] (A : Finset α) (i : α) :
    symmDiffCard A (A.erase i) ≤ 1 := by
  have sub : ((A \ A.erase i) ∪ (A.erase i \ A)) ⊆ {i} := by
    intro x h
    simp only [Finset.mem_union,Finset.mem_sdiff,Finset.mem_erase,Finset.mem_singleton] at *
    tauto
  simpa only [symmDiffCard,Finset.card_singleton] using Finset.card_le_card sub

theorem edit_insert {α : Type*} [DecidableEq α] (A : Finset α) (i : α) :
    symmDiffCard A (insert i A) ≤ 1 := by
  have sub : ((A \ insert i A) ∪ (insert i A \ A)) ⊆ {i} := by
    intro x h
    simp only [Finset.mem_union,Finset.mem_sdiff,Finset.mem_insert,Finset.mem_singleton] at *
    tauto
  simpa only [symmDiffCard,Finset.card_singleton] using Finset.card_le_card sub

/-- A compatible pair of actual candidate chords whose insertion is nonsingular. -/
def TwoInsert (σ : Fin N → Bool) (V P Y T : Edges N) : Prop :=
  ∃ p ∈ P, ∃ y ∈ Y, p ∉ V ∧ y ∉ V ∧ p ≠ y ∧ T = insert p (insert y V) ∧
    IsMatching T ∧ (signedCrossingMatrix σ T).det = 1

theorem TwoInsert.facts {σ : Fin N → Bool} {V P Y T : Edges N} (h : TwoInsert σ V P Y T) :
    V ⊆ T ∧ T.card = V.card+2 ∧ symmDiffCard V T ≤ 2 ∧
      IsMatching T ∧ (signedCrossingMatrix σ T).det = 1 := by
  obtain ⟨p,_,y,_,hp,hy,hne,rfl,hm,hd⟩ := h
  refine ⟨fun _ h => Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h),?_,?_,hm,hd⟩
  · simp [Finset.card_insert_of_notMem,hy,hne,hp]
  · have h := edit_triangle V (insert y V) (insert p (insert y V))
    have := edit_insert V y
    have := edit_insert (insert y V) p
    omega

/-- Localization bounds the number of distinct unlocked rows for which some
nearby base has no compatible pair with a fixed missing color. -/
def Scarce (σ : Fin N → Bool) (U seed P : Edges N) (Y : U → Edges N) (q : ℕ) : Prop :=
  ∀ I : Finset U, (∀ i ∈ I, i.val ∉ seed ∧ ∃ V : Edges N, seed ⊆ V ∧
    IsMatching V ∧ (signedCrossingMatrix σ V).det = 1 ∧ symmDiffCard U V ≤ 4 ∧
    ¬ ∃ T, TwoInsert σ V P (Y i) T) → 10*I.card < q

/-- Replace two distinct unlocked edges by four eligible edges. The replacement
for column `j` accompanies the first missing color, then the replacement for
row `i` accompanies the second missing color. -/
theorem augment_two (σ : Fin N → Bool) (U seed P Q : Edges N) (Y : U → Edges N)
    (q : ℕ) (hm : IsMatching U) (hd : (signedCrossingMatrix σ U).det = 1)
    (hev : Even U.card) (hseed : seed ⊆ U)
    (dense : 3*q + 20*seed.card ≤ 10*U.card)
    (p_small : Scarce σ U seed P Y q) (q_small : Scarce σ U seed Q Y q) :
    ∃ i j : U, i ≠ j ∧ i.val ∉ seed ∧ j.val ∉ seed ∧ ∃ V T : Edges N,
      TwoInsert σ ((U.erase i.val).erase j.val) P (Y j) V ∧ TwoInsert σ V Q (Y i) T ∧
      seed ⊆ T ∧ T.card = U.card+2 ∧ symmDiffCard U T ≤ 6 ∧
      IsMatching T ∧ (signedCrossingMatrix σ T).det = 1 := by
  classical
  obtain ⟨π,rem⟩ := removable_partners σ U hev hd
  let lock := U.attach.filter fun i => i.val ∈ seed
  let V₀ (i : U) := (U.erase i.val).erase (π i).val
  let live := U.attach.filter fun i => i.val ∉ seed ∧ (π i).val ∉ seed
  let first (i : U) := ∃ V, TwoInsert σ (V₀ i) P (Y (π i)) V
  let yes := live.filter first
  let no := live.filter (fun i => ¬ first i)
  have lc : lock.card ≤ seed.card := by
    rw [← Finset.card_image_of_injective lock Subtype.val_injective]
    apply Finset.card_le_card
    rintro _ h
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp h
    exact (Finset.mem_filter.mp hi).2
  have base {i : U} (hi : i ∈ live) : seed ⊆ V₀ i ∧ IsMatching (V₀ i) ∧
      (signedCrossingMatrix σ (V₀ i)).det = 1 ∧ symmDiffCard U (V₀ i) ≤ 2 ∧
      (V₀ i).card+2 = U.card := by
    obtain ⟨h1,h2⟩ := (Finset.mem_filter.mp hi).2
    have ne := Subtype.coe_ne_coe.mpr (rem i).1
    refine ⟨fun x hx => Finset.mem_erase.mpr ⟨fun h => h2 (h ▸ hx),
      Finset.mem_erase.mpr ⟨fun h => h1 (h ▸ hx),hseed hx⟩⟩,
      matching_mono ((Finset.erase_subset ..).trans (Finset.erase_subset ..)) hm,(rem i).2,?_,?_⟩
    · have h := edit_triangle U (U.erase i.val) (V₀ i)
      have h1 := edit_erase U i.val
      have h2 := edit_erase (U.erase i.val) (π i).val
      dsimp [V₀] at *
      omega
    · have h := Finset.card_erase_add_one (s := U.erase i.val)
          (Finset.mem_erase.mpr ⟨ne.symm,(π i).prop⟩)
      have h' := Finset.card_erase_add_one i.prop
      dsimp [V₀]; omega
  by_contra! fail
  have smallYes := q_small yes (by
    intro i hi
    obtain ⟨hli,hfirst⟩ := Finset.mem_filter.mp hi
    obtain ⟨V,hV⟩ := hfirst
    have b := base hli
    have v := hV.facts
    have vdist := edit_triangle U (V₀ i) V
    have unl := (Finset.mem_filter.mp hli).2
    refine ⟨unl.1,V,b.1.trans v.1,v.2.2.2.1,v.2.2.2.2,by omega,?_⟩
    rintro ⟨T,hT⟩
    have t := hT.facts
    have tdist := edit_triangle U V T
    exact fail i (π i) (rem i).1 unl.1 unl.2 V T hV hT (b.1.trans (v.1.trans t.1))
      (by omega) (by omega) t.2.2.2.1 t.2.2.2.2)
  have smallNo := p_small (no.image π) (by
    intro j hj
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hj
    obtain ⟨hli,hn⟩ := Finset.mem_filter.mp hi
    have b := base hli
    exact ⟨(Finset.mem_filter.mp hli).2.2,V₀ i,b.1,b.2.1,b.2.2.1,by omega,hn⟩)
  have pos : 0 < q := by omega
  obtain ⟨i,hlock,hyes,_,hplock,hno⟩ := augmentation_count π lock yes ∅ (no.image π)
    smallYes (by simpa using pos) smallNo (by simpa using (show 3*q+20*lock.card ≤ 10*U.card by omega))
  have hli : i ∈ live := by
    simp only [lock,live,Finset.mem_filter,Finset.mem_attach,true_and] at *
    exact ⟨hlock,hplock⟩
  apply hno
  exact Finset.mem_image_of_mem π (Finset.mem_filter.mpr ⟨hli,fun h => hyes (Finset.mem_filter.mpr ⟨hli,h⟩)⟩)

end StageRepair
end Bermond

