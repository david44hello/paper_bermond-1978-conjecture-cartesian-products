-- Copyright (C) Dave Goel 2026--now.
-- SPDX-License-Identifier: Apache-2.0
module

public import Bermond.Proofs.Sec3StageRepairRaw
public import Bermond.Proofs.Sec3StageRepairAugment
public import Bermond.Proofs.Sec3GreedyState

/-! # Missing colors and preservation of quotas in an actual rank augmentation -/

@[expose] public section

namespace Bermond
namespace StageRepair

open Greedy (Valid used)

variable {n s b : ℕ} [NeZero n] {c f κ : ℝ} (st : Stage1Setup n s c f κ b)

noncomputable def owner (e : Chord n) : Fin s := by
  classical
  exact if h : ∃ j ∈ st.C_colors, toEdge st e ∈ (st.decomp.cycles j).edgeSet
    then h.choose else ⟨0,by have := st.hs; omega⟩

theorem owner_spec {M : Edges (n-4)} (hM : Valid st M) {e : Chord n} (he : e ∈ M) :
    owner st e ∈ st.C_colors ∧ toEdge st e ∈ (st.decomp.cycles (owner st e)).edgeSet := by
  classical
  have h := (hM.allowed _ he).2
  simpa only [owner,dite_eq_left h] using h.choose_spec

theorem used_mono {A B : Edges (n-4)} (h : A ⊆ B) (j : Fin s) :
    used st A j ≤ used st B j := by
  classical
  exact Finset.card_le_card (Finset.filter_subset_filter _ h)

theorem valid_subset {A B : Edges (n-4)} (hB : Valid st B) (hs : st.M₀ ⊆ A) (sub : A ⊆ B) :
    Valid st A := ⟨matching_mono sub hB.matching,hs,fun e he => hB.allowed e (sub he),
      fun j hj => (used_mono st sub j).trans (hB.quota j hj)⟩

theorem seed_remaining (j : Fin s) (hj : j ∈ st.C_colors) :
    st.k j ≤ used st st.M₀ j + 1 := by
  classical
  rcases st.hk_range j hj with one | two
  · omega
  obtain ⟨all,_⟩ | ⟨j₂,hj₂,hk,hcases⟩ := st.hM₀_cases
  · have := all j hj; omega
  have eq := st.hk_at_most_one_two j hj j₂ hj₂ two hk
  subst j₂
  have slice {S : Finset (Chord n)} (h : ∀ e, e ∈ S ↔ e ∈ st.M₀ ∧
      toEdge st e ∈ (st.decomp.cycles j).edgeSet) : used st st.M₀ j = S.card := by
    unfold used
    congr 1
    ext e
    rw [Finset.mem_filter,h]
  rcases hcases with ⟨_,S,hS,hc⟩ | ⟨_,⟨S,hS,hc⟩,_⟩ <;> rw [slice hS] <;> omega

theorem seed_even_small : Even st.M₀.card ∧ st.M₀.card ≤ 4 := by
  rcases st.hM₀_cases with ⟨_,h⟩ | ⟨_,_,_,⟨h,_⟩ | ⟨h,_⟩⟩
  · simp [h]
  · rw [h]; exact ⟨⟨2,rfl⟩,le_rfl⟩
  · rw [h]; exact ⟨⟨1,rfl⟩,by decide⟩

theorem unlocked_injective {U : Edges (n-4)} (v : Valid st U) (i j : U)
    (hi : i.val ∉ st.M₀) (hj : j.val ∉ st.M₀) (eq : owner st i = owner st j) : i = j := by
  classical
  by_contra hne
  let k := owner st i
  have hci := owner_spec st v i.prop
  have hcj : toEdge st j ∈ (st.decomp.cycles k).edgeSet := by
    dsimp [k]; rw [eq]; exact (owner_spec st v j.prop).2
  let F := st.M₀.filter fun e => toEdge st e ∈ (st.decomp.cycles k).edgeSet
  have sub : insert i.val (insert j.val F) ⊆ U.filter (fun e => toEdge st e ∈ (st.decomp.cycles k).edgeSet) := by
    intro e he
    rcases Finset.mem_insert.mp he with h | h
    · exact h ▸ Finset.mem_filter.mpr ⟨i.prop,hci.2⟩
    rcases Finset.mem_insert.mp h with h | h
    · exact h ▸ Finset.mem_filter.mpr ⟨j.prop,hcj⟩
    obtain ⟨hm,hc⟩ := Finset.mem_filter.mp h
    exact Finset.mem_filter.mpr ⟨v.seed hm,hc⟩
  have card := Finset.card_le_card sub
  have ni : i.val ∉ F := fun h => hi (Finset.mem_filter.mp h).1
  have nj : j.val ∉ F := fun h => hj (Finset.mem_filter.mp h).1
  rw [Finset.card_insert_of_notMem (by simpa [ni] using (Subtype.coe_ne_coe.mpr hne)),
      Finset.card_insert_of_notMem nj] at card
  change used st st.M₀ k + 1 + 1 ≤ used st U k at card
  have := v.quota k hci.1
  have := seed_remaining st k hci.1
  omega

open Classical in
noncomputable def missing (U : Edges (n-4)) := st.C_colors.filter fun j => used st U j < st.k j

theorem missing_count {U : Edges (n-4)} (v : Valid st U) :
    U.card + (missing st U).card = st.targetSize := by
  classical
  rw [← Greedy.sum_used st v]
  unfold missing Stage1Setup.targetSize
  rw [Finset.card_filter,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j hj
  have := v.quota j hj
  have := used_mono st v.seed j
  have := seed_remaining st j hj
  split <;> omega

private theorem used_insert {U : Edges (n-4)} {e : Chord n} (he : e ∉ U) {j : Fin s}
    (hc : toEdge st e ∈ (st.decomp.cycles j).edgeSet) (l : Fin s) :
    used st (insert e U) l = used st U l + if j=l then 1 else 0 := by
  classical
  by_cases h : j=l
  · subst l
    simp [used,Finset.filter_insert,hc,he]
  · have other : toEdge st e ∉ (st.decomp.cycles l).edgeSet := fun hl => h (color_unique st hc hl)
    simp [used,Finset.filter_insert,other,h]

private theorem used_erase {U : Edges (n-4)} {e : Chord n} (he : e ∈ U) {j : Fin s}
    (hc : toEdge st e ∈ (st.decomp.cycles j).edgeSet) (l : Fin s) :
    used st U l = used st (U.erase e) l + if j=l then 1 else 0 := by
  simpa only [Finset.insert_erase he] using used_insert st (Finset.notMem_erase e U) hc l

theorem valid_after_exchange {U W T : Edges (n-4)} (v : Valid st U) (arc : ArcOK st U)
    {a b' : Fin s} (ha : a ∈ missing st U) (hb : b' ∈ missing st U) (hab : a ≠ b')
    {i j : U} (hij : i ≠ j) (hs : st.M₀ ⊆ T)
    (e₁ : TwoInsert st.σ ((U.erase i.val).erase j.val) (candidates st a) (candidates st (owner st j)) W)
    (e₂ : TwoInsert st.σ W (candidates st b') (candidates st (owner st i)) T) :
    Valid st T ∧ ArcOK st T := by
  classical
  have him := owner_spec st v i.prop
  have hjm := owner_spec st v j.prop
  obtain ⟨aC,aL⟩ := Finset.mem_filter.mp ha
  obtain ⟨bC,bL⟩ := Finset.mem_filter.mp hb
  have hm := e₂.facts.2.2.2.1
  obtain ⟨p,hp,y,hy,pfree,yfree,hpy,rfl,_,_⟩ := e₁
  obtain ⟨q,hq,z,hz,qfree,zfree,hqz,rfl,_,_⟩ := e₂
  have ep := (mem_candidates st).mp hp
  have ey := (mem_candidates st).mp hy
  have eq := (mem_candidates st).mp hq
  have ez := (mem_candidates st).mp hz
  have candAllowed {k : Fin s} (hk : k ∈ st.C_colors) {e : Chord n} (h : e ∈ candidates st k) :
      toEdge st e ∉ st.F_forb ∧ ∃ j ∈ st.C_colors, toEdge st e ∈ (st.decomp.cycles j).edgeSet :=
    ⟨((mem_candidates st).mp h).2.1,k,hk,((mem_candidates st).mp h).1⟩
  have candArc {k l : Fin s} {e : Chord n} (h : e ∈ candidates st k)
      (hl : st.k l = 2) (h2 : st.M₀.card = 2) (el : toEdge st e ∈ (st.decomp.cycles l).edgeSet) :
      toEdge st e ∈ st.I₂ := by
    obtain rfl := color_unique st ((mem_candidates st).mp h).1 el
    exact ((mem_candidates st).mp h).2.2 hl h2
  constructor
  · refine ⟨hm,hs,?_,?_⟩
    · intro e he
      simp only [Finset.mem_insert,Finset.mem_erase] at he
      rcases he with rfl | rfl | rfl | rfl | ⟨_,_,hu⟩
      · exact candAllowed bC hq
      · exact candAllowed him.1 hz
      · exact candAllowed aC hp
      · exact candAllowed hjm.1 hy
      · exact v.allowed _ hu
    · intro l hl
      have n1 := used_erase st i.prop him.2 l
      have n2 := used_erase st (Finset.mem_erase.mpr ⟨Subtype.coe_ne_coe.mpr hij.symm,j.prop⟩) hjm.2 l
      have n3 := used_insert st yfree ey.1 l
      have n4 := used_insert st (show p ∉ insert y ((U.erase i.val).erase j.val) by simp [hpy,pfree]) ep.1 l
      have n5 := used_insert st zfree ez.1 l
      have n6 := used_insert st (show q ∉ insert z (insert p (insert y ((U.erase i.val).erase j.val))) by simp [hqz,qfree]) eq.1 l
      have bound := v.quota l hl
      by_cases ea : a=l <;> by_cases eb : b'=l <;> subst_vars <;> simp_all only [ite_true,ite_false] <;> omega
  · intro l hl h2 hsize e he hcol
    obtain ⟨he,hnot⟩ := Finset.mem_sdiff.mp he
    simp only [Finset.mem_insert,Finset.mem_erase] at he
    rcases he with rfl | rfl | rfl | rfl | ⟨_,_,hu⟩
    · exact candArc hq h2 hsize hcol
    · exact candArc hz h2 hsize hcol
    · exact candArc hp h2 hsize hcol
    · exact candArc hy h2 hsize hcol
    · exact arc l hl h2 hsize _ (Finset.mem_sdiff.mpr ⟨hu,hnot⟩) hcol

end StageRepair
end Bermond

