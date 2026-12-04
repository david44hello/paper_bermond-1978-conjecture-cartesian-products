-- Copyright (C) Dave Goel 2026--now.
-- SPDX-License-Identifier: Apache-2.0
module

public import Bermond.Proofs.Sec3GreedyCycle
public import Bermond.Proofs.Sec3GreedyFamilies

/-! # Indexed protected quadruples, retaining both orientations -/

@[expose] public section

namespace Bermond.Greedy

open SimpleGraph
open scoped Fin.CommRing

variable {n s C_forb : ℕ} [NeZero n] {c₁ f_min κ : ℝ}
variable (st : Stage1Setup n s c₁ f_min κ C_forb)
abbrev QuadIndex (n : ℕ) := Fin (n-4) × Fin n
abbrev quadEdge (p : QuadIndex n) := s(col st p.1,p.2)

include st in
theorem orderNeZero : NeZero (n-4) := ⟨by have := st.hW_pos; omega⟩
abbrev quadSites (p : QuadIndex n) := @quadrupleTest n (n-4) (orderNeZero st) (col st) p.1 p.2

open Classical in
noncomputable def quadTests (j : Fin s) : Finset (QuadIndex n) :=
  Finset.univ.filter fun p => quadEdge st p ∈ (st.decomp.cycles j).edgeSet ∧
    p.2 ∈ workingCols n ∧ quadEdge st p ∉ st.F_forb ∧
    (st.k j = 2 → st.M₀.card = 2 → quadEdge st p ∈ st.I₂) ∧
    ¬ @IsPerimeterEdge n (n-4) (orderNeZero st) (col st) (quadEdge st p)

theorem quad_mem {j : Fin s} {p : QuadIndex n} :
    p ∈ quadTests st j ↔ quadEdge st p ∈ (st.decomp.cycles j).edgeSet ∧
    p.2 ∈ workingCols n ∧ quadEdge st p ∉ st.F_forb ∧
    (st.k j = 2 → st.M₀.card = 2 → quadEdge st p ∈ st.I₂) ∧
    ¬ @IsPerimeterEdge n (n-4) (orderNeZero st) (col st) (quadEdge st p) := by
  classical
  simp [quadTests]

theorem quad_arity (hn : 8 ≤ n) {j} {p} (hp : p ∈ quadTests st j) : (quadSites st p).card = 4 := by
  let _ := orderNeZero st
  obtain ⟨hc,_,_,_,hnp⟩ := (quad_mem st).mp hp
  let i := p.1
  have one : (1 : Fin (n-4)) ≠ 0 := by
    intro h
    have := congrArg Fin.val h
    simp [Nat.mod_eq_of_lt (show 1 < n-4 by omega)] at this
  have two : (2 : Fin (n-4)) ≠ 0 := by
    intro h
    have := congrArg Fin.val h
    simp [Nat.mod_eq_of_lt (show 2 < n-4 by omega)] at this
  have h₁ : i-1 ≠ i := by simpa using one
  have h₂ : i ≠ i+1 := by simpa using one
  have h₃ : i-1 ≠ i+1 := by
    intro h
    have hh : i = i+2 := calc i = (i-1)+1 := by simp
                              _ = i+2 := by rw [h]; ring
    exact two (add_left_cancel (a := i) (by simpa using hh.symm : i+2=i+0))
  have h₄ : col st (i-1) ≠ p.2 := by
    rintro h
    apply hnp ⟨i-1,?_⟩
    simp only [sub_add_cancel,h,quadEdge,Sym2.eq_swap]; rfl
  have h₅ : col st (i+1) ≠ p.2 := fun h => hnp ⟨i,by rw [h]⟩
  have h₆ : col st i ≠ p.2 := (show (st.decomp.cycles j).Adj (col st i) p.2 from hc).ne
  change ({col st (i-1),col st i,col st (i+1),p.2} : Finset _).card = 4
  simp [h₄,h₅,h₆,(col_injective st).ne h₁,(col_injective st).ne h₂,(col_injective st).ne h₃]

private theorem fiber_le_two (j : Fin s) (U : Finset (QuadIndex n)) (x : Fin n)
    (slot : QuadIndex n → Fin n) (inj : Set.InjOn slot (U : Set (QuadIndex n)))
    (neighbor : ∀ p ∈ U, (st.decomp.cycles j).Adj x (slot p)) : U.card ≤ 2 := by
  classical
  have h : U.image slot ⊆ (st.decomp.cycles j).neighborFinset x := fun v hv => by
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hv
    exact ((st.decomp.cycles j).mem_neighborFinset _ _).mpr (neighbor p hp)
  have hh := Finset.card_le_card h
  rw [Finset.card_image_of_injOn inj,SimpleGraph.card_neighborFinset_eq_degree,
    degree_two _ (st.decomp.isCycle j)] at hh
  exact hh

private theorem first_two (j : Fin s) (i : Fin (n-4)) :
    ((quadTests st j).filter fun p => p.1 = i).card ≤ 2 := by
  apply fiber_le_two st j _ (col st i) Prod.snd
  · intro a ha b hb h
    exact Prod.ext ((Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm) h
  · intro p hp
    obtain ⟨hp,hi⟩ := Finset.mem_filter.mp hp
    exact hi ▸ (quad_mem st |>.mp hp).1

private theorem second_two (j : Fin s) (x : Fin n) :
    ((quadTests st j).filter fun p => p.2 = x).card ≤ 2 := by
  apply fiber_le_two st j _ x (fun p => col st p.1)
  · intro a ha b hb h
    exact Prod.ext (col_injective st h) ((Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm)
  · intro p hp
    obtain ⟨hp,hi⟩ := Finset.mem_filter.mp hp
    exact hi ▸ (show (st.decomp.cycles j).Adj (col st p.1) p.2 from ((quad_mem st).mp hp).1).symm

theorem quad_multiplicity (j : Fin s) (x : Fin n) :
    ((quadTests st j).filter fun p => x ∈ quadSites st p).card ≤ 8 := by
  classical
  let _ := orderNeZero st
  let Q := quadTests st j
  let last := Q.filter fun p => p.2 = x
  have lt2 : last.card ≤ 2 := second_two st j x
  by_cases h : ∃ i, col st i = x
  · obtain ⟨i,rfl⟩ := h
    let near : Finset (Fin (n-4)) := {i+1,i,i-1}
    let stars := near.biUnion fun z => Q.filter fun p => p.1 = z
    have cover : (Q.filter fun p => col st i ∈ quadSites st p) ⊆ stars ∪ last := by
      intro p hp
      obtain ⟨hp,hx⟩ := Finset.mem_filter.mp hp
      simp only [quadSites,quadrupleTest,Finset.mem_insert,Finset.mem_singleton] at hx
      rcases hx with h | h | h | h
      · have eq := col_injective st h
        exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨i+1,by simp [near],
          Finset.mem_filter.mpr ⟨hp,by rw [eq]; simp⟩⟩)
      · exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨i,by simp [near],
          Finset.mem_filter.mpr ⟨hp,(col_injective st h).symm⟩⟩)
      · have eq := col_injective st h
        exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨i-1,by simp [near],
          Finset.mem_filter.mpr ⟨hp,by rw [eq]; simp⟩⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hp,h.symm⟩)
    have near3 : near.card ≤ 3 := by
      calc _ ≤ ({i,i-1} : Finset _).card+1 := Finset.card_insert_le ..
           _ ≤ 3 := by have h := Finset.card_insert_le i ({i-1} : Finset _); simp only [Finset.card_singleton] at h; omega
    have hs : stars.card ≤ near.card*2 := Finset.card_biUnion_le.trans
      (by simpa using Finset.sum_le_sum (s := near) (fun z _ => first_two st j z))
    have hu := (Finset.card_le_card cover).trans (Finset.card_union_le ..)
    change (Q.filter _).card ≤ 8
    omega
  · have sub : (Q.filter fun p => x ∈ quadSites st p) ⊆ last := by
      intro p hp
      obtain ⟨hp,hx⟩ := Finset.mem_filter.mp hp
      simp only [quadSites,quadrupleTest,Finset.mem_insert,Finset.mem_singleton] at hx
      rcases hx with h' | h' | h' | h'
      all_goals first | exact (h ⟨_,h'.symm⟩).elim | exact Finset.mem_filter.mpr ⟨hp,h'.symm⟩
    exact (Finset.card_le_card sub).trans (lt2.trans (by decide))

theorem quad_count_upper (j : Fin s) : (quadTests st j).card ≤ 2*n := by
  classical
  have eq := Finset.card_eq_sum_card_fiberwise (s := quadTests st j) (t := Finset.univ)
    (f := Prod.fst) (by simp)
  rw [eq]
  calc _ ≤ ∑ _i : Fin (n-4), 2 := Finset.sum_le_sum fun i _ => first_two st j i
       _ ≤ _ := by simp; omega

theorem quad_count_lower {j : Fin s} (hj : j ∈ st.C_colors) :
    κ*n - C_forb ≤ ((quadTests st j).card : ℝ) := by
  classical
  obtain ⟨E,hel,hfloor⟩ := st.hnonperim j hj
  have cover : E ⊆ (quadTests st j).image (quadEdge st) ∪ misses st j := by
    intro g hg
    by_cases bad : g ∈ misses st j
    · exact Finset.mem_union_right _ bad
    obtain ⟨hc,hf,hw,hp⟩ := hel g hg
    obtain ⟨x,y,rfl⟩ := (show ∃ x y, g = s(x,y) from Sym2.ind (fun x y => ⟨x,y,rfl⟩) g)
    let i := st.C_init.symm ⟨x,hw x (by simp)⟩
    have hi : col st i = x := congrArg Subtype.val (st.C_init.apply_symm_apply _)
    have heq : quadEdge st (i,y) = s(x,y) := by simp [quadEdge,hi]
    apply Finset.mem_union_left _
    refine Finset.mem_image.mpr ⟨(i,y),(quad_mem st).mpr ?_,heq⟩
    rw [heq]
    refine ⟨hc,Finset.mem_filter.mpr ⟨by simp,hw y (by simp)⟩,hf,?_,hp⟩
    intro hk hm
    by_contra hno
    apply bad
    simp [misses,hk,hm,hc,hno]
  have count := (Finset.card_le_card cover).trans (Finset.card_union_le ..)
  have im := Finset.card_image_le (s := quadTests st j) (f := quadEdge st)
  have miss := misses_bound st hj
  have hk : (E.card : ℝ) ≤ (quadTests st j).card + C_forb := by exact_mod_cast (by omega : E.card ≤ _)
  linarith

end Bermond.Greedy
