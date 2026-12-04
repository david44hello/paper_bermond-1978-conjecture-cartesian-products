-- Copyright (C) Dave Goel 2026--now.
-- SPDX-License-Identifier: Apache-2.0
module

public import Bermond.Proofs.Sec3GreedyTailObservables

/-! # Static four-site test families and finite tail parameter choices -/

@[expose] public section

namespace Bermond.Greedy.Tail

variable {n s C_forb : ℕ} [NeZero n] {c₁ f_min κ : ℝ}
variable (st : Stage1Setup n s c₁ f_min κ C_forb)

open Classical in
/-- All eligible indexed nonperimeter four-site tests on the working circle. -/
noncomputable def tests (j : Fin s) : Finset (Stability.TestIndex n) :=
  Finset.univ.filter (Stability.TestGood st j (workingCols n))

/-- The optional restricted arc costs at most one additional forbidden budget.
Every surviving undirected witness has an orientation in the indexed family. -/
theorem tests_large {j : Fin s} (hj : j ∈ st.C_colors) :
    κ*(n:ℝ) ≤ (tests st j).card + (C_forb:ℝ) := by
  classical
  obtain ⟨S,valid,big⟩ := st.hnonperim j hj
  let edge (p : Stability.TestIndex n) := s(col st p.1,p.2)
  have sub : S \ misses st j ⊆ (tests st j).image edge := by
    intro e he
    obtain ⟨heS,heI⟩ := Finset.mem_sdiff.mp he
    obtain ⟨x,y,rfl⟩ := (show ∃ x y, e = s(x,y) from Sym2.ind (fun x y => ⟨x,y,rfl⟩) e)
    obtain ⟨hc,hforb,hw,hnp⟩ := valid _ heS
    let i := st.C_init.symm ⟨x,hw x (Sym2.mem_mk_left ..)⟩
    have eq : col st i = x := congrArg Subtype.val (st.C_init.apply_symm_apply _)
    refine Finset.mem_image.mpr ⟨(i,y),Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩,
      by simp [edge,eq]⟩
    have orient : s(StageRepair.toVertex st i,y) = s(x,y) := congrArg (fun t => s(t,y)) eq
    refine ⟨orient ▸ hc,orient ▸ hforb,?_,orient ▸ hnp,?_⟩
    · intro hk hm
      rw [orient]
      by_contra bad
      apply heI
      simp [misses,hk,hm,hc,bad]
    · have inside (z : Fin (n-4)) : StageRepair.toVertex st z ∈ workingCols n :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _,(st.C_init z).2⟩
      intro z hz
      simp only [Stability.footprint,quadrupleTest,Finset.mem_insert,Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl | rfl
      · apply inside
      · apply inside
      · apply inside
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hw _ (Sym2.mem_mk_right ..)⟩
  have rem := (Finset.card_le_card sub).trans Finset.card_image_le
  have cnt := Finset.card_le_card_sdiff_add_card (s := S) (t := misses st j)
  have miss := misses_bound st hj
  have small : S.card ≤ (tests st j).card + C_forb := by omega
  exact big.trans (by exact_mod_cast small)

theorem cutoff_tests_of_deviations {C : State n} {δ : ℝ}
    (large : 8*(C_forb:ℝ) ≤ κ*n)
    (tracked : ∀ j ∈ st.C_colors,
      let T := tests st j
      |((live T (Stability.footprint st) (free st C)).card:ℝ) -
        (T.card:ℝ)*Stability.fraction st C^4| ≤ δ) : CutoffTests st δ C := by
  classical
  intro j hj
  refine ⟨tests st j,?_,by linarith [tests_large st hj],?_⟩
  · intro p hp
    obtain ⟨hp,hs⟩ := Finset.mem_filter.mp hp
    obtain ⟨hc,hf,ha,hnp,_⟩ := (Finset.mem_filter.mp hp).2
    exact ⟨hc,hf,ha,hnp,hs⟩
  · have lb := (abs_le.mp (tracked j hj)).1
    linarith

/-- Constants can be fixed before the instance. The cutoff, forbidden-edge
budget, four-core loss, and four-site margin then all meet the tail hypotheses. -/
theorem parameters (c f κ : ℝ) (b : ℕ) (hc : 0 < c) (hf : 0 < f) (hk : 0 < κ) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∃ N : ℕ, ∀ ε : ℝ, 0 ≤ ε → ε ≤ ε₀ →
      ∀ (n s : ℕ) [NeZero n] (st : Stage1Setup n s c f κ b), N ≤ n →
      ε ≤ 1/2 ∧ ε ≤ f^2/32 ∧ ε ≤ κ*f^4/136 ∧
      64 ≤ f*(n:ℝ) ∧ 2*(b:ℝ) ≤ f^2*(n:ℝ)/32 ∧
      8 ≤ st.targetSize ∧ 8*(b:ℝ) ≤ κ*n := by
  let ε₀ := min (1/2:ℝ) (min (f^2/32) (κ*f^4/136))
  obtain ⟨N,hN⟩ := exists_nat_ge (max (max (64/f) (64*b/f^2)) (max (8/c) (8*b/κ)))
  refine ⟨ε₀,lt_min (by norm_num) (lt_min (by positivity) (by positivity)),N,?_⟩
  intro ε _ he n s inst st nn
  have num : (max (max (64/f) (64*b/f^2)) (max (8/c) (8*b/κ)):ℝ) ≤ n :=
    hN.trans (by exact_mod_cast nn)
  obtain ⟨⟨a,b'⟩,c',d⟩ := (max_le_iff.mp num).imp max_le_iff.mp max_le_iff.mp
  have A := (div_le_iff₀ hf).mp a
  have B := (div_le_iff₀ (sq_pos_of_pos hf)).mp b'
  have C := (div_le_iff₀ hc).mp c'
  have D := (div_le_iff₀ hk).mp d
  obtain ⟨e₁,e₂,e₃⟩ := (le_min_iff.mp he).imp id le_min_iff.mp
  have q : (8:ℝ) ≤ st.targetSize := (by linarith : (8:ℝ) ≤ c*n) |>.trans st.hq_floor
  exact ⟨e₁,e₂,e₃,by linarith,by linarith,by exact_mod_cast q,by linarith⟩

end Bermond.Greedy.Tail
