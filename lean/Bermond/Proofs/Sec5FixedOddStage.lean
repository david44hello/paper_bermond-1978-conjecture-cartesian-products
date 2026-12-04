-- Copyright (C) Dave Goel 2026--now.
-- SPDX-License-Identifier: Apache-2.0
module

public import Bermond.Proofs.Sec5FixedOddDefs
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

/-! # The exact Stage-1 input and its uniform one-cut consequence -/

@[expose] public section

namespace Bermond.FixedOdd

/-- The frozen Theorem 3.1 statement, used solely as an explicit argument. -/
def Stage1Input : Prop :=
  ∀ (c₁ f_min κ : ℝ) (_hc₁ : 0 < c₁) (_hf : 0 < f_min) (_hκ : 0 < κ) (C_forb : ℕ),
    ∃ (C_deg C_edge C_rect ε₀ : ℝ),
      0 < C_deg ∧ 0 < C_edge ∧ 0 < C_rect ∧ 0 < ε₀ ∧
      ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
        ∃ s_S1 : ℕ, ∀ (n s : ℕ) [NeZero n]
          (st : Stage1Setup n s c₁ f_min κ C_forb),
          s_S1 ≤ s →
          ∃ M : Finset (Sym2 (Fin (n - 4))),
            let toW : Sym2 (Fin (n - 4)) → Sym2 (Fin n) := Sym2.map fun i => (st.C_init i).1
            let M_W : Finset (Sym2 (Fin n)) := M.image toW
            let F : Finset (Fin n) := workingCols n \ matchingVerts M_W
            let f : ℝ := (F.card : ℝ) / (n : ℝ)
            st.M₀ ⊆ M ∧
            IsRainbowMatching st.decomp.cycles st.C_colors st.k (workingCols n) M_W ∧
            (∀ e ∈ M_W, e ∉ st.F_forb) ∧
            (∀ j₂ ∈ st.C_colors, st.k j₂ = 2 → st.M₀.card = 2 →
              ∀ e ∈ M \ st.M₀, toW e ∈ (st.decomp.cycles j₂).edgeSet → toW e ∈ st.I₂) ∧
            (signedCrossingMatrix st.σ M).det = 1 ∧
            (∀ z : Fin n,
              |(colorUnionDeg st.decomp.cycles st.C_colors z F : ℝ) -
                2 * (st.C_colors.card : ℝ) * f| ≤ C_deg * ε * (n : ℝ)) ∧
            (∀ j ∈ st.C_colors,
              |(inducedEdgeCount (st.decomp.cycles j) F : ℝ) -
                (n : ℝ) * f ^ 2| ≤ C_edge * ε * (n : ℝ)) ∧
            (∀ (S : Finset (Fin n)) (I : Finset (Fin s)), I ⊆ st.C_colors →
              |(incidenceSum st.decomp.cycles I S F : ℝ) -
                2 * f * (S.card : ℝ) * (I.card : ℝ)| ≤ C_rect * ε * (n : ℝ) ^ 2)

open SimpleGraph

/-- With `m` fixed, one threshold works for every cut, every tour order,
every omission schedule satisfying the two floors, and every admissible
forbidden set contributed by earlier cuts. -/
theorem uniform_cut_matching (stage : Stage1Input) (m : ℕ) (hm : 3 ≤ m) :
    ∃ s₀ : ℕ, ∀ {n s : ℕ} [NeZero n] (_hs : s₀ ≤ s) (hs2 : 2 ≤ s)
      (_lo : 2*s+1 ≤ n) (_hi : n ≤ 6*s) (hn : 5 ≤ n)
      (H : SimpleGraph (Fin n)) (D : HamiltonDecomp H s)
      (ord : Fin (n-4) ≃ {x : Fin n // 4 ≤ x.val}) (σ : Fin (n-4) → Bool)
      (J : Finset (Fin s)) (F : Finset (Sym2 (Fin n))),
      ⟨0,by omega⟩ ∉ J → Even J.card → n ≤ 12*J.card → n ≤ 2*m*(n-2*J.card) →
      (∀ j ∈ J, forbCountInColor (D.cycles j) F ≤ m) → maxDegOfEdges F m →
      (∀ j ∈ J, ∃ S : Finset (Sym2 (Fin n)),
        (∀ e ∈ S, e ∈ (D.cycles j).edgeSet ∧ e ∉ F ∧ (∀ x ∈ e, 4 ≤ x.val) ∧
          ¬ @IsPerimeterEdge n (n-4) ⟨by omega⟩ (fun i => (ord i).val) e) ∧
          n ≤ 3*S.card) →
      ∃ M : Finset (Sym2 (Fin (n-4))),
        let phys := M.image (Sym2.map (fun i => (ord i).val))
        IsRainbowMatching D.cycles J (fun _ => 1) (workingCols n) phys ∧
        (∀ e ∈ phys, e ∉ F) ∧ (signedCrossingMatrix σ M).det = 1 := by
  classical
  have hm' : 0 < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  obtain ⟨_,_,_,eps,_,_,_,hε,H⟩ := stage (1/12) (1/(2*m)) (1/3)
    (by norm_num) (by positivity) (by norm_num) m
  obtain ⟨s₀,threshold⟩ := H eps hε le_rfl
  refine ⟨s₀,?_⟩
  intro n s _ hs hs2 lo hi hn H D ord σ J F hz hpar hq hfree hc hd hnon
  let st : Stage1Setup n s (1/12) (1/(2*m)) (1/3) m := {
    H := H
    decomp := D
    hs := hs2
    hn_lo := lo
    hn_hi := hi
    hW_pos := hn
    C_init := ord
    σ := σ
    C_colors := J
    h0_not_mem := hz
    k := fun _ => 1
    hk_range := by simp
    hk_at_most_one_two := by simp
    hq_even := by simpa using hpar
    hq_floor := by
      simp only [Finset.sum_const,smul_eq_mul,mul_one]
      have h : (n : ℝ) ≤ 12*(J.card : ℝ) := by exact_mod_cast hq
      linarith
    hfree_floor := by
      simp only [Finset.sum_const,smul_eq_mul,mul_one]
      have hle : 2*J.card ≤ n := by
        by_contra! he
        rw [Nat.sub_eq_zero_of_le he.le,mul_zero] at hfree
        omega
      have h : (n : ℝ) ≤ (2*(m : ℝ))*((n-2*J.card : ℕ) : ℝ) := by exact_mod_cast hfree
      rw [Nat.cast_sub hle, Nat.cast_mul, Nat.cast_ofNat] at h
      rw [one_div,inv_mul_eq_div,div_le_iff₀ (by positivity)]
      linarith
    F_forb := F
    hforb_color := hc
    hforb_deg := hd
    hnonperim := by
      intro j hj
      obtain ⟨S,hS,hcard⟩ := hnon j hj
      refine ⟨S,hS,?_⟩
      have h : (n : ℝ) ≤ 3*(S.card : ℝ) := by exact_mod_cast hcard
      linarith
    M₀ := ∅
    hM₀_match := by simp [IsMatching]
    hM₀_det := by simp
    hM₀_eligible := by simp
    hM₀_quotas := by intro j hj; exact ⟨∅,by simp⟩
    I₂ := ∅
    hM₀_cases := Or.inl ⟨by simp,rfl⟩
  }
  obtain ⟨M,_,hr,hf,_,hdet,_⟩ := threshold n s st hs
  exact ⟨M,hr,hf,hdet⟩

end Bermond.FixedOdd
