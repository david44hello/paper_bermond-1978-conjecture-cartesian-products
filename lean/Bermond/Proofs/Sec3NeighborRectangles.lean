-- Copyright (C) Dave Goel 2026--now.
-- SPDX-License-Identifier: Apache-2.0
module

public import Bermond.Proofs.Sec3NeighborPairs

@[expose] public section

namespace Bermond.Greedy
open Finset SimpleGraph

variable {n s : ℕ} {H : SimpleGraph (Fin n)} (D : HamiltonDecomp H s) (C : Finset (Fin s))

open Classical in
noncomputable def flag (j : Fin s) (z u : Fin n) : ℕ := if (D.cycles j).Adj z u then 1 else 0

theorem loop_le_common (z w : Fin n) :
    loopCount D C z w ≤ ∑ j ∈ C, ∑ u : Fin n, flag D j z u * flag D j w u := by
  classical
  let U (j : Fin s) := univ.filter fun u => (D.cycles j).Adj z u ∧ (D.cycles j).Adj w u
  let V := C.sigma U
  have h : loopCount D C z w ≤ V.card := by
    apply card_le_card_of_injOn (fun t : PairIndex n s => Sigma.mk t.1 t.2.1)
    · intro t ht
      obtain ⟨hp,he⟩ := mem_filter.mp ht
      obtain ⟨hc,_,hz,_,hw⟩ := (mem_pairTriples D C).mp hp
      have hwu : (D.cycles t.1).Adj w t.2.1 := by rw [he]; exact hw
      exact mem_sigma.mpr ⟨hc, mem_filter.mpr ⟨mem_univ _,hz,hwu⟩⟩
    · rintro ⟨i,x,y⟩ h₁ ⟨i',x',y'⟩ h₂ he
      obtain ⟨_,e₁⟩ := mem_filter.mp h₁
      obtain ⟨_,e₂⟩ := mem_filter.mp h₂
      change x = y at e₁
      change x' = y' at e₂
      cases e₁; cases e₂; cases he; rfl
  refine h.trans_eq ?_
  rw [show V = C.sigma U from rfl,card_sigma]
  apply sum_congr rfl
  intro j _
  simp only [U,Finset.card_filter]
  apply sum_congr rfl
  intro u _
  by_cases hz : (D.cycles j).Adj z u <;> by_cases hw : (D.cycles j).Adj w u <;> simp [flag,hz,hw]

theorem loop_sum (S : Finset (Fin n)) :
    ∑ z ∈ S, ∑ w ∈ S, loopCount D C z w ≤ 4*n*C.card := by
  classical
  have deg (j : Fin s) (u : Fin n) : ∑ z ∈ S, flag D j z u ≤ 2 := by
    rw [← degInto_univ D j u]
    have h : ∑ z ∈ S, flag D j z u = degInto (D.cycles j) u S := by
      simp only [degInto,Finset.card_filter]
      apply sum_congr rfl
      intro z _
      simp only [flag,adj_comm]
    rw [h]; apply card_le_card
    exact filter_subset_filter _ (subset_univ S)
  calc
    _ ≤ ∑ z ∈ S, ∑ w ∈ S, ∑ j ∈ C, ∑ u : Fin n, flag D j z u * flag D j w u :=
      sum_le_sum fun z _ => sum_le_sum fun w _ => loop_le_common D C z w
    _ = ∑ j ∈ C, ∑ u : Fin n, (∑ z ∈ S, flag D j z u) * (∑ w ∈ S, flag D j w u) := by
      simp only [sum_mul,mul_sum]
      let f := fun (z w : Fin n) (j : Fin s) (u : Fin n) => flag D j z u * flag D j w u
      calc _ = ∑ z ∈ S, ∑ j ∈ C, ∑ w ∈ S, ∑ u, f z w j u :=
             sum_congr rfl fun _ _ => sum_comm
           _ = ∑ j ∈ C, ∑ z ∈ S, ∑ w ∈ S, ∑ u, f z w j u := sum_comm
           _ = ∑ j ∈ C, ∑ z ∈ S, ∑ u, ∑ w ∈ S, f z w j u :=
             sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_comm
           _ = ∑ j ∈ C, ∑ u, ∑ z ∈ S, ∑ w ∈ S, f z w j u := sum_congr rfl fun _ _ => sum_comm
           _ = _ := sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_comm
    _ ≤ ∑ _j ∈ C, ∑ _u : Fin n, 4 := sum_le_sum fun j _ => sum_le_sum fun u _ =>
      Nat.mul_le_mul (deg j u) (deg j u)
    _ = _ := by simp; ring

theorem tracked_rectangles {F : Finset (Fin n)} {f err : ℝ} (hf : 0 ≤ f) (hf1 : f ≤ 1)
    (row : ∀ z : Fin n, |(colorUnionDeg D.cycles C z F : ℝ) - 2*C.card*f| ≤ err)
    (pair : ∀ z w : Fin n, |((live (pairTests D C z w) pairSites F).card:ℝ) -
      (pairTests D C z w).card*f^2| ≤ err)
    (S : Finset (Fin n)) (I : Finset (Fin s)) (hI : I ⊆ C) :
    ((incidenceSum D.cycles I S F:ℝ) - 2*f*S.card*I.card)^2 ≤
      (I.card:ℝ) * ((S.card:ℝ)^2*(5*err) + 4*n*C.card) := by
  classical
  have gram (z w : Fin n) :
      (∑ j ∈ C, ((degInto (D.cycles j) z F:ℝ)-2*f)*((degInto (D.cycles j) w F:ℝ)-2*f)) ≤
        5*err+(loopCount D C z w:ℝ) := by
    apply centered_gram_le C _ _ f err _ hf hf1
    · simpa [colorUnionDeg] using row z
    · simpa [colorUnionDeg] using row w
    · have h := pair_decomp D C z w F
      rw [pairTriples_card] at h
      have hcast : (∑ j ∈ C, (degInto (D.cycles j) z F:ℝ)*(degInto (D.cycles j) w F:ℝ)) ≤
          ((live (pairTests D C z w) pairSites F).card:ℝ) + loopCount D C z w := by exact_mod_cast h
      have hm := (abs_le.mp (pair z w)).2
      have sz : ((pairTests D C z w).card:ℝ) ≤ 4 * (C.card:ℝ) := by exact_mod_cast pairTests_card_le D C z w
      nlinarith [mul_le_mul_of_nonneg_right sz (sq_nonneg f)]
  have h := incidence_rectangle_sq_le D.cycles C I hI S F f (5*err) (fun z w => loopCount D C z w)
    (fun z _ w _ => gram z w)
  have loops : (∑ z ∈ S, ∑ w ∈ S, (loopCount D C z w:ℝ)) ≤ 4*(n:ℝ)*C.card := by
    exact_mod_cast loop_sum D C S
  exact h.trans (mul_le_mul_of_nonneg_left (add_le_add_right (a := _) loops) (by positivity))


/-- A scalar tolerance of order ε²n suffices for all rectangle errors of order εn². -/
theorem rectangle_of_scalar_control (hs : s ≤ n) (F : Finset (Fin n)) (f err ε : ℝ)
    (hf : 0 ≤ f) (hf1 : f ≤ 1) (herr : 0 ≤ err) (hε : 0 ≤ ε)
    (budget : 5*err+4 ≤ ε^2*(n:ℝ))
    (row : ∀ z : Fin n, |(colorUnionDeg D.cycles C z F:ℝ) - 2*C.card*f| ≤ err)
    (pair : ∀ z w : Fin n, |((live (pairTests D C z w) pairSites F).card:ℝ) -
      (pairTests D C z w).card*f^2| ≤ err)
    (S : Finset (Fin n)) (I : Finset (Fin s)) (hI : I ⊆ C) :
    |(incidenceSum D.cycles I S F:ℝ) - 2*f*S.card*I.card| ≤ ε*(n:ℝ)^2 := by
  have cc : C.card ≤ n := (by simpa using Finset.card_le_univ C : C.card ≤ s) |>.trans hs
  have ii : I.card ≤ n := (Finset.card_le_card hI).trans cc
  have ss : S.card ≤ n := by simpa using Finset.card_le_univ S
  have cc' : (C.card:ℝ) ≤ n := by exact_mod_cast cc
  have ii' : (I.card:ℝ) ≤ n := by exact_mod_cast ii
  have ss' : (S.card:ℝ) ≤ n := by exact_mod_cast ss
  let x : ℝ := (incidenceSum D.cycles I S F:ℝ) - 2*f*S.card*I.card
  have hx : x^2 ≤ (ε*(n:ℝ)^2)^2 := calc
    x^2 ≤ _ := tracked_rectangles D C hf hf1 row pair S I hI
    _ ≤ (n:ℝ)*((n:ℝ)^2*(5*err)+4*n*n) := by gcongr
    _ = (n:ℝ)^3*(5*err+4) := by ring
    _ ≤ (n:ℝ)^3*(ε^2*n) := mul_le_mul_of_nonneg_left budget (by positivity)
    _ = _ := by ring
  change |x| ≤ _
  rw [← sq_abs] at hx
  exact (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp hx

end Bermond.Greedy
