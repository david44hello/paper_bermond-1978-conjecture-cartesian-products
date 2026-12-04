-- Copyright (C) Dave Goel 2026--now.
-- SPDX-License-Identifier: Apache-2.0
module

public import Bermond.Proofs.Sec3GreedyComponentSize
public import Bermond.Proofs.Sec2Nullity
public import Bermond.Proofs.Sec3GreedyProcess
public import Mathlib.NumberTheory.Harmonic.Bounds

/-! # Short switched circuits and the harmonic birth budget -/

@[expose] public section

namespace Bermond.Greedy

open SimpleGraph

/-- Assign unit mass to each half-edge graph vertex. This eliminates any choice of
orientation or starting point in the long-component bound. -/
theorem component_mass_bound {V : Type*} [Fintype V] (G : SimpleGraph V) (L : ℝ) (hL : 0 < L) :
    (Nat.card G.ConnectedComponent : ℝ) ≤ smallComponents G L + Fintype.card V / L := by
  classical
  let _ := Fintype.ofFinite G.ConnectedComponent
  let mass := fun c : G.ConnectedComponent =>
    (Finset.univ.filter fun v : V => G.connectedComponentMk v = c).card
  let U : Finset G.ConnectedComponent := Finset.univ
  let large := U.filter fun c => ¬(mass c : ℝ) < L
  have total : ∑ c ∈ U, mass c = Fintype.card V := by
    simpa only [Finset.card_univ] using
      (Finset.card_eq_sum_card_fiberwise (f := G.connectedComponentMk)
        (s := Finset.univ) (t := U) (fun _ _ => Finset.mem_univ _)).symm
  have lower : large.card*L ≤ (Fintype.card V : ℝ) := calc
    _ = ∑ _c ∈ large, L := by simp
    _ ≤ ∑ c ∈ large, (mass c : ℝ) := Finset.sum_le_sum fun c hc =>
      le_of_not_gt (Finset.mem_filter.mp hc).2
    _ ≤ ∑ c ∈ U, (mass c : ℝ) := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.filter_subset ..) (fun _ _ _ => by positivity)
    _ = _ := by exact_mod_cast total
  have split : smallComponents G L + large.card = Nat.card G.ConnectedComponent := by
    rw [Nat.card_eq_fintype_card]
    exact (Finset.card_filter_add_card_filter_not (s := U) (p := fun c => (mass c : ℝ) < L)).trans
      (Finset.card_univ)
  have split' : (smallComponents G L : ℝ) + large.card = Nat.card G.ConnectedComponent := by
    exact_mod_cast split
  linarith [(le_div_iff₀ hL).mpr lower]

theorem nullity_mass_bound {N : ℕ} [NeZero N] (σ : Fin N → Bool) (M : Finset (Sym2 (Fin N)))
    (hm : IsMatching M) (L : ℝ) (hL : 0 < L) :
    1 + (f2Nullity (signedCrossingMatrix σ M) : ℝ) ≤
      smallComponents (switchedGraph σ M) L + 3*N / L := by
  have h := component_mass_bound (switchedGraph σ M) L hL
  rw [(lem_2_2_signed_circuit_nullity_proved σ M hm).2] at h
  simpa [HalfEdge,mul_comm] using h

theorem harmonic_cost (q : ℕ) (a : ℝ) (ha : 0 ≤ a) :
    (∑ k ∈ Finset.range q, a / ((k : ℝ)+1)) ≤ a*(1+Real.log q) := by
  have eq : ∑ k ∈ Finset.range q, a / ((k : ℝ)+1) = a*(harmonic q : ℝ) := by
    simp [harmonic,Finset.mul_sum,div_eq_mul_inv]
  rw [eq]
  exact mul_le_mul_of_nonneg_left (harmonic_le_one_add_log q) ha

/-- Balancing the two circuit costs with a real length cutoff avoids rounding loss. -/
theorem balance_circuits (q n c a : ℝ) (hc : 0 < c) (hq : 0 < q) (hlog : 1 ≤ Real.log q)
    (hn : c*n ≤ q) (ha : 0 ≤ a) :
    let L := Real.sqrt q / Real.sqrt (Real.log q)
    3*n/L + a*L*(1+Real.log q) ≤ (3/c+2*a)*Real.sqrt (q*Real.log q) := by
  dsimp only
  have u := Real.sqrt_pos.mpr hq
  have v := Real.sqrt_pos.mpr (show 0 < Real.log q by linarith)
  have hu := Real.sq_sqrt hq.le
  have hv := Real.sq_sqrt (show 0 ≤ Real.log q by linarith)
  rw [Real.sqrt_mul hq.le]
  let U := Real.sqrt q
  let V := Real.sqrt (Real.log q)
  have hbase : 3*n/(U/V) ≤ (3/c)*(U*V) := by
    rw [div_div_eq_mul_div,div_le_iff₀ u]
    rw [div_mul_eq_mul_div,div_mul_eq_mul_div,le_div_iff₀ hc]
    dsimp [U,V] at *
    nlinarith [mul_le_mul_of_nonneg_right hn v.le,
      congrArg (fun t => t*Real.sqrt (Real.log q)) hu]
  have hbirth : a*(U/V)*(1+Real.log q) ≤ (2*a)*(U*V) := by
    rw [← mul_div_assoc,div_mul_eq_mul_div,div_le_iff₀ v]
    calc
      _ ≤ a*U*(2*Real.log q) := by gcongr; linarith
      _ = _ := by
        calc
          _ = a*U*(2*V^2) := congrArg (fun t => a*U*(2*t)) hv.symm
          _ = _ := by ring
  change 3*n/(U/V) + _ ≤ _
  rw [add_mul]
  exact add_le_add hbase hbirth

end Bermond.Greedy
