-- Copyright (C) Dave Goel 2026--now.
-- SPDX-License-Identifier: Apache-2.0
module

public import Bermond.Proofs.Sec3CircuitBirth
public import Bermond.Proofs.Sec3GreedyStopped
public import Bermond.Proofs.Sec3GreedyNullity
public import Bermond.Proofs.Sec3GreedyState
public import Bermond.Proofs.Sec2SlabSupport

@[expose] public section

namespace Bermond.Greedy

open Finset Real

variable {n s C_forb : ℕ} [NeZero n] {c₁ f_min κ : ℝ}
variable (st : Stage1Setup n s c₁ f_min κ C_forb)

private theorem seed_small_le (L : ℝ) :
    smallComponents (@switchedGraph (n-4) (show NeZero (n-4) from ⟨by have := st.hW_pos; omega⟩) st.σ st.M₀) L ≤ 1 := by
  classical
  let : NeZero (n-4) := ⟨by have := st.hW_pos; omega⟩
  let G := switchedGraph st.σ st.M₀
  have pc := switched_preconnected_of_det_one st.σ st.M₀ st.hM₀_match st.hM₀_det
  have : Subsingleton G.ConnectedComponent := pc.subsingleton_connectedComponent
  unfold smallComponents
  exact Finset.card_le_one_of_subsingleton _

/-- Charge births of short switched circuits up to stopping. The bound applies
to the exact greedy event and preserves the probability of the tracked guard. -/
theorem full_nullity_event (a : ℝ) (ha : 0 < a) (hc : 0 < c₁)
    (q T : ℕ) (htq : T ≤ q) (hq : c₁*(n:ℝ) ≤ q) (hlog : 1 ≤ log (q:ℝ))
    (ok : ℕ → State n → Prop) (P : State n → Prop)
    (valid : ∀ k M, ok k M → Valid st M)
    (pool : ∀ k M, ok (k+1) M → a*(n:ℝ)*((k:ℝ)+1) ≤ ((eligibleNextEdges st M).card:ℝ))
    (term : ∀ M, ok 0 M → P M)
    (survival : 1 - 1/(n:ℝ)^4 ≤ stopped st ok (fun _ => 1) T st.M₀) :
    1/2 - 1/(n:ℝ)^4 ≤ greedyEventProb st (fun M => P M ∧
      (f2Nullity (signedCrossingMatrix st.σ M):ℝ) ≤
        2*(1+3/c₁+48/a)*sqrt ((q:ℝ)*log q)) T st.M₀ := by
  classical
  let : NeZero (n-4) := ⟨by have := st.hW_pos; omega⟩
  have hn : (0:ℝ) < n := by exact_mod_cast NeZero.pos n
  have hqp : (0:ℝ) < q := (mul_pos hc hn).trans_le hq
  have hqn : q ≠ 0 := by intro h; simp [h] at hqp
  have hq1 : 1 ≤ (q:ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hqn
  let L := sqrt (q:ℝ) / sqrt (log q)
  have hL : 1 ≤ L := by
    apply (one_le_div (sqrt_pos.mpr (by linarith : 0 < log (q:ℝ)))).mpr
    exact sqrt_le_sqrt ((log_le_sub_one_of_pos hqp).trans (by linarith))
  let X := fun M : State n => (f2Nullity (signedCrossingMatrix st.σ M):ℝ)
  let S := fun M : State n => (smallComponents (switchedGraph st.σ M) L:ℝ)
  let B := fun M => S M + 3*n/L
  let cost := fun k : ℕ => (24/a)*L/((k:ℝ)+1)
  have hcost (k) : 0 ≤ cost k := by dsimp [cost]; positivity
  have bud := stopped_budget st (ok := ok) (B := B) (X := X) (cost := cost)
    (fun M => by dsimp [B,S]; positivity) hcost (by
      intro M h
      have h := nullity_mass_bound st.σ M (valid 0 M h).matching L (by linarith)
      have hle : ((n-4:ℕ):ℝ) ≤ n := by exact_mod_cast Nat.sub_le n 4
      dsimp [X,B,S]
      linarith [div_le_div_of_nonneg_right (show 3*((n-4:ℕ):ℝ) ≤ 3*n by linarith) (by linarith : 0 ≤ L)]
    ) (by
      intro k M h
      let E := eligibleNextEdges st M
      have hv := valid (k+1) M h
      have hp := pool k M h
      have hd : (0:ℝ) < E.card := (show 0 < a*(n:ℝ)*((k:ℝ)+1) by positivity).trans_le hp
      have hh := circuitBirth_mean_le st.σ M E hv.matching
        (fun e he => (valid_insert st hv he).matching) L hL
      have charge : 12*((n-4:ℕ):ℝ)*(L+1)/(E.card:ℝ) ≤ cost k := by
        apply (div_le_iff₀ hd).mpr
        have hle : ((n-4:ℕ):ℝ) ≤ n := by exact_mod_cast Nat.sub_le n 4
        have hp' : a*(n:ℝ)*((k:ℝ)+1) ≤ (E.card:ℝ) := hp
        calc
          _ ≤ 12*(n:ℝ)*(2*L) := by gcongr; linarith
          _ = cost k*(a*n*((k:ℝ)+1)) := by
            dsimp [cost]; field_simp; ring
          _ ≤ _ := mul_le_mul_of_nonneg_left hp' (hcost k)
      change (∑ e ∈ E, (S (insert e M) + 3*n/L))/(E.card:ℝ) ≤ S M + 3*n/L + cost k
      rw [sum_add_distrib,sum_const,nsmul_eq_mul,add_div,mul_div_cancel_left₀ _ hd.ne']
      dsimp only [S]; linarith
    ) T st.M₀
  have hs0 : S st.M₀ ≤ 1 := by dsimp [S]; exact_mod_cast seed_small_le st L
  have har : ∑ k ∈ range T, cost k ≤ (24/a)*L*(1+log q) := by
    have hsub : range T ⊆ range q := range_mono htq
    refine (sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => hcost i)).trans ?_
    exact harmonic_cost q _ (by positivity)
  have balance := balance_circuits q n c₁ (24/a) hc hqp hlog hq (by positivity)
  change 3*(n:ℝ)/L + (24/a)*L*(1+log q) ≤ (3/c₁+2*(24/a))*sqrt ((q:ℝ)*log q) at balance
  let root := sqrt ((q:ℝ)*log q)
  have hroot : 1 ≤ root := by
    change 1 ≤ sqrt _
    rw [show (1:ℝ) = sqrt 1 by simp]
    apply sqrt_le_sqrt
    simpa using mul_le_mul hq1 hlog (by norm_num : (0:ℝ) ≤ 1) hqp.le
  let K := 2*(1+3/c₁+48/a)*root
  have hpK : 0 < K := by dsimp [K]; positivity
  have half : stopped st ok X T st.M₀ / K ≤ 1/2 := by
    apply (div_le_iff₀ hpK).mpr
    change stopped st ok X T st.M₀ ≤ 1/2 * (2*(1+3/c₁+48/a)*root)
    change stopped st ok X T st.M₀ ≤ S st.M₀ + 3*(n:ℝ)/L + ∑ t ∈ range T, cost t at bud
    change _ ≤ (3/c₁+2*(24/a))*root at balance
    calc _ ≤ 1 + (3*(n:ℝ)/L + (24/a)*L*(1+log q)) := by linarith only [bud,hs0,har]
         _ ≤ root + (3/c₁+2*(24/a))*root := add_le_add hroot balance
         _ = _ := by ring
  have lower := stopped_markov st term (fun M => (by dsimp [X]; positivity : 0 ≤ X M)) hpK T st.M₀
  change _ ≤ greedyEventProb st (fun M => P M ∧ X M ≤ K) T st.M₀
  linarith

end Bermond.Greedy
