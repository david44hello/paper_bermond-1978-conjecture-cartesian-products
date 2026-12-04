-- Copyright (C) Dave Goel 2026--now.
-- SPDX-License-Identifier: Apache-2.0
module

public import Bermond.Proofs.Sec3GreedyTailCutoff

/-! # Uniform eligible count and terminal-event transfer for the full guard -/

@[expose] public section

namespace Bermond.Greedy.Tail

variable {n s C_forb : ℕ} [NeZero n] {c₁ f_min κ : ℝ}
variable (st : Stage1Setup n s c₁ f_min κ C_forb)

theorem cutoff_choice {δ : ℝ} {M : State n} (hm : Valid st M) (track : CutoffEdges st δ M)
    (hf : 0 ≤ f_min) (large : 16 ≤ f_min*(n:ℝ))
    (err : δ+2*C_forb ≤ f_min^2*(n:ℝ)/16) {j : Fin s} (hj : j ∈ active st M) :
    f_min^2/2*(n:ℝ) ≤ (choices st M j).card := by
  have hs := active_card st hm
  have hd := cutoff_density st hm (by omega) large
  have sq := pow_le_pow_left₀ (show 0 ≤ 3*f_min/4 by positivity) hd 2
  have sqn := mul_le_mul_of_nonneg_left sq (Nat.cast_nonneg n : (0:ℝ) ≤ n)
  have raw := (abs_le.mp (track j (Finset.mem_filter.mp hj).1)).1
  have fixed : (inducedEdgeCount (st.decomp.cycles j) (free st M):ℝ) ≤
      (choices st M j).card + 2*(C_forb:ℝ) := by exact_mod_cast choice_approx st hj
  nlinarith

/-- The same uniform count needed by the short-circuit-birth estimate holds
at every live state, including the untracked portion after the cutoff. -/
theorem guard_eligible {ok : ℕ → State n → Prop} {h k : ℕ} {M : State n} {δ : ℝ}
    (track : ∀ t C, Valid st C → C.card+(t+h) = st.targetSize → ok t C → CutoffEdges st δ C)
    (hf : 0 < f_min) (large : 16 ≤ f_min*(n:ℝ)) (err : δ+2*C_forb ≤ f_min^2*(n:ℝ)/16)
    (short : 4*(h:ℝ) ≤ f_min^2*(n:ℝ)/4) (pass : guard st ok h k M) :
    (∀ j ∈ active st M, f_min^2/4*(n:ℝ) ≤ (choices st M j).card) ∧
    f_min^2/4*(n:ℝ)*k ≤ (eligibleNextEdges st M).card := by
  by_cases tail : k ≤ h
  · have live : At st (ok 0) h k M := by simpa [guard,tail] using pass
    exact floors st live (fun C hc sz hp => track 0 C hc (by simpa using sz) hp) hf large err short
  · obtain ⟨hm,sz,okM⟩ : Valid st M ∧ M.card+k = st.targetSize ∧ ok (k-h) M := by
      simpa [guard,tail] using pass
    have est := track (k-h) M hm (by omega) okM
    have per (j) (hj : j ∈ active st M) : f_min^2/4*(n:ℝ) ≤ (choices st M j).card :=
      (show f_min^2/4*(n:ℝ) ≤ f_min^2/2*(n:ℝ) by
        nlinarith [mul_nonneg (sq_nonneg f_min) (Nat.cast_nonneg n : (0:ℝ) ≤ n)]).trans
          (cutoff_choice st hm est hf.le large err hj)
    have card : (active st M).card = k := by have := active_card st hm; omega
    refine ⟨per,?_⟩
    simpa only [Finset.sum_const,nsmul_eq_mul,← Nat.cast_sum,sum_choices,card,mul_comm (k:ℝ)]
      using Finset.sum_le_sum per

/-- Direct plug-in for a stopped expected nullity bound. The lower bound on
frozen success probability is expressed in terms of the verified prefix mass
and the full guarded first moment. -/
theorem raw_probability {ε L : ℝ} {h T : ℕ} (ok : ℕ → State n → Prop)
    (mass : stopped st (guard st ok h) (fun _ => 1) (T+h) st.M₀ =
      stopped st ok (fun _ => 1) T st.M₀)
    (terminal : ∀ M, guard st ok h 0 M → Finished st ε M)
    (size : st.M₀.card+(T+h) = st.targetSize)
    (pos : 0 < L * Real.sqrt ((st.targetSize:ℝ)*Real.log (st.targetSize:ℝ))) :
    let cost := fun M : State n => (f2Nullity (signedCrossingMatrix st.σ M):ℝ)
    let threshold := L * Real.sqrt ((st.targetSize:ℝ)*Real.log (st.targetSize:ℝ))
    stopped st ok (fun _ => 1) T st.M₀ -
      stopped st (guard st ok h) cost (T+h) st.M₀ / threshold ≤
    greedyEventProb st (StageRepair.RawGood st 5 9 5 L ε) (st.targetSize-st.M₀.card) st.M₀ := by
  classical
  intro cost threshold
  have mark := stopped_markov st (ok := guard st ok h) (P := Finished st ε) (X := cost) terminal
    (fun M => Nat.cast_nonneg _) pos (T+h) st.M₀
  rw [mass] at mark
  apply mark.trans
  rw [show st.targetSize-st.M₀.card = T+h by omega,prob_eq_mean,prob_eq_mean]
  apply mean_mono
  intro M
  split
  next joint =>
    rw [ite_eq_left (raw_of_finished st joint.1 joint.2)]
  next =>
    split <;> norm_num

end Bermond.Greedy.Tail
