-- Copyright (C) Dave Goel 2026--now.
-- SPDX-License-Identifier: Apache-2.0
module

public import Bermond.Proofs.Sec3GreedyCutoff
public import Bermond.Proofs.Sec3GreedyStaticMean
public import Bermond.Proofs.Sec3TrackingEnvelope

@[expose] public section

namespace Bermond.Greedy

variable {n s C_forb : ℕ} [NeZero n] {c₁ f_min κ : ℝ}
variable (st : Stage1Setup n s c₁ f_min κ C_forb)

def ActiveEst (a K : ℝ) : Prop :=
  ∀ M : State n, Valid st M → ∀ b : ℝ, 0 ≤ b → Rates st M b K →
    a*n ≤ (active st M).card → ∀ z : Fin n, |activeDev st M z| ≤ b →
    (∀ e ∈ eligibleNextEdges st M, |activeDev st (insert e M) z - activeDev st M z| ≤ 12) ∧
    |Tracking.avg (eligibleNextEdges st M) (fun e => activeDev st (insert e M) z - activeDev st M z)| ≤
      (8*K+1/a+4)*(b+1)/n

noncomputable def driftConst (a K : ℝ) := max (60*K+112) (8*K+1/a+4)

private theorem signed_est {E : Type*} (S : Finset E) (x : Bool) (u : E → ℝ) (d D : ℝ)
    (step : ∀ e ∈ S, |u e| ≤ D) (drift : |Tracking.avg S u| ≤ d) :
    (∀ e ∈ S, |(if x then u e else -(u e))| ≤ D) ∧
      Tracking.avg S (fun e => if x then u e else -(u e)) ≤ d := by
  cases x
  · simp only [Bool.false_eq_true,ite_false,abs_neg] at *
    exact ⟨step,by simpa only [Tracking.avg,Finset.sum_neg_distrib,neg_div] using (neg_le.mpr (abs_le.mp drift).1)⟩
  · exact ⟨step,(abs_le.mp drift).2⟩

theorem prefix_mass (hn8 : 8 ≤ n) (hf : 0 < f_min) (_hc : 0 < c₁)
    (ε : ℝ) (he : 0 < ε) (hε : ε ≤ 1/2) (big : 8 ≤ st.targetSize) (large : 16 ≤ f_min*(n:ℝ))
    (a r K : ℝ) (ha : 0 < a) (hr : 0 < r) (hK : 0 ≤ K)
    (aslots : a = ε*c₁) (rfloor : r ≤ 3*f_min/4) (hk : K = rateConst a r C_forb)
    (activeEst : ActiveEst st a K)
    (b : ℕ → ℝ) (hb : ∀ t, 0 ≤ b t) (small : ∀ t ≤ n, b t+2*C_forb ≤ n*r^2/2)
    (lam : ℝ) (hl : 0 < lam) (hld : lam*48 ≤ 1)
    (tail : 12*(n:ℝ)^2 * Real.exp (lam*(192-b 0)) ≤ 1/(n:ℝ)^4)
    (budget : ∀ k, driftConst a K*(b k+1)/n + lam*48^2 ≤ b (k+1)-b k) :
    let h := ⌊ε*(st.targetSize:ℝ)⌋₊
    let T := st.targetSize-st.M₀.card-h
    1 - 1/(n:ℝ)^4 ≤ stopped st (fun t => Tracking.within (deviation st hn8) b (T-t))
      (fun _ => 1) T st.M₀ := by
  let h := ⌊ε*(st.targetSize:ℝ)⌋₊
  let T := st.targetSize-st.M₀.card-h
  let good := fun (t : ℕ) (M : State n) => Valid st M ∧ M.card = st.M₀.card+t
  have total : st.M₀.card+(T+h) = st.targetSize := Tail.time_split st he.le hε big
  have qn := Tail.target_le_order st hf.le
  refine Tracking.stopped_mass_from_drift st T good (deviation st hn8) b lam (driftConst a K) 48 12 192
    hl (by norm_num) hld (coord_count st) ?_ ⟨valid_seed st,by simp⟩ tail (fun t _ => budget t) ?_
  · rintro ⟨sign,j | z⟩
    · have hi := Static.initial st (ofIdx st hn8 j)
      cases sign
      · exact neg_le.mpr (abs_le.mp hi).1
      · exact (abs_le.mp hi).2
    · have hi := active_initial st z
      cases sign
      · exact neg_le.mpr (abs_le.mp hi).1
      · exact (abs_le.mp hi).2
  · intro k kt M hv hw
    obtain ⟨hm,sz⟩ := hv
    have size := active_card st hm
    have ah : h < (active st M).card := by omega
    have ar : ε*(st.targetSize:ℝ) ≤ (active st M).card :=
      ((Nat.lt_of_floor_lt ah)).le
    have slots : a*n ≤ (active st M).card := by
      rw [aslots,mul_assoc]
      exact (mul_le_mul_of_nonneg_left st.hq_floor he.le).trans ar
    have floor := (rfloor.trans (Tail.cutoff_density st hm (by omega) large))
    have rates := within_rates st hw ha hr (hb k) slots floor (small k (by omega))
    rw [← hk] at rates
    have child (e) (he : e ∈ eligibleNextEdges st M) : good (k+1) (insert e M) := by
      refine ⟨valid_insert st hm he,?_⟩
      rw [Finset.card_insert_of_notMem (fresh st he),sz]
      omega
    have bounds (i : Coord n s) :
        (∀ e ∈ eligibleNextEdges st M,
          |deviation st hn8 (k+1) (insert e M) i - deviation st hn8 k M i| ≤ 48) ∧
        Tracking.avg (eligibleNextEdges st M)
          (fun e => deviation st hn8 (k+1) (insert e M) i - deviation st hn8 k M i) ≤
          driftConst a K*(b k+1)/n := by
      rcases i with ⟨sign,j | z⟩
      · let S := ofIdx st hn8 j
        have hd := Static.drift st S (hb k) hK rates (within_static st hw j)
        have le : (60*K+112)*(b k+1)/n ≤ driftConst a K*(b k+1)/n := by
          apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
          exact mul_le_mul_of_nonneg_right (le_max_left ..) (by linarith [hb k])
        have hs := signed_est _ sign _ _ _ (fun e he => Static.increment st S he) (hd.trans le)
        cases sign <;> simpa [deviation,S,sub_eq_add_neg,add_comm] using hs
      · obtain ⟨hs,hd⟩ := activeEst M hm _ (hb k) rates slots z (within_active st hw z)
        have le : (8*K+1/a+4)*(b k+1)/n ≤ driftConst a K*(b k+1)/n := by
          apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
          exact mul_le_mul_of_nonneg_right (le_max_right ..) (by linarith [hb k])
        have hh := signed_est _ sign _ _ 48 (fun e he => (hs e he).trans (by norm_num)) (hd.trans le)
        cases sign <;> simpa [deviation,sub_eq_add_neg,add_comm] using hh
    exact ⟨rates.nonempty,child,fun i => (bounds i).1,fun i => (bounds i).2⟩

end Bermond.Greedy
