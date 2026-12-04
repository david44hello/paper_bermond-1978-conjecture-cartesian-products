-- Copyright (C) Dave Goel 2026--now.
-- SPDX-License-Identifier: Apache-2.0
module

public import Bermond.Proofs.Sec3GreedyCutoff
public import Bermond.Proofs.Sec3GreedyEndgame

@[expose] public section

namespace Bermond.Greedy

variable {n s C_forb : ℕ} [NeZero n] {c₁ f_min κ : ℝ}
variable (st : Stage1Setup n s c₁ f_min κ C_forb)

noncomputable def nullConst (c f : ℝ) := 2*(1+3/c+48/(f^2/4))

/-- Extend the tracked prefixes through every tail choice and charge short-circuit births
along the resulting single guarded tree. -/
theorem finish_prefix (hc : 0 < c₁) (hf : 0 < f_min) (hk : 0 < κ) (hn8 : 8 ≤ n)
    (ε : ℝ) (he : 0 < ε) (small : ε ≤ 1/2) (poolMargin : ε ≤ f_min^2/32)
    (testMargin : ε ≤ κ*f_min^4/136) (large : 64 ≤ f_min*(n:ℝ))
    (fixed : 2*(C_forb:ℝ) ≤ f_min^2*(n:ℝ)/32) (big : 8 ≤ st.targetSize)
    (bigTests : 8*(C_forb:ℝ) ≤ κ*n) (hlog : 1 ≤ Real.log (st.targetSize:ℝ))
    (b : ℕ → ℝ) (hb : ∀ t, 0 ≤ b t)
    (cap : ∀ t ≤ n, b t ≤ ε*n) (rect : ∀ t ≤ n, 5*b t+4 ≤ ε^2*n)
    (survive : let h := ⌊ε*(st.targetSize:ℝ)⌋₊
      let T := st.targetSize-st.M₀.card-h
      1-1/(n:ℝ)^4 ≤ stopped st (fun k => Tracking.within (deviation st hn8) b (T-k))
        (fun _ => 1) T st.M₀) :
    1/2-1/(n:ℝ)^4 ≤ greedyEventProb st (StageRepair.RawGood st 5 9 5 (nullConst c₁ f_min) ε)
      (st.targetSize-st.M₀.card) st.M₀ := by
  let q := st.targetSize
  let h := ⌊ε*(q:ℝ)⌋₊
  let T := q-st.M₀.card-h
  let ok := fun t => Tracking.within (deviation st hn8) b (T-t)
  have eq : st.M₀.card+(T+h) = q := Tail.time_split st he.le small big
  have qn := Tail.target_le_order st hf.le
  have tn : T ≤ n := by change q ≤ n at qn; omega
  have cutoff (M : State n) (_ : Valid st M) (_ : M.card+h = q) (hM : ok 0 M) :
      Tail.Verified st ε M := by
    apply within_verified st hM he.le (hb _) (cap _ (by omega)) (rect _ (by omega)) bigTests
  have comp := Tail.floor_completion st hf hk.le he.le small poolMargin testMargin large fixed big ok cutoff
  have pass : 1-1/(n:ℝ)^4 ≤ stopped st (Tail.guard st ok h) (fun _ => 1) (T+h) st.M₀ :=
    comp.1 ▸ survive
  have valid (k M) (hM : Tail.guard st ok h k M) : Valid st M := by
    by_cases t : k ≤ h
    · exact (show Tail.At st (ok 0) h k M by simpa only [Tail.guard,ite_eq_left t] using hM).valid
    · exact (show Valid st M ∧ _ by simpa only [Tail.guard,ite_eq_right t] using hM).1
  have track (t M) (_ : Valid st M) (_ : M.card+(t+h) = q) (hM : ok t M) :
      Tail.CutoffEdges st (ε*n) M :=
    fun j _ => (within_edges st hM j).trans (cap _ (by omega))
  have err : ε*n+2*C_forb ≤ f_min^2*(n:ℝ)/16 := by
    have h₁ := mul_le_mul_of_nonneg_right poolMargin (Nat.cast_nonneg n : (0:ℝ) ≤ n)
    linarith
  have short : 4*(h:ℝ) ≤ f_min^2*(n:ℝ)/4 :=
    Tail.floor_short st hf.le he.le (by nlinarith [sq_nonneg f_min])
  have out := full_nullity_event st (f_min^2/4) (by positivity) hc q (T+h) (by omega)
    st.hq_floor hlog _ (Tail.Finished st ε) valid (fun k M hM => by
      simpa only [Nat.cast_add,Nat.cast_one] using
        (Tail.guard_eligible st track hf (by linarith) err short hM).2)
    comp.2.1 pass
  rw [show st.targetSize-st.M₀.card = T+h by change q-st.M₀.card = _; omega]
  apply out.trans
  rw [prob_eq_mean,prob_eq_mean]
  apply mean_mono
  intro M
  split
  next hgood =>
    unfold nullConst
    rw [ite_eq_left (Tail.raw_of_finished st hgood.1 hgood.2)]
  next => split <;> norm_num

end Bermond.Greedy
