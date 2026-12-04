-- Copyright (C) Dave Goel 2026--now.
-- SPDX-License-Identifier: Apache-2.0
module

public import Bermond.Proofs.Sec3GreedyTail
public import Bermond.Proofs.Sec3GreedyStopped

/-! # The stopped prefix and its deterministic full tail have equal mass -/

@[expose] public section

namespace Bermond.Greedy.Tail

variable {n s C_forb : ℕ} [NeZero n] {c₁ f_min κ : ℝ}
variable (st : Stage1Setup n s c₁ f_min κ C_forb)

/-- Before the cutoff `ok` counts down to the cutoff. Afterwards the state
retains a witness to the verified cutoff from which it grew. -/
def guard (ok : ℕ → State n → Prop) (h k : ℕ) (M : State n) : Prop :=
  if k ≤ h then At st (ok 0) h k M
  else Valid st M ∧ M.card+k = st.targetSize ∧ ok (k-h) M

theorem completion {P : State n → Prop} {h : ℕ} {M : State n} (hM : At st P h 0 M) :
    M.card = st.targetSize ∧ st.M₀ ⊆ M ∧
    (∀ e ∈ M.image (toW st), e ∉ st.F_forb) ∧
    IsRainbowMatching st.decomp.cycles st.C_colors st.k (workingCols n) (M.image (toW st)) ∧
    ∃ C, P C ∧ Valid st C ∧ C.card+h = st.targetSize ∧ C ⊆ M ∧
      free st M ⊆ free st C ∧ (free st C \ free st M).card = 2*h := by
  have hs : M.card = st.targetSize := by simpa using hM.size
  obtain ⟨C,hp,hc,sz,sub⟩ := hM.cutoff
  refine ⟨hs,hM.valid.seed,?_,full_rainbow st hM.valid hs,C,hp,hc,sz,sub,free_subset st sub,?_⟩
  · intro e he
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp he
    exact (hM.valid.allowed u hu).1
  · rw [free_loss st hc hM.valid sub,show M.card-C.card=h by omega]

theorem available {P : State n → Prop} {h k : ℕ} {M : State n} {δ : ℝ}
    (hm : At st P h (k+1) M)
    (track : ∀ C, Valid st C → C.card+h = st.targetSize → P C → CutoffEdges st δ C)
    (hf : 0 < f_min) (large : 16 ≤ f_min*(n:ℝ))
    (err : δ+2*C_forb ≤ f_min^2*(n:ℝ)/16)
    (short : 4*(h:ℝ) ≤ f_min^2*(n:ℝ)/4) : (eligibleNextEdges st M).Nonempty := by
  have total := (floors st hm track hf large err short).2
  have hn : (0:ℝ) < n := by exact_mod_cast NeZero.pos n
  have p : 0 < f_min^2/4*(n:ℝ)*(k+1:ℕ) := by positivity
  apply Finset.card_pos.mp
  exact_mod_cast p.trans_le total

private theorem cutoff_iff {P : State n → Prop} {h : ℕ} {M : State n}
    (hm : Valid st M) (hs : M.card+h = st.targetSize) : At st P h h M ↔ P M := by
  constructor
  · intro live
    obtain ⟨C,hc,_,sz,sub⟩ := live.cutoff
    have eq := Finset.eq_of_subset_of_card_le sub (show M.card ≤ C.card by omega)
    exact eq ▸ hc
  · exact at_cutoff st hm hs

private theorem zero_of_stop {ok : ℕ → State n → Prop} {X : State n → ℝ} {k : ℕ} {M : State n}
    (bad : ¬ ok k M) : stopped st ok X k M = 0 := by cases k <;> simp [stopped,bad]

private theorem tail_one {ok : ℕ → State n → Prop} {h : ℕ}
    (draw : ∀ k M, At st (ok 0) h (k+1) M → (eligibleNextEdges st M).Nonempty)
    (k : ℕ) (M : State n) (hk : k ≤ h) (hm : At st (ok 0) h k M) :
    stopped st (guard st ok h) (fun _ => 1) k M = 1 := by
  have pass : guard st ok h k M := by simpa [guard,hk] using hm
  induction k generalizing M with
  | zero => simp [stopped,pass]
  | succ k ih =>
    rw [stopped,ite_eq_left pass]
    have child e (he : e ∈ eligibleNextEdges st M) :
        stopped st (guard st ok h) (fun _ => 1) k (insert e M) = 1 := by
      have live := At.next st hm he
      exact ih _ (by omega) live (by simp [guard,show k ≤ h by omega,live])
    rw [Finset.sum_congr rfl child]
    simp [Finset.card_ne_zero.mpr (draw k M hm)]

/-- For the exact frozen uniform sampler, extending the guarded prefix through
all remaining slots loses zero probability mass. The input guard is arbitrary
and its terminal tracking estimate is needed only at valid cutoff states. -/
theorem stopped_mass {ok : ℕ → State n → Prop} {h : ℕ} {δ : ℝ}
    (track : ∀ C, Valid st C → C.card+h = st.targetSize → ok 0 C → CutoffEdges st δ C)
    (hf : 0 < f_min) (large : 16 ≤ f_min*(n:ℝ)) (err : δ+2*C_forb ≤ f_min^2*(n:ℝ)/16)
    (short : 4*(h:ℝ) ≤ f_min^2*(n:ℝ)/4)
    (t : ℕ) (M : State n) (hm : Valid st M) (size : M.card+(t+h) = st.targetSize) :
    stopped st (guard st ok h) (fun _ => 1) (t+h) M =
      stopped st ok (fun _ => 1) t M := by
  induction t generalizing M with
  | zero =>
    simp only [Nat.zero_add] at size ⊢
    by_cases hp : ok 0 M
    · rw [tail_one st (fun _ _ hv => available st hv track hf large err short)
        h M le_rfl (at_cutoff st hm size hp)]
      simp [stopped,hp]
    · rw [zero_of_stop st (by simpa [guard,cutoff_iff st hm size] using hp)]
      simp [stopped,hp]
  | succ t ih =>
    rw [Nat.succ_add,stopped,stopped]
    have guards : guard st ok h (t+h+1) M ↔ ok (t+1) M := by
      simp [guard,show ¬ t+h+1 ≤ h by omega,hm,show M.card+(t+h+1) = st.targetSize by omega,
        show t+h+1-h = t+1 by omega]
    by_cases hp : ok (t+1) M
    · rw [ite_eq_left (guards.mpr hp),ite_eq_left hp]
      congr 1
      apply Finset.sum_congr rfl
      intro e he
      exact ih _ (valid_insert st hm he) (by rw [Finset.card_insert_of_notMem (fresh st he)]; omega)
    · rw [ite_eq_right (mt guards.mp hp),ite_eq_right hp]

/-- Every live terminal path contributes to the unguarded frozen probability
of any event certified at those terminal states. -/
theorem stopped_le_event {ok : ℕ → State n → Prop} {P : State n → Prop}
    (finish : ∀ M, ok 0 M → P M) (t : ℕ) (M : State n) :
    stopped st ok (fun _ => 1) t M ≤ greedyEventProb st P t M := by
  classical
  rw [prob_eq_mean]
  induction t generalizing M with
  | zero =>
    simp only [stopped,mean]
    by_cases h : ok 0 M
    · simp [h,finish M h]
    · simp [h]; split <;> norm_num
  | succ t ih =>
    rw [stopped]
    split
    · exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun e _ => ih (insert e M)) (by positivity)
    · exact mean_nonneg st (fun _ => by split <;> norm_num) _ _

/-- A lower bound on tracked cutoff mass transfers to the frozen process at
the full horizon, with the actual cutoff witness still available for stability. -/
theorem full_event {ok : ℕ → State n → Prop} {h : ℕ} {δ : ℝ}
    (track : ∀ C, Valid st C → C.card+h = st.targetSize → ok 0 C → CutoffEdges st δ C)
    (hf : 0 < f_min) (large : 16 ≤ f_min*(n:ℝ)) (err : δ+2*C_forb ≤ f_min^2*(n:ℝ)/16)
    (short : 4*(h:ℝ) ≤ f_min^2*(n:ℝ)/4)
    (t : ℕ) (hs : st.M₀.card+(t+h) = st.targetSize) :
    stopped st ok (fun _ => 1) t st.M₀ ≤
      greedyEventProb st (At st (ok 0) h 0) (st.targetSize-st.M₀.card) st.M₀ := by
  rw [← stopped_mass st track hf large err short t st.M₀ (valid_seed st) hs,
    show st.targetSize - st.M₀.card = t+h by omega]
  exact stopped_le_event st (fun M hM => by simpa [guard] using hM) _ _

end Bermond.Greedy.Tail
