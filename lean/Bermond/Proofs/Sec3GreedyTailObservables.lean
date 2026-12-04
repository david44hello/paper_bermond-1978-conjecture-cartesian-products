-- Copyright (C) Dave Goel 2026--now.
-- SPDX-License-Identifier: Apache-2.0
module

public import Bermond.Proofs.Sec3GreedyTailStopped
public import Bermond.Proofs.Sec3StabilityTargets
public import Bermond.Proofs.Sec3StabilityTests

/-! # Transferring verified cutoff observables through the full greedy tail -/

@[expose] public section

namespace Bermond.Greedy.Tail

variable {n s C_forb : ℕ} [NeZero n] {c₁ f_min κ : ℝ}
variable (st : Stage1Setup n s c₁ f_min κ C_forb)

/-- Actual indexed test families at the cutoff. Multiple indices with the
same footprint are counted separately. -/
def CutoffTests (δ : ℝ) (C : State n) : Prop :=
  ∀ j ∈ st.C_colors, ∃ T : Finset (Stability.TestIndex n),
    let Q := live T (Stability.footprint st) (free st C)
    (∀ p ∈ Q, Stability.TestGood st j (free st C) p) ∧
    7/8*κ*(n:ℝ) ≤ T.card ∧
    (T.card:ℝ)*(Stability.fraction st C)^4 - δ ≤ Q.card

def Verified (ε : ℝ) (C : State n) : Prop :=
  Stability.Estimates st C (ε*n) (ε*n) (ε*n^2) ∧ CutoffTests st (ε*n) C

/-- All leaf conclusions of Lemma 3.3 that are deterministic after the cutoff. -/
def Finished (ε : ℝ) (M : State n) : Prop :=
  M.card = st.targetSize ∧ st.M₀ ⊆ M ∧
    IsRainbowMatching st.decomp.cycles st.C_colors st.k (workingCols n) (M.image (toW st)) ∧
    (∀ e ∈ M.image (toW st), e ∉ st.F_forb) ∧
    Stability.Estimates st M (5*ε*n) (9*ε*n) (5*ε*n^2) ∧
    ∀ j ∈ st.C_colors, ∃ Q : Finset (Stability.TestIndex n),
      (∀ p ∈ Q, Stability.TestGood st j (free st M) p) ∧
      (1:ℝ)/2*κ*f_min^4*n ≤ Q.card

omit [NeZero n] in
theorem exact_edits {C M : State n} (sub : C ⊆ M) :
    symmDiffCard C M = M.card-C.card := by
  simp only [symmDiffCard,Finset.sdiff_eq_empty_iff_subset.mpr sub,Finset.empty_union,
    Finset.card_sdiff_of_subset sub]

theorem cutoff_density_tests {C : State n} (hc : Valid st C) (hs : C.card ≤ st.targetSize)
    (large : 64 ≤ f_min*(n:ℝ)) : 15*f_min/16 ≤ Stability.fraction st C := by
  have hn : (0:ℝ) < n := by exact_mod_cast NeZero.pos n
  have cn := free_card st hc.matching
  have hw := st.hW_pos
  have eq : (free st C).card + 2*C.card + 4 = n := by omega
  have eq' : ((free st C).card:ℝ) + 2*(C.card:ℝ) + 4 = n := by exact_mod_cast eq
  have hs' : (C.card:ℝ) ≤ st.targetSize := by exact_mod_cast hs
  have lim := st.hfree_floor
  change f_min*(n:ℝ) ≤ (n:ℝ)-2*(st.targetSize:ℝ) at lim
  change _ ≤ ((free st C).card:ℝ)/n
  apply (le_div_iff₀ hn).mpr
  nlinarith

/-- Quantitative observable transfer for any final continuation. -/
theorem finished {P : State n → Prop} {M : State n} {ε : ℝ} {h : ℕ}
    (hm : At st P h 0 M)
    (verify : ∀ C, Valid st C → C.card+h = st.targetSize → P C → Verified st ε C)
    (hf : 0 ≤ f_min) (hk : 0 ≤ κ) (large : 64 ≤ f_min*(n:ℝ))
    (budget : (h:ℝ) ≤ ε*n) (margin : ε ≤ κ*f_min^4/136) : Finished st ε M := by
  obtain ⟨sz,seed,allowed,rainbow,C,hp,hc,ch,sub,_,_⟩ := completion st hm
  obtain ⟨est,tests⟩ := verify C hc ch hp
  have edits : symmDiffCard C M ≤ h := by rw [exact_edits sub]; omega
  have finalEst := Stability.estimates_edit st C M edits est
  have scaled := mul_le_mul_of_nonneg_right budget (Nat.cast_nonneg n : (0:ℝ) ≤ n)
  refine ⟨sz,seed,rainbow,allowed,⟨?_,?_,?_⟩,?_⟩
  · intro z; exact (finalEst.degree z).trans (by linarith)
  · intro j hj; exact (finalEst.edges j hj).trans (by linarith)
  · intro S I hI; exact (finalEst.rectangle S I hI).trans (by nlinarith)
  · intro j hj
    obtain ⟨T,hqual,hcard,hcount⟩ := tests j hj
    let Q := live T (Stability.footprint st) (free st C)
    obtain ⟨Q',_,qual,le⟩ := Stability.surviving_tests st C M edits j Q hqual
    refine ⟨Q',qual,?_⟩
    have loss : (Q.card:ℝ) ≤ Q'.card + 16*(h:ℝ) := by exact_mod_cast le
    have frac := cutoff_density_tests st hc (by omega) large
    have pow₄ := pow_le_pow_left₀ (show 0 ≤ 15*f_min/16 by positivity) frac 4
    have main := mul_le_mul hcard pow₄ (by positivity) (Nat.cast_nonneg T.card)
    have lower : (5:ℝ)/8 * κ*f_min^4*n ≤ (7/8*κ*(n:ℝ))*(15*f_min/16)^4 := by
      nlinarith [mul_nonneg (mul_nonneg hk (pow_nonneg hf 4)) (Nat.cast_nonneg n : (0:ℝ) ≤ n)]
    have allowance := mul_le_mul_of_nonneg_right margin (Nat.cast_nonneg n : (0:ℝ) ≤ n)
    change (T.card:ℝ)*Stability.fraction st C^4 - ε*n ≤ (Q.card:ℝ) at hcount
    nlinarith [lower.trans main]

/-- Pointwise interface to the separate circuit-nullity estimate. -/
theorem raw_of_finished {M : State n} {ε L : ℝ} (hm : Finished st ε M)
    (nullity : (f2Nullity (signedCrossingMatrix st.σ M):ℝ) ≤
      L * Real.sqrt ((st.targetSize:ℝ) * Real.log (st.targetSize:ℝ))) :
    StageRepair.RawGood st 5 9 5 L ε M := by
  obtain ⟨_,seed,rainbow,allowed,est,tests⟩ := hm
  exact ⟨seed,rainbow,allowed,est.edges,est.degree,tests,est.rectangle,nullity⟩

/-- The deterministic truncation time, starting at the actual seed. -/
theorem time_split {ε : ℝ} (he : 0 ≤ ε) (small : ε ≤ 1/2)
    (big : 8 ≤ st.targetSize) :
    let h := ⌊ε*(st.targetSize:ℝ)⌋₊
    st.M₀.card + (st.targetSize-st.M₀.card-h+h) = st.targetSize := by
  have seed : st.M₀.card ≤ 4 := by
    rcases st.hM₀_cases with ⟨_,e⟩ | ⟨_,_,_,h | h⟩
    · simp [e]
    · omega
    · omega
  have le := Nat.floor_le (mul_nonneg he (Nat.cast_nonneg st.targetSize))
  have hh := mul_le_mul_of_nonneg_right small (Nat.cast_nonneg st.targetSize : (0:ℝ) ≤ st.targetSize)
  have max : 2*⌊ε*(st.targetSize:ℝ)⌋₊ ≤ st.targetSize := by
    exact_mod_cast (show 2*(⌊ε*(st.targetSize:ℝ)⌋₊:ℝ) ≤ st.targetSize by linarith)
  dsimp only
  omega

/-- A verified prefix at the printed cutoff has the same mass under the full
guard and all of its terminal states satisfy the final observable bounds. -/
theorem floor_completion {ε : ℝ} (hf : 0 < f_min) (hk : 0 ≤ κ) (he : 0 ≤ ε)
    (small : ε ≤ 1/2) (poolMargin : ε ≤ f_min^2/32) (testMargin : ε ≤ κ*f_min^4/136)
    (large : 64 ≤ f_min*(n:ℝ)) (fixed : 2*(C_forb:ℝ) ≤ f_min^2*(n:ℝ)/32)
    (big : 8 ≤ st.targetSize) (ok : ℕ → State n → Prop)
    (verify : ∀ C, Valid st C → C.card+⌊ε*(st.targetSize:ℝ)⌋₊ = st.targetSize →
      ok 0 C → Verified st ε C) :
    let h := ⌊ε*(st.targetSize:ℝ)⌋₊
    let T := st.targetSize-st.M₀.card-h
    stopped st (guard st ok h) (fun _ => 1) (T+h) st.M₀ =
      stopped st ok (fun _ => 1) T st.M₀ ∧
    (∀ M, guard st ok h 0 M → Finished st ε M) ∧
    stopped st ok (fun _ => 1) T st.M₀ ≤
      greedyEventProb st (Finished st ε) (st.targetSize-st.M₀.card) st.M₀ := by
  let h := ⌊ε*(st.targetSize:ℝ)⌋₊
  let T := st.targetSize-st.M₀.card-h
  have sz : st.M₀.card+(T+h) = st.targetSize := time_split st he small big
  have hq : (st.targetSize:ℝ) ≤ n := by exact_mod_cast target_le_order st hf.le
  have budget : (h:ℝ) ≤ ε*n := (Nat.floor_le (mul_nonneg he (Nat.cast_nonneg _))).trans
    (mul_le_mul_of_nonneg_left hq he)
  have err : ε*n+2*C_forb ≤ f_min^2*(n:ℝ)/16 := by
    have h₁ := mul_le_mul_of_nonneg_right poolMargin (Nat.cast_nonneg n : (0:ℝ) ≤ n)
    linarith
  have sh : 4*(h:ℝ) ≤ f_min^2*(n:ℝ)/4 := floor_short st hf.le he
    (by nlinarith [sq_nonneg f_min])
  have eq := stopped_mass st (ok := ok) (h := h) (δ := ε*n)
    (fun C hv sc okC => (verify C hv sc okC).1.edges) hf (by linarith) err sh T st.M₀ (valid_seed st) sz
  have terminal (M : State n) (pass : guard st ok h 0 M) : Finished st ε M := by
    exact finished st (by simpa [guard] using pass) verify hf.le hk large budget testMargin
  refine ⟨eq,terminal,?_⟩
  rw [← eq,show st.targetSize-st.M₀.card = T+h by omega]
  exact stopped_le_event st terminal _ _

end Bermond.Greedy.Tail
