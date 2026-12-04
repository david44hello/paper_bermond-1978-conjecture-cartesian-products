-- Copyright (C) Dave Goel 2026--now.
-- SPDX-License-Identifier: Apache-2.0
module

public import Bermond.Proofs.Sec3GreedyCoordinates
public import Bermond.Proofs.Sec3GreedyStaticMean

@[expose] public section

namespace Bermond.Greedy

open Finset

variable {n s C_forb : ℕ} [NeZero n] {c₁ f_min κ : ℝ}
variable (st : Stage1Setup n s c₁ f_min κ C_forb)

/-- The active-degree estimates in the prefix tracker, for any valid state
whose sampling rates and current deviation satisfy the tracking bounds. -/
theorem activeEst_of_rates {a K : ℝ} (ha : 0 < a) (hK : 0 ≤ K) :
    ∀ M : State n, Valid st M → ∀ b : ℝ, 0 ≤ b → Rates st M b K →
    a*n ≤ (active st M).card → ∀ z : Fin n, |activeDev st M z| ≤ b →
    (∀ e ∈ eligibleNextEdges st M, |activeDev st (insert e M) z - activeDev st M z| ≤ 12) ∧
    |Tracking.avg (eligibleNextEdges st M) (fun e => activeDev st (insert e M) z - activeDev st M z)| ≤
      (8*K+1/a+4)*(b+1)/n := by
  intro M hm b hb rates slots z hz
  let h : ℝ := (active st M).card
  let F : ℝ := (free st M).card
  let E : ℝ := (eligibleNextEdges st M).card
  let d : ℝ := activeDegree st M z
  have hn : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
  have hpos : 0 < h := (mul_pos ha hn).trans_le slots
  have hle : h ≤ n := by
    have hs := card_le_univ (active st M)
    simp only [Fintype.card_fin] at hs
    dsimp only [h]
    exact_mod_cast (show (active st M).card ≤ n by have := st.hn_lo; omega)
  have Fle : F ≤ n := by simpa [F] using (Nat.cast_le (α := ℝ)).mpr (card_le_univ (free st M))
  have dle : d ≤ n := (show d ≤ F by
    dsimp only [d,F]; exact_mod_cast activeDegree_le_sites st M z).trans Fle
  obtain ⟨e₀,he₀⟩ := rates.nonempty
  have Ftwo : 2 ≤ F := by
    dsimp only [F]
    exact_mod_cast (show 2 ≤ (free st M).card by have := free_card_step st he₀; omega)
  have Fpos : 0 < F := by linarith
  -- Both h and |F| fall by fixed amounts, so the target change is independent of e.
  let t := (4*h+2*F-4)/(n:ℝ)
  have drop e (he : e ∈ eligibleNextEdges st M) :
      activeTarget st M - activeTarget st (insert e M) = t := by
    rw [activeTarget_step st hm he]
    change (2/F + 1/h) * (2*h*F/n) - 4/n = (4*h+2*F-4)/n
    field_simp
    ring
  have tbound : 0 ≤ t ∧ t ≤ 6 := by
    constructor
    · exact div_nonneg (by linarith) hn.le
    · exact (div_le_iff₀ hn).mpr (by linarith)
  constructor
  · intro e he
    have inc := abs_le.mp (activeDegree_step st hm he z)
    unfold activeDev
    rw [abs_le]
    constructor <;> linarith only [inc.1,inc.2,drop e he,tbound.1,tbound.2]
  · let δ := K*(b+1)/(n:ℝ)^2
    have δpos : 0 ≤ δ := by dsimp [δ]; positivity
    have raw := activeDegree_drift st hm z rates.nonempty δ δ rates.site rates.color
    have centered := activeDegree_centered_drift st hm z he₀ _ raw
    rw [drop e₀ he₀] at centered
    have avg_eq : Tracking.avg (eligibleNextEdges st M) (fun e => activeDev st (insert e M) z - activeDev st M z) =
        -(activeMeanDrop st M z - t) := by
      let loss := fun e => d - (activeDegree st (insert e M) z : ℝ)
      calc
        _ = Tracking.avg (eligibleNextEdges st M) (fun e => -loss e - (-t)) := by
          apply avg_congr_on
          intro e he
          dsimp only [activeDev, loss, d]
          linarith only [drop e he]
        _ = -Tracking.avg (eligibleNextEdges st M) loss - (-t) :=
          avg_neg_sub_const _ rates.nonempty _ _
        _ = _ := by change -(activeMeanDrop st M z) - -t = _; ring
    rw [avg_eq, abs_neg]
    apply centered.trans
    have rate : activeRate st M ≤ (K+1/a)/n := by
      have inv := one_div_le_one_div_of_le (mul_pos ha hn) slots
      calc activeRate st M ≤ K/n + 1/(a*n) := add_le_add rates.port inv
           _ = _ := by ring
    have joint : 4*h/E ≤ 4*(n:ℝ)*(K/(n:ℝ)^2) := by
      calc _ = 4*h*(1/E) := by ring
           _ ≤ _ := mul_le_mul (by linarith only [hle]) rates.inv (by dsimp [E]; positivity) (by positivity)
    have curve : activeRate st M * |d-activeTarget st M| ≤ (K+1/a)/n*b := by
      exact mul_le_mul rate hz (abs_nonneg _) (by positivity)
    change d*(δ+δ) + 4*h/E + activeRate st M * |d-activeTarget st M| + 4/n ≤ _
    calc _ ≤ n*(δ+δ) + 4*n*(K/(n:ℝ)^2) + (K+1/a)/n*b + 4/n :=
           add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_right dle (by positivity)) joint) curve) le_rfl
         _ ≤ _ := by
           dsimp only [δ]
           field_simp
           nlinarith only [mul_nonneg hK hb, hK, hb, ha.le, mul_nonneg ha.le hb,
             mul_nonneg ha.le hK, mul_nonneg ha.le (mul_nonneg hK hb)]

end Bermond.Greedy
