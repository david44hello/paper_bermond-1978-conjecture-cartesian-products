-- Copyright (C) Dave Goel 2026--now.
-- SPDX-License-Identifier: Apache-2.0
module

public import Bermond.Proofs.Sec3GreedyFamilies
public import Mathlib.Tactic.Ring

/-! # Bounded increments and conditional drift for one-, two-, and four-site statistics -/

@[expose] public section

namespace Bermond.Greedy

variable {V J : Type*} [DecidableEq V] [DecidableEq J]

omit [DecidableEq J] in
theorem live_drop (T : Finset J) (sites : J → Finset V) (F : Finset V) (e : Sym2 V) :
    ((live T sites F).card : ℝ) - (live T sites (F \ e.toFinset)).card =
      ∑ j ∈ live T sites F, bit (∃ v ∈ sites j, v ∈ e) := by
  classical
  let L := live T sites F
  let hit := fun j => ∃ v ∈ sites j, v ∈ e
  let _ : DecidablePred hit := fun j => Classical.propDecidable (hit j)
  have eq : live T sites (F \ e.toFinset) = L.filter (fun j => ¬hit j) := by
    ext j
    simp only [L,live,Finset.mem_filter]
    constructor
    · rintro ⟨hj,h⟩
      exact ⟨⟨hj,fun v hv => (Finset.mem_sdiff.mp (h hv)).1⟩,
        fun ⟨v,hv,he⟩ => (Finset.mem_sdiff.mp (h hv)).2 (Sym2.mem_toFinset.mpr he)⟩
    · rintro ⟨⟨hj,h⟩,hh⟩
      exact ⟨hj,fun v hv => Finset.mem_sdiff.mpr ⟨h hv,fun he => hh ⟨v,hv,Sym2.mem_toFinset.mp he⟩⟩⟩
  rw [eq,sum_bit]
  have count := Finset.card_filter_add_card_filter_not (s := L) (p := hit)
  change (L.card : ℝ) - _ = _
  exact_mod_cast (show (L.card : ℤ) - (L.filter (fun j => ¬hit j)).card = (L.filter hit).card by omega)

theorem live_step_bound (T : Finset J) (sites : J → Finset V) (F : Finset V) (d : ℕ)
    (thin : ∀ v, (T.filter fun j => v ∈ sites j).card ≤ d) (e : Sym2 V) (hne : ¬e.IsDiag) :
    |((live T sites (F \ e.toFinset)).card : ℝ) - (live T sites F).card| ≤ 2*d := by
  have lo : (live T sites (F \ e.toFinset)).card ≤ (live T sites F).card :=
    Finset.card_le_card fun j hj => by
      obtain ⟨hT,hs⟩ := Finset.mem_filter.mp hj
      exact Finset.mem_filter.mpr ⟨hT,hs.trans Finset.sdiff_subset⟩
  have hi := live_tail T sites F e.toFinset d (fun v _ => thin v)
  rw [Sym2.card_toFinset_of_not_isDiag e hne] at hi
  rw [abs_of_nonpos (sub_nonpos.mpr (Nat.cast_le.mpr lo))]
  exact_mod_cast (show -((live T sites (F \ e.toFinset)).card - ((live T sites F).card : ℤ)) ≤ 2*d by omega)

omit [DecidableEq J] in
/-- The average is that of the actual simple edge set, so each possible double hit
has probability at most `1 / A.card`. Multiplicities of test footprints are retained. -/
theorem live_drift (A : Finset (Sym2 V)) (T : Finset J) (sites : J → Finset V) (F : Finset V)
    (k : ℕ) (hk : ∀ j ∈ T, (sites j).card = k) (ha : A.Nonempty) (hnd : ∀ e ∈ A, ¬e.IsDiag)
    (p δ : ℝ) (site : ∀ v ∈ F, |(∑ e ∈ A, bit (v ∈ e))/A.card - p| ≤ δ) :
    let L := live T sites F
    |(∑ e ∈ A, ((L.card : ℝ) - (live T sites (F \ e.toFinset)).card))/A.card -
      L.card*(k*p)| ≤ L.card*(k*δ + (Nat.choose (k+1) 2 : ℝ)/A.card) := by
  classical
  let L := live T sites F
  let hit := fun (j : J) (e : Sym2 V) => bit (∃ v ∈ sites j, v ∈ e)
  have point (j) (hj : j ∈ L) :
      |(∑ e ∈ A, hit j e)/A.card - k*p| ≤ k*δ + (Nat.choose (k+1) 2 : ℝ)/A.card := by
    obtain ⟨ht,hf⟩ := Finset.mem_filter.mp hj
    simpa only [hk j ht] using test_hit_drift A (sites j) ha hnd p δ (fun v hv => site v (hf hv))
  have ex : (∑ e ∈ A, ((L.card : ℝ) - (live T sites (F \ e.toFinset)).card))/A.card =
      ∑ j ∈ L, (∑ e ∈ A, hit j e)/A.card := by
    simp only [L,live_drop,hit,← Finset.sum_div]
    rw [Finset.sum_comm]
  change |_ - (L.card : ℝ)*(k*p)| ≤ _
  rw [ex,← nsmul_eq_mul,← Finset.sum_const,← Finset.sum_sub_distrib]
  exact (Finset.abs_sum_le_sum_abs ..).trans (by simpa only [Finset.sum_const,nsmul_eq_mul] using Finset.sum_le_sum point)

/-- The discrete target increment differs from its first derivative by at most `7*r²`
for each of the three footprint sizes used in the paper. -/
theorem power_remainder {f r : ℝ} (hr : 0 ≤ r) (hrf : r ≤ f) (hf : f ≤ 1)
    (k : ℕ) (hk : k = 1 ∨ k = 2 ∨ k = 4) :
    |(f-r)^k - f^k + k*r*f^(k-1)| ≤ 7*r^2 := by
  have hf0 := hr.trans hrf
  have hr1 := hrf.trans hf
  rcases hk with rfl | rfl | rfl
  · norm_num; positivity
  · norm_num
    rw [show (f-r)^2-f^2+2*r*f = r^2 by ring,abs_of_nonneg (sq_nonneg _)]
    nlinarith [sq_nonneg r]
  · norm_num
    rw [show (f-r)^4-f^4+4*r*f^3 = (6*f^2-4*f*r+r^2)*r^2 by ring,
      abs_mul,abs_of_nonneg (sq_nonneg r)]
    have low : 0 ≤ 6*f^2-4*f*r+r^2 := by nlinarith [sq_nonneg (2*f-r),sq_nonneg f]
    rw [abs_of_nonneg low]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg r)
    nlinarith [mul_nonneg hf0 hr, mul_nonneg (sub_nonneg.mpr hf) (by linarith : 0 ≤ 1+f),
      mul_nonneg (sub_nonneg.mpr hr1) (by linarith : 0 ≤ 1+r)]

end Bermond.Greedy
