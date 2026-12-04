-- Copyright (C) Dave Goel 2026--now.
-- SPDX-License-Identifier: Apache-2.0
module

public import Bermond.Defs.External
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.MeanInequalities
public import Mathlib.Tactic.Positivity
public import Mathlib.Algebra.Order.Chebyshev

/-!
# Talagrand's certifiable concentration inequality

For every observation of a finite Bernoulli product, the cube induction constructs
a probability distribution supported on the event being measured. Its coordinate
mismatch probabilities have a squared norm with a controlled exponential moment.
A certificate gives a lower bound on this same norm at observations in the opposite
tail. The resulting two-event inequality yields both median bounds, including for
degenerate coordinate biases.

This is the convex-distance argument of Michel Talagrand, *Concentration of measure
and isoperimetric inequalities in product spaces*, Publ. Math. IHÉS 81 (1995).
-/

@[expose] public section

namespace Bermond.TalagrandProof

/-! ## Mismatch costs and event-supported distributions -/

section Base

abbrev Cube (m : ℕ) := Fin m → Bool

def mismatch {m : ℕ} (x y : Cube m) (i : Fin m) : ℝ := if x i = y i then 0 else 1

def coord {m : ℕ} (d : FinProb (Cube m)) (x : Cube m) (i : Fin m) : ℝ :=
  d.expect (fun y => mismatch x y i)

def energy {m : ℕ} (d : FinProb (Cube m)) (x : Cube m) : ℝ :=
  ∑ i, (coord d x i)^2

def Supported {m : ℕ} (d : FinProb (Cube m)) (A : Finset (Cube m)) : Prop :=
  ∀ y, y ∉ A → d.weight y = 0

def slice {m : ℕ} (A : Finset (Cube (m+1))) (b : Bool) : Finset (Cube m) :=
  Finset.univ.filter fun x => Fin.cons b x ∈ A

noncomputable abbrev mass {m : ℕ} (μ : FinProb (Cube m)) (A : Finset (Cube m)) : ℝ :=
  μ.prob (fun x => x ∈ A)

/-- The two-event inequality supplied by the Bernoulli cube induction. -/
def EventBound : Prop :=
  ∀ (m : ℕ) (p : Fin m → ℝ) (h0 : ∀ i, 0 ≤ p i) (h1 : ∀ i, p i ≤ 1)
    (A B : Finset (Cube m)) (u : ℝ),
    (∀ x ∈ B, ∀ d : FinProb (Cube m), Supported d A → u ≤ energy d x) →
    mass (bernoulliProd p h0 h1) A * mass (bernoulliProd p h0 h1) B ≤ Real.exp (-u/4)

end Base

/-! ## Splitting a Bernoulli product at the first coordinate -/

section Product

/-- Split the product expectation by the first coin, including biases zero and one. -/
theorem expect_cons {m : ℕ} (p : Fin (m+1) → ℝ) (hp0 : ∀ i, 0 ≤ p i)
    (hp1 : ∀ i, p i ≤ 1) (F : Cube (m+1) → ℝ) :
    (bernoulliProd p hp0 hp1).expect F =
      (1 - p 0) * (bernoulliProd (fun i : Fin m => p i.succ) (fun i => hp0 i.succ)
        (fun i => hp1 i.succ)).expect (fun x => F (Fin.cons false x)) +
      p 0 * (bernoulliProd (fun i : Fin m => p i.succ) (fun i => hp0 i.succ)
        (fun i => hp1 i.succ)).expect (fun x => F (Fin.cons true x)) := by
  classical
  have weight (b : Bool) (x : Cube m) :
      bernoulliWeight p (Fin.cons b x) =
        (if b then p 0 else 1 - p 0) * bernoulliWeight (fun i => p i.succ) x := by
    unfold bernoulliWeight
    rw [Fin.prod_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
  let split := Fin.consEquiv (fun _ : Fin (m+1) => Bool)
  change (∑ x : Cube (m+1), bernoulliWeight p x * F x) = _
  rw [← split.sum_comp (fun x => bernoulliWeight p x * F x), Fintype.sum_prod_type, Fintype.sum_bool]
  change (∑ x : Cube m, bernoulliWeight p (Fin.cons true x) * F (Fin.cons true x)) +
    (∑ x : Cube m, bernoulliWeight p (Fin.cons false x) * F (Fin.cons false x)) = _
  simp only [weight, Bool.false_eq_true, ite_false, ite_true,
    mul_assoc, ← Finset.mul_sum, FinProb.expect, bernoulliProd]
  exact add_comm _ _

private theorem product_mass_indicator {m : ℕ} (μ : FinProb (Cube m)) (A : Finset (Cube m)) :
    mass μ A = μ.expect (fun x => if x ∈ A then 1 else 0) := by
  classical
  simp [mass, FinProb.prob, FinProb.expect, mul_ite]

/-- The mass of a cube event is the weighted sum of its two slice masses. -/
theorem mass_cons {m : ℕ} (p : Fin (m+1) → ℝ) (hp0 : ∀ i, 0 ≤ p i)
    (hp1 : ∀ i, p i ≤ 1) (A : Finset (Cube (m+1))) :
    mass (bernoulliProd p hp0 hp1) A =
      (1 - p 0) * mass (bernoulliProd (fun i : Fin m => p i.succ)
        (fun i => hp0 i.succ) (fun i => hp1 i.succ)) (slice A false) +
      p 0 * mass (bernoulliProd (fun i : Fin m => p i.succ)
        (fun i => hp0 i.succ) (fun i => hp1 i.succ)) (slice A true) := by
  classical
  simp only [product_mass_indicator, expect_cons p hp0 hp1, slice, Finset.mem_filter,
    Finset.mem_univ, true_and]

theorem mass_nonneg {m : ℕ} (μ : FinProb (Cube m)) (A : Finset (Cube m)) : 0 ≤ mass μ A :=
  Finset.sum_nonneg fun x _ => μ.nonneg x

theorem mass_le_one {m : ℕ} (μ : FinProb (Cube m)) (A : Finset (Cube m)) : mass μ A ≤ 1 := by
  classical
  rw [← μ.sum_one]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun x _ _ => μ.nonneg x)

end Product

/-! ## Lifting and mixing distributions on two slices -/

section Mix

/-- Place the entire distribution on the face with first coordinate `c`. -/
noncomputable def liftOnly {m : ℕ} (c : Bool) (e : FinProb (Cube m)) :
    FinProb (Cube (m+1)) where
  weight y := ∑ z, if Fin.cons c z = y then e.weight z else 0
  nonneg y := Finset.sum_nonneg fun z _ => by split <;> first | exact e.nonneg z | exact le_rfl
  sum_one := by
    rw [Finset.sum_comm]
    simpa using e.sum_one

theorem liftOnly_supported {m : ℕ} (A : Finset (Cube (m+1))) (c : Bool) (e : FinProb (Cube m))
    (he : Supported e (slice A c)) : Supported (liftOnly c e) A := by
  intro y hy
  apply Finset.sum_eq_zero
  intro z _
  by_cases eq : Fin.cons c z = y
  · exact (ite_eq_left eq).trans (he z (by simpa [slice,eq] using hy))
  · exact ite_eq_right eq

private theorem liftOnly_expect_cons {m : ℕ} (c : Bool) (e : FinProb (Cube m))
    (f : Cube (m+1) → ℝ) :
    (liftOnly c e).expect f = e.expect (fun z => f (Fin.cons c z)) := by
  classical
  unfold FinProb.expect
  simp only [liftOnly,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro z _
  simp [ite_mul]

private theorem liftOnly_coord_head {m : ℕ} (b c : Bool) (e : FinProb (Cube m)) (x : Cube m) :
    coord (liftOnly c e) (Fin.cons b x) 0 = if b = c then 0 else 1 := by
  unfold coord
  rw [liftOnly_expect_cons]
  simp [FinProb.expect,mismatch,e.sum_one]

private theorem liftOnly_coord_tail {m : ℕ} (b c : Bool) (e : FinProb (Cube m)) (x : Cube m)
    (i : Fin m) : coord (liftOnly c e) (Fin.cons b x) i.succ = coord e x i := by
  unfold coord
  rw [liftOnly_expect_cons]
  simp [mismatch]

theorem liftOnly_energy_le {m : ℕ} (b c : Bool) (e : FinProb (Cube m)) (x : Cube m) :
    energy (liftOnly c e) (Fin.cons b x) ≤ energy e x + 1 := by
  unfold energy
  rw [Fin.sum_univ_succ]
  simp only [liftOnly_coord_head,liftOnly_coord_tail]
  split <;> simp [add_comm]

/-- Mix the pushforwards onto two faces. Coincident faces are allowed. -/
noncomputable def liftMix {m : ℕ} (b c : Bool) (l : ℝ) (h0 : 0 ≤ l) (h1 : l ≤ 1)
    (d e : FinProb (Cube m)) : FinProb (Cube (m+1)) where
  weight y := l*(liftOnly b d).weight y + (1-l)*(liftOnly c e).weight y
  nonneg y := add_nonneg (mul_nonneg h0 ((liftOnly b d).nonneg y))
    (mul_nonneg (sub_nonneg.mpr h1) ((liftOnly c e).nonneg y))
  sum_one := by
    rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,
      (liftOnly b d).sum_one,(liftOnly c e).sum_one]
    ring

theorem liftMix_supported {m : ℕ} (A : Finset (Cube (m+1))) (b c : Bool) (l : ℝ)
    (h0 : 0 ≤ l) (h1 : l ≤ 1) (d e : FinProb (Cube m))
    (hd : Supported d (slice A b)) (he : Supported e (slice A c)) :
    Supported (liftMix b c l h0 h1 d e) A := by
  intro y hy
  change l*(liftOnly b d).weight y + (1-l)*(liftOnly c e).weight y = 0
  rw [liftOnly_supported A b d hd y hy,liftOnly_supported A c e he y hy]
  ring

private theorem liftMix_coord_split {m : ℕ} (b c : Bool) (l : ℝ) (h0 : 0 ≤ l) (h1 : l ≤ 1)
    (d e : FinProb (Cube m)) (y : Cube (m+1)) (i : Fin (m+1)) :
    coord (liftMix b c l h0 h1 d e) y i =
      l*coord (liftOnly b d) y i + (1-l)*coord (liftOnly c e) y i := by
  simp only [coord,FinProb.expect,liftMix,add_mul,mul_assoc,Finset.sum_add_distrib,
    ← Finset.mul_sum]

theorem liftMix_energy_le {m : ℕ} (b c : Bool) (l : ℝ) (h0 : 0 ≤ l) (h1 : l ≤ 1)
    (d e : FinProb (Cube m)) (x : Cube m) :
    energy (liftMix b c l h0 h1 d e) (Fin.cons b x) ≤
      l*energy d x + (1-l)*energy e x + (1-l)^2 := by
  let μ := liftMix b c l h0 h1 d e
  have head : (coord μ (Fin.cons b x) 0)^2 ≤ (1-l)^2 := by
    simp only [μ,liftMix_coord_split,liftOnly_coord_head,ite_true,mul_zero,zero_add]
    split <;> simp [sq_nonneg]
  have tail (i : Fin m) : (coord μ (Fin.cons b x) i.succ)^2 ≤
      l*(coord d x i)^2 + (1-l)*(coord e x i)^2 := by
    rw [show μ = _ from rfl,liftMix_coord_split,liftOnly_coord_tail,liftOnly_coord_tail]
    nlinarith only [mul_nonneg (mul_nonneg h0 (sub_nonneg.mpr h1))
      (sq_nonneg (coord d x i - coord e x i))]
  calc
    energy μ (Fin.cons b x) = (coord μ (Fin.cons b x) 0)^2 +
        ∑ i : Fin m, (coord μ (Fin.cons b x) i.succ)^2 := Fin.sum_univ_succ _
    _ ≤ (1-l)^2 + ∑ i : Fin m, (l*(coord d x i)^2 + (1-l)*(coord e x i)^2) :=
      add_le_add head (Finset.sum_le_sum fun i _ => tail i)
    _ = _ := by rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum]; unfold energy; ring

end Mix

/-! ## The scalar mixing inequality -/

section Scalar

/-- The normalized bound at the interior optimizer. The tangent inequality
`1 - 2u ≤ exp (-2u)` makes the derivative of the sum nonpositive. -/
private theorem scalarMix_exp_bound (u : ℝ) (hu : 0 ≤ u) :
    Real.exp (u-u^2) ≤ 2-Real.exp (-u) := by
  have slope (v : ℝ) :
      HasDerivAt (fun t : ℝ => Real.exp (-t) + Real.exp (t-t^2))
        (-Real.exp (-v) + Real.exp (v-v^2)*(1-2*v)) v := by
    simpa only [Pi.add_def, Pi.neg_apply, Pi.sub_apply, id_eq, Nat.cast_ofNat, Nat.reduceSub, pow_one,
      mul_neg_one] using! (hasDerivAt_id v).neg.exp.add (((hasDerivAt_id v).sub (hasDerivAt_pow 2 v)).exp)
  have anti := antitone_of_hasDerivAt_nonpos slope (by
    intro v
    have step : Real.exp (v-v^2)*(1-2*v) ≤ Real.exp (-v) := calc
      _ ≤ Real.exp (v-v^2)*Real.exp (-(2*v)) :=
        mul_le_mul_of_nonneg_left (Real.one_sub_le_exp_neg _) (Real.exp_pos _).le
      _ = Real.exp (v-v^2 + -(2*v)) := (Real.exp_add ..).symm
      _ ≤ Real.exp (-v) := Real.exp_le_exp.mpr (by nlinarith [sq_nonneg v])
    change -Real.exp (-v) + Real.exp (v-v^2)*(1-2*v) ≤ 0
    linarith)
  have h := anti hu
  change Real.exp (-u) + Real.exp (u-u^2) ≤ Real.exp (-(0:ℝ)) + Real.exp (0-0^2) at h
  simp only [neg_zero,zero_pow (by decide : 2 ≠ 0),sub_zero,Real.exp_zero] at h
  linarith

private theorem scalarMix_half : Real.exp (1/4 : ℝ) ≤ 2-Real.exp (-(1/2 : ℝ)) := by
  convert scalarMix_exp_bound (1/2) (by norm_num) using 2
  norm_num

theorem scalar_empty : Real.exp (1/4 : ℝ) ≤ 2 := by
  linarith [scalarMix_half, Real.exp_pos (-(1/2 : ℝ))]

/-- Choose the mixing weight on the smaller positive slice of mass q.
The unconstrained weight is 1 minus twice the logarithmic mass ratio. -/
theorem scalar_mix (q L : ℝ) (hq : 0 < q) (hL : q ≤ L) :
    ∃ l : ℝ, 0 ≤ l ∧ l ≤ 1 ∧
      Real.exp ((1-l)^2/4) * ((1/q)^l * (1/L)^(1-l)) ≤ (2-q/L)/L := by
  have hpos := hq.trans_le hL
  let u := Real.log L - Real.log q
  have hu : 0 ≤ u := sub_nonneg.mpr (Real.log_le_log hq hL)
  have ratio : Real.exp (-u) = q/L := by
    rw [show -u = Real.log q - Real.log L by dsimp [u]; ring, Real.exp_sub,
      Real.exp_log hq, Real.exp_log hpos]
  have scale (l : ℝ) :
      Real.exp ((1-l)^2/4) * ((1/q)^l * (1/L)^(1-l)) =
        Real.exp ((1-l)^2/4 + u*l)/L := by
    rw [Real.rpow_def_of_pos (by positivity : 0 < 1/q),
      Real.rpow_def_of_pos (by positivity : 0 < 1/L), ← Real.exp_add, ← Real.exp_add,
      show Real.log (1/q) = -Real.log q by simp, show Real.log (1/L) = -Real.log L by simp]
    have he : (1-l)^2/4 + (-Real.log q*l + -Real.log L*(1-l)) =
        ((1-l)^2/4+u*l) - Real.log L := by dsimp [u]; ring
    rw [he, Real.exp_sub,Real.exp_log hpos]
  by_cases hs : u ≤ 1/2
  · refine ⟨1-2*u,by linarith,by linarith,?_⟩
    rw [scale,← ratio]
    apply div_le_div_of_nonneg_right _ hpos.le
    rw [show (1-(1-2*u))^2/4 + u*(1-2*u) = u-u^2 by ring]
    exact scalarMix_exp_bound u hu
  · refine ⟨0,le_rfl,zero_le_one,?_⟩
    rw [scale,← ratio]
    apply div_le_div_of_nonneg_right _ hpos.le
    simp only [sub_zero,one_pow,mul_zero,add_zero]
    exact scalarMix_half.trans (sub_le_sub_left (Real.exp_le_exp.mpr (by linarith)) 2)

end Scalar

/-! ## The exponential moment of a mixture -/

section Holder

variable {Ω : Type*} [Fintype Ω]

theorem expect_mono (μ : FinProb Ω) {f g : Ω → ℝ} (h : ∀ x, f x ≤ g x) :
    μ.expect f ≤ μ.expect g :=
  Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (h x) (μ.nonneg x)

theorem expect_mul_left (μ : FinProb Ω) (a : ℝ) (f : Ω → ℝ) :
    μ.expect (fun x => a * f x) = a * μ.expect f := by
  simp only [FinProb.expect, Finset.mul_sum, mul_left_comm]

private theorem holder_expect_div (μ : FinProb Ω) (f : Ω → ℝ) (a : ℝ) :
    μ.expect (fun x => f x / a) = μ.expect f / a := by
  calc
    _ = μ.expect (fun x => a⁻¹ * f x) := by simp only [div_eq_mul_inv, mul_comm]
    _ = _ := by rw [expect_mul_left, div_eq_mul_inv, mul_comm]

/-- Finite weighted Hölder with positive upper bounds on the two expectations. -/
theorem holder_weighted_geometric (μ : FinProb Ω) (f g : Ω → ℝ) (l U V : ℝ)
    (hl : 0 ≤ l) (hl' : l ≤ 1) (hU : 0 < U) (hV : 0 < V)
    (f_nonneg : ∀ x, 0 ≤ f x) (g_nonneg : ∀ x, 0 ≤ g x)
    (hf : μ.expect f ≤ U) (hg : μ.expect g ≤ V) :
    μ.expect (fun x => f x ^ l * g x ^ (1-l)) ≤ U ^ l * V ^ (1-l) := by
  have hr : 0 ≤ 1-l := sub_nonneg.mpr hl'
  have nf : μ.expect (fun x => f x / U) ≤ 1 := by
    rw [holder_expect_div]; exact (div_le_one hU).mpr hf
  have ng : μ.expect (fun x => g x / V) ≤ 1 := by
    rw [holder_expect_div]; exact (div_le_one hV).mpr hg
  have point (x : Ω) :
      (f x ^ l * g x ^ (1-l)) / (U ^ l * V ^ (1-l)) ≤ l * (f x / U) + (1-l) * (g x / V) := by
    have h := Real.geom_mean_le_arith_mean2_weighted hl hr
      (div_nonneg (f_nonneg x) hU.le) (div_nonneg (g_nonneg x) hV.le) (by ring)
    rw [Real.div_rpow (f_nonneg x) hU.le, Real.div_rpow (g_nonneg x) hV.le] at h
    simpa only [div_mul_div_comm] using h
  apply (div_le_one (mul_pos (Real.rpow_pos_of_pos hU _) (Real.rpow_pos_of_pos hV _))).mp
  rw [← holder_expect_div]
  calc
    _ ≤ μ.expect (fun x => l * (f x / U) + (1-l) * (g x / V)) := expect_mono μ point
    _ = l * μ.expect (fun x => f x / U) + (1-l) * μ.expect (fun x => g x / V) := by
      rw [← expect_mul_left, ← expect_mul_left]
      simp only [FinProb.expect, mul_add, Finset.sum_add_distrib]
    _ ≤ l * 1 + (1-l) * 1 :=
      add_le_add (mul_le_mul_of_nonneg_left nf hl) (mul_le_mul_of_nonneg_left ng hr)
    _ = 1 := by ring

/-- Exponential interpolation for arbitrary real costs, including both endpoint weights. -/
theorem holder_exp (μ : FinProb Ω) (f g : Ω → ℝ) (l U V : ℝ)
    (hl : 0 ≤ l) (hl' : l ≤ 1) (hU : 0 < U) (hV : 0 < V)
    (hf : μ.expect (fun x => Real.exp (f x / 4)) ≤ U)
    (hg : μ.expect (fun x => Real.exp (g x / 4)) ≤ V) :
    μ.expect (fun x => Real.exp ((l*f x + (1-l)*g x)/4)) ≤ U^l * V^(1-l) := by
  have point (x : Ω) : Real.exp ((l*f x + (1-l)*g x)/4) =
      Real.exp (f x/4)^l * Real.exp (g x/4)^(1-l) := by
    rw [← Real.exp_mul, ← Real.exp_mul, ← Real.exp_add]
    congr 1
    ring
  simp_rw [point]
  exact holder_weighted_geometric μ _ _ l U V hl hl' hU hV
    (fun x => (Real.exp_pos (f x/4)).le) (fun x => (Real.exp_pos (g x/4)).le) hf hg

end Holder

/-! ## Event separation from an exponential moment -/

section Moment

/-- For each observation choose a distribution on the event. The tail proof
only needs a bound on the exponential moment of these choices. -/
def HasWitness {m : ℕ} (μ : FinProb (Cube m)) (A : Finset (Cube m)) : Prop :=
  ∃ W : Cube m → FinProb (Cube m), (∀ x, Supported (W x) A) ∧
    μ.expect (fun x => Real.exp (energy (W x) x/4)) ≤ 1/mass μ A

theorem mass_as_sum {m : ℕ} (μ : FinProb (Cube m)) (A : Finset (Cube m)) :
    mass μ A = ∑ y ∈ A, μ.weight y := by
  classical
  simp [mass,FinProb.prob]

theorem zero_cube_witness (μ : FinProb (Cube 0)) (A : Finset (Cube 0)) (ha : 0 < mass μ A) :
    HasWitness μ A := by
  classical
  have hne : A.Nonempty := by
    by_contra! hn
    simp [mass_as_sum,hn] at ha
  obtain ⟨y,hy⟩ := hne
  have allm (x : Cube 0) : x ∈ A := (Subsingleton.elim y x) ▸ hy
  have hun : A = Finset.univ := Finset.eq_univ_of_forall allm
  refine ⟨fun _ => μ, fun _ x hx => (hx (allm x)).elim, ?_⟩
  have hm : mass μ A = 1 := by rw [mass_as_sum,hun]; exact μ.sum_one
  rw [hm,div_one]
  have he : (fun x : Cube 0 => Real.exp (energy μ x / 4)) = fun _ => 1 := by
    funext x
    simp [energy]
  rw [he]
  exact le_of_eq (by simpa only [FinProb.expect,mul_one] using μ.sum_one)

/-- Finite Markov bound for the exponential cost, with the zero-probability
event handled directly. -/
theorem event_of_witness
    (all : ∀ (m : ℕ) (p : Fin m → ℝ) (h0 : ∀ i, 0 ≤ p i) (h1 : ∀ i, p i ≤ 1)
      (A : Finset (Cube m)), 0 < mass (bernoulliProd p h0 h1) A →
        HasWitness (bernoulliProd p h0 h1) A) : EventBound := by
  classical
  intro m p h0 h1 A B u far
  let μ := bernoulliProd p h0 h1
  have nn : 0 ≤ mass μ A := by rw [mass_as_sum]; exact Finset.sum_nonneg fun x _ => μ.nonneg x
  rcases nn.eq_or_lt with hA | hA
  · change mass μ A * mass μ B ≤ _
    rw [← hA,zero_mul]
    exact (Real.exp_pos _).le
  · obtain ⟨W,hw,hm⟩ := all m p h0 h1 A hA
    change μ.expect _ ≤ 1/mass μ A at hm
    have low : mass μ B * Real.exp (u/4) ≤ μ.expect (fun x => Real.exp (energy (W x) x/4)) := by
      rw [mass_as_sum,Finset.sum_mul]
      calc
        _ ≤ ∑ x ∈ B, μ.weight x * Real.exp (energy (W x) x/4) := by
          apply Finset.sum_le_sum
          intro x hx
          exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith [far x hx (W x) (hw x)])) (μ.nonneg x)
        _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ B)
          (fun x _ _ => mul_nonneg (μ.nonneg x) (Real.exp_pos _).le)
    have h := (le_div_iff₀ hA).mp (low.trans hm)
    change mass μ A * mass μ B ≤ Real.exp (-u/4)
    rw [neg_div,Real.exp_neg,← one_div]
    apply (le_div_iff₀ (Real.exp_pos _)).mpr
    linarith

/-- The scalar estimate for the slices combines to give the reciprocal of the
full event mass. -/
theorem combine_slices {p L q₀ q₁ E₀ E₁ : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hL : 0 < L) (hq : 0 < (1-p)*q₀+p*q₁)
    (h₀ : E₀ ≤ (2-q₀/L)/L) (h₁ : E₁ ≤ (2-q₁/L)/L) :
    (1-p)*E₀+p*E₁ ≤ 1 / ((1-p)*q₀+p*q₁) := by
  let Q := (1-p)*q₀+p*q₁
  calc
    _ ≤ (1-p)*((2-q₀/L)/L)+p*((2-q₁/L)/L) :=
      add_le_add (mul_le_mul_of_nonneg_left h₀ (by linarith)) (mul_le_mul_of_nonneg_left h₁ hp)
    _ = (2*L-Q)/L^2 := by dsimp [Q]; field_simp; ring
    _ ≤ 1/Q := by
      rw [div_le_div_iff₀ (sq_pos_of_pos hL) hq]
      nlinarith [sq_nonneg (L-Q)]

end Moment

/-! ## Induction on the dimension of the cube -/

section Induction

open Real

/-- Construct the observation-dependent witnesses on one slice. The comparison
slice has maximal mass; it can carry all the weight when the observed slice
has probability zero. -/
theorem slice_witness {m : ℕ} (μ : FinProb (Cube m)) (A : Finset (Cube (m+1)))
    (b c : Bool) (hmax : mass μ (slice A b) ≤ mass μ (slice A c))
    (hpos : 0 < mass μ (slice A c))
    (own : 0 < mass μ (slice A b) → HasWitness μ (slice A b))
    (other : HasWitness μ (slice A c)) :
    ∃ W : Cube m → FinProb (Cube (m+1)), (∀ x, Supported (W x) A) ∧
      μ.expect (fun x => exp (energy (W x) (Fin.cons b x)/4)) ≤
        (2-mass μ (slice A b)/mass μ (slice A c))/mass μ (slice A c) := by
  let Q := mass μ (slice A b)
  let L := mass μ (slice A c)
  obtain ⟨K,hK,eK⟩ := other
  rcases (mass_nonneg μ (slice A b)).eq_or_lt with zero | pos
  · refine ⟨fun x => liftOnly c (K x),fun x => liftOnly_supported A c _ (hK x),?_⟩
    change μ.expect _ ≤ (2-Q/L)/L
    have hQ : Q = 0 := zero.symm
    rw [hQ,zero_div,sub_zero]
    have bd := expect_mono μ (f := fun x => exp (energy (liftOnly c (K x)) (Fin.cons b x)/4))
      (g := fun x => exp (1/4) * exp (energy (K x) x/4)) (by
        intro x
        rw [← exp_add]
        apply exp_le_exp.mpr
        linarith [liftOnly_energy_le b c (K x) x])
    rw [expect_mul_left] at bd
    calc _ ≤ _ := bd
         _ ≤ exp (1/4) * (1/L) := mul_le_mul_of_nonneg_left eK (exp_pos _).le
         _ ≤ 2/L := by rw [mul_one_div]; exact div_le_div_of_nonneg_right scalar_empty hpos.le
  · obtain ⟨J,hJ,eJ⟩ := own pos
    obtain ⟨l,h0,h1,hs⟩ := scalar_mix Q L pos hmax
    let W (x : Cube m) := liftMix b c l h0 h1 (J x) (K x)
    refine ⟨W,fun x => liftMix_supported A b c l h0 h1 _ _ (hJ x) (hK x),?_⟩
    let a (x : Cube m) := energy (J x) x
    let g (x : Cube m) := energy (K x) x
    have ho := holder_exp μ a g l (1/Q) (1/L) h0 h1 (one_div_pos.mpr pos) (one_div_pos.mpr hpos) eJ eK
    have bd := expect_mono μ (f := fun x => exp (energy (W x) (Fin.cons b x)/4))
      (g := fun x => exp ((1-l)^2/4) * exp ((l*a x+(1-l)*g x)/4)) (by
        intro x
        rw [← exp_add]
        apply exp_le_exp.mpr
        have hh := liftMix_energy_le b c l h0 h1 (J x) (K x) x
        dsimp [W,a,g]
        linarith)
    rw [expect_mul_left] at bd
    exact (bd.trans (mul_le_mul_of_nonneg_left ho (exp_pos _).le)).trans hs

/-- Finite-product version of the convex-distance exponential moment bound. -/
theorem cube_witness (m : ℕ) (p : Fin m → ℝ) (h0 : ∀ i, 0 ≤ p i) (h1 : ∀ i, p i ≤ 1)
    (A : Finset (Cube m)) (hA : 0 < mass (bernoulliProd p h0 h1) A) :
    HasWitness (bernoulliProd p h0 h1) A := by
  classical
  induction m with
  | zero => exact zero_cube_witness _ _ hA
  | succ m ih =>
    let p' := fun i : Fin m => p i.succ
    let μ := bernoulliProd p' (fun i => h0 i.succ) (fun i => h1 i.succ)
    let q (b : Bool) := mass μ (slice A b)
    have hm : mass (bernoulliProd p h0 h1) A = (1-p 0)*q false + p 0*q true :=
      mass_cons p h0 h1 A
    have hp := h0 0
    have hp' := h1 0
    let c := decide (q false ≤ q true)
    have mx (b : Bool) : q b ≤ q c := by
      cases b <;> by_cases h : q false ≤ q true <;> simp [c,h,le_of_not_ge]
    have pos : 0 < q c := by
      by_contra! hn
      have hf := (mx false).trans hn
      have ht := (mx true).trans hn
      linarith [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hp') hf,
        mul_nonpos_of_nonneg_of_nonpos hp ht]
    have smaller (b : Bool) (hb : 0 < q b) : HasWitness μ (slice A b) :=
      ih p' _ _ _ hb
    have get (b : Bool) := slice_witness μ A b c (mx b) pos (smaller b) (smaller c pos)
    choose W supported bound using get
    let K (y : Cube (m+1)) := W (y 0) (Fin.tail y)
    refine ⟨K,fun y => supported (y 0) (Fin.tail y),?_⟩
    rw [expect_cons,hm]
    have merge := combine_slices hp hp' pos (hm ▸ hA) (bound false) (bound true)
    simpa only [K,Fin.cons_zero,Fin.tail_cons] using merge

end Induction

/-! ## The energy lower bound from a coordinate certificate -/

section Cert

/-- Copy the certificate coordinates from `x` into `y`. -/
private def certificatePatch {m : ℕ} (I : Finset (Fin m)) (x y : Cube m) : Cube m :=
  fun i => if i ∈ I then x i else y i

/-- Only coordinates on which the two configurations disagree incur a cost. -/
private theorem certificatePatch_cost {m : ℕ} (f : Cube m → ℝ) {c : ℝ}
    (hlip : IsCoordLipschitz f c) (I : Finset (Fin m)) (x y : Cube m) :
    f (certificatePatch I x y) - f y ≤ c * ∑ i ∈ I, mismatch x y i := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    have same : certificatePatch ∅ x y = y := by funext i; simp [certificatePatch]
    simp [same]
  | @insert i I hi ih =>
    have patched : certificatePatch (insert i I) x y =
        Function.update (certificatePatch I x y) i (x i) := by
      funext j
      by_cases e : j = i
      · subst j; simp [certificatePatch]
      · simp [certificatePatch,e]
    have step : f (Function.update (certificatePatch I x y) i (x i)) -
        f (certificatePatch I x y) ≤ c * mismatch x y i := by
      by_cases hxy : x i = y i
      · have unchanged : x i = certificatePatch I x y i := by simp [certificatePatch,hi,hxy]
        simp only [mismatch,ite_eq_left hxy,mul_zero]
        rw [unchanged,Function.update_eq_self,sub_self]
      · have h := (abs_le.mp (hlip (certificatePatch I x y) i (x i))).1
        simp only [mismatch,ite_eq_right hxy,mul_one]
        linarith
    rw [patched,Finset.sum_insert hi,mul_add]
    linarith

/-- A certificate for level `b` separates `x` from every law supported on
the sublevel set at `a`, in the squared mismatch energy. -/
theorem certificate_bound {m : ℕ} (Z : Cube m → ℕ) (c : ℝ) (r b : ℕ) (a : ℝ)
    (hc : 0 < c) (hr : 0 < r) (hb : 0 < b) (hab : a < (b : ℝ))
    (hlip : IsCoordLipschitz (fun x => (Z x : ℝ)) c) (hcert : IsCertifiable Z r)
    (A : Finset (Cube m)) (hA : ∀ y ∈ A, (Z y : ℝ) ≤ a)
    (x : Cube m) (hx : b ≤ Z x) (d : FinProb (Cube m)) (hd : Supported d A) :
    (((b : ℝ) - a)^2) / (c^2 * (r : ℝ) * (b : ℝ)) ≤ energy d x := by
  classical
  obtain ⟨I, size, force⟩ := hcert x b hx
  have pointwise (y : Cube m) (hy : y ∈ A) :
      ((b : ℝ)-a)/c ≤ ∑ i ∈ I, mismatch x y i := by
    have h := force (certificatePatch I x y) (fun i hi => by simp [certificatePatch,hi])
    have high : (b : ℝ) ≤ Z (certificatePatch I x y) := by exact_mod_cast h
    have cost := certificatePatch_cost (fun z => (Z z : ℝ)) hlip I x y
    apply (div_le_iff₀ hc).mpr
    linarith [hA y hy]
  have avg : ((b : ℝ)-a)/c ≤ ∑ i ∈ I, coord d x i := calc
    _ = ∑ y : Cube m, d.weight y * (((b : ℝ)-a)/c) := by
      rw [← Finset.sum_mul,d.sum_one,one_mul]
    _ ≤ ∑ y : Cube m, d.weight y * (∑ i ∈ I, mismatch x y i) := by
      apply Finset.sum_le_sum
      intro y _
      by_cases hy : y ∈ A
      · exact mul_le_mul_of_nonneg_left (pointwise y hy) (d.nonneg y)
      · simp [hd y hy]
    _ = ∑ i ∈ I, coord d x i := by
      simp only [coord,FinProb.expect,Finset.mul_sum]
      rw [Finset.sum_comm]
  have cs : (∑ i ∈ I, coord d x i)^2 ≤ (I.card : ℝ) * ∑ i ∈ I, (coord d x i)^2 :=
    sq_sum_le_card_mul_sum_sq
  have enlarge : ∑ i ∈ I, (coord d x i)^2 ≤ energy d x :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ I) (fun i _ _ => sq_nonneg _)
  have card : (I.card : ℝ) ≤ (r : ℝ)*b := by exact_mod_cast size
  have bound := (pow_le_pow_left₀ (div_nonneg (sub_nonneg.mpr hab.le) hc.le) avg 2).trans
    (cs.trans (mul_le_mul card enlarge (Finset.sum_nonneg (fun i _ => sq_nonneg _))
      (by positivity)))
  rw [div_pow] at bound
  apply (div_le_iff₀ (by positivity)).mpr
  exact ((div_le_iff₀ (sq_pos_of_pos hc)).mp bound).trans_eq (by ring)

end Cert

/-! ## Lower and upper tails at a median -/

section Tails

private theorem mass_filter_univ {m : ℕ} (μ : FinProb (Cube m)) (P : Cube m → Prop)
    [DecidablePred P] : mass μ (Finset.univ.filter P) = μ.prob P := by
  classical
  unfold mass FinProb.prob
  congr 1
  ext x
  simp

private theorem tail_prob_nonneg {m : ℕ} (μ : FinProb (Cube m)) (P : Cube m → Prop) :
    0 ≤ μ.prob P := Finset.sum_nonneg fun x _ => μ.nonneg x

/-- Rounding the upper threshold upward increases the certificate exponent. -/
private theorem tail_ratio_mono {a x y : ℝ} (ha : 0 ≤ a) (hx : 0 < x)
    (hax : a ≤ x) (hxy : x ≤ y) : (x-a)^2/x ≤ (y-a)^2/y := by
  apply (div_le_div_iff₀ hx (hx.trans_le hxy)).mpr
  have hprod : a*a ≤ x*y := mul_le_mul hax (hax.trans hxy) ha hx.le
  nlinarith only [mul_nonneg (sub_nonneg.mpr hxy) (sub_nonneg.mpr hprod)]

/-- The two-event inequality and a certificate at the integral upper level
give both median tails for arbitrary positive real deviations. -/
theorem talagrand_of_event_bound (h : EventBound) :
    Talagrand1995Hypothesis := by
  classical
  intro m p h0 h1 Z c r M t hc hr ht hlip hcert medLo medHi
  let μ := bernoulliProd p h0 h1
  have separated (a : ℝ) (b : ℕ) (hb : 0 < b) (hab : a < (b : ℝ)) :
      μ.prob (fun y => (Z y : ℝ) ≤ a) * μ.prob (fun x => b ≤ Z x) ≤
        Real.exp (-((b : ℝ)-a)^2/(4*c^2*(r : ℝ)*b)) := by
    let A := Finset.univ.filter (fun y => (Z y : ℝ) ≤ a)
    let B := Finset.univ.filter (fun x => b ≤ Z x)
    have H := h m p h0 h1 A B (((b : ℝ)-a)^2/(c^2*r*b)) (fun x hx d hd =>
      certificate_bound Z c r b a hc hr hb hab hlip hcert A (fun y hy => (Finset.mem_filter.mp hy).2)
        x (Finset.mem_filter.mp hx).2 d hd)
    simp only [A,B,mass_filter_univ] at H
    refine H.trans_eq (congrArg Real.exp ?_)
    ring
  constructor
  · intro hM
    have H := separated ((M : ℝ)-t) M hM (by linarith)
    rw [show (M : ℝ) - (M-t) = t by ring] at H
    have hm := mul_le_mul_of_nonneg_left medHi (tail_prob_nonneg μ (fun y => (Z y : ℝ) ≤ M-t))
    change μ.prob _ ≤ _
    change μ.prob _ * (1/2) ≤ μ.prob _ * μ.prob _ at hm
    linarith only [hm,H]
  · let b := ⌈(M : ℝ)+t⌉₊
    have hMt : 0 < (M : ℝ)+t := by positivity
    have hceil : (M : ℝ)+t ≤ b := Nat.le_ceil _
    have H := separated (M : ℝ) b (Nat.ceil_pos.mpr hMt)
      ((lt_add_of_pos_right _ ht).trans_le hceil)
    simp only [Nat.cast_le] at H
    have hm := mul_le_mul_of_nonneg_right medLo (tail_prob_nonneg μ (fun x => b ≤ Z x))
    change (1/2) * μ.prob _ ≤ μ.prob _ * μ.prob _ at hm
    have bound : μ.prob (fun x => b ≤ Z x) ≤
        2*Real.exp (-((b : ℝ)-M)^2/(4*c^2*(r : ℝ)*b)) := by linarith only [hm,H]
    have eq : (fun x : Cube m => (M : ℝ)+t ≤ (Z x : ℝ)) = (fun x => b ≤ Z x) :=
      funext fun _ => propext Nat.ceil_le.symm
    change μ.prob _ ≤ _
    rw [eq]
    apply bound.trans
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply Real.exp_le_exp.mpr
    have Hratio := tail_ratio_mono (Nat.cast_nonneg M) hMt (by linarith) hceil
    rw [show (M : ℝ)+t-M = t by ring] at Hratio
    have scaled := neg_le_neg (div_le_div_of_nonneg_right Hratio (show 0 ≤ 4*c^2*(r:ℝ) by positivity))
    simpa only [div_div, mul_comm (b : ℝ) (4*c^2*(r : ℝ)),
      mul_comm ((M : ℝ)+t) (4*c^2*(r : ℝ)), neg_div] using scaled

end Tails

end Bermond.TalagrandProof

namespace Bermond

/-- Talagrand's lower and upper median inequalities for a certifiable, coordinate-
Lipschitz observable on a finite product of independent Bernoulli coordinates. -/
theorem talagrand_1995 : Talagrand1995Hypothesis :=
  TalagrandProof.talagrand_of_event_bound (TalagrandProof.event_of_witness TalagrandProof.cube_witness)

end Bermond
