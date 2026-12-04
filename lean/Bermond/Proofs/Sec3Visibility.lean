-- Copyright (C) Dave Goel 2026--now.
-- SPDX-License-Identifier: Apache-2.0
module

public import Bermond.Proofs.Sec3VisibilityIncidence
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.GCongr
public import Mathlib.Data.Nat.Cast.Order.Field
public import Mathlib.Algebra.Order.Archimedean.Real.Basic

@[expose] public section

namespace Bermond

open Finset Classical Visibility

private theorem obstacle_mass {n B K : ℕ} [NeZero B] {c : ℝ}
    (hB : 16*(K:ℝ) ≤ c*B) (hn : (B:ℝ) ≤ n) :
    (4*K*(n/B+1) : ℕ) ≤ c*(n:ℝ)/2 := by
  have bpos : (0:ℝ) < B := by exact_mod_cast NeZero.pos B
  have hdiv : ((n/B:ℕ):ℝ)*B ≤ n := by exact_mod_cast Nat.div_mul_le_self n B
  have hh : (((n/B:ℕ):ℝ)+1)*B ≤ 2*n := by linarith
  have h1 := mul_le_mul_of_nonneg_left hh (show 0 ≤ 4*(K:ℝ) by positivity)
  have h2 := mul_le_mul_of_nonneg_right hB (show 0 ≤ (n:ℝ) by positivity)
  push_cast
  apply le_of_mul_le_mul_right _ bpos
  nlinarith only [h1,h2]

private theorem count_contradiction {n x j a b f C ε t K E : ℝ}
    (hn : 0 < n) (ha : 0 < a) (hb : 0 < b) (hf : 0 < f)
    (hs : a*n ≤ x) (hj : b*n ≤ j) (hfree : f ≤ t)
    (hn1 : 8*K ≤ f*a*n) (hn2 : 24 ≤ f*a*b*n)
    (heps : C*ε ≤ f*a*b/4)
    (hupper : E ≤ 6*n+4*K*j)
    (hlower : 2*t*x*j - E ≤ C*ε*n^2) : False := by
  have hn' := hn.le
  have hjpos : 0 < j := lt_of_lt_of_le (mul_pos hb hn) hj
  have hxpos : 0 < x := lt_of_lt_of_le (mul_pos ha hn) hs
  have ht : 0 ≤ t := hf.le.trans hfree
  have hprod : f*(a*n)*j ≤ t*x*j := by gcongr
  have first := mul_le_mul_of_nonneg_right hn1 hjpos.le
  have second := mul_le_mul_of_nonneg_right hn2 hn'
  have small := mul_le_mul_of_nonneg_right heps (sq_nonneg n)
  have factor := mul_le_mul_of_nonneg_left hj (show 0 ≤ f*a*n by positivity)
  have pos : 0 < f*a*n*j := by positivity
  nlinarith only [first,second,small,factor,hprod,pos,hupper,hlower]

/-- Quantitative visibility exclusion using one color bucket and ordered successor flanks. -/
theorem lem_3_4_part3_visibility_exclusion_proved
    (c₁ f_min c₀ C_rect : ℝ) (hc₁ : 0 < c₁) (hf : 0 < f_min) (hc₀ : 0 < c₀) (hCr : 0 < C_rect)
    (K_int : ℕ) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧
      ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
        ∃ n_loc : ℕ, ∀ (n s q N : ℕ) [NeZero N]
          (H_cycles : Fin s → SimpleGraph (Fin n))
          (hSimple_disj : Pairwise fun j₁ j₂ => Disjoint (H_cycles j₁) (H_cycles j₂))
          (hDeg2 : ∀ j v, ((H_cycles j).neighborSet v).ncard ≤ 2)
          (C_U : Fin N ↪ Fin n) (σ_U : Fin N → Bool)
          (C_colors : Finset (Fin s)),
          n_loc ≤ n → c₁ * (n : ℝ) ≤ (q : ℝ) → f_min * (n : ℝ) ≤ (N : ℝ) →
          (∀ (S : Finset (Fin n)) (I : Finset (Fin s)), I ⊆ C_colors →
            |(incidenceSum H_cycles I S (Finset.univ.image C_U) : ℝ) -
              2 * ((N : ℝ) / (n : ℝ)) * (S.card : ℝ) * (I.card : ℝ)| ≤ C_rect * ε * (n : ℝ) ^ 2) →
          ∀ (P : Finset (Sym2 (Fin N))),
            (∀ e ∈ P, ¬ e.IsDiag ∧ ¬ IsPerimeterEdge C_U (Sym2.map C_U e)) →
            (∀ v : Fin N, (P.filter fun e => v ∈ e).card ≤ 2) →
            c₀ * (n : ℝ) ≤ (P.card : ℝ) →
            ∀ (I : Finset (Fin s)), I ⊆ C_colors →
              (∀ i ∈ I, ∃ (bdry excl : Finset (Fin N))
                (rule : Bool → Bool → Fin (K_int + 1) → Fin (K_int + 1) → Fin (K_int + 1) → Fin (K_int + 1) → Bool),
                bdry.card ≤ K_int ∧ excl.card ≤ K_int ∧
                ∀ (p y : Sym2 (Fin N)),
                  p ∈ P →
                  (Sym2.map C_U y) ∈ (H_cycles i).edgeSet →
                  Disjoint (Sym2.toFinset p) (Sym2.toFinset y) →
                  Disjoint (Sym2.toFinset p) excl →
                  Disjoint (Sym2.toFinset y) excl →
                  ∀ (a b c d : Fin N), p = s(a, b) → y = s(c, d) → a < b → c < d →
                    let lbl (x : Fin N) : Fin (K_int + 1) :=
                      ⟨min K_int (bdry.filter fun z => z < x).card, by omega⟩
                    (pairInterlace p y ↔
                      rule (decide (σ_U a = σ_U b)) (decide (σ_U c = σ_U d))
                           (lbl a) (lbl b) (lbl c) (lbl d) = true)) →
              10 * I.card < q := by
  classical
  obtain ⟨b0,hb0⟩ := exists_nat_gt (16*(K_int:ℝ)/c₀)
  let B := b0+1
  let _ : NeZero B := ⟨Nat.succ_ne_zero _⟩
  have hB : 16*(K_int:ℝ) ≤ c₀*B := by
    have h := (div_lt_iff₀ hc₀).mp hb0
    dsimp [B]
    push_cast
    linarith
  let L : ℝ := ((B*B*2:ℕ):ℝ)
  let T : ℝ := ((2^B:ℕ):ℝ)
  have hBP : 0 < B := NeZero.pos _
  have hL : 0 < L := by dsimp [L]; positivity
  have hT : 0 < T := by dsimp [T]; positivity
  let a := c₀/(4*L)
  let b := c₁/(10*T)
  have ha : 0 < a := by dsimp [a]; positivity
  have hb : 0 < b := by dsimp [b]; positivity
  refine ⟨f_min*a*b/(4*C_rect), by positivity, ?_⟩
  intro ε _ hε
  obtain ⟨nloc,hnloc⟩ := exists_nat_gt (max (B:ℝ)
    (max (8*(K_int:ℝ)/(f_min*a)) (24/(f_min*a*b))))
  refine ⟨nloc, ?_⟩
  intro n s q N _ H hdisj hd C σ colors hn hq hfN hrect P hstrict hdeg hP I hIc hcert
  have lower : max (B:ℝ) (max (8*(K_int:ℝ)/(f_min*a)) (24/(f_min*a*b))) ≤ n :=
    hnloc.le.trans (by exact_mod_cast hn)
  have hBn := (le_max_left ..).trans lower
  have hnpos : (0:ℝ) < n := lt_of_lt_of_le (by exact_mod_cast hBP) hBn
  have hNl : N ≤ n := by simpa using Fintype.card_le_of_injective C C.injective
  by_contra hnot
  have hqI : (q:ℝ) ≤ 10*I.card := by exact_mod_cast (show q ≤ 10*I.card by omega)
  have hI : I.Nonempty := by
    by_contra! he
    rw [he, card_empty, Nat.cast_zero, mul_zero] at hqI
    linarith only [hqI, hq, mul_pos hc₁ hnpos]
  have certs : ∀ i, ∃ t : CutData N K_int, i ∈ I → t.bdry.card ≤ K_int ∧
      t.excl.card ≤ K_int ∧ Determines t C σ P (H i) := by
    intro i
    by_cases hiI : i ∈ I
    · obtain ⟨D,E,r,hD,hE,hc⟩ := hcert i hiI
      refine ⟨⟨D,E,r⟩, fun _ => ⟨hD,hE,?_⟩⟩
      intro e he y hy hdis heE hyE
      have hynd : ¬ y.IsDiag := fun h => (H i).not_isDiag_of_mem_edgeSet hy h.map
      exact hc e y he hy hdis heE hyE (lo e) (hi e) (lo y) (hi y)
        (endpoints e).symm (endpoints y).symm (ordered (hstrict e he).1) (ordered hynd)
    · exact ⟨⟨∅,∅,fun _ _ _ _ _ _ => false⟩, fun h => (hiI h).elim⟩
  choose t ht using certs
  obtain ⟨J,hJI,A,hAP,hIm,hPm,common⟩ := chooseBucket (B := B) I hI P σ
    (fun i => (t i).bdry) (fun i => (t i).excl)
    (fun i hi => ⟨(ht i hi).1,(ht i hi).2.1⟩) hdeg (binOf hNl) (binMono hNl) _ (binSize hNl)
  have hAd (z : Fin N) : (A.filter fun e => z ∈ e).card ≤ 2 :=
    (card_le_card (filter_subset_filter _ hAP)).trans (hdeg z)
  have hfl e (he : e ∈ A) := strict_flank C (hstrict e (hAP he)).1 (hstrict e (hAP he)).2
  let S := A.image flank
  have hAS : A.card ≤ S.card*2 := by
    apply fiber_bound A S flank 2 (fun _ he => mem_image_of_mem _ he)
    intro w hw
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hw
    apply le_trans (card_le_card ?_) (hAd (lo p))
    intro e he
    obtain ⟨he, hEq⟩ := mem_filter.mp he
    have hv := congrArg Fin.val hEq
    have hl : lo e = lo p := Fin.ext (by have := (hfl e he).1; have := (hfl p hp).1; omega)
    exact mem_filter.mpr ⟨he, hl ▸ lo_mem e⟩
  have hAup : (P.card:ℝ) ≤ ((4*K_int*(n/B+1):ℕ):ℝ) + L*A.card := by
    dsimp only [L]; exact_mod_cast hPm
  have hSup : (A.card:ℝ) ≤ S.card*2 := by exact_mod_cast hAS
  have hSm : a*n ≤ S.card := by
    have hm := obstacle_mass (n := n) (B := B) hB hBn
    have h := mul_le_mul_of_nonneg_left hSup hL.le
    change c₀/(4*L)*n ≤ _
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity : 0 < 4*L)]
    nlinarith only [hm,hP,hAup,h]
  have hIm' : (I.card:ℝ) ≤ T*J.card := by
    dsimp only [T]; exact_mod_cast hIm
  have hJm : b*n ≤ J.card := by
    change c₁/(10*T)*n ≤ _
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity : 0 < 10*T)]
    linarith only [hq,hqI,hIm']
  have bound := incidence_flanks H C J A (fun i => (t i).excl) hd hdisj
    (fun i hi => (ht i (hJI hi)).2.1) hAd hfl (by
      intro i hi w z hw hz hadj
      exact uniform_of_edge hAP (ht i (hJI hi)).2.2 (common i hi) hz hw hadj.symm)
  let count : ℝ := incidenceSum H J (S.image C) (univ.image C)
  have upper : count ≤ 6*(N:ℝ)+4*(K_int:ℝ)*J.card := by
    dsimp only [count, S]; exact_mod_cast bound
  have lower' := (abs_le.mp (hrect (S.image C) J (hJI.trans hIc))).1
  rw [card_image_of_injective _ C.injective] at lower'
  have hNreal : (N:ℝ) ≤ n := by exact_mod_cast hNl
  apply count_contradiction (C := C_rect) (ε := ε) (E := count) (K := K_int)
    hnpos ha hb hf hSm hJm ((le_div_iff₀ hnpos).mpr hfN)
  · exact (div_le_iff₀ (mul_pos hf ha)).mp ((le_max_left ..).trans ((le_max_right ..).trans lower))
      |> fun h => by linarith only [h]
  · have h := (div_le_iff₀ (mul_pos (mul_pos hf ha) hb)).mp
      ((le_max_right ..).trans ((le_max_right ..).trans lower))
    linarith only [h]
  · have h := (le_div_iff₀ (by positivity : 0 < 4*C_rect)).mp hε
    linarith only [h]
  · linarith only [upper,hNreal]
  · dsimp [count]
    linarith only [lower']

end Bermond
