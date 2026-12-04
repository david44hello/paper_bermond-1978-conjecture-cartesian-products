-- Copyright (C) Dave Goel 2026--now.
-- SPDX-License-Identifier: Apache-2.0
module

public import Bermond.Proofs.Sec3VisibilityFlanks
public import Mathlib.Tactic.Ring

@[expose] public section

namespace Bermond.Visibility

open Finset Classical

variable {N B K s : ℕ}

def binOf {n : ℕ} [NeZero B] (hN : N ≤ n) (x : Fin N) : Fin B :=
  ⟨x.val / (n/B+1), by
    apply (Nat.div_lt_iff_lt_mul (Nat.succ_pos _)).mpr
    have h := Nat.mod_lt n (NeZero.pos B)
    have hh := Nat.mod_add_div n B
    rw [Nat.mul_succ]
    omega⟩

theorem binMono {n : ℕ} [NeZero B] (hN : N ≤ n) : Monotone (binOf (B := B) hN) :=
  fun _ _ h => Nat.div_le_div_right h

theorem binSize {n : ℕ} [NeZero B] (hN : N ≤ n) (b : Fin B) :
    (univ.filter fun x : Fin N => binOf hN x = b).card ≤ n/B+1 := by
  let d := n/B+1
  let f (x : Fin N) : Fin d := ⟨x.val % d, Nat.mod_lt _ (Nat.succ_pos _)⟩
  have inj : ((univ.filter fun x : Fin N => binOf hN x = b : Finset _) : Set _).InjOn f := by
    intro x hx y hy he
    have hq := congrArg Fin.val ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm)
    have hr := congrArg Fin.val he
    change x.val / d = y.val / d at hq
    change x.val % d = y.val % d at hr
    apply Fin.ext
    rw [← Nat.mod_add_div x.val d, ← Nat.mod_add_div y.val d, hq, hr]
  simpa [d] using card_le_card_of_injOn (t := univ) f (by simp [Set.MapsTo]) inj

def label (K : ℕ) (D : Finset (Fin N)) (x : Fin N) : Fin (K+1) :=
  ⟨min K (D.filter (· < x)).card, by omega⟩

theorem same_label (D : Finset (Fin N)) (bin : Fin N → Fin B) (hm : Monotone bin)
    {x y : Fin N} (hxy : bin x = bin y) (hx : bin x ∉ D.image bin) :
    label K D x = label K D y := by
  have aux {a b : Fin N} (hab : bin a = bin b) (ha : bin a ∉ D.image bin) :
      D.filter (· < a) ⊆ D.filter (· < b) := by
    intro z hz
    obtain ⟨hz,hza⟩ := mem_filter.mp hz
    refine mem_filter.mpr ⟨hz, ?_⟩
    by_contra! hbz
    have eq := le_antisymm (hm hza.le) (hab ▸ hm hbz)
    exact ha (eq ▸ mem_image_of_mem bin hz)
  apply Fin.ext
  dsimp only [label]
  rw [show D.filter (· < x) = D.filter (· < y) from
    Subset.antisymm (aux hxy hx) (aux hxy.symm (hxy ▸ hx))]

noncomputable def sameSign (σ : Fin N → Bool) (e : Sym2 (Fin N)) : Bool :=
  decide (σ (lo e) = σ (hi e))

/-- Each retained obstacle has the same input to a given color's rule,
regardless of the test edge at which that rule is evaluated. -/
def commonInputs (σ : Fin N → Bool) (D E : Finset (Fin N))
    (K : ℕ) (A : Finset (Sym2 (Fin N))) : Prop :=
  (∀ e ∈ A, Disjoint e.toFinset E) ∧
  ∀ p ∈ A, ∀ e ∈ A,
    sameSign σ p = sameSign σ e ∧ label K D (lo p) = label K D (lo e) ∧
    label K D (hi p) = label K D (hi e)

theorem chooseBucket [NeZero B] (I : Finset (Fin s)) (hI : I.Nonempty)
    (P : Finset (Sym2 (Fin N))) (σ : Fin N → Bool)
    (D E : Fin s → Finset (Fin N)) (hDE : ∀ i ∈ I, (D i).card ≤ K ∧ (E i).card ≤ K)
    (hp : ∀ x, (P.filter fun e => x ∈ e).card ≤ 2)
    (bin : Fin N → Fin B) (hm : Monotone bin) (d : ℕ)
    (hsize : ∀ b, (univ.filter fun x => bin x = b).card ≤ d) :
    ∃ J ⊆ I, ∃ A ⊆ P, I.card ≤ 2^B * J.card ∧
      P.card ≤ 4*K*d + (B*B*2)*A.card ∧ ∀ i ∈ J, commonInputs σ (D i) (E i) K A := by
  let bad (i : Fin s) := ((D i) ∪ (E i)).image bin
  obtain ⟨T,hT⟩ := large_fiber I bad
  let J := I.filter fun i => bad i = T
  have hJ : I.card ≤ 2^B * J.card := by simpa [J] using hT
  have hJne : J.Nonempty := by
    apply card_pos.mp
    by_contra! hempty
    rw [show J.card = 0 by omega, mul_zero] at hJ
    have := card_pos.mpr hI
    omega
  obtain ⟨i,hiJ⟩ := hJne
  obtain ⟨hiI, he⟩ := mem_filter.mp hiJ
  have hTsize : T.card ≤ 2*K := by
    rw [← he]
    exact (card_image_le.trans (card_union_le ..)).trans (by have := hDE i hiI; omega)
  let V := univ.filter fun x => bin x ∈ T
  have hV : V.card ≤ T.card*d := by
    apply fiber_bound V T bin d (fun _ h => (mem_filter.mp h).2)
    intro b _
    exact (card_le_card (filter_subset_filter _ (subset_univ V))).trans (hsize b)
  let badP := V.biUnion fun x => P.filter fun e => x ∈ e
  have hbad : badP.card ≤ 4*K*d := by
    calc badP.card ≤ _ := card_biUnion_le
         _ ≤ ∑ _x ∈ V, 2 := sum_le_sum fun x _ => hp x
         _ = 2*V.card := by simp [Nat.mul_comm]
         _ ≤ 2 * ((2*K)*d) := Nat.mul_le_mul_left _ (hV.trans (Nat.mul_le_mul_right _ hTsize))
         _ = _ := by ring
  let Q := P \ badP
  let key (e : Sym2 (Fin N)) := (bin (lo e), bin (hi e), sameSign σ e)
  obtain ⟨b,hb⟩ := large_fiber Q key
  let A := Q.filter fun e => key e = b
  have hA : Q.card ≤ (B*B*2)*A.card := by simpa [A, Nat.mul_assoc] using hb
  have memA {e} (he : e ∈ A) : e ∈ P ∧ e ∉ badP := mem_sdiff.mp (mem_filter.mp he).1
  have outside {e x} (he : e ∈ A) (hx : x ∈ e) : bin x ∉ T := by
    intro h
    exact (memA he).2 (mem_biUnion.mpr ⟨x, mem_filter.mpr ⟨mem_univ _,h⟩,
      mem_filter.mpr ⟨(memA he).1,hx⟩⟩)
  refine ⟨J,filter_subset ..,A,fun _ he => (memA he).1,hJ,?_,?_⟩
  · have h := card_sdiff_add_card_inter P badP
    have hle := card_le_card (inter_subset_right (s₁ := P) (s₂ := badP))
    change (P \ badP).card ≤ _ at hA
    omega
  · intro j hj
    have hjT := (mem_filter.mp hj).2
    have bd {x : Fin N} (hx : bin x ∉ T) : bin x ∉ (D j).image bin := by
      intro h
      apply hx
      rw [← hjT]
      obtain ⟨v,hv,hv'⟩ := mem_image.mp h
      exact mem_image.mpr ⟨v, mem_union_left _ hv, hv'⟩
    constructor
    · intro e he
      refine disjoint_left.mpr fun x hxe hxE => outside he (Sym2.mem_toFinset.mp hxe) ?_
      rw [← hjT]
      exact mem_image_of_mem _ (mem_union_right _ hxE)
    · intro p hp e he
      have eq := (mem_filter.mp hp).2.trans (mem_filter.mp he).2.symm
      have eq' : bin (lo p) = bin (lo e) ∧ bin (hi p) = bin (hi e) ∧ sameSign σ p = sameSign σ e :=
        by simpa [key] using eq
      exact ⟨eq'.2.2, same_label _ _ hm eq'.1 (bd (outside hp (lo_mem p))),
        same_label _ _ hm eq'.2.1 (bd (outside hp (hi_mem p)))⟩

end Bermond.Visibility
