-- Copyright (C) Dave Goel 2026--now.
-- SPDX-License-Identifier: Apache-2.0
module

public import Bermond.Proofs.Sec3VisibilityBuckets

@[expose] public section

namespace Bermond.Visibility

open Finset Classical

variable {n s N K : ℕ}
abbrev Rule (K : ℕ) :=
  Bool → Bool → Fin (K+1) → Fin (K+1) → Fin (K+1) → Fin (K+1) → Bool

structure CutData (N K : ℕ) where
  bdry : Finset (Fin N)
  excl : Finset (Fin N)
  rule : Rule K

def Determines (t : CutData N K) (C : Fin N ↪ Fin n) (σ : Fin N → Bool)
    (P : Finset (Sym2 (Fin N))) (G : SimpleGraph (Fin n)) : Prop :=
  ∀ p ∈ P, ∀ y : Sym2 (Fin N), Sym2.map C y ∈ G.edgeSet →
    Disjoint p.toFinset y.toFinset → Disjoint p.toFinset t.excl → Disjoint y.toFinset t.excl →
    (pairInterlace p y ↔ t.rule (sameSign σ p) (sameSign σ y)
      (label K t.bdry (lo p)) (label K t.bdry (hi p))
      (label K t.bdry (lo y)) (label K t.bdry (hi y)) = true)

theorem uniform_of_edge {t : CutData N K} {C : Fin N ↪ Fin n} {σ : Fin N → Bool}
    {P A : Finset (Sym2 (Fin N))} {G : SimpleGraph (Fin n)} {z w : Fin N}
    (hAP : A ⊆ P) (hc : Determines t C σ P G) (ha : commonInputs σ t.bdry t.excl K A)
    (hz : z ∉ t.excl) (hw : w ∉ t.excl) (hy : G.Adj (C z) (C w)) :
    ∃ bit, uniformAt A z w bit := by
  by_cases hne : A.Nonempty
  · obtain ⟨p,hp⟩ := hne
    let y := s(z,w)
    refine ⟨t.rule (sameSign σ p) (sameSign σ y) (label K t.bdry (lo p))
      (label K t.bdry (hi p)) (label K t.bdry (lo y)) (label K t.bdry (hi y)), ?_⟩
    intro e he hze hwe
    have disj : Disjoint e.toFinset y.toFinset := by
      simp [y, Sym2.toFinset_mk_eq, disjoint_insert_right, hze, hwe]
    have ex : Disjoint y.toFinset t.excl := by
      simp [y, Sym2.toFinset_mk_eq, hz, hw]
    have hh := hc e (hAP he) y hy disj (ha.1 _ he) ex
    obtain ⟨h1,h2,h3⟩ := ha.2 e he p hp
    simpa only [h1,h2,h3] using hh
  · exact ⟨false, fun e he => (hne ⟨e,he⟩).elim⟩

noncomputable def edgeBit (H : Fin s → SimpleGraph (Fin n)) (C : Fin N ↪ Fin n)
    (i : Fin s) (w z : Fin N) : ℕ := if (H i).Adj (C w) (C z) then 1 else 0

theorem edge_sum_le (H : Fin s → SimpleGraph (Fin n)) (C : Fin N ↪ Fin n)
    (hd : ∀ i x, ((H i).neighborSet x).ncard ≤ 2) (i : Fin s) (w : Fin N)
    (Z : Finset (Fin N)) : ∑ z ∈ Z, edgeBit H C i w z ≤ 2 := by
  let T := Z.filter fun z => (H i).Adj (C w) (C z)
  have sub : ↑(T.image C) ⊆ (H i).neighborSet (C w) := by
    rintro _ hx
    obtain ⟨x,hT,rfl⟩ := mem_image.mp hx
    exact (mem_filter.mp hT).2
  have h := Set.ncard_le_ncard sub
  rw [Set.ncard_coe_finset, card_image_of_injective _ C.injective] at h
  simpa [edgeBit, sum_boole, T] using h.trans (hd _ _)

private theorem restrictedSum {α : Type*} (S E : Finset α)
    (f : α → ℕ) (d : ℕ) (hf : ∀ x ∈ S, f x ≤ if x ∈ E then d else 0) :
    ∑ x ∈ S, f x ≤ E.card*d := by
  calc _ ≤ ∑ x ∈ S, if x ∈ E then d else 0 := sum_le_sum hf
       _ = (S.filter (· ∈ E)).card*d := by rw [← sum_filter]; simp
       _ ≤ _ := Nat.mul_le_mul_right _ (card_le_card fun _ h => (mem_filter.mp h).2)

def total (J : Finset (Fin s)) (S : Finset (Fin N)) (g : Fin s → Fin N → Fin N → ℕ) :=
  ∑ i ∈ J, ∑ w ∈ S, ∑ z, g i w z

theorem incidence_eq_total (H : Fin s → SimpleGraph (Fin n)) (C : Fin N ↪ Fin n)
    (J : Finset (Fin s)) (S : Finset (Fin N)) :
    incidenceSum H J (S.image C) (univ.image C) = total J S (edgeBit H C) := by
  unfold incidenceSum total
  rw [sum_image (fun _ _ _ _ h => C.injective h), sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun w _ => ?_
  simp [degInto, filter_image, card_image_of_injective _ C.injective, edgeBit, sum_boole]

theorem incidence_flanks [NeZero N] (H : Fin s → SimpleGraph (Fin n)) (C : Fin N ↪ Fin n)
    (J : Finset (Fin s)) (A : Finset (Sym2 (Fin N))) (E : Fin s → Finset (Fin N))
    (hd : ∀ i x, ((H i).neighborSet x).ncard ≤ 2)
    (hdisj : Pairwise fun i j => Disjoint (H i) (H j))
    (hex : ∀ i ∈ J, (E i).card ≤ K)
    (ap : ∀ z, (A.filter fun e => z ∈ e).card ≤ 2)
    (hs : ∀ e ∈ A, (flank e).val = (lo e).val+1 ∧ flank e < hi e)
    (hu : ∀ i ∈ J, ∀ w z, w ∉ E i → z ∉ E i → (H i).Adj (C w) (C z) →
      ∃ bit, uniformAt A z w bit) :
    incidenceSum H J ((A.image flank).image C) (univ.image C) ≤ 6*N + 4*K*J.card := by
  let S := A.image flank
  let edge := edgeBit H C
  let g := fun i w z => if ∃ bit, uniformAt A z w bit then edge i w z else 0
  let l := fun i w z => if w ∈ E i then edge i w z else 0
  let r := fun i w z => if z ∈ E i then edge i w z else 0
  rw [incidence_eq_total]
  have split : total J S edge ≤ total J S g + total J S l + total J S r := by
    simp only [total, ← sum_add_distrib]
    refine sum_le_sum fun i hi => sum_le_sum fun w _ => sum_le_sum fun z _ => ?_
    by_cases hw : w ∈ E i
    · simp only [l, ite_eq_left hw]; omega
    by_cases hz : z ∈ E i
    · simp only [r, ite_eq_left hz]; omega
    by_cases h : (H i).Adj (C w) (C z)
    · simp only [g, ite_eq_left (hu i hi w z hw hz h)]; omega
    · simp [edge,edgeBit,h]
  have perPair (w z : Fin N) : ∑ i ∈ J, edge i w z ≤ 1 := by
    simp only [edge, edgeBit, sum_boole]
    apply card_le_one.mpr
    intro i hi j hj
    by_contra h
    exact SimpleGraph.disjoint_left.mp (hdisj h) _ _ (mem_filter.mp hi).2 (mem_filter.mp hj).2
  have hg : total J S g ≤ 6*N := by
    calc total J S g = ∑ w ∈ S, ∑ i ∈ J, ∑ z, g i w z := sum_comm
         _ = ∑ w ∈ S, ∑ z, ∑ i ∈ J, g i w z := sum_congr rfl fun _ _ => sum_comm
         _ = ∑ z, ∑ w ∈ S, ∑ i ∈ J, g i w z := sum_comm
         _ ≤ ∑ _z : Fin N, 6 := by
           apply sum_le_sum
           intro z _
           calc _ ≤ ∑ w ∈ S, if ∃ bit, uniformAt A z w bit then 1 else 0 := by
                    apply sum_le_sum
                    intro w _
                    by_cases h : ∃ bit, uniformAt A z w bit
                    · simpa only [g, ite_eq_left h] using perPair w z
                    · simp only [g, ite_eq_right h, sum_const_zero, le_refl]
                _ ≤ 6 := by simpa [sum_boole, S] using flank_bound A z (ap z) hs
         _ = 6*N := by simp [Nat.mul_comm]
  have hl : total J S l ≤ J.card*(K*2) := by
    unfold total
    calc _ ≤ ∑ _i ∈ J, K*2 := by
           apply sum_le_sum
           intro i hi
           apply le_trans (restrictedSum S (E i) _ 2 ?_) (Nat.mul_le_mul_right _ (hex i hi))
           intro w _
           by_cases hw : w ∈ E i <;> simp [l,hw,edge,edge_sum_le H C hd]
         _ = _ := by simp
  have hr : total J S r ≤ J.card*(K*2) := by
    unfold total
    calc _ ≤ ∑ _i ∈ J, K*2 := by
           apply sum_le_sum
           intro i hi
           rw [sum_comm]
           apply le_trans (restrictedSum univ (E i) _ 2 ?_) (Nat.mul_le_mul_right _ (hex i hi))
           intro z _
           by_cases hz : z ∈ E i
           · simpa only [r, ite_eq_left hz, edge, edgeBit, SimpleGraph.adj_comm (G := H i) (C z)]
               using edge_sum_le H C hd i z S
           · simp [r,hz]
         _ = _ := by simp
  change total J S edge ≤ _
  calc _ ≤ _ := split
       _ ≤ 6*N + J.card*(K*2) + J.card*(K*2) := by omega
       _ = _ := by ring

end Bermond.Visibility
