-- Copyright (C) Dave Goel 2026--now.
-- SPDX-License-Identifier: Apache-2.0
module

public import Bermond.Proofs.Sec3StabilityCounts
public import Bermond.Proofs.Sec3GreedyFamilies

@[expose] public section

namespace Bermond.Stability

open StageRepair

variable {n s b : ℕ} [NeZero n] {c f κ : ℝ}
variable (st : Stage1Setup n s c f κ b)

abbrev TestIndex (n : ℕ) := Fin (n-4) × Fin n

abbrev footprint (p : TestIndex n) : Finset (Fin n) :=
  @quadrupleTest n (n-4) ⟨by have := st.hW_pos; omega⟩ (toVertex st) p.1 p.2

/-- All five conditions imposed on an individual ordered surviving test by Lemma 3.3. -/
def TestGood (j : Fin s) (F : Finset (Fin n)) (p : TestIndex n) : Prop :=
  let e := s(toVertex st p.1,p.2)
  e ∈ (st.decomp.cycles j).edgeSet ∧ e ∉ st.F_forb ∧
    (st.k j = 2 → st.M₀.card = 2 → e ∈ st.I₂) ∧
    ¬ @IsPerimeterEdge n (n-4) ⟨by have := st.hW_pos; omega⟩ (toVertex st) e ∧
    footprint st p ⊆ F

/-- For any injective mark on the tail indices, at most two ordered edges have a
given mark, because their heads are distinct neighbors of the unique tail. -/
private theorem marked_le (j : Fin s) (Q : Finset (TestIndex n))
    (valid : ∀ p ∈ Q, (st.decomp.cycles j).Adj (toVertex st p.1) p.2)
    (a : Fin (n-4) → Fin n) (inj : Function.Injective a) (x : Fin n) :
    (Q.filter fun p => a p.1 = x).card ≤ 2 := by
  classical
  let T := Q.filter fun p => a p.1 = x
  by_cases h : T.Nonempty
  · obtain ⟨p,hp⟩ := h
    have same {q : TestIndex n} (hq : q ∈ T) : q.1 = p.1 :=
      inj ((Finset.mem_filter.mp hq).2.trans (Finset.mem_filter.mp hp).2.symm)
    have cnt : T.card ≤ ((st.decomp.cycles j).neighborFinset (toVertex st p.1)).card := by
      apply Finset.card_le_card_of_injOn Prod.snd
      · intro q hq
        exact ((st.decomp.cycles j).mem_neighborFinset _ _).mpr
          ((same hq) ▸ valid q (Finset.mem_filter.mp hq).1)
      · intro q hq r hr eqv
        exact Prod.ext ((same hq).trans (same hr).symm) eqv
    apply cnt.trans
    change (st.decomp.cycles j).degree _ ≤ 2
    rw [← SimpleGraph.ncard_neighborSet, SlabColors.cycle_neighbor_count (st.decomp.isCycle j)]
  · change T.card ≤ 2
    simp [Finset.not_nonempty_iff_eq_empty.mp h]

/-- A site may appear as the tail, one of its two flanks, or the head.
Each role contributes at most two ordered candidates from the Hamilton color. -/
theorem test_incidence (j : Fin s) (Q : Finset (TestIndex n))
    (valid : ∀ p ∈ Q, s(toVertex st p.1,p.2) ∈ (st.decomp.cycles j).edgeSet) (x : Fin n) :
    (Q.filter fun p => x ∈ footprint st p).card ≤ 8 := by
  classical
  let _ : NeZero (n-4) := ⟨by have := st.hW_pos; omega⟩
  let A := Q.filter fun p => toVertex st (p.1-1) = x
  let B := Q.filter fun p => toVertex st p.1 = x
  let C := Q.filter fun p => toVertex st (p.1+1) = x
  let D := Q.filter fun p => p.2 = x
  have hA : A.card ≤ 2 := marked_le st j Q valid _ ((toVertex_injective st).comp
    (fun _ _ h => sub_left_inj.mp h)) x
  have hB : B.card ≤ 2 := marked_le st j Q valid _ (toVertex_injective st) x
  have hC : C.card ≤ 2 := marked_le st j Q valid _ ((toVertex_injective st).comp
    (fun _ _ h => add_right_cancel h)) x
  have hD : D.card ≤ ((st.decomp.cycles j).neighborFinset x).card := by
    apply Finset.card_le_card_of_injOn (fun p => toVertex st p.1)
    · intro p hp
      obtain ⟨hp,eqv⟩ := Finset.mem_filter.mp hp
      have ha : (st.decomp.cycles j).Adj (toVertex st p.1) p.2 := valid p hp
      exact ((st.decomp.cycles j).mem_neighborFinset _ _).mpr (eqv ▸ ha.symm)
    · intro p hp q hq h
      exact Prod.ext (toVertex_injective st h)
        ((Finset.mem_filter.mp hp).2.trans (Finset.mem_filter.mp hq).2.symm)
  change D.card ≤ (st.decomp.cycles j).degree x at hD
  rw [← SimpleGraph.ncard_neighborSet, SlabColors.cycle_neighbor_count (st.decomp.isCycle j)] at hD
  have sub : (Q.filter fun p => x ∈ footprint st p) ⊆ A ∪ (B ∪ (C ∪ D)) := by
    intro p hp
    obtain ⟨hp,hx⟩ := Finset.mem_filter.mp hp
    simp only [footprint,quadrupleTest,Finset.mem_insert,Finset.mem_singleton] at hx
    simp only [A,B,C,D,Finset.mem_union,Finset.mem_filter,hp,true_and]
    exact hx.elim (fun e => Or.inl e.symm) (fun h => Or.inr (h.elim
      (fun e => Or.inl e.symm) (fun h => Or.inr (h.imp Eq.symm Eq.symm))))
  have h₁ := Finset.card_le_card sub
  have h₂ := Finset.card_union_le A (B ∪ (C ∪ D))
  have h₃ := Finset.card_union_le B (C ∪ D)
  have h₄ := Finset.card_union_le C D
  omega

theorem surviving_tests (U V : Finset (Chord n)) {t : ℕ} (ht : symmDiffCard U V ≤ t)
    (j : Fin s) (Q : Finset (TestIndex n)) (hQ : ∀ p ∈ Q, TestGood st j (free st U) p) :
    ∃ Q' ⊆ Q, (∀ p ∈ Q', TestGood st j (free st V) p) ∧ Q.card ≤ Q'.card + 16*t := by
  classical
  let lost := free st U \ free st V
  let rest := free st U \ lost
  let Q' := Greedy.live Q (footprint st) rest
  have full : Greedy.live Q (footprint st) (free st U) = Q :=
    Finset.filter_eq_self.mpr fun p hp => (hQ p hp).2.2.2.2
  have thin (v : Fin n) (_ : v ∈ lost) := test_incidence st j Q (fun p h => (hQ p h).1) v
  have ct := Greedy.live_tail Q (footprint st) (free st U) lost 8 thin
  rw [full] at ct
  change Q.card ≤ Q'.card + lost.card*8 at ct
  have loss := (removed_le (free st U) (free st V)).trans
    ((free_edits st U V).trans (Nat.mul_le_mul_left 2 ht))
  change lost.card ≤ 2*t at loss
  refine ⟨Q',Finset.filter_subset ..,?_,by omega⟩
  intro p hp
  obtain ⟨hpQ,hs⟩ := Finset.mem_filter.mp hp
  obtain ⟨he,hforb,harc,hnp,_⟩ := hQ p hpQ
  refine ⟨he,hforb,harc,hnp,fun x hx => ?_⟩
  obtain ⟨h₁,h₂⟩ := Finset.mem_sdiff.mp (hs hx)
  exact Classical.byContradiction fun hn => h₂ (Finset.mem_sdiff.mpr ⟨h₁,hn⟩)

abbrev testEdge (p : TestIndex n) : Sym2 (Fin n) := s(toVertex st p.1,p.2)

/-- Forgetting orientation loses at most a factor of two, even when both
orientations of the same edge belong to the raw witness. -/
theorem distinct_chords (Q : Finset (TestIndex n)) :
    Q.card ≤ 2 * (Q.image (testEdge st)).card := by
  classical
  let key (p : TestIndex n) := (testEdge st p, decide (toVertex st p.1 ≤ p.2))
  have inj : Function.Injective key := by
    intro p q h
    have he : testEdge st p = testEdge st q := congrArg Prod.fst h
    have hb : decide (toVertex st p.1 ≤ p.2) = decide (toVertex st q.1 ≤ q.2) := congrArg Prod.snd h
    rcases Sym2.eq_iff.mp he with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
    · exact Prod.ext (toVertex_injective st h₁) h₂
    · have iff : toVertex st p.1 ≤ p.2 ↔ toVertex st q.1 ≤ q.2 := by simpa using hb
      rw [h₁, h₂] at iff
      have hq : q.2 = toVertex st q.1 := le_antisymm (by omega) (by omega)
      exact Prod.ext (toVertex_injective st (h₁.trans hq)) (h₂.trans hq.symm)
  have cnt : Q.card ≤ ((Q.image (testEdge st)) ×ˢ (Finset.univ : Finset Bool)).card := by
    apply Finset.card_le_card_of_injOn key
    · intro p hp
      exact Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hp, Finset.mem_univ _⟩
    · exact inj.injOn
  simpa [Nat.mul_comm] using cnt

end Bermond.Stability
