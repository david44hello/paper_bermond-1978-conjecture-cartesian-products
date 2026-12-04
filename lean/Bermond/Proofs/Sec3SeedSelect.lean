-- Copyright (C) Dave Goel 2026--now.
-- SPDX-License-Identifier: Apache-2.0
module

public import Bermond.Proofs.Sec3SeedBounds
public import Bermond.Proofs.Sec3SeedCandidates
public import Bermond.Proofs.Sec3SeedRule

@[expose] public section

namespace Bermond
namespace SeedWindows
open SeedDet

/-- Select a good ordered pair from a fixed window and a dense auxiliary graph.
The two elements of the pair are disjoint, and both avoid the locked sites. -/
theorem select {n : ℕ} [NeZero n] [NeZero (n-4)] (hn : 8 ≤ n)
    {C : SimpleGraph (Fin n)} (φ : SimpleGraph.cycleGraph n ≃g C) (p : Path φ)
    (hC : Disjoint C (SimpleGraph.cycleGraph n))
    (base : ℕ) (hb : base+30000 ≤ 90040)
    (R : Rule (n-4)) (A : SimpleGraph (Fin (n-4))) (X : Finset (Fin (n-4))) (hX : X.card ≤ 4)
    (B : Finset (Sym2 (Fin n))) (hB : B.card ≤ 2)
    (hdense : ∀ z ∉ X, 2*SeedBounds.width (n-4) + X.card + 4 < (A.neighborSet z).ncard) :
    ∃ (i : Fin 15000) (z w : Fin (n-4)),
      let e := p.sample base hb i
      (∀ v ∈ e, v ∉ X) ∧ physical n e ∉ B ∧ z ∉ X ∧ w ∉ X ∧
      A.Adj z w ∧ z ∉ e ∧ w ∉ e ∧ R.score e s(z,w) = 1 := by
  classical
  let S := p.candidates base hb
  have hS := p.candidates_match base hb
  obtain ⟨E, hsub, hcard, hclean⟩ := prune S hS (insert 0 X) B
  have hlarge : 13000 < E.card := by
    have := Finset.card_insert_le (0 : Fin (n-4)) X
    have hs : S.card = 15000 := p.candidates_card _ _
    omega
  have strict (e : Chord (n-4)) (he : e ∈ E) : ¬e.IsDiag ∧ ¬IsPerimeterEdge id e := by
    obtain ⟨i,_,hi⟩ := Finset.mem_map.mp (hsub he)
    have hc : physical n e ∈ C.edgeSet := by
      rw [← hi]
      change Sym2.map (workingColEquiv n) (p.chord (base+2*i.val) (by have := i.isLt; omega)) ∈ C.edgeSet
      rw [p.lift_chord]
      exact edgeAt_mem (by omega) φ _ _
    apply And.intro (hS.1 e (hsub he))
    apply nonperimeter hn (fun h => (hclean e he).1 0 h (by simp))
    induction e using Sym2.ind with
    | _ x y => exact SimpleGraph.disjoint_left.mp hC _ _ hc
  by_contra bad
  have fail (e : Chord (n-4)) (he : e ∈ E) (z w : Fin (n-4)) (hz : z ∉ X) (hw : w ∉ X)
      (ha : A.Adj z w) (hze : z ∉ e) (hwe : w ∉ e) : R.score e s(z,w) ≠ 1 := by
    intro good
    obtain ⟨i,_,hi⟩ := Finset.mem_map.mp (hsub he)
    apply bad
    refine ⟨i,z,w,?_⟩
    dsimp only
    rw [hi]
    exact ⟨fun v hv hy => (hclean e he).1 v hv (Finset.mem_insert_of_mem hy),
      (hclean e he).2,hz,hw,ha,hze,hwe,good⟩
  apply (Nat.not_le_of_lt hlarge)
  apply SeedBounds.badChord_bound (by omega) A X hX E (fun e => code (R.features e)) strict
  · intro v
    have sub := Finset.filter_subset_filter (fun e => v ∈ e) hsub
    exact (Finset.card_le_card sub).trans ((matching_incidence_le hS v).trans (by decide))
  · exact hdense
  · intro e he f hf h z hz w hw ha hze hwe hzf hwf
    exact R.common_failure h (fail e he z w hz hw ha hze hwe) (fail f hf z w hz hw ha hzf hwf)

end SeedWindows
end Bermond
