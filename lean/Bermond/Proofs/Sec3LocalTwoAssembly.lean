-- Copyright (C) Dave Goel 2026--now.
-- SPDX-License-Identifier: Apache-2.0
module

public import Bermond.Proofs.Sec3LocalTwoIntervals

@[expose] public section

namespace Bermond

open LocalTwo

theorem LocalTwo.comparison_of_failure {M_len N_U N_V : ℕ}
    [NeZero M_len] [NeZero N_U] [NeZero N_V]
    (σ : Fin M_len → Bool)
    (U V : Finset (Sym2 (Fin M_len)))
    (hU_match : IsMatching U) (hV_match : IsMatching V)
    (hdiff : symmDiffCard U V ≤ 4)
    (circU : SwitchedFreeCircle σ U N_U)
    (circV : SwitchedFreeCircle σ V N_V) (transfer : ExtensionFailure circV) :
    ∃ (bdry excl : Finset (Fin N_U))
      (rule : Bool → Bool → Fin 17 → Fin 17 → Fin 17 → Fin 17 → Bool),
      bdry.card ≤ 16 ∧ excl.card ≤ 16 ∧
      ∀ (p y : Sym2 (Fin N_U)),
        ¬ p.IsDiag → ¬ y.IsDiag →
        Disjoint (Sym2.toFinset p) (Sym2.toFinset y) →
        Disjoint (Sym2.toFinset p) excl →
        Disjoint (Sym2.toFinset y) excl →
        let p' := Sym2.map circU.order p
        let y' := Sym2.map circU.order y
        IsMatching (insert p' (insert y' V)) →
        (signedCrossingMatrix σ (insert p' (insert y' V))).det = 0 →
        ∀ (a b c d : Fin N_U), p = s(a, b) → y = s(c, d) → a < b → c < d →
          let lbl (x : Fin N_U) : Fin 17 :=
            ⟨min 16 (bdry.filter fun z => z < x).card, by omega⟩
          (pairInterlace p y ↔
            rule (decide (circU.portSign a = circU.portSign b))
                 (decide (circU.portSign c = circU.portSign d))
                 (lbl a) (lbl b) (lbl c) (lbl d) = true) := by
  classical
  let E := excluded circU circV
  let B := boundaries circU circV
  let l := label17 B
  let pos := position circU circV
  obtain ⟨rev,before,sgn,cmpEq⟩ := common_intervals circU circV hU_match hV_match hdiff
  let shift := cmpShift rev before
  have bounds := card_bounds circU circV hdiff
  refine ⟨B,E,rule rev shift,le_trans bounds.1 (by decide),le_trans bounds.2 (by decide),?_⟩
  intro p y _ _ dis pe ye
  dsimp only
  intro hm hd a b c d hp he ab cd
  subst p y
  have mem {x z : Fin N_U} : x ∈ (s(x,z) : Sym2 (Fin N_U)).toFinset ∧
      z ∈ (s(x,z) : Sym2 (Fin N_U)).toFinset := ⟨by simp,by simp⟩
  have ha : a ∉ E := Finset.disjoint_left.mp pe mem.1
  have hb : b ∉ E := Finset.disjoint_left.mp pe mem.2
  have hc : c ∉ E := Finset.disjoint_left.mp ye mem.1
  have hdc : d ∉ E := Finset.disjoint_left.mp ye mem.2
  have ac : a ≠ c := fun eq => Finset.disjoint_left.mp dis mem.1 (eq ▸ mem.1)
  have ad : a ≠ d := fun eq => Finset.disjoint_left.mp dis mem.1 (eq ▸ mem.2)
  have bc : b ≠ c := fun eq => Finset.disjoint_left.mp dis mem.2 (eq ▸ mem.1)
  have bd : b ≠ d := fun eq => Finset.disjoint_left.mp dis mem.2 (eq ▸ mem.2)
  have diff {x z : Fin N_U} (hx : x ∉ E) (hz : z ∉ E) (ne : x ≠ z) :
      pos x ≠ pos z := fun e => ne (pos_inj circU circV hx hz e)
  have order {x : Fin N_U} (hx : x ∉ E) : circV.order (pos x) = circU.order x :=
    (position_spec circU circV hx).1
  have eqM : insert s(circV.order (pos a),circV.order (pos b))
      (insert s(circV.order (pos c),circV.order (pos d)) V) =
      insert (Sym2.map circU.order s(a,b)) (insert (Sym2.map circU.order s(c,d)) V) := by
    rw [order ha,order hb,order hc,order hdc,Sym2.map_mk,Sym2.map_mk]
  have fail := transfer (pos a) (pos b) (pos c) (pos d)
    (diff ha hb ab.ne) (diff hc hdc cd.ne) (diff ha hc ac) (diff ha hdc ad)
    (diff hb hc bc) (diff hb hdc bd)
    (eqM ▸ hm) (eqM ▸ hd)
  dsimp only at fail
  change pairInterlace s(a,b) s(c,d) ↔ (rule rev shift _ _ (l a) (l b) (l c) (l d)) = true
  apply rule_correct l rev shift circU.portSign ab cd ac ad bc bd (crossing (pos a) (pos b) (pos c) (pos d))
  · exact crossing_shift l pos shift a b c d (cmpEq a ha c hc ac) (cmpEq a ha d hdc ad)
      (cmpEq b hb c hc bc) (cmpEq b hb d hdc bd)
  · change _ = 0
    have signs (x : Fin N_U) (hx : x ∉ E) :
        circV.portSign (pos x) = xor (circU.portSign x) (rev (l x)) := sgn x hx
    rw [signs a ha,signs b hb,signs c hc,signs d hdc] at fail
    exact fail

end Bermond
