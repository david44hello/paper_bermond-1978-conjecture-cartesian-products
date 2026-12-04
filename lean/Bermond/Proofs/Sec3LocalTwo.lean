-- Copyright (C) Dave Goel 2026--now.
-- SPDX-License-Identifier: Apache-2.0
module

public import Bermond.Proofs.Sec3LocalTwoAssembly
public import Bermond.Proofs.Sec3CircleExtendTwo

/-! # Direct common-interval circuit comparison, Lemma 3.4(2) -/

@[expose] public section

namespace Bermond

set_option linter.unusedVariables false in
/-- The construction uses at most nine interval boundaries on the first circle. -/
theorem lem_3_4_part2_common_interval_comparison_proved {M_len N_U N_V : ℕ}
    [NeZero M_len] [NeZero N_U] [NeZero N_V]
    (σ : Fin M_len → Bool)
    (U V : Finset (Sym2 (Fin M_len)))
    (hU_match : IsMatching U) (hV_match : IsMatching V)
    (hU_det : (signedCrossingMatrix σ U).det = 1)
    (hV_det : (signedCrossingMatrix σ V).det = 1)
    (hdiff : symmDiffCard U V ≤ 4)
    (circU : SwitchedFreeCircle σ U N_U)
    (circV : SwitchedFreeCircle σ V N_V) :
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
                 (lbl a) (lbl b) (lbl c) (lbl d) = true) :=
  LocalTwo.comparison_of_failure σ U V hU_match hV_match hdiff circU circV
    (CircleExtend.extensionFailure circV hV_match hV_det)

end Bermond
