-- Copyright (C) Dave Goel 2026--now.
-- SPDX-License-Identifier: Apache-2.0
module

public import Bermond.Proofs.Sec3CircleExtend
public import Bermond.Proofs.Sec3LocalTwoRules
public import Bermond.Proofs.Sec3SeedDet

/-! # Physical two-chord extensions on a switched free circle -/

@[expose] public section

namespace Bermond.CircleExtend

variable {L N : ℕ} [NeZero L] [NeZero N] {σ : Fin L → Bool} {U : Finset (Sym2 (Fin L))}
variable (C : SwitchedFreeCircle σ U N)

theorem matching_of_expand {Q : Finset (Sym2 (Fin N))} (h : IsMatching (expand C Q)) :
    IsMatching Q := by
  have maps {e} (he : e ∈ Q) : Sym2.map C.order e ∈ expand C Q :=
    Finset.mem_union_right _ (Finset.mem_image_of_mem _ he)
  have inj : Function.Injective (Sym2.map C.order) := by
    intro e f
    induction e using Sym2.inductionOn with
    | _ a b =>
      induction f using Sym2.inductionOn with
      | _ x y =>
        intro eq
        rcases Sym2.eq_iff.mp eq with ⟨h,k⟩ | ⟨h,k⟩
        · exact Sym2.eq_iff.mpr (.inl ⟨C.order.injective h,C.order.injective k⟩)
        · exact Sym2.eq_iff.mpr (.inr ⟨C.order.injective h,C.order.injective k⟩)
  refine ⟨fun e he hd => h.1 _ (maps he) ((Sym2.isDiag_map C.order.injective).mpr hd),?_⟩
  intro e he f hf hn x hx hy
  exact h.2 _ (maps he) _ (maps hf) (fun eq => hn (inj eq)) _
    (Sym2.mem_map.mpr ⟨x,hx,rfl⟩) (Sym2.mem_map.mpr ⟨x,hy,rfl⟩)

private theorem diag_eq {a b : Fin N} (ab : a ≠ b) :
    SeedDet.diag C.portSign s(a,b) = LocalTwo.bit (C.portSign a == C.portSign b) := by
  classical
  have h : samePortSign C.portSign s(a,b) ↔ C.portSign a = C.portSign b := by
    constructor
    · rintro ⟨x,y,e,_,hs⟩
      rcases Sym2.eq_iff.mp e with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact hs
      · exact hs.symm
    · exact fun hs => ⟨a,b,rfl,ab,hs⟩
  simp [SeedDet.diag,LocalTwo.bit,h]

/-- Exact determinant for two new chords with four distinct free endpoints.
The crossing bit uses the actual free-circle order, allowing either ordering
of the endpoints within either chord. -/
theorem two_chord_det (hm : IsMatching U) (hd : (signedCrossingMatrix σ U).det = 1)
    (a b c d : Fin N) (ab : a ≠ b) (cd : c ≠ d) (ac : a ≠ c) (ad : a ≠ d)
    (bc : b ≠ c) (bd : b ≠ d)
    (he : IsMatching (insert s(C.order a,C.order b) (insert s(C.order c,C.order d) U))) :
    let diag (x y : Fin N) := LocalTwo.bit (C.portSign x == C.portSign y)
    let s := LocalTwo.crossing a b c d
    (signedCrossingMatrix σ (insert s(C.order a,C.order b) (insert s(C.order c,C.order d) U))).det =
      (!![diag a b,s;s,diag c d] : Matrix (Fin 2) (Fin 2) (ZMod 2)).det := by
  classical
  have hN : 2 ≤ N := by
    by_contra! h
    exact ab (Fin.ext (by have := a.isLt; have := b.isLt; omega))
  let Q : Finset (Sym2 (Fin N)) := {s(a,b),s(c,d)}
  have eq : expand C Q = insert s(C.order a,C.order b) (insert s(C.order c,C.order d) U) := by
    ext e
    simp [expand,Q,or_comm,or_left_comm]
  have hm' : IsMatching (expand C Q) := eq ▸ he
  rw [← eq,det_eq C Q hN hm hd (matching_of_expand C hm') hm']
  have ne : s(a,b) ≠ s(c,d) := by
    rintro eq
    rcases Sym2.eq_iff.mp eq with h | h
    · exact ac h.1
    · exact ad h.1
  change (signedCrossingMatrix C.portSign {s(a,b),s(c,d)}).det = _
  rw [SeedDet.det_two _ ne,diag_eq C ab,diag_eq C cd]
  have hcross : SeedDet.cross s(a,b) s(c,d) = LocalTwo.crossing a b c d := by
    rw [SeedDet.cross,LocalTwo.interlace_iff_crossing ab cd ac ad bc bd]
    by_cases h : LocalTwo.crossing a b c d = 1
    · simp [h]
    · have hz := (show ∀ x : ZMod 2, x ≠ 1 → x = 0 by decide) _ h
      simp [hz]
  rw [hcross]
  rfl

/-- Drop-in witness for LocalTwo's extension-failure predicate. -/
theorem extensionFailure (hm : IsMatching U) (hd : (signedCrossingMatrix σ U).det = 1) :
    ∀ a b c d : Fin N, a ≠ b → c ≠ d → a ≠ c → a ≠ d → b ≠ c → b ≠ d →
    let M := insert s(C.order a,C.order b) (insert s(C.order c,C.order d) U)
    IsMatching M → (signedCrossingMatrix σ M).det = 0 →
    let diag (x y : Fin N) := LocalTwo.bit (C.portSign x == C.portSign y)
    let s := LocalTwo.crossing a b c d
    (!![diag a b,s;s,diag c d] : Matrix (Fin 2) (Fin 2) (ZMod 2)).det = 0 := by
  intro a b c d ab cd ac ad bc bd
  dsimp only
  intro he hz
  exact (two_chord_det C hm hd a b c d ab cd ac ad bc bd he).symm.trans hz

end Bermond.CircleExtend
