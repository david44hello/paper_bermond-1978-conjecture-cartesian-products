-- Copyright (C) Dave Goel 2026--now.
-- SPDX-License-Identifier: Apache-2.0
module

public import Bermond.Proofs.Sec3LocalTwoCharts
public import Bermond.Proofs.Sec3LocalTwoEdits

/-! # Bounded common intervals on the actual two switched circles -/

@[expose] public section

namespace Bermond.LocalTwo

variable {L N K : ℕ} [NeZero L] [NeZero N] [NeZero K] {σ : Fin L → Bool}
variable {U V : Finset (Sym2 (Fin L))}

noncomputable def boundaries (C : SwitchedFreeCircle σ U N) (D : SwitchedFreeCircle σ V K) :=
  broken C V ∪ excluded C D

theorem card_bounds (C : SwitchedFreeCircle σ U N) (D : SwitchedFreeCircle σ V K)
    (diff : symmDiffCard U V ≤ 4) : (boundaries C D).card ≤ 9 ∧ (excluded C D).card ≤ 9 := by
  have dis : Disjoint (U \ V) (V \ U) := Finset.disjoint_left.mpr
    (fun _ hx hy => (Finset.mem_sdiff.mp hx).2 (Finset.mem_sdiff.mp hy).1)
  have h : (U \ V).card + (V \ U).card ≤ 4 := by
    simpa only [symmDiffCard,Finset.card_union_of_disjoint dis] using diff
  have a := card_broken (V := V) C
  have b := card_excluded C D
  have c := Finset.card_union_le (broken C V) (excluded C D)
  unfold boundaries
  omega

theorem pos_inj (C : SwitchedFreeCircle σ U N) (D : SwitchedFreeCircle σ V K)
    {i j : Fin N} (hi : i ∉ excluded C D) (hj : j ∉ excluded C D)
    (eq : position C D i = position C D j) : i = j :=
  C.order.injective (((position_spec C D hi).1.symm.trans (congrArg D.order eq)).trans
    (position_spec C D hj).1)

private theorem val_next {n : ℕ} [NeZero n] (a : Fin n) : (a+1).val = (a.val+1)%n := by
  change (a.val + 1%n)%n = _
  simp

private theorem next_linear {n : ℕ} [NeZero n] {a b : Fin n} (eq : a+1 = b) (nz : b ≠ 0) :
    a.val+1 = b.val := by
  have he := congrArg Fin.val eq
  rw [val_next] at he
  by_cases small : a.val+1 < n
  · simpa only [Nat.mod_eq_of_lt small] using he
  · have max : a.val+1 = n := by have := a.isLt; omega
    exact (nz (Fin.ext (by simpa [max] using he.symm))).elim

/-- At most nine boundaries suffice, including the seam of the second linear
order. The signs and the changes of all pairwise strict comparisons factor
through the labels used by the frozen statement. -/
theorem common_intervals (C : SwitchedFreeCircle σ U N) (D : SwitchedFreeCircle σ V K)
    (hU : IsMatching U) (hV : IsMatching V) (diff : symmDiffCard U V ≤ 4) :
    let label := label17 (boundaries C D)
    ∃ rev : Fin 17 → Bool, ∃ precedes : Fin 17 → Fin 17 → Bool,
      (∀ x ∉ excluded C D, D.portSign (position C D x) = xor (C.portSign x) (rev (label x))) ∧
      (∀ x ∉ excluded C D, ∀ y ∉ excluded C D, x ≠ y →
        cmp (position C D x) (position C D y) =
          cmp x y + cmpShift rev precedes (label x) (label y)) := by
  let E := excluded C D
  let B := boundaries C D
  have bd : B.card ≤ 16 := le_trans (card_bounds C D diff).1 (by decide)
  have sub : E ⊆ B := Finset.subset_union_right
  obtain ⟨rev,before,sign,compare⟩ := interval_charts bd sub (position C D) (flipAt C D)
    (fun _ hi _ hj => pos_inj C D hi hj) (by
      intro i j ij hb hj
      have hi : i ∉ E := fun h => hb (sub h)
      have ne : i ≠ j := fun e => by have := congrArg Fin.val e; omega
      have hpq : position C D i ≠ position C D j := fun h => ne (pos_inj C D hi hj h)
      have hN : 2 ≤ N := by have := i.isLt; have := j.isLt; omega
      have hK : 2 ≤ K := by have := (position C D i).isLt; have := (position C D j).isLt; omega
      have es : i+1 = j := Fin.ext (by rw [val_next,ij,Nat.mod_eq_of_lt j.isLt])
      have hstep := preserved_step C D hU hV hN hK hi (es ▸ hj)
        (fun h => hb (Finset.mem_union_left _ h))
      rw [es] at hstep
      refine ⟨hstep.1,?_⟩
      obtain ⟨_,hp⟩ := hstep
      cases e : flipAt C D i
      · simp only [e,Bool.false_eq_true,ite_false] at hp ⊢
        exact next_linear hp.symm (position_spec C D hj).2
      · simp only [e,ite_true] at hp ⊢
        exact next_linear (by rw [hp,sub_add_cancel]) (position_spec C D hi).2)
  exact ⟨rev,before,fun x hx => (port_sign_position C D hx).trans
    (congrArg _ (sign x hx).symm),compare⟩

/-- The remaining determinant interface uses four indices of the second circle. -/
def ExtensionFailure (D : SwitchedFreeCircle σ V K) : Prop :=
  ∀ a b c d : Fin K, a ≠ b → c ≠ d → a ≠ c → a ≠ d → b ≠ c → b ≠ d →
    let M := insert s(D.order a,D.order b) (insert s(D.order c,D.order d) V)
    IsMatching M → (signedCrossingMatrix σ M).det = 0 →
    let diag (x y : Fin K) := bit (D.portSign x == D.portSign y)
    let s := crossing a b c d
    (!![diag a b,s;s,diag c d] : Matrix (Fin 2) (Fin 2) (ZMod 2)).det = 0

end Bermond.LocalTwo
