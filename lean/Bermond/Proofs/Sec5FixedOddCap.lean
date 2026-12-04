-- Copyright (C) Dave Goel 2026--now.
-- SPDX-License-Identifier: Apache-2.0
module

public import Bermond.Proofs.Sec5FixedOddTour
public import Bermond.Proofs.Sec3LocalTwoGaps
public import Bermond.Proofs.Sec2SlabColorsDegree

/-! # Detecting consecutive physical ports through an intact cap -/

@[expose] public section

namespace Bermond.FixedOdd

open SimpleGraph SlabPorts

variable {m n : ℕ} [NeZero m]

def gaps (B : SimpleGraph (Fin m × Fin n)) (h : Fin m) : SimpleGraph (Fin m × Fin n) where
  Adj p q := B.Adj p q ∧ ∀ x : Col n, s(p,q) ≠ s(low h x,high h x)
  symm := ⟨fun _ _ ⟨e,hs⟩ => ⟨e.symm,fun x eq => hs x ((Sym2.eq_swap ..).trans eq)⟩⟩
  loopless := ⟨fun _ e => e.1.ne rfl⟩

private theorem thin {V : Type*} [Fintype V] {C : SimpleGraph V} (hc : IsHamiltonCycleGraph C)
    {v a b z} (ha : C.Adj v a) (hb : C.Adj v b) (hne : a ≠ b) (hz : C.Adj v z) :
    z = a ∨ z = b := by
  classical
  have sub : ({a,b} : Set V) ⊆ C.neighborSet v := by
    rintro _ (rfl | h)
    · exact ha
    · simpa using h ▸ hb
  have eq := Set.eq_of_subset_of_ncard_le sub (by rw [Set.ncard_pair hne,SlabColors.cycle_neighbor_count hc])
  have : z ∈ ({a,b} : Set V) := eq.symm ▸ hz
  simpa using this

variable {B : SimpleGraph (Fin m × Fin n)} {h : Fin m}

private theorem leaf_low (hc : IsHamiltonCycleGraph B) (x : Col n) (hx : B.Adj (low h x) (high h x))
    {a b} (ea : (gaps B h).Adj (low h x) a) (eb : (gaps B h).Adj (low h x) b) : a = b := by
  by_contra hn
  rcases thin hc ea.1 eb.1 hn hx with eq | eq
  · exact ea.2 x (by rw [← eq])
  · exact eb.2 x (by rw [← eq])

private theorem leaf_high (hc : IsHamiltonCycleGraph B) (x : Col n) (hx : B.Adj (low h x) (high h x))
    {a b} (ea : (gaps B h).Adj (high h x) a) (eb : (gaps B h).Adj (high h x) b) : a = b := by
  by_contra hn
  rcases thin hc ea.1 eb.1 hn hx.symm with eq | eq
  · exact ea.2 x (by rw [← eq]; exact Sym2.eq_swap)
  · exact eb.2 x (by rw [← eq]; exact Sym2.eq_swap)

variable [NeZero (m*n)] [NeZero (n-4)]

abbrev CutTour.endAt (T : CutTour B h) (i : Fin (n-4)) (b : Bool) :=
  side (low h ∘ T.col) (high h ∘ T.col) i b

omit [NeZero (n-4)] in
private theorem end_col (T : CutTour B h) (i : Fin (n-4)) (b : Bool) :
    (T.endAt i b).2 = (T.col i).val := by cases b <;> rfl

private theorem CutTour.gap_arc (hm : 3 ≤ m) (hn : 5 ≤ n) (T : CutTour B h) (i : Fin (n-4)) :
    (gaps B h).Reachable (T.endAt i (!(T.dir i))) (T.endAt (i+1) (T.dir (i+1))) := by
  have hT : 3 ≤ m*n := by have := Nat.mul_le_mul hm hn; omega
  unfold CutTour.endAt
  rw [← T.leave,← T.enter]
  apply ordered_arcs _ T.tour T.pos T.mono
  intro k hk
  apply Adj.reachable
  refine ⟨T.tour.toHom.map_rel' (cycleGraph_adj'.mpr (Or.inr (by
    simp [Nat.mod_eq_of_lt (show 1<m*n by omega)]))),?_⟩
  intro x e
  let j := T.col.symm x
  apply hk j
  apply edge_index_inj hT _ T.tour.injective
  change s(T.tour (T.pos j),T.tour (T.pos j+1)) = s(T.tour k,T.tour (k+1))
  rw [e,T.enter,T.leave]
  cases s : T.dir j <;> simp [side,j,Sym2.eq_swap]

/-- If a path from a cut end at `x` to a cut end at `y` avoids all the working
cut edges, the `x,y` pair is on the perimeter of the actual cut tour. -/
theorem CutTour.perimeter_of_cap (hm : 3 ≤ m) (hn : 6 ≤ n) (T : CutTour B h)
    (hc : IsHamiltonCycleGraph B) (vert : ∀ x : Col n, B.Adj (low h x) (high h x))
    (x y : Col n) (ne : x ≠ y) (b c : Bool)
    (cap : (gaps B h).Reachable (T.endAt (T.col.symm x) b) (T.endAt (T.col.symm y) c)) :
    IsPerimeterEdge (fun i => (T.col i).val) s(x.val,y.val) := by
  let i := T.col.symm x
  let j := T.col.symm y
  have ij : i ≠ j := fun e => ne (T.col.symm.injective e)
  have ind {k l : Fin (n-4)} {s t : Bool} (e : T.endAt k s = T.endAt l t) : k = l :=
    T.col.injective (Subtype.ext ((end_col T k s).symm.trans ((congrArg Prod.snd e).trans (end_col T l t))))
  have leaf (k : Fin (n-4)) (s : Bool) {a z} (ea : (gaps B h).Adj (T.endAt k s) a)
      (ez : (gaps B h).Adj (T.endAt k s) z) : a = z := by
    cases s
    · exact leaf_high hc _ (vert _) ea ez
    · exact leaf_low hc _ (vert _) ea ez
  have ends (k : Fin (n-4)) (reach : (gaps B h).Reachable (T.endAt k (!(T.dir k))) (T.endAt j c)) :
      j=k ∨ j=k+1 := by
    have hne : k ≠ k+1 := (LocalTwo.next_ne k (by omega)).symm
    have alt := LocalTwo.third_leaf (G := gaps B h) (fun a b n e => thin hc a.1 b.1 n e.1)
      (fun eq => hne (ind eq)) (T.gap_arc hm (by omega) k) reach
      (fun a b => leaf _ _ a b) (fun a b => leaf _ _ a b) (fun a b => leaf _ _ a b)
    exact alt.imp ind ind
  have adjacent : j=i+1 ∨ i=j+1 := by
    by_cases hdir : b = !(T.dir i)
    · exact Or.inl ((ends i (hdir ▸ cap)).resolve_left ij.symm)
    · have he : b = T.dir i := (show ∀ b d : Bool, b ≠ !d → b = d by decide) _ _ hdir
      have ar := T.gap_arc hm (by omega) (i-1)
      rw [sub_add_cancel,← he] at ar
      obtain e | e := ends (i-1) (ar.trans cap)
      · exact Or.inr (by rw [e,sub_add_cancel])
      · exact (ij.symm (by simpa using e)).elim
  have ix : T.col i = x := T.col.apply_symm_apply x
  have jy : T.col j = y := T.col.apply_symm_apply y
  rcases adjacent with e | e
  · exact ⟨i,by simp only [← e,ix,jy]⟩
  · exact ⟨j,by simp only [← e,ix,jy]; exact Sym2.eq_swap⟩

end Bermond.FixedOdd
