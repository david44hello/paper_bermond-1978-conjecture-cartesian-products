-- Copyright (C) Dave Goel 2026--now.
-- SPDX-License-Identifier: Apache-2.0
module

public import Bermond.Proofs.Sec5FixedOddDefs
public import Bermond.Proofs.Sec2SlabPortsBlue
public import Mathlib.Data.Finset.Sort

/-! # Oriented working ports on a physical carrier, including the wrap cut -/

@[expose] public section

namespace Bermond.FixedOdd

open SimpleGraph SlabPorts

abbrev Col (n : ℕ) := {x : Fin n // 4 ≤ x.val}

def stdCol (n : ℕ) : Fin (n-4) ≃ Col n where
  toFun i := ⟨workingColEquiv n i,by dsimp [workingColEquiv]; omega⟩
  invFun x := ⟨x.val.val-4,by have := x.val.isLt; have := x.property; omega⟩
  left_inv := by intro i; apply Fin.ext; dsimp [workingColEquiv]; omega
  right_inv := by intro x; apply Subtype.ext; apply Fin.ext; dsimp [workingColEquiv]; have := x.property; omega

abbrev low {m n : ℕ} (h : Fin m) (x : Col n) := (h,x.val)
abbrev high {m n : ℕ} [NeZero m] (h : Fin m) (x : Col n) := (h+1,x.val)

structure CutTour {m n : ℕ} [NeZero m] [NeZero (m*n)] (B : SimpleGraph (Fin m × Fin n)) (h : Fin m) where
  tour : cycleGraph (m*n) ≃g B
  col : Fin (n-4) ≃ Col n
  dir : Fin (n-4) → Bool
  pos : Fin (n-4) → Fin (m*n)
  mono : StrictMono pos
  enter (i) : tour (pos i) = side (low h ∘ col) (high h ∘ col) i (dir i)
  leave (i) : tour (pos i+1) = side (low h ∘ col) (high h ∘ col) i (!(dir i))

variable {m n : ℕ} [NeZero m] [NeZero (m*n)] {B : SimpleGraph (Fin m × Fin n)} {h : Fin m}

theorem cutTour_exists (hm : 3 ≤ m) (hn : 5 ≤ n) (old : IsHamiltonCycleGraph B)
    (vert : ∀ x : Col n, B.Adj (low h x) (high h x)) : Nonempty (CutTour B h) := by
  classical
  have iso : Nonempty (cycleGraph (m*n) ≃g B) := by
    rw [← show Fintype.card (Fin m × Fin n) = m*n by simp [Fintype.card_prod]]
    exact old.2
  obtain ⟨tour⟩ := iso
  have hT : 3 ≤ m*n := by
    have e := Nat.mul_le_mul hm hn
    omega
  have directed (x : Col n) : ∃ (k : Fin (m*n)) (b : Bool),
      (tour k = if b then low h x else high h x) ∧
      (tour (k+1) = if b then high h x else low h x) := by
    let a := tour.symm (low h x)
    let z := tour.symm (high h x)
    have edge : (cycleGraph (m*n)).Adj a z := tour.symm.toHom.map_rel' (vert x)
    have one {j : Fin (m*n)} (e : j.val = 1) : j = 1 := Fin.ext (by
      simpa [Nat.mod_eq_of_lt (show 1 < m*n by omega)] using e)
    rcases cycleGraph_adj'.mp edge with e | e
    · have eq : a = z+1 := by simpa [add_comm] using sub_eq_iff_eq_add.mp (one e)
      exact ⟨z,false,tour.apply_symm_apply _,by rw [← eq]; exact tour.apply_symm_apply _⟩
    · have eq : z = a+1 := by simpa [add_comm] using sub_eq_iff_eq_add.mp (one e)
      exact ⟨a,true,tour.apply_symm_apply _,by rw [← eq]; exact tour.apply_symm_apply _⟩
  choose rank d start stop using directed
  have fstCol (x) : (tour (rank x)).2 = x.val := by rw [start]; cases d x <;> rfl
  have inj : Function.Injective rank := by
    intro x y eq
    exact Subtype.ext ((fstCol x).symm.trans ((congrArg (fun k => (tour k).2) eq).trans (fstCol y)))
  let S := Finset.univ.image rank
  have sc : S.card = n-4 := by
    rw [Finset.card_image_of_injective _ inj,Finset.card_univ,← Fintype.card_congr (stdCol n),Fintype.card_fin]
  let pos := S.orderEmbOfFin sc
  have all (i : Fin (n-4)) : ∃ x, rank x = pos i := by
    obtain ⟨x,_,e⟩ := Finset.mem_image.mp (S.orderEmbOfFin_mem sc i)
    exact ⟨x,e⟩
  choose f eq using all
  let col := Equiv.ofBijective f (show Function.Bijective f from
    ⟨fun i j e => pos.injective (((eq i).symm.trans (congrArg rank e)).trans (eq j)),by
      intro x
      have hx : rank x ∈ Set.range pos := by
        rw [show Set.range pos = S from S.range_orderEmbOfFin sc]
        exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
      obtain ⟨i,hi⟩ := hx
      exact ⟨i,inj ((eq i).trans hi)⟩⟩)
  refine ⟨⟨tour,col,fun i => d (f i),pos,pos.strictMono,?_,?_⟩⟩
  · intro i; rw [← eq]; exact start _
  · intro i; rw [← eq]; cases he : d (f i) <;> simpa [side,col,he] using stop (f i)

def CutTour.phys (T : CutTour B h) (M : Finset (Sym2 (Fin (n-4)))) :=
  M.image (Sym2.map (fun i => (T.col i).val))

theorem CutTour.traded_preconnected [NeZero (n-4)] (hm : 3 ≤ m) (hn : 5 ≤ n)
    (T : CutTour B h) (M : Finset (Sym2 (Fin (n-4)))) (matchM : IsMatching M)
    (hd : (signedCrossingMatrix T.dir M).det = 1) :
    let E := graphOfEdges (T.phys M)
    ((B \ verticalAt h E) ⊔ horizontalAt h E).Preconnected := by
  classical
  let E := graphOfEdges (T.phys M)
  let G := (B \ verticalAt h E) ⊔ horizontalAt h E
  have hT : 3 ≤ m*n := by have := Nat.mul_le_mul hm hn; omega
  have ordInj : Function.Injective (fun i => (T.col i).val) := Subtype.val_injective.comp T.col.injective
  have incident {x : Fin n} (hx : x ∈ E.support) : ∃ i, x = (T.col i).val ∧ ∃ e ∈ M, i ∈ e := by
    obtain ⟨y,hy⟩ := hx
    obtain ⟨e,he,eq⟩ := Finset.mem_image.mp hy.2
    have hx' := Sym2.mem_mk_left x y
    rw [← eq] at hx'
    obtain ⟨i,hi,hix⟩ := Sym2.mem_map.mp hx'
    exact ⟨i,hix.symm,e,he,hi⟩
  refine (connected_of_ordered_trade G T.tour T.tour.surjective T.pos T.mono
    (low h ∘ T.col) (high h ∘ T.col) T.dir M (fun i => ⟨T.enter i,T.leave i⟩)
    (switched_preconnected_of_det_one _ _ matchM hd) ?_ ?_).preconnected
  · intro k keep
    apply Adj.reachable
    left; constructor
    · exact T.tour.toHom.map_rel' (cycleGraph_adj'.mpr (Or.inr (by simp [Nat.mod_eq_of_lt (show 1<m*n by omega)])))
    · rintro ⟨_,hx,hs,rows⟩
      obtain ⟨i,eq,e,he,hi⟩ := incident hs
      have edge : s(T.tour k,T.tour (k+1)) = s(low h (T.col i), high h (T.col i)) := by
        rcases rows with ⟨lo,up⟩ | ⟨up,lo⟩
        · exact Sym2.eq_iff.mpr (.inl ⟨Prod.ext lo eq,Prod.ext up (hx.symm.trans eq)⟩)
        · exact Sym2.eq_iff.mpr (.inr ⟨Prod.ext lo eq,Prod.ext up (hx.symm.trans eq)⟩)
      apply keep i _ e he hi
      apply edge_index_inj hT _ T.tour.injective
      change s(T.tour (T.pos i),T.tour (T.pos i+1)) = s(T.tour k,T.tour (k+1))
      rw [edge,T.enter,T.leave]
      cases d : T.dir i <;> simp [side,Sym2.eq_swap]
  · intro i j he b
    have adj : E.Adj (T.col i).val (T.col j).val := ⟨fun eq => matchM.1 _ he (ordInj eq),
      Finset.mem_image_of_mem _ he⟩
    apply Adj.reachable
    right
    cases b
    · exact ⟨rfl,.inr rfl,adj⟩
    · exact ⟨rfl,.inl rfl,adj⟩

end Bermond.FixedOdd
