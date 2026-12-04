-- Copyright (C) Dave Goel 2026--now.
-- SPDX-License-Identifier: Apache-2.0
module

public import Bermond.Proofs.Sec2SlabPorts
public import Bermond.Proofs.Sec2SlabPartDefs
public import Bermond.Proofs.Sec2SlabSupport

/-! # The switched blue carrier on the physical slab -/

@[expose] public section

namespace Bermond
namespace SlabPorts

open SimpleGraph SlabPart

private theorem col_inj (n : ℕ) : Function.Injective (workingColEquiv n) := by
  intro a b h
  exact Fin.ext (Nat.add_right_cancel (congrArg Fin.val h))

/-- Recover the port matching required by the signed-support theorem from
the matching on actual working columns supplied by the rainbow hypothesis. -/
theorem matching_of_lift {n : ℕ} {M : Finset (Sym2 (Fin (n-4)))}
    (h : IsMatching (liftWorkingMatching M)) : IsMatching M := by
  let f := workingColEquiv n
  have inj := col_inj n
  have maps {e} (he : e ∈ M) : Sym2.map f e ∈ liftWorkingMatching M :=
    Finset.mem_image_of_mem _ he
  have pairinj : Function.Injective (Sym2.map f) := by
    intro a b
    induction a using Sym2.inductionOn with
    | _ x y =>
      induction b using Sym2.inductionOn with
      | _ z w =>
        intro he
        rcases Sym2.eq_iff.mp he with ⟨hx,hy⟩ | ⟨hx,hy⟩
        · exact Sym2.eq_iff.mpr (Or.inl ⟨inj hx,inj hy⟩)
        · exact Sym2.eq_iff.mpr (Or.inr ⟨inj hx,inj hy⟩)
  have mapped_mem {v e} (hv : v ∈ e) : f v ∈ Sym2.map f e := by
    exact Sym2.mem_map.mpr ⟨v,hv,rfl⟩
  constructor
  · intro e he
    induction e using Sym2.inductionOn with
    | _ x y =>
      intro hd
      have hxy : x = y := hd
      subst y
      exact h.1 _ (maps he) rfl
  · intro a ha b hb hab v hva hvb
    exact h.2 _ (maps ha) _ (maps hb) (fun e => hab (pairinj e)) _ (mapped_mem hva) (mapped_mem hvb)

/-- Every physical column touched by the lifted matching is an incident indexed port. -/
theorem port_of_support {n : ℕ} {M : Finset (Sym2 (Fin (n-4)))} {x : Fin n}
    (h : x ∈ (graphOfEdges (liftWorkingMatching M)).support) :
    ∃ i, x = workingColEquiv n i ∧ ∃ e ∈ M, i ∈ e := by
  obtain ⟨y,hy⟩ := h
  obtain ⟨e,he,eq⟩ := Finset.mem_image.mp hy.2
  induction e using Sym2.inductionOn with
  | _ a b =>
    rcases Sym2.eq_iff.mp eq with ⟨hx,_⟩ | ⟨_,hx⟩
    · exact ⟨a,hx.symm,_,he,Sym2.mem_mk_left ..⟩
    · exact ⟨b,hx.symm,_,he,Sym2.mem_mk_right ..⟩

private theorem blue_vert_port {m n : ℕ} (hm : 3 ≤ m)
    {M : Finset (Sym2 (Fin (n-4)))} {p q : Fin m × Fin n}
    (h : (vert m (blueCut (graphOfEdges (liftWorkingMatching M)))).Adj p q) :
    ∃ i, (∃ e ∈ M, i ∈ e) ∧ s(p,q) =
      s((⟨0,by omega⟩, workingColEquiv n i), (⟨1,by omega⟩, workingColEquiv n i)) := by
  obtain ⟨⟨a,ha⟩,x⟩ := p
  obtain ⟨⟨b,hb⟩,y⟩ := q
  obtain ⟨rfl, h | h⟩ := h
  · obtain ⟨hab,hx⟩ := h
    change a+1 = b at hab
    change x ∈ (blueCut _ b).support at hx
    by_cases h1 : b = 1
    · obtain ⟨i,rfl,hi⟩ := port_of_support (by simpa [blueCut,h1] using hx)
      exact ⟨i, hi, Sym2.eq_iff.mpr (Or.inl ⟨Prod.ext (Fin.ext (by dsimp; omega)) rfl,
        Prod.ext (Fin.ext h1) rfl⟩)⟩
    · simp [blueCut,h1] at hx
  · obtain ⟨hba,hx⟩ := h
    change b+1 = a at hba
    change x ∈ (blueCut _ a).support at hx
    by_cases h1 : a = 1
    · obtain ⟨i,rfl,hi⟩ := port_of_support (by simpa [blueCut,h1] using hx)
      exact ⟨i, hi, Sym2.eq_iff.mpr (Or.inr ⟨Prod.ext (Fin.ext h1) rfl,
        Prod.ext (Fin.ext (by dsimp; omega)) rfl⟩)⟩
    · simp [blueCut,h1] at hx

/-- An unordered tour edge determines its forward index when the cycle has at least three vertices. -/
theorem edge_index_inj {L : ℕ} [NeZero L] {V : Type*} (hL : 3 ≤ L)
    (tour : Fin L → V) (ht : Function.Injective tour) :
    Function.Injective (fun i : Fin L => s(tour i,tour (i+1))) := by
  intro i j he
  rcases Sym2.eq_iff.mp he with ⟨h,_⟩ | ⟨h,k⟩
  · exact ht h
  · have h₁ := ht h
    have h₂ := ht k
    have h₃ : (1+1 : Fin L) = 0 := by
      apply add_left_cancel (a := j)
      calc
        j + (1 + 1) = (j+1)+1 := (add_assoc ..).symm
        _ = j := by rw [← h₁,h₂]
        _ = j + 0 := (add_zero j).symm
    have hval := congrArg Fin.val h₃
    simp only [Fin.val_add,Fin.val_one',Nat.mod_eq_of_lt (show 1 < L by omega),
      Nat.mod_eq_of_lt (show 1+1 < L by omega), Fin.val_zero] at hval
    omega

/-- The actual blue graph of Theorem 2.3 is connected after the even matching
trade. Its input matching condition is the first field of the rainbow witness. -/
theorem blueGraph_preconnected {m n : ℕ} {hm : 3 ≤ m} {hn : 5 ≤ n}
    (B : BaseWiringWitness m n hm hn) (M : Finset (Sym2 (Fin (n-4))))
    (hM : IsMatching (liftWorkingMatching M))
    (det : (signedCrossingMatrix (altPortSign n) M).det = 1) :
    (blueGraph m B.blue (graphOfEdges (liftWorkingMatching M))).Preconnected := by
  let : NeZero (n-4) := ⟨by omega⟩
  have hL : 3 ≤ m*n := by nlinarith
  let : NeZero (m*n) := ⟨by omega⟩
  let lo (i : Fin (n-4)) : Fin m × Fin n := (⟨0,by omega⟩, workingColEquiv n i)
  let hi (i : Fin (n-4)) : Fin m × Fin n := (⟨1,by omega⟩, workingColEquiv n i)
  let σ (i : Fin (n-4)) := xor B.b_blue01 (altPortSign n i)
  let E := graphOfEdges (liftWorkingMatching M)
  let G := blueGraph m B.blue E
  obtain ⟨pos,mono,hpos⟩ := B.blue_cut01_order
  have orient i : B.blue_orient (pos i) = side lo hi i (σ i) ∧
      B.blue_orient (pos i+1) = side lo hi i (!(σ i)) := by
    have hh := hpos i
    dsimp only at hh
    have hidx : (pos i+1 : Fin (m*n)) =
        ⟨((pos i).val+1) % (m*n), Nat.mod_lt _ (by omega)⟩ := by
      apply Fin.ext
      simp [Fin.val_add, Nat.mod_eq_of_lt (show 1 < m*n by omega)]
    rw [hidx]
    cases h : xor B.b_blue01 (altPortSign n i) <;> simpa [side,lo,hi,σ,h] using hh
  have portEdge i : s(B.blue_orient (pos i), B.blue_orient (pos i+1)) = s(lo i,hi i) := by
    rw [(orient i).1, (orient i).2]
    cases h : σ i <;> simp [side,Sym2.eq_swap]
  have support : (switchedGraph σ M).Preconnected := by
    rw [show switchedGraph σ M = _ from switchedGraph_xor ..]
    exact switched_preconnected_of_det_one _ _ (matching_of_lift hM) det
  apply (connected_of_ordered_trade G B.blue_orient B.blue_orient.surjective pos mono lo hi σ M
    orient support ?_ ?_).preconnected
  · intro k hk
    apply Adj.reachable
    left
    constructor
    · apply B.blue_orient.toHom.map_rel'
      exact cycleGraph_adj'.mpr (Or.inr (by simp [Nat.mod_eq_of_lt (show 1 < m*n by omega)]))
    · intro hv
      obtain ⟨i,⟨e,he,hie⟩,hp⟩ := blue_vert_port hm hv
      have eq := edge_index_inj hL _ B.blue_orient.injective ((portEdge i).trans hp.symm)
      exact hk i eq e he hie
  · intro i j hij b
    have hadj : E.Adj (workingColEquiv n i) (workingColEquiv n j) :=
      ⟨fun e => (matching_of_lift hM).1 _ hij (col_inj n e), Finset.mem_image_of_mem _ hij⟩
    apply Adj.reachable
    right
    cases b
    · exact ⟨rfl, Or.inl (by simpa [hi,side,blueCut] using hadj)⟩
    · exact ⟨rfl, Or.inr ⟨by change 0+1 < m; omega, by simpa [lo,side,blueCut] using hadj⟩⟩

end SlabPorts
end Bermond
