-- Copyright (C) Dave Goel 2026--now.
-- SPDX-License-Identifier: Apache-2.0
module

public import Bermond.Proofs.Sec2SlabPartDefs

/-! # Exchanging edge families in a partition -/

@[expose] public section

namespace Bermond.SlabPart

open SimpleGraph

variable {V I : Type*}

structure EdgePartition (G : SimpleGraph V) (F : I → SimpleGraph V) : Prop where
  cover (p q : V) : G.Adj p q ↔ ∃ i, (F i).Adj p q
  unique {p q : V} {i j : I} : (F i).Adj p q → (F j).Adj p q → i = j

theorem EdgePartition.exchange {G : SimpleGraph V} {F : I → SimpleGraph V}
    (P : EdgePartition G F) (take give : I → SimpleGraph V)
    (sub : ∀ i, take i ≤ F i)
    (trade : ∀ p q, (∃ i, (take i).Adj p q) ↔ ∃ i, (give i).Adj p q)
    (uniq : ∀ {p q i j}, (give i).Adj p q → (give j).Adj p q → i = j) :
    EdgePartition G (fun i => (F i \ take i) ⊔ give i) := by
  have exclusive {p q i j} (h : (F i).Adj p q) (ht : ¬(take i).Adj p q)
      (hg : (give j).Adj p q) : False := by
    obtain ⟨k,hk⟩ := (trade p q).mpr ⟨j,hg⟩
    obtain rfl := P.unique h (sub k hk)
    exact ht hk
  constructor
  · intro p q
    constructor
    · intro h
      obtain ⟨i,hi⟩ := (P.cover p q).mp h
      by_cases ht : (take i).Adj p q
      · obtain ⟨j,hj⟩ := (trade p q).mp ⟨i,ht⟩
        exact ⟨j,Or.inr hj⟩
      · exact ⟨i,Or.inl ⟨hi,ht⟩⟩
    · rintro ⟨i,⟨hi,_⟩ | hi⟩
      · exact (P.cover p q).mpr ⟨i,hi⟩
      · obtain ⟨k,hk⟩ := (trade p q).mpr ⟨i,hi⟩
        exact (P.cover p q).mpr ⟨k,sub k hk⟩
  · rintro p q i j (⟨hi,hti⟩ | hi) (⟨hj,htj⟩ | hj)
    · exact P.unique hi hj
    · exact (exclusive hi hti hj).elim
    · exact (exclusive hj htj hi).elim
    · exact uniq hi hj

inductive Piece (s : ℕ) where
  | blue
  | red
  | ordinary (j : Fin s) (hj : j.val ≠ 0)

def Piece.graph {s : ℕ} (B R : SimpleGraph V) (C : Fin s → SimpleGraph V) :
    Piece s → SimpleGraph V
  | .blue => B
  | .red => R
  | .ordinary j _ => C j

/-- Blue has index zero, red has index one, and color `j ≠ 0` has index `j.succ`. -/
def pieceEquiv {s : ℕ} (hs : 0 < s) : Fin (s+1) ≃ Piece s where
  toFun := Fin.cases .blue (fun j => if h : j.val = 0 then .red else .ordinary j h)
  invFun
    | .blue => 0
    | .red => (⟨0,hs⟩ : Fin s).succ
    | .ordinary j _ => j.succ
  left_inv := by
    refine Fin.cases ?_ (fun j => ?_)
    · rfl
    · by_cases h : j.val = 0
      · obtain rfl : j = ⟨0,hs⟩ := Fin.ext h
        simp
      · simp [h]
  right_inv := by
    intro i
    cases i with
    | blue => rfl
    | red => simp
    | ordinary j hj => simp [hj]

def EdgePartition.decomp {s : ℕ} [Fintype V] {G : SimpleGraph V}
    {F : Piece s → SimpleGraph V} (P : EdgePartition G F) (hs : 0 < s)
    (ham : ∀ i, IsHamiltonCycleGraph (F i)) : HamiltonDecomp G (s+1) where
  cycles i := F (pieceEquiv hs i)
  isCycle i := ham _
  pairwiseDisjoint := by
    intro i j hij
    apply SimpleGraph.disjoint_left.mpr
    intro p q hi hj
    exact hij ((pieceEquiv hs).injective (P.unique hi hj))
  iSup_eq := by
    ext p q
    rw [SimpleGraph.iSup_adj, P.cover]
    exact ((pieceEquiv hs).surjective.exists (p := fun i => (F i).Adj p q)).symm

end Bermond.SlabPart
