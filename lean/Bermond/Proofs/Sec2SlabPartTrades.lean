-- Copyright (C) Dave Goel 2026--now.
-- SPDX-License-Identifier: Apache-2.0
module

public import Bermond.Proofs.Sec2SlabPartBase

/-! # The two directions of a switch and uniqueness of the receiving color -/

@[expose] public section

namespace Bermond.SlabPart

open SimpleGraph

variable {V : Type*} {m n s : ℕ}

private theorem horiz_forward {I : Type*} {S : ℕ → SimpleGraph V} {T : I → ℕ → SimpleGraph V}
    (h : ∀ i < m, ∀ x y, (S i).Adj x y → ∃ k, (T k i).Adj x y) {p q : Fin m × V}
    (hp : (horiz m S).Adj p q) : ∃ k, (horiz m (T k)).Adj p q := by
  rcases hp with ⟨hl,hp | ⟨ht,hp⟩⟩
  · obtain ⟨k,hk⟩ := h _ p.1.isLt _ _ hp
    exact ⟨k,hl,Or.inl hk⟩
  · obtain ⟨k,hk⟩ := h _ ht _ _ hp
    exact ⟨k,hl,Or.inr ⟨ht,hk⟩⟩

private theorem vert_forward {I : Type*} {S : ℕ → SimpleGraph V} {T : I → ℕ → SimpleGraph V}
    (h : ∀ i < m, ∀ x y, (S i).Adj x y → ∃ k, (T k i).Adj x y) {p q : Fin m × V}
    (hp : (vert m S).Adj p q) : ∃ k, (vert m (T k)).Adj p q := by
  rcases hp with ⟨hl,⟨hu,y,hy⟩ | ⟨hd,y,hy⟩⟩
  · obtain ⟨k,hk⟩ := h _ q.1.isLt _ _ hy
    exact ⟨k,hl,Or.inl ⟨hu,y,hk⟩⟩
  · obtain ⟨k,hk⟩ := h _ p.1.isLt _ _ hy
    exact ⟨k,hl,Or.inr ⟨hd,y,hk⟩⟩

private def twoCuts (E O A : SimpleGraph V) : Bool → ℕ → SimpleGraph V
  | true => blueCut E
  | false => redCut O A

/-- Each axis transports the same set of cuts, whether indexed by carrier or ordinary color. -/
private theorem axis_trade {C : Fin s → SimpleGraph (Fin n)} {E O A : SimpleGraph (Fin n)}
    (F : CutFacts m C E O A) (p q : Fin m × Fin n)
    (L : (ℕ → SimpleGraph (Fin n)) → SimpleGraph (Fin m × Fin n))
    (forward : ∀ {I : Type} {S : ℕ → SimpleGraph (Fin n)} {T : I → ℕ → SimpleGraph (Fin n)},
      (∀ i < m, ∀ x y, (S i).Adj x y → ∃ k, (T k i).Adj x y) →
      (L S).Adj p q → ∃ k, (L (T k)).Adj p q) :
    ( (L (blueCut E)).Adj p q ∨ (L (redCut O A)).Adj p q ) ↔
      ∃ j : Fin s, j.val ≠ 0 ∧ (L (colorCut (C j) E O A)).Adj p q := by
  constructor
  · intro h
    obtain ⟨b,hb⟩ : ∃ b, (L (twoCuts E O A b)).Adj p q := by
      rcases h with h | h
      · exact ⟨true,h⟩
      · exact ⟨false,h⟩
    obtain ⟨j,hj⟩ := forward (T := fun j : {j : Fin s // j.val ≠ 0} =>
        colorCut (C j.val) E O A) (fun i hi x y h => by
      have hc : (cutGraph E O A i).Adj x y := by
        cases b
        · exact Or.inr h
        · exact Or.inl h
      obtain ⟨j,hn,hj⟩ := F.colored hi hc
      exact ⟨⟨j,hn⟩,hc,hj⟩) hb
    exact ⟨j.val,j.property,hj⟩
  · rintro ⟨j,_,hj⟩
    obtain ⟨b,hb⟩ := forward (T := twoCuts E O A) (S := colorCut (C j) E O A)
      (fun i _ x y h => by
        rcases h.1 with h | h
        · exact ⟨true,h⟩
        · exact ⟨false,h⟩) hj
    cases b
    · exact Or.inr hb
    · exact Or.inl hb

theorem trade_coverage {C : Fin s → SimpleGraph (Fin n)} {E O A : SimpleGraph (Fin n)}
    (F : CutFacts m C E O A) (p q : Fin m × Fin n) :
    (∃ i, (Piece.graph (vert m (blueCut E)) (vert m (redCut O A))
      (fun j => horiz m (colorCut (C j) E O A)) i).Adj p q) ↔
    ∃ i, (Piece.graph (horiz m (blueCut E)) (horiz m (redCut O A))
      (fun j => vert m (colorCut (C j) E O A)) i).Adj p q := by
  have v := axis_trade F p q (vert m) (fun h => vert_forward h)
  have h := axis_trade F p q (horiz m) (fun h => horiz_forward h)
  constructor
  · rintro ⟨k,hk⟩
    cases k with
    | blue =>
      obtain ⟨j,hn,hj⟩ := v.mp (.inl hk)
      exact ⟨.ordinary j hn,hj⟩
    | red =>
      obtain ⟨j,hn,hj⟩ := v.mp (.inr hk)
      exact ⟨.ordinary j hn,hj⟩
    | ordinary j hn =>
      rcases h.mpr ⟨j,hn,hk⟩ with hb | hr
      · exact ⟨.blue,hb⟩
      · exact ⟨.red,hr⟩
  · rintro ⟨k,hk⟩
    cases k with
    | blue =>
      obtain ⟨j,hn,hj⟩ := h.mp (.inl hk)
      exact ⟨.ordinary j hn,hj⟩
    | red =>
      obtain ⟨j,hn,hj⟩ := h.mp (.inr hk)
      exact ⟨.ordinary j hn,hj⟩
    | ordinary j hn =>
      rcases v.mpr ⟨j,hn,hk⟩ with hb | hr
      · exact ⟨.blue,hb⟩
      · exact ⟨.red,hr⟩

private theorem axes_apart {S T : ℕ → SimpleGraph V} {p q : Fin m × V}
    (h : (horiz m S).Adj p q) (v : (vert m T).Adj p q) : False := by
  have eq := congrArg Fin.val h.1
  rcases v.2 with ⟨hh,_⟩ | ⟨hh,_⟩ <;> omega

private theorem added_carriers_apart {C : Fin s → SimpleGraph (Fin n)} {E O A : SimpleGraph (Fin n)}
    (F : CutFacts m C E O A) {p q : Fin m × Fin n}
    (hb : (horiz m (blueCut E)).Adj p q) (hr : (horiz m (redCut O A)).Adj p q) : False := by
  have same {i : ℕ} (b : (blueCut E i).Adj p.2 q.2) (r : (redCut O A i).Adj p.2 q.2) :
      False := by
    by_cases h : i = 1
    · simp [redCut,h] at r
    · simp [blueCut,h] at b
  rcases hb.2 with b | ⟨hi,b⟩ <;> rcases hr.2 with r | ⟨hj,r⟩
  · exact same b r
  · exact F.separate hj (.inl b) (.inr r)
  · exact F.separate hi (.inr r) (.inl b)
  · exact same b r

theorem receiver_unique {H : SimpleGraph (Fin n)} (D : HamiltonDecomp H s)
    {E O A : SimpleGraph (Fin n)} (F : CutFacts m D.cycles E O A)
    {p q : Fin m × Fin n} {i j : Piece s}
    (hi : (Piece.graph (horiz m (blueCut E)) (horiz m (redCut O A))
      (fun k => vert m (colorCut (D.cycles k) E O A)) i).Adj p q)
    (hj : (Piece.graph (horiz m (blueCut E)) (horiz m (redCut O A))
      (fun k => vert m (colorCut (D.cycles k) E O A)) j).Adj p q) : i = j := by
  cases i <;> cases j
  all_goals try first
    | rfl
    | exact (added_carriers_apart F hi hj).elim
    | exact (added_carriers_apart F hj hi).elim
    | exact (axes_apart hi hj).elim
    | exact (axes_apart hj hi).elim
  rename_i a ha b hb
  have atCut {i : ℕ} (ht : i < m)
      (xa : p.2 ∈ (colorCut (D.cycles a) E O A i).support)
      (xb : p.2 ∈ (colorCut (D.cycles b) E O A i).support) : a = b := by
    obtain ⟨y,hy⟩ := xa
    obtain ⟨z,hz⟩ := xb
    obtain rfl := F.thin ht hy.1 hz.1
    exact cycle_owner D hy.2 hz.2
  rcases hi.2 with ⟨hu,xa⟩ | ⟨hd,xa⟩ <;> rcases hj.2 with ⟨hu',xb⟩ | ⟨hd',xb⟩
  · exact congrArg (fun j : {j : Fin s // j.val ≠ 0} => Piece.ordinary j.val j.property)
      (Subtype.ext (atCut q.1.isLt xa xb) : (⟨a,ha⟩ : {j : Fin s // j.val ≠ 0}) = ⟨b,hb⟩)
  · omega
  · omega
  · obtain rfl := atCut p.1.isLt xa xb
    rfl

end Bermond.SlabPart
