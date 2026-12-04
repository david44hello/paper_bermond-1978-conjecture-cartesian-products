-- Copyright (C) Dave Goel 2026--now.
-- SPDX-License-Identifier: Apache-2.0
module

public import Bermond.Defs.SignedSwitch

/-! # Ordinary-color strips and two-row gap tiles -/

@[expose] public section

namespace Bermond
namespace SlabColors

open SimpleGraph

variable {V : Type*} {C S O : SimpleGraph V}

/-- Every component of the cycle after cutting at `S` meets an endpoint of `O`. -/
def GapCover (C S O : SimpleGraph V) : Prop :=
  ∀ P : V → Prop, (∀ x ∈ O.support, P x) →
    (∀ x y, C.Adj x y → ¬ S.Adj x y → P x → P y) → ∀ x, P x

/-- The local hypotheses for adding a pair of rows. The two cover conditions say
that neither kind of cut occurs twice consecutively around the color. -/
structure Tile (C S O : SimpleGraph V) : Prop where
  selected : S ≤ C
  separate : ∀ ⦃x y⦄, S.Adj x y → ¬ O.Adj x y
  forward : GapCover C S O
  backward : GapCover C O S

/-- Labels constant on the surviving edges of the two new rows have exactly
the boundary identifications of the deleted edges. The second conclusion rules
out a component wholly inside the new rows. -/
theorem Tile.glue {T : Type*} (h : Tile C S O) (a b c : V → T)
    (mid : ∀ x y, C.Adj x y → ¬ S.Adj x y → ¬ O.Adj x y → b x = b y)
    (top : ∀ x y, C.Adj x y → ¬ O.Adj x y → c x = c y)
    (upS : ∀ x ∈ S.support, a x = b x)
    (upO : ∀ x ∈ O.support, b x = c x) :
    (∀ x y, S.Adj x y → a x = a y) ∧
    (∀ t, (∀ x, a x = t) → ∀ x, b x = t ∧ c x = t) := by
  have bc : ∀ x, b x = c x := by
    apply h.forward _ upO
    intro x y hc hs hx
    by_cases ho : O.Adj x y
    · exact upO y ⟨x, ho.symm⟩
    · exact (mid x y hc hs ho).symm.trans (hx.trans (top x y hc ho))
  constructor
  · intro x y hs
    calc
      a x = b x := upS x ⟨y, hs⟩
      _ = c x := bc x
      _ = c y := top x y (h.selected hs) (h.separate hs)
      _ = b y := (bc y).symm
      _ = a y := (upS y ⟨x, hs.symm⟩).symm
  · intro t ha
    have ct : ∀ x, c x = t := by
      apply h.backward
      · intro x hx
        exact (bc x).symm.trans ((upS x hx).symm.trans (ha x))
      · intro x y hc ho hx
        exact (top x y hc ho).symm.trans hx
    exact fun x => ⟨(bc x).trans (ct x), ct x⟩

/-- `cut j` is the matching on the interface with upper row `j`. Cut zero
is empty. The rightmost row has no outgoing cut. -/
def Horizontal (m : ℕ) (C : SimpleGraph V) (cut : ℕ → SimpleGraph V)
    (i : ℕ) (x y : V) : Prop :=
  C.Adj x y ∧ ¬ (cut i).Adj x y ∧ (i + 1 < m → ¬ (cut (i+1)).Adj x y)

/-- The switched ordinary color, on the actual product vertex type. -/
def stripGraph (m : ℕ) (C : SimpleGraph V) (cut : ℕ → SimpleGraph V) :
    SimpleGraph (Fin m × V) where
  Adj p q :=
    (p.1 = q.1 ∧ Horizontal m C cut p.1 p.2 q.2) ∨
    (p.2 = q.2 ∧
      ((p.1.val + 1 = q.1.val ∧ p.2 ∈ (cut q.1).support) ∨
       (q.1.val + 1 = p.1.val ∧ p.2 ∈ (cut p.1).support)))
  symm := ⟨by
    rintro ⟨i,x⟩ ⟨j,y⟩ (⟨rfl,hc,hl,hr⟩ | ⟨rfl, h | h⟩)
    · exact Or.inl ⟨rfl,hc.symm,fun h => hl h.symm,fun hk h => hr hk h.symm⟩
    · exact Or.inr ⟨rfl, Or.inr h⟩
    · exact Or.inr ⟨rfl, Or.inl h⟩⟩
  loopless := ⟨by
    rintro ⟨i,x⟩ (⟨_,hc,_,_⟩ | ⟨_,⟨hh,_⟩ | ⟨hh,_⟩⟩)
    · exact hc.ne rfl
    all_goals exact Nat.succ_ne_self _ hh⟩

/-- A complete induction from a single row, adjoining one two-row tile at a time. -/
theorem strip_labels {T : Type*} (r : ℕ) (cut : ℕ → SimpleGraph V)
    (empty : cut 0 = ⊥) (tiles : ∀ k < r, Tile C (cut (2*k+1)) (cut (2*k+2)))
    (connected : C.Preconnected) (root : V) (f : ℕ → V → T)
    (hor : ∀ i < 2*r+1, ∀ x y, Horizontal (2*r+1) C cut i x y → f i x = f i y)
    (vert : ∀ i, i+1 < 2*r+1 → ∀ x ∈ (cut (i+1)).support, f i x = f (i+1) x) :
    ∀ i < 2*r+1, ∀ x, f i x = f 0 root := by
  induction r with
  | zero =>
    intro i hi x
    have : i = 0 := by omega
    subst i
    obtain ⟨p⟩ := connected x root
    have aux {u v} (w : C.Walk u v) : f 0 u = f 0 v := by
      induction w with
      | nil => rfl
      | cons h _ ih =>
        exact (hor 0 (by decide) _ _ ⟨h, by simp [empty], by omega⟩).trans ih
    exact aux p
  | succ r ih =>
    let j := 2*r
    obtain ⟨replace, cover⟩ := (tiles r (by omega)).glue (f j) (f (j+1)) (f (j+2))
      (fun x y hc hs ho => hor (j+1) (by dsimp [j]; omega) x y ⟨hc,hs,fun _ => ho⟩)
      (fun x y hc ho => hor (j+2) (by dsimp [j]; omega) x y ⟨hc,ho,by dsimp [j]; omega⟩)
      (vert j (by dsimp [j]; omega)) (vert (j+1) (by dsimp [j]; omega))
    have old := ih (fun k hk => tiles k (by omega)) (by
      intro i hi x y h
      by_cases he : i = j
      · subst i
        by_cases hs : (cut (j+1)).Adj x y
        · exact replace x y hs
        · exact hor j (by dsimp [j]; omega) x y ⟨h.1,h.2.1,fun _ => hs⟩
      · exact hor i (by omega) x y ⟨h.1,h.2.1,fun _ => h.2.2 (by dsimp [j] at he; omega)⟩)
      (fun i hi => vert i (by omega))
    intro i hi x
    by_cases hl : i < 2*r+1
    · exact old i hl x
    · have hx := cover _ (old j (by dsimp [j]; omega)) x
      rcases (show i = j+1 ∨ i = j+2 by dsimp [j]; omega) with rfl | rfl
      · exact hx.1
      · exact hx.2

theorem strip_preconnected (r : ℕ) (cut : ℕ → SimpleGraph V)
    (empty : cut 0 = ⊥) (tiles : ∀ k < r, Tile C (cut (2*k+1)) (cut (2*k+2)))
    (connected : C.Preconnected) : (stripGraph (2*r+1) C cut).Preconnected := by
  let G := stripGraph (2*r+1) C cut
  let row (i : ℕ) : Fin (2*r+1) := if h : i < 2*r+1 then ⟨i,h⟩ else 0
  have row_lt {i : ℕ} (h : i < 2*r+1) : (row i).val = i := by simp only [row,dite_eq_left h]
  intro p q
  let f := fun i x => G.connectedComponentMk (row i,x)
  have all_eq := strip_labels r cut empty tiles connected p.2 f (by
    intro i hi x y h
    apply ConnectedComponent.connectedComponentMk_eq_of_adj
    exact Or.inl ⟨rfl, by simpa only [row_lt hi] using h⟩) (by
    intro i hi x hx
    apply ConnectedComponent.connectedComponentMk_eq_of_adj
    exact Or.inr ⟨rfl, Or.inl ⟨by rw [row_lt (by omega),row_lt hi],
      by simpa only [row_lt hi] using hx⟩⟩)
  have h := (all_eq _ p.1.isLt p.2).trans (all_eq _ q.1.isLt q.2).symm
  have rp : row p.1.val = p.1 := Fin.ext (row_lt p.1.isLt)
  have rq : row q.1.val = q.1 := Fin.ext (row_lt q.1.isLt)
  change G.Reachable p q
  apply ConnectedComponent.exact
  simpa only [f,rp,rq,Prod.eta] using h

end SlabColors
end Bermond

