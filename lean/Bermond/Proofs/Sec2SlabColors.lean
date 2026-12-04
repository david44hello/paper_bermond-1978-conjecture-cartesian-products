-- Copyright (C) Dave Goel 2026--now.
-- SPDX-License-Identifier: Apache-2.0
module

public import Bermond.Proofs.Sec2SlabColorsGaps
public import Bermond.Proofs.Sec2SlabPartDefs

/-! # Individual ordinary Hamilton cycles for the decoupled slab lift -/

@[expose] public section

namespace Bermond
namespace SlabColors

open SimpleGraph SlabPart

private theorem cut_zero {V : Type*} (C E O A : SimpleGraph V) :
    colorCut C E O A 0 = ⊥ := by simp [colorCut,cutGraph,redCut,blueCut]

private theorem cut_one {V : Type*} (C E O A : SimpleGraph V) :
    colorCut C E O A 1 = E ⊓ C := by simp [colorCut,cutGraph,redCut,blueCut]

private theorem cut_even {V : Type*} (C E O A : SimpleGraph V) {i : ℕ}
    (hi : 2 ≤ i) (he : i%2 = 0) : colorCut C E O A i = O ⊓ C := by
  simp [colorCut,cutGraph,redCut,blueCut,show i ≠ 1 by omega,not_lt.mpr hi,he]

private theorem cut_odd {V : Type*} (C E O A : SimpleGraph V) {i : ℕ}
    (hi : 2 ≤ i) (he : i%2 ≠ 0) : colorCut C E O A i = A ⊓ C := by
  simp [colorCut,cutGraph,redCut,blueCut,show i ≠ 1 by omega,not_lt.mpr hi,he]

/-- Graph-parametric form. The first and subsequent tile certificates may use
different coordinates on the ordinary cycle. -/
theorem ordinary_hamilton_of_tiles {V : Type*} [Fintype V] {m : ℕ}
    (hm : 3 ≤ m) (odd : Odd m) (C E O A : SimpleGraph V) (hc : IsHamiltonCycleGraph C)
    (thinE : Thin E) (thinO : Thin O) (thinA : 5 ≤ m → Thin A)
    (first : Tile C (E ⊓ C) (O ⊓ C)) (later : 5 ≤ m → Tile C (A ⊓ C) (O ⊓ C)) :
    IsHamiltonCycleGraph (ordinaryGraph m C E O A) := by
  obtain ⟨r,rfl⟩ := odd
  let cut := colorCut C E O A
  have zero : cut 0 = ⊥ := cut_zero ..
  have one : cut 1 = E ⊓ C := cut_one ..
  have evenCut {i} (hi : 2 ≤ i) (he : i%2 = 0) : cut i = O ⊓ C := cut_even C E O A hi he
  have oddCut {i} (hi : 2 ≤ i) (he : i%2 ≠ 0) : cut i = A ⊓ C := cut_odd C E O A hi he
  have tiles : ∀ k < r, Tile C (cut (2*k+1)) (cut (2*k+2)) := by
    intro k hk
    rw [evenCut (i := 2*k+2) (by omega) (by omega)]
    cases k with
    | zero => exact one.symm ▸ first
    | succ k =>
      rw [oddCut (by omega) (by omega)]
      exact later (by omega)
  have thin : ∀ j < 2*r+1, Thin (cut j) := by
    intro j hj
    rcases (show j = 0 ∨ j = 1 ∨ 2 ≤ j by omega) with rfl | rfl | h
    · rw [zero]
      exact fun {_ _ _} ha => False.elim ha
    · rw [one]
      exact fun {_ _ _} ha hb => thinE ha.1 hb.1
    by_cases he : j%2 = 0
    · rw [evenCut h he]
      exact fun {_ _ _} ha hb => thinO ha.1 hb.1
    · rw [oddCut h he]
      exact fun {_ _ _} ha hb => thinA (by omega) ha.1 hb.1
  have sep : ∀ i, i+1 < 2*r+1 → ∀ ⦃x y⦄, (cut i).Adj x y → ¬ (cut (i+1)).Adj x y := by
    intro i hi x y
    rcases (show i = 0 ∨ i = 1 ∨ 2 ≤ i by omega) with rfl | rfl | h
    · rw [zero]
      exact fun ha => False.elim ha
    · rw [one,evenCut (i := 2) (by decide) (by decide)]
      exact fun h => first.separate h
    by_cases he : i%2 = 0
    · rw [evenCut h he,oddCut (by omega) (by omega)]
      exact fun ho ha => (later (by omega)).separate ha ho
    · rw [oddCut h he,evenCut (by omega) (by omega)]
      exact fun ha => (later (by omega)).separate ha
  apply hamilton_of_preconnected_degree
  · rw [Fintype.card_prod,Fintype.card_fin]
    exact hc.1.trans (Nat.le_mul_of_pos_left _ (by omega))
  · exact strip_preconnected r cut zero tiles (cycle_preconnected hc)
  · rintro ⟨i,x⟩
    exact (strip_neighbor_count C cut zero (fun _ _ => inf_le_right) thin sep i x).trans
      (cycle_neighbor_count hc x)

private theorem restricted_eq {V : Type*} [DecidableEq V] {C : SimpleGraph V}
    {S M : Finset (Sym2 V)} (hs : ∀ e, e ∈ S ↔ e ∈ M ∧ e ∈ C.edgeSet) :
    graphOfEdges S = graphOfEdges M ⊓ C := by
  ext x y
  change (x ≠ y ∧ s(x,y) ∈ S) ↔ (x ≠ y ∧ s(x,y) ∈ M) ∧ C.Adj x y
  rw [hs]
  tauto

private theorem support_of_single {V : Type*} [DecidableEq V] {C : SimpleGraph V}
    {S : Finset (Sym2 V)} (hs : S.card = 1) (hsub : ∀ e ∈ S, e ∈ C.edgeSet) :
    (graphOfEdges S).support.Nonempty := by
  obtain ⟨⟨x,y⟩,rfl⟩ := Finset.card_eq_one.mp hs
  have h : C.Adj x y := hsub s(x,y) (Finset.mem_singleton_self _)
  exact ⟨x,y,h.ne,by simp⟩

/-- The two alternatives in the frozen ordinary-color data. -/
def LocalAlternation {n : ℕ} [NeZero n] (C : SimpleGraph (Fin n))
    (M N : Finset (Sym2 (Fin n))) : Prop :=
  ∃ S T : Finset (Sym2 (Fin n)),
    (∀ e, e ∈ S ↔ e ∈ M ∧ e ∈ C.edgeSet) ∧
    (∀ e, e ∈ T ↔ e ∈ N ∧ e ∈ C.edgeSet) ∧ CyclicallyAlternatesOnCycle C S T

private theorem rainbow_tile {n s : ℕ} [NeZero n] {family : Fin s → SimpleGraph (Fin n)}
    {colors : Finset (Fin s)} {k : Fin s → ℕ} {W : Finset (Fin n)} {j : Fin s}
    {M N : Finset (Sym2 (Fin n))} (hc : IsHamiltonCycleGraph (family j))
    (hj : j ∈ colors) (hk : k j = 1 ∨ k j = 2)
    (hm : IsRainbowMatching family colors k W M) (hn : IsRainbowMatching family colors k W N)
    (hd : Disjoint M N) (halt : k j = 2 → LocalAlternation (family j) M N) :
    Tile (family j) (graphOfEdges M ⊓ family j) (graphOfEdges N ⊓ family j) := by
  refine ⟨inf_le_right,fun {_ _} ha hb => Finset.disjoint_left.mp hd ha.1.2 hb.1.2,?_,?_⟩ <;>
    rcases hk with h1 | h2
  · obtain ⟨S,hs,hcard⟩ := hm.2.2.2 j hj
    obtain ⟨T,ht,htcard⟩ := hn.2.2.2 j hj
    rw [← restricted_eq hs,← restricted_eq ht]
    exact gapCover_singleton hc (hcard.trans h1) (fun e h => ((hs e).mp h).2)
      (support_of_single (htcard.trans h1) (fun e h => ((ht e).mp h).2))
  · obtain ⟨S,T,hs,ht,h⟩ := halt h2
    rw [← restricted_eq hs,← restricted_eq ht]
    exact gapCover_alternates (by simpa using hc.1) h
  · obtain ⟨S,hs,hcard⟩ := hm.2.2.2 j hj
    obtain ⟨T,ht,htcard⟩ := hn.2.2.2 j hj
    rw [← restricted_eq hs,← restricted_eq ht]
    exact gapCover_singleton hc (htcard.trans h1) (fun e h => ((ht e).mp h).2)
      (support_of_single (hcard.trans h1) (fun e h => ((hs e).mp h).2))
  · obtain ⟨S,T,hs,ht,h⟩ := halt h2
    rw [← restricted_eq hs,← restricted_eq ht]
    exact gapCover_alternates (by simpa using hc.1) (alternates_swap h)

/-- One ordinary color of Theorem 2.3, for the partition worker's graph and
the frozen rainbow matchings. Only the odd/even and odd/auxiliary pairs are
constrained. For three rows the auxiliary matching is unrestricted. -/
theorem ordinary_hamilton {m n s : ℕ} [NeZero n] {H : SimpleGraph (Fin n)}
    (D : HamiltonDecomp H s) (j : Fin s) {k : Fin s → ℕ} {colors : Finset (Fin s)}
    (hm : 3 ≤ m) (odd : Odd m) (hj : j ∈ colors) (hk : k j = 1 ∨ k j = 2)
    (E O A : Finset (Sym2 (Fin (n-4))))
    (ev : IsRainbowMatching D.cycles colors k (workingCols n) (liftWorkingMatching E))
    (od : IsRainbowMatching D.cycles colors k (workingCols n) (liftWorkingMatching O))
    (sep : Disjoint E O)
    (alt : k j = 2 → LocalAlternation (D.cycles j) (liftWorkingMatching E) (liftWorkingMatching O))
    (aux : 5 ≤ m →
      IsRainbowMatching D.cycles colors k (workingCols n) (liftWorkingMatching A) ∧
      IsEvenPathForest (liftWorkingMatching A) (liftWorkingMatching O) ∧
      (k j = 2 → LocalAlternation (D.cycles j) (liftWorkingMatching A) (liftWorkingMatching O))) :
    IsHamiltonCycleGraph (ordinaryGraph m (D.cycles j) (graphOfEdges (liftWorkingMatching E))
      (graphOfEdges (liftWorkingMatching O)) (graphOfEdges (liftWorkingMatching A))) := by
  have inj : Function.Injective (workingColEquiv n) := by
    intro i j h
    apply Fin.ext
    have eq := congrArg Fin.val h
    dsimp [workingColEquiv] at eq
    omega
  have disj : Disjoint (liftWorkingMatching E) (liftWorkingMatching O) :=
    (Finset.disjoint_image (Sym2.map.injective inj)).mpr sep
  exact ordinary_hamilton_of_tiles hm odd _ _ _ _ (D.isCycle j)
    (graphOfEdges_thin ev.1) (graphOfEdges_thin od.1)
    (fun h => graphOfEdges_thin (aux h).1.1)
    (rainbow_tile (D.isCycle j) hj hk ev od disj alt)
    (fun h => rainbow_tile (D.isCycle j) hj hk (aux h).1 od (aux h).2.1.1 (aux h).2.2)

/-- All ordinary colors at once, with the quota and alternation hypotheses in
the indexing used by Theorem 2.3. -/
theorem ordinary_hamilton_of_slabData {m n s : ℕ} [NeZero n] {H : SimpleGraph (Fin n)}
    (D : HamiltonDecomp H s) {k : Fin s → ℕ} {colors : Finset (Fin s)}
    (hm : 3 ≤ m) (odd : Odd m) (hs : 2 ≤ s)
    (hcolors : colors = Finset.univ.erase ⟨0,by omega⟩)
    (hk1 : k ⟨1,by omega⟩ = 1 ∨ k ⟨1,by omega⟩ = 2)
    (hrest : ∀ j : Fin s, 2 ≤ j.val → k j = 1)
    (E O A : Finset (Sym2 (Fin (n-4))))
    (ev : IsRainbowMatching D.cycles colors k (workingCols n) (liftWorkingMatching E))
    (od : IsRainbowMatching D.cycles colors k (workingCols n) (liftWorkingMatching O))
    (sep : Disjoint E O)
    (alt : k ⟨1,by omega⟩ = 2 →
      LocalAlternation (D.cycles ⟨1,by omega⟩) (liftWorkingMatching E) (liftWorkingMatching O))
    (aux : 5 ≤ m →
      IsRainbowMatching D.cycles colors k (workingCols n) (liftWorkingMatching A) ∧
      IsEvenPathForest (liftWorkingMatching A) (liftWorkingMatching O) ∧
      (k ⟨1,by omega⟩ = 2 → LocalAlternation (D.cycles ⟨1,by omega⟩)
        (liftWorkingMatching A) (liftWorkingMatching O))) :
    ∀ j ∈ colors,
      IsHamiltonCycleGraph (ordinaryGraph m (D.cycles j) (graphOfEdges (liftWorkingMatching E))
        (graphOfEdges (liftWorkingMatching O)) (graphOfEdges (liftWorkingMatching A))) := by
  intro j hj
  by_cases he : j = ⟨1,by omega⟩
  · subst j
    exact ordinary_hamilton D _ hm odd hj hk1 E O A ev od sep alt aux
  · have h0 : j ≠ ⟨0,by omega⟩ := (Finset.mem_erase.mp (hcolors ▸ hj)).1
    have h1 : k j = 1 := hrest j (by
      have hv0 : j.val ≠ 0 := fun h => h0 (Fin.ext h)
      have hv1 : j.val ≠ 1 := fun h => he (Fin.ext h)
      omega)
    exact ordinary_hamilton D j hm odd hj (Or.inl h1) E O A ev od sep
      (fun h2 => by omega) (fun h => ⟨(aux h).1,(aux h).2.1,fun h2 => by omega⟩)

end SlabColors
end Bermond

