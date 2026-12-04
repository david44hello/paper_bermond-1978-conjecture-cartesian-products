-- Copyright (C) Dave Goel 2026--now.
-- SPDX-License-Identifier: Apache-2.0
module

public import Bermond.Proofs.Sec3GreedyQuads
public import Bermond.Proofs.Sec3GreedyStatic
public import Bermond.Proofs.Sec3NeighborStatic
public import Bermond.Proofs.Sec3ActiveDrift
public import Bermond.Proofs.Sec3GreedyTailCutoff

@[expose] public section

namespace Bermond.Greedy

open SimpleGraph

variable {n s C_forb : ℕ} [NeZero n] {c₁ f_min κ : ℝ}
variable (st : Stage1Setup n s c₁ f_min κ C_forb)

open Classical in
noncomputable def edgeStatic (j : Fin s) : Static n where
  Index := Sym2 (Fin n)
  tests := (st.decomp.cycles j).edgeFinset
  sites := Sym2.toFinset
  k := 2
  arity := .inr (.inl rfl)
  size e he := Sym2.card_toFinset_of_not_isDiag e
    (fun hd => (st.decomp.cycles j).not_isDiag_of_mem_edgeSet ((st.decomp.cycles j).mem_edgeFinset.mp he) hd)
  sparse v := by
    simp only [Sym2.mem_toFinset, ← SimpleGraph.incidenceFinset_eq_filter,SimpleGraph.card_incidenceFinset_eq_degree,
      degree_two _ (st.decomp.isCycle j)]
    decide
  total := by rw [card_edges _ (st.decomp.isCycle j)]; omega

theorem edge_dev (M : State n) (j : Fin s) :
    (edgeStatic st j).dev st M = (inducedEdgeCount (st.decomp.cycles j) (free st M) : ℝ) - n*(density st M)^2 := by
  classical
  let C := st.decomp.cycles j
  have eq : live C.edgeFinset Sym2.toFinset (free st M) = pool C (free st M) := by
    ext e
    simp only [live,Finset.mem_filter,SimpleGraph.mem_edgeFinset,mem_pool]
    exact and_congr_right fun _ => ⟨fun h v hv => h (Sym2.mem_toFinset.mpr hv),
      fun h v hv => h v (Sym2.mem_toFinset.mp hv)⟩
  change ((live C.edgeFinset Sym2.toFinset (free st M)).card:ℝ) - (C.edgeFinset.card:ℝ)*(density st M)^2 = _
  rw [eq,pool_card,card_edges C (st.decomp.isCycle j)]

noncomputable def rowTests (I : Finset (Fin s)) (z : Fin n) :=
  I.biUnion (fun j => neighbors (st.decomp.cycles j) z Finset.univ)

theorem live_row (I : Finset (Fin s)) (z : Fin n) (F : Finset (Fin n)) :
    live (rowTests st I z) (fun x => {x}) F =
      I.biUnion (fun j => neighbors (st.decomp.cycles j) z F) := by
  classical
  ext x
  simp only [rowTests,live,Finset.mem_filter,Finset.mem_biUnion,neighbors,Finset.mem_univ,
    true_and,Finset.singleton_subset_iff]
  grind

theorem row_card (I : Finset (Fin s)) (z : Fin n) : (rowTests st I z).card = 2*I.card := by
  rw [rowTests,neighborhood_sum]
  classical
  simp [colorUnionDeg,degInto_univ st.decomp, Nat.mul_comm]

noncomputable def staticRow (I : Finset (Fin s)) (z : Fin n) : Static n where
  Index := Fin n
  tests := rowTests st I z
  sites x := {x}
  k := 1
  arity := .inl rfl
  size := by simp
  sparse v := by
    have sub : ((rowTests st I z).filter fun x => v ∈ ({x} : Finset (Fin n))) ⊆ {v} := by
      intro x hx
      simpa [eq_comm] using (Finset.mem_filter.mp hx).2
    have := Finset.card_le_card sub
    simp only [Finset.card_singleton] at this
    omega
  total := by have := Finset.card_le_univ (rowTests st I z); simp only [Fintype.card_fin] at this; omega

theorem row_dev (M : State n) (I : Finset (Fin s)) (z : Fin n) :
    (staticRow st I z).dev st M = (colorUnionDeg st.decomp.cycles I z (free st M):ℝ) -
      2*I.card*density st M := by
  simp only [Static.dev,staticRow,live_row,neighborhood_sum,row_card,Nat.cast_mul,Nat.cast_ofNat,pow_one]

noncomputable def quadStatic (hn : 8 ≤ n) (j : Fin s) : Static n where
  Index := QuadIndex n
  tests := quadTests st j
  sites := quadSites st
  k := 4
  arity := .inr (.inr rfl)
  size _ := quad_arity st hn
  sparse := quad_multiplicity st j
  total := (quad_count_upper st j).trans (by omega)

theorem quads_eq_tail (j : Fin s) : quadTests st j = Tail.tests st j := by
  classical
  ext p
  simp only [quad_mem,Tail.tests,Finset.mem_filter,Finset.mem_univ,true_and,Stability.TestGood]
  have sub : quadSites st p ⊆ workingCols n ↔ p.2 ∈ workingCols n := by
    constructor
    · intro h
      exact h (by simp [quadSites,quadrupleTest])
    · intro h x hx
      have inside (i : Fin (n-4)) : col st i ∈ workingCols n :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _,(st.C_init i).property⟩
      simp only [quadSites,quadrupleTest,Finset.mem_insert,Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · apply inside
      · apply inside
      · apply inside
      · exact h
  change (_ ∧ _ ∧ _ ∧ _ ∧ _) ↔ (_ ∧ _ ∧ _ ∧ _ ∧ quadSites st p ⊆ workingCols n)
  rw [sub]
  tauto

theorem quad_dev (hn : 8 ≤ n) (j : Fin s) (M : State n) :
    (quadStatic st hn j).dev st M =
      ((live (Tail.tests st j) (Stability.footprint st) (free st M)).card : ℝ) -
        (Tail.tests st j).card*(Stability.fraction st M)^4 := by
  simp only [Static.dev,quadStatic,quads_eq_tail]
  rfl

noncomputable def activeDev (M : State n) (z : Fin n) : ℝ :=
  (activeDegree st M z : ℝ) - activeTarget st M

theorem active_dev_expr (M : State n) (z : Fin n) :
    activeDev st M z = (staticRow st (active st M) z).dev st M := by
  rw [row_dev]
  unfold activeDev activeDegree activeTarget density colorUnionDeg
  ring

theorem active_initial (z : Fin n) : |activeDev st st.M₀ z| ≤ 192 := by
  rw [active_dev_expr]
  exact Static.initial st _

/-- The finite coordinate type has two oriented signs, including both signs of the changing unused-degree statistic. -/
abbrev StaticIdx (n s : ℕ) := Fin s ⊕ Fin n ⊕ Fin s ⊕ (Fin n × Fin n)
abbrev Coord (n s : ℕ) := Bool × (StaticIdx n s ⊕ Fin n)

noncomputable def ofIdx (hn : 8 ≤ n) : StaticIdx n s → Static n
  | .inl j => edgeStatic st j
  | .inr (.inl z) => staticRow st st.C_colors z
  | .inr (.inr (.inl j)) => quadStatic st hn j
  | .inr (.inr (.inr (z,w))) => neighborPairStatic st z w

noncomputable def deviation (hn : 8 ≤ n) (_t : ℕ) (M : State n) (i : Coord n s) : ℝ :=
  let x := match i.2 with
    | .inl j => (ofIdx st hn j).dev st M
    | .inr z => activeDev st M z
  if i.1 then x else -x

theorem within_static {hn : 8 ≤ n} {b : ℕ → ℝ} {t : ℕ} {M : State n}
    (hw : Tracking.within (deviation st hn) b t M) (j : StaticIdx n s) :
    |(ofIdx st hn j).dev st M| ≤ b t := by
  exact abs_le.mpr ⟨neg_le.mp (hw (false,.inl j)), hw (true,.inl j)⟩

theorem within_active {hn : 8 ≤ n} {b : ℕ → ℝ} {t : ℕ} {M : State n}
    (hw : Tracking.within (deviation st hn) b t M) (z : Fin n) : |activeDev st M z| ≤ b t :=
  abs_le.mpr ⟨neg_le.mp (hw (false,.inr z)),hw (true,.inr z)⟩

include st in
theorem coord_count : (Fintype.card (Coord n s) : ℝ) ≤ 12*(n:ℝ)^2 := by
  have hn : 1 ≤ n := NeZero.pos n
  have hs := st.hn_lo
  simp [Coord,StaticIdx,Fintype.card_sum,Fintype.card_prod]
  have hs' : (s:ℝ) ≤ n := by exact_mod_cast (show s ≤ n by omega)
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  nlinarith [mul_nonneg (sub_nonneg.mpr hn') (Nat.cast_nonneg n : (0:ℝ) ≤ n)]

end Bermond.Greedy
