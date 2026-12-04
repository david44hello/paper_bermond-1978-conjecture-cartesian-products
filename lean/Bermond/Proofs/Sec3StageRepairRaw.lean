-- Copyright (C) Dave Goel 2026--now.
-- SPDX-License-Identifier: Apache-2.0
module

public import Bermond.Defs.Stage1
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Real.Sqrt

/-! # Deterministic information retained by a successful random greedy run -/

@[expose] public section

namespace Bermond
namespace StageRepair

variable {n s : ℕ} [NeZero n] {c f κ : ℝ} {b : ℕ}
variable (st : Stage1Setup n s c f κ b)

abbrev Chord (n : ℕ) := Sym2 (Fin (n-4))

abbrev toVertex (i : Fin (n-4)) : Fin n := (st.C_init i).1

abbrev toEdge (e : Chord n) : Sym2 (Fin n) := Sym2.map (toVertex st) e

theorem toVertex_injective : Function.Injective (toVertex st) :=
  Subtype.val_injective.comp st.C_init.injective

theorem toEdge_injective : Function.Injective (toEdge st) := Sym2.map.injective (toVertex_injective st)

/-- Distinct decomposition colors have disjoint edge sets. -/
theorem color_unique {e : Sym2 (Fin n)} {i j : Fin s}
    (hi : e ∈ (st.decomp.cycles i).edgeSet) (hj : e ∈ (st.decomp.cycles j).edgeSet) : i = j := by
  obtain ⟨x,y⟩ := e
  by_contra h
  exact SimpleGraph.disjoint_left.mp (st.decomp.pairwiseDisjoint h) x y hi hj

def ArcOK (M : Finset (Chord n)) : Prop :=
  ∀ j ∈ st.C_colors, st.k j = 2 → st.M₀.card = 2 →
    ∀ e ∈ M \ st.M₀, toEdge st e ∈ (st.decomp.cycles j).edgeSet → toEdge st e ∈ st.I₂

theorem arcOK_insert {M : Finset (Chord n)} (hM : ArcOK st M)
    {e : Chord n} (he : e ∈ eligibleNextEdges st M) : ArcOK st (insert e M) := by
  classical
  obtain ⟨_,_,_,j,hj,hcol,_,harc⟩ := (Finset.mem_filter.mp he).2
  intro i hi hk hsize g hg hcg
  obtain ⟨hg,hnot⟩ := Finset.mem_sdiff.mp hg
  rcases Finset.mem_insert.mp hg with rfl | h
  · exact harc ((color_unique st hcol hcg).symm ▸ hk) hsize
  · exact hM i hi hk hsize g (Finset.mem_sdiff.mpr ⟨h,hnot⟩) hcg

/-- Positive mass gives a leaf satisfying the event and every insertion invariant. -/
theorem greedy_trajectory {P Q : Finset (Chord n) → Prop}
    (step : ∀ M, Q M → ∀ e ∈ eligibleNextEdges st M, Q (insert e M))
    (t : ℕ) (M : Finset (Chord n)) (hQ : Q M)
    (hp : 0 < greedyEventProb st P t M) : ∃ T, P T ∧ Q T := by
  classical
  induction t generalizing M with
  | zero =>
    rw [greedyEventProb] at hp
    split at hp
    · exact ⟨M,by assumption,hQ⟩
    · exact (lt_irrefl _ hp).elim
  | succ t ih =>
    rw [greedyEventProb] at hp
    split at hp
    · exact (lt_irrefl _ hp).elim
    · by_contra! h
      have hn : ∑ e ∈ eligibleNextEdges st M, greedyEventProb st P t (insert e M) ≤ 0 := by
        apply Finset.sum_nonpos
        intro e he
        by_contra! pos
        obtain ⟨T,hT,hQT⟩ := ih _ (step _ hQ _ he) pos
        exact h T hT hQT
      exact hp.not_ge (div_nonpos_of_nonpos_of_nonneg hn (by positivity))

theorem greedy_leaf_with_arc {P : Finset (Chord n) → Prop} {t : ℕ}
    (hp : 0 < greedyEventProb st P t st.M₀) : ∃ M, P M ∧ ArcOK st M :=
  greedy_trajectory st (fun _ h _ he => arcOK_insert st h he) t st.M₀ (by
    intro _ _ _ _ _ h; simp at h) hp

/-- The exact tracked event in the statement of Lemma 3.3. -/
def RawGood (C_deg C_edge C_rect C_null ε : ℝ) (M_raw : Finset (Chord n)) : Prop :=
  let q := st.targetSize
  let toW := toEdge st
  let M_W := M_raw.image toW
  let F_raw := workingCols n \ matchingVerts M_W
  let f_raw : ℝ := (F_raw.card : ℝ) / (n : ℝ)
  st.M₀ ⊆ M_raw ∧
  IsRainbowMatching st.decomp.cycles st.C_colors st.k (workingCols n) M_W ∧
  (∀ e ∈ M_W, e ∉ st.F_forb) ∧
  (∀ j ∈ st.C_colors,
    |(inducedEdgeCount (st.decomp.cycles j) F_raw : ℝ) -
      (n : ℝ) * f_raw ^ 2| ≤ C_edge * ε * (n : ℝ)) ∧
  (∀ z : Fin n,
    |(colorUnionDeg st.decomp.cycles st.C_colors z F_raw : ℝ) -
      2 * (st.C_colors.card : ℝ) * f_raw| ≤ C_deg * ε * (n : ℝ)) ∧
  (∀ j ∈ st.C_colors,
    ∃ Q_surv : Finset (Fin (n - 4) × Fin n),
      (∀ p ∈ Q_surv,
        let u := (st.C_init p.1).1
        let e := s(u, p.2)
        e ∈ (st.decomp.cycles j).edgeSet ∧ e ∉ st.F_forb ∧
        (st.k j = 2 → st.M₀.card = 2 → e ∈ st.I₂) ∧
        ¬ @IsPerimeterEdge n (n - 4) ⟨by have := st.hW_pos; omega⟩ (fun i => (st.C_init i).1) e ∧
        @quadrupleTest n (n - 4) ⟨by have := st.hW_pos; omega⟩ (fun i => (st.C_init i).1) p.1 p.2 ⊆ F_raw) ∧
      (1 : ℝ) / 2 * κ * f ^ 4 * (n : ℝ) ≤ (Q_surv.card : ℝ)) ∧
  (∀ (S : Finset (Fin n)) (I : Finset (Fin s)), I ⊆ st.C_colors →
    |(incidenceSum st.decomp.cycles I S F_raw : ℝ) -
      2 * f_raw * (S.card : ℝ) * (I.card : ℝ)| ≤ C_rect * ε * (n : ℝ) ^ 2) ∧
  (f2Nullity (signedCrossingMatrix st.σ M_raw) : ℝ) ≤
    C_null * Real.sqrt ((q : ℝ) * Real.log (q : ℝ))

/-- All replacement chords allowed for an unlocked slot of color j. -/
noncomputable def candidates (j : Fin s) : Finset (Chord n) := by
  classical
  exact Finset.univ.filter fun e => toEdge st e ∈ (st.decomp.cycles j).edgeSet ∧
    toEdge st e ∉ st.F_forb ∧ (st.k j = 2 → st.M₀.card = 2 → toEdge st e ∈ st.I₂)

theorem mem_candidates {j : Fin s} {e : Chord n} :
    e ∈ candidates st j ↔ toEdge st e ∈ (st.decomp.cycles j).edgeSet ∧
      toEdge st e ∉ st.F_forb ∧ (st.k j = 2 → st.M₀.card = 2 → toEdge st e ∈ st.I₂) := by
  classical
  simp [candidates]

end StageRepair
end Bermond

