-- Copyright (C) Dave Goel 2026--now.
-- SPDX-License-Identifier: Apache-2.0
module

public import Bermond.Proofs.Sec3StabilityTargets
public import Bermond.Proofs.Sec3StabilityTests
public import Bermond.Proofs.Sec3GreedyState

/-! # Bounded edits between the successful greedy leaf and a repaired matching -/

@[expose] public section

namespace Bermond.Stability

open StageRepair

variable {n s b : ℕ} [NeZero n] {c f κ : ℝ}
variable (st : Stage1Setup n s c f κ b)

/-- Transfer all four tracked families from the literal successful event of Lemma 3.3.
The edited state may be an intermediate state of the repair. -/
theorem transfer_raw {D E R L ε : ℝ} {U V : Finset (Chord n)} {t : ℕ}
    (raw : RawGood st D E R L ε U) (ht : symmDiffCard U V ≤ t) :
    Estimates st V (D*ε*n+4*t) (E*ε*n+8*t) (R*ε*n^2+4*t*n) ∧
    ∀ j ∈ st.C_colors, ∃ Q : Finset (TestIndex n),
      (∀ p ∈ Q, TestGood st j (free st V) p) ∧
      (1:ℝ)/2*κ*f^4*n-16*t ≤ Q.card := by
  obtain ⟨_,_,_,he,hd,hq,hr,_⟩ := raw
  refine ⟨estimates_edit st U V ht ⟨hd,he,hr⟩,?_⟩
  intro j hj
  obtain ⟨Q,hQ,hcount⟩ := hq j hj
  obtain ⟨Q',_,hv,hsize⟩ := surviving_tests st U V ht j Q hQ
  have bound : (Q.card : ℝ) ≤ Q'.card + 16*(t : ℝ) := by exact_mod_cast hsize
  exact ⟨Q',hv,by linarith⟩

/-- The one-third test floor used during rank repair, with an explicit edit budget. -/
theorem repair_test_floor {D E R L ε : ℝ} {U V : Finset (Chord n)} {t : ℕ}
    (raw : RawGood st D E R L ε U) (ht : symmDiffCard U V ≤ t)
    (budget : 96*(t : ℝ) ≤ κ*f^4*n) (j : Fin s) (hj : j ∈ st.C_colors) :
    ∃ Q : Finset (TestIndex n), (∀ p ∈ Q, TestGood st j (free st V) p) ∧
      κ*f^4*n/3 ≤ Q.card ∧ κ*f^4*n/6 ≤ (Q.image (testEdge st)).card := by
  obtain ⟨Q,hQ,hfloor⟩ := (transfer_raw st raw ht).2 j hj
  have cnt : (Q.card : ℝ) ≤ 2*((Q.image (testEdge st)).card : ℝ) := by
    exact_mod_cast distinct_chords st Q
  exact ⟨Q,hQ,by linarith,by linarith⟩

/-- Once repair costs at most εn edits, its three concentration constants increase
by 4, 8, and 4, independently of ε. -/
theorem stage1_estimates {D E R L ε : ℝ} {U V : Finset (Chord n)} {t : ℕ}
    (raw : RawGood st D E R L ε U) (ht : symmDiffCard U V ≤ t) (budget : (t : ℝ) ≤ ε*n) :
    Estimates st V ((D+4)*ε*n) ((E+8)*ε*n) ((R+4)*ε*n^2) := by
  have est := (transfer_raw st raw ht).1
  constructor
  · intro z
    exact (est.degree z).trans (by linarith)
  · intro j hj
    exact (est.edges j hj).trans (by linarith)
  · intro S I hi
    have scaled := mul_le_mul_of_nonneg_right budget (Nat.cast_nonneg n : (0:ℝ) ≤ n)
    exact (est.rectangle S I hi).trans (by linarith)

/-- Assemble the frozen final conjunction using the repaired structural fields and
the bounded-edit budget. The estimates need no additional graph or test hypotheses. -/
theorem stage1_transfer {D E R L ε : ℝ} {U V : Finset (Chord n)} {t : ℕ}
    (raw : RawGood st D E R L ε U) (ht : symmDiffCard U V ≤ t) (budget : (t : ℝ) ≤ ε*n)
    (valid : Greedy.Valid st V) (full : V.card = st.targetSize) (arc : ArcOK st V)
    (rank : (signedCrossingMatrix st.σ V).det = 1) :
    let MW := V.image (toEdge st)
    let F := workingCols n \ matchingVerts MW
    let fV : ℝ := (F.card : ℝ)/n
    st.M₀ ⊆ V ∧ IsRainbowMatching st.decomp.cycles st.C_colors st.k (workingCols n) MW ∧
    (∀ e ∈ MW, e ∉ st.F_forb) ∧
    (∀ j ∈ st.C_colors, st.k j = 2 → st.M₀.card = 2 →
      ∀ e ∈ V \ st.M₀, toEdge st e ∈ (st.decomp.cycles j).edgeSet → toEdge st e ∈ st.I₂) ∧
    (signedCrossingMatrix st.σ V).det = 1 ∧
    (∀ z : Fin n, |(colorUnionDeg st.decomp.cycles st.C_colors z F : ℝ) -
      2 * (st.C_colors.card : ℝ) * fV| ≤ (D+4)*ε*n) ∧
    (∀ j ∈ st.C_colors, |(inducedEdgeCount (st.decomp.cycles j) F : ℝ) -
      (n : ℝ)*fV^2| ≤ (E+8)*ε*n) ∧
    (∀ (S : Finset (Fin n)) (I : Finset (Fin s)), I ⊆ st.C_colors →
      |(incidenceSum st.decomp.cycles I S F : ℝ) - 2*fV*(S.card : ℝ)*I.card| ≤
        (R+4)*ε*n^2) := by
  have h := stage1_estimates st raw ht budget
  refine ⟨valid.seed,Greedy.full_rainbow st valid full,?_,arc,rank,h.degree,h.edges,h.rectangle⟩
  intro e he
  obtain ⟨g,hg,rfl⟩ := Finset.mem_image.mp he
  exact (valid.allowed g hg).1

end Bermond.Stability
