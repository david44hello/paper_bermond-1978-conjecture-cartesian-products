-- Copyright (C) Dave Goel 2026--now.
-- SPDX-License-Identifier: Apache-2.0
module

public import Bermond.Proofs.Sec3StageRepairConstruct
public import Bermond.Proofs.Sec3Stability
public import Bermond.Proofs.Sec3Visibility

/-! # Uniform constants and assembly of the Stage 1 matching theorem -/

@[expose] public section

namespace Bermond
namespace StageRepair

def StageConclusion (c₁ f_min κ : ℝ) (C_forb : ℕ) : Prop :=
    ∃ (C_deg C_edge C_rect ε₀ : ℝ),
      0 < C_deg ∧ 0 < C_edge ∧ 0 < C_rect ∧ 0 < ε₀ ∧
      ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
        ∃ s_S1 : ℕ, ∀ (n s : ℕ) [NeZero n]
          (st : Stage1Setup n s c₁ f_min κ C_forb),
          s_S1 ≤ s →
          ∃ M : Finset (Sym2 (Fin (n - 4))),
            let toW : Sym2 (Fin (n - 4)) → Sym2 (Fin n) := Sym2.map fun i => (st.C_init i).1
            let M_W : Finset (Sym2 (Fin n)) := M.image toW
            let F : Finset (Fin n) := workingCols n \ matchingVerts M_W
            let f : ℝ := (F.card : ℝ) / (n : ℝ)
            st.M₀ ⊆ M ∧
            IsRainbowMatching st.decomp.cycles st.C_colors st.k (workingCols n) M_W ∧
            (∀ e ∈ M_W, e ∉ st.F_forb) ∧
            (∀ j₂ ∈ st.C_colors, st.k j₂ = 2 → st.M₀.card = 2 →
              ∀ e ∈ M \ st.M₀, toW e ∈ (st.decomp.cycles j₂).edgeSet → toW e ∈ st.I₂) ∧
            (signedCrossingMatrix st.σ M).det = 1 ∧
            (∀ z : Fin n,
              |(colorUnionDeg st.decomp.cycles st.C_colors z F : ℝ) -
                2 * (st.C_colors.card : ℝ) * f| ≤ C_deg * ε * (n : ℝ)) ∧
            (∀ j ∈ st.C_colors,
              |(inducedEdgeCount (st.decomp.cycles j) F : ℝ) -
                (n : ℝ) * f ^ 2| ≤ C_edge * ε * (n : ℝ)) ∧
            (∀ (S : Finset (Fin n)) (I : Finset (Fin s)), I ⊆ st.C_colors →
              |(incidenceSum st.decomp.cycles I S F : ℝ) -
                2 * f * (S.card : ℝ) * (I.card : ℝ)| ≤ C_rect * ε * (n : ℝ) ^ 2)

/-- Lemma 3.3 for the four fixed parameters, with its literal greedy event. -/
def GreedyConclusion (c f κ : ℝ) (b : ℕ) : Prop :=
  ∃ D E R L B η : ℝ, 0 < D ∧ 0 < E ∧ 0 < R ∧ 0 < L ∧ 0 < B ∧ 0 < η ∧
    ∀ ε : ℝ, 0 < ε → ε ≤ η → ∃ s₀ : ℕ, ∀ (n s : ℕ) [NeZero n]
      (st : Stage1Setup n s c f κ b), s₀ ≤ s →
      1/2 - B/(n:ℝ)^4 ≤ greedyEventProb st (RawGood st D E R L ε) (st.targetSize-st.M₀.card) st.M₀

variable {n s b : ℕ} [NeZero n] {c f κ : ℝ} (st : Stage1Setup n s c f κ b)

/-- The input used from the strict-chord pool construction for a single circle. -/
def PoolAt [NeZero (n-4)] {N : ℕ} [NeZero N] {U : Edges (n-4)}
    (circ : SwitchedFreeCircle st.σ U N) (j : Fin s) (floor : ℝ) : Prop :=
  ∃ P : Edges N,
    (∀ p ∈ P, ¬p.IsDiag ∧ Sym2.map circ.order p ∈ candidates st j ∧
      ¬ IsPerimeterEdge (siteOrder st circ.order) (Sym2.map (siteOrder st circ.order) p)) ∧
    (∀ v : Fin N, (P.filter fun e => v ∈ e).card ≤ 2) ∧ floor*n ≤ P.card

/-- Conversion from the surviving four-site tests to a pool, independent of
the rectangle and rank calculations. -/
def TestPoolInput (c f κ : ℝ) (b : ℕ) : Prop :=
  ∀ (n s : ℕ) [NeZero n] [NeZero (n-4)] (st : Stage1Setup n s c f κ b)
    (U : Edges (n-4)), IsMatching U → ∀ N [NeZero N], 9 ≤ N →
    ∀ (circ : SwitchedFreeCircle st.σ U N) (j : Fin s) (Q : Finset (Stability.TestIndex n)),
    (∀ p ∈ Q, Stability.TestGood st j (Greedy.free st U) p) →
    κ*f^4*n/6 ≤ ((Q.image (Stability.testEdge st)).card : ℝ) →
    PoolAt st circ j (κ*f^4/6)

theorem free_room {U : Edges (n-4)} (hm : IsMatching U) (hsize : U.card ≤ st.targetSize)
    (large : 32 ≤ f*n) : 9 ≤ (Greedy.free st U).card ∧ f/2*n ≤ ((Greedy.free st U).card : ℝ) := by
  have hc : (Greedy.free st U).card+2*U.card+4 = n := by
    have := Greedy.free_card st hm
    have := st.hW_pos
    omega
  have hr : ((Greedy.free st U).card : ℝ)+2*U.card+4 = n := by exact_mod_cast hc
  have floor := st.hfree_floor
  change f*n ≤ (n:ℝ) - 2*st.targetSize at floor
  have sz : (U.card : ℝ) ≤ st.targetSize := by exact_mod_cast hsize
  constructor
  · exact_mod_cast (show (9:ℝ) ≤ (Greedy.free st U).card by linarith)
  · linarith

theorem from_greedy_and_pools (c f κ : ℝ) (hc : 0 < c) (hf : 0 < f) (hκ : 0 < κ) (b : ℕ)
    (greedy : GreedyConclusion c f κ b) (supply : TestPoolInput c f κ b) : StageConclusion c f κ b := by
  classical
  obtain ⟨D,E,R,L,B,η,hD,hE,hR,hL,hB,hη,gr⟩ := greedy
  let p := κ*f^4/6
  have hp : 0 < p := by dsimp [p]; positivity
  obtain ⟨θ,hθ,exclude⟩ := lem_3_4_part3_visibility_exclusion_proved c (f/2) p (R+4)
    hc (by positivity) hp (by positivity) (24+4*b)
  refine ⟨D+4,E+8,R+4,min η θ,by positivity,by positivity,by positivity,lt_min hη hθ,?_⟩
  intro ε hε heps
  obtain ⟨sg,run⟩ := gr ε hε (heps.trans (min_le_left ..))
  obtain ⟨nl,vis⟩ := exclude ε hε (heps.trans (min_le_right ..))
  let τ := min ε (min (κ*f^4/96) c)
  have hτ : 0 < τ := lt_min hε (lt_min (by positivity) hc)
  obtain ⟨nr,edit⟩ := repair_threshold L τ hL hτ
  obtain ⟨ng,hng⟩ := exists_nat_gt (max (32/f) (max (20/c) (2*B+1)))
  refine ⟨max sg (max nl (max nr ng)),?_⟩
  intro n s nn st hs
  have sn : s ≤ n := by have := st.hn_lo; omega
  have hbig : max (32/f) (max (20/c) (2*B+1)) ≤ (n:ℝ) :=
    hng.le.trans (by exact_mod_cast (show ng ≤ n by omega))
  have hfree := (div_le_iff₀ hf).mp ((le_max_left ..).trans hbig)
  have hqsize := (div_le_iff₀ hc).mp ((le_max_left ..).trans ((le_max_right ..).trans hbig))
  rw [mul_comm (n:ℝ) f] at hfree
  rw [mul_comm (n:ℝ) c] at hqsize
  have hprob := (le_max_right ..).trans ((le_max_right ..).trans hbig)
  have hn : (1:ℝ) ≤ n := by exact_mod_cast (NeZero.pos n)
  have power : (n:ℝ) ≤ (n:ℝ)^4 := by simpa using pow_le_pow_right₀ hn (show 1 ≤ 4 by decide)
  have hpos : 0 < 1/2-B/(n:ℝ)^4 := by
    rw [sub_pos,div_lt_iff₀ (by positivity)]
    linarith
  obtain ⟨raw,good,valid,arc,full⟩ := good_raw_leaf st (hpos.trans_le (run n s st (by omega)))
  let d := f2Nullity (signedCrossingMatrix st.σ raw)
  let t := 4*(d+1)
  have null : (d:ℝ) ≤ L*Real.sqrt ((st.targetSize:ℝ)*Real.log st.targetSize) := good.2.2.2.2.2.2.2
  have qn : st.targetSize ≤ n := by have := Greedy.free_card st valid.matching; omega
  have cap : (t:ℝ) ≤ τ*n := by
    have h := edit n st.targetSize (by omega) qn
    dsimp [t]
    push_cast
    linarith
  have eps := cap.trans (mul_le_mul_of_nonneg_right (min_le_left ..) (Nat.cast_nonneg n))
  have test := cap.trans (mul_le_mul_of_nonneg_right ((min_le_right ..).trans (min_le_left ..)) (Nat.cast_nonneg n))
  have cc := cap.trans (mul_le_mul_of_nonneg_right ((min_le_right ..).trans (min_le_right ..)) (Nat.cast_nonneg n))
  have hfloor : c*n ≤ (st.targetSize:ℝ) := st.hq_floor
  have tq : t ≤ st.targetSize := by exact_mod_cast cc.trans hfloor
  have q20 : 20 ≤ st.targetSize := by exact_mod_cast hqsize.trans hfloor
  have den : 3*st.targetSize+20*st.M₀.card ≤ 10*(st.targetSize-(d+1)) := by
    have := (seed_even_small st).2
    dsimp [t] at tq
    omega
  let _ : NeZero (n-4) := ⟨by have := st.hW_pos; omega⟩
  obtain ⟨M,vM,aM,mc,det,near⟩ := repair_raw st raw valid arc full d le_rfl den
    (fun _ v h => (free_room st v.matching h hfree).1) (by
      intro U v hsz distance N nN circ j hj
      have eqF := siteOrder_image st circ
      have eqN : (Greedy.free st U).card = N := by
        rw [← eqF,Finset.card_image_of_injective _ (siteOrder st circ.order).injective,
          Finset.card_univ,Fintype.card_fin]
      have hroom := free_room st v.matching hsz.le hfree
      rw [eqN] at hroom
      have jC := (Finset.mem_filter.mp hj).1
      obtain ⟨Q,hQ,_,Qn⟩ := Stability.repair_test_floor st good (t := t) distance
        (by linarith) j jC
      obtain ⟨P,hP,hdeg,lower⟩ := supply n s st U v.matching N hroom.1 circ j Q hQ Qn
      refine ⟨P,fun e he => ⟨(hP e he).1,(hP e he).2.1⟩,?_⟩
      apply vis n s st.targetSize N st.decomp.cycles st.decomp.pairwiseDisjoint
        (fun k x => (SlabColors.cycle_neighbor_count (st.decomp.isCycle k) x).le)
        (siteOrder st circ.order) circ.portSign st.C_colors (by omega) hfloor hroom.2 _
        P (fun e he => ⟨(hP e he).1,(hP e he).2.2⟩) hdeg lower
      intro S I hI
      rw [eqF,←eqN]
      exact (Stability.stage1_estimates st good (t := t) distance eps).rectangle S I hI)
  exact ⟨M,Stability.stage1_transfer st good near eps vM mc aM det⟩

end StageRepair
end Bermond
