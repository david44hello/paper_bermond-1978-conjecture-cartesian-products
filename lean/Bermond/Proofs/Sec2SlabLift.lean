-- Copyright (C) Dave Goel 2026--now.
-- SPDX-License-Identifier: Apache-2.0
module

public import Bermond.Proofs.Sec2BaseWiring
public import Bermond.Proofs.Sec2SlabRedCarrier
public import Bermond.Proofs.Sec2SlabCarrierCycles
public import Bermond.Proofs.Sec2SlabPartition
public import Bermond.Proofs.Sec2SlabColors

@[expose] public section

namespace Bermond

open SimpleGraph SlabPart

/-- The two carriers and every ordinary color give a Hamilton decomposition
after the cut switches, with no loss or duplication of edges. -/
theorem thm_2_3_slab_lift_proved (m n s : ℕ) [NeZero n]
    (hm_odd : Odd m) (hm : 3 ≤ m) (hs : 2 ≤ s)
    (H : SimpleGraph (Fin n)) (D : HamiltonDecomp H s)
    (hH₁ : D.cycles ⟨0, by omega⟩ = SimpleGraph.cycleGraph n)
    (k : Fin s → ℕ)
    (hk1 : k ⟨1, by omega⟩ = 1 ∨ k ⟨1, by omega⟩ = 2)
    (hk_rest : ∀ j : Fin s, 2 ≤ j.1 → k j = 1)
    (C_colors : Finset (Fin s))
    (hC : C_colors = Finset.univ.erase ⟨0, by omega⟩)
    (hq_even : Even (∑ j ∈ C_colors, k j))
    (hn : 2 * (∑ j ∈ C_colors, k j) + 5 ≤ n)
    (M_od M_ev M_A : Finset (Sym2 (Fin (n - 4))))
    (hMod_rb : IsRainbowMatching D.cycles C_colors k (workingCols n) (liftWorkingMatching M_od))
    (hMev_rb : IsRainbowMatching D.cycles C_colors k (workingCols n) (liftWorkingMatching M_ev))
    (hMod_det : (signedCrossingMatrix (altPortSign n) M_od).det = 1)
    (hMev_det : (signedCrossingMatrix (altPortSign n) M_ev).det = 1)
    (hdisj_ev_od : Disjoint M_ev M_od)
    (halt_ev : k ⟨1, by omega⟩ = 2 →
      ∃ S_ev S_od : Finset (Sym2 (Fin n)),
        (∀ e, e ∈ S_ev ↔ e ∈ liftWorkingMatching M_ev ∧ e ∈ (D.cycles ⟨1, by omega⟩).edgeSet) ∧
        (∀ e, e ∈ S_od ↔ e ∈ liftWorkingMatching M_od ∧ e ∈ (D.cycles ⟨1, by omega⟩).edgeSet) ∧
        CyclicallyAlternatesOnCycle (D.cycles ⟨1, by omega⟩) S_ev S_od)
    (hMA : 5 ≤ m →
      IsRainbowMatching D.cycles C_colors k (workingCols n) (liftWorkingMatching M_A) ∧
      IsEvenPathForest (liftWorkingMatching M_A) (liftWorkingMatching M_od) ∧
      (k ⟨1, by omega⟩ = 2 →
        ∃ S_A S_od : Finset (Sym2 (Fin n)),
          (∀ e, e ∈ S_A ↔ e ∈ liftWorkingMatching M_A ∧ e ∈ (D.cycles ⟨1, by omega⟩).edgeSet) ∧
          (∀ e, e ∈ S_od ↔ e ∈ liftWorkingMatching M_od ∧ e ∈ (D.cycles ⟨1, by omega⟩).edgeSet) ∧
          CyclicallyAlternatesOnCycle (D.cycles ⟨1, by omega⟩) S_A S_od)) :
    IsHamiltonDecomposable (SimpleGraph.cycleGraph m □ H) (s + 1) := by
  classical
  have hn5 : 5 ≤ n := by
    obtain ⟨q,hq⟩ := hq_even
    rw [hq] at hn
    omega
  let W := (lem_2_1_base_wiring_proved m n hm_odd hm hn5).some
  let E := workingGraph M_ev
  let O := workingGraph M_od
  let A := workingGraph M_A
  have hpos : 0 < s := by omega
  have facts : CutFacts m D.cycles E O A := cutFacts_of_rainbow hm_odd hpos hC hMev_rb hMod_rb
    hdisj_ev_od (fun h => ⟨(hMA h).1,(hMA h).2.1.1⟩)
  have partition := switchedPartition W D hpos hH₁ facts
  have hb := SlabPorts.blueGraph_preconnected W M_ev hMev_rb.1 hMev_det
  have hr := SlabRed.redGraph_preconnected W hm_odd M_od M_A hMod_rb.1 hMod_det
    (fun h => (hMA h).2.1)
  obtain ⟨cb,cr⟩ := carrier_cycles W D hpos hH₁ E O A facts hb hr
  have colors := SlabColors.ordinary_hamilton_of_slabData D hm hm_odd hs hC hk1 hk_rest
    M_ev M_od M_A hMev_rb hMod_rb hdisj_ev_od halt_ev hMA
  exact ⟨slabDecompOfCycles W D hpos partition cb cr (fun j hj =>
    colors j (hC ▸ Finset.mem_erase.mpr ⟨fun he => hj (congrArg Fin.val he),Finset.mem_univ _⟩))⟩

end Bermond
