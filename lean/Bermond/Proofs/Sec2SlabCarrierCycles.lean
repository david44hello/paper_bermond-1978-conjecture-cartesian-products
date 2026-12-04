-- Copyright (C) Dave Goel 2026--now.
-- SPDX-License-Identifier: Apache-2.0
module

public import Bermond.Proofs.Sec2SlabCarrierDegree
public import Bermond.Proofs.Sec2SlabPartBase

@[expose] public section

namespace Bermond.SlabPart

open SimpleGraph

/-- The two physical carrier graphs are Hamilton cycles as soon as their
respective port reconnections have been shown to stay connected. -/
theorem carrier_cycles {m n s : ℕ} {hm : 3 ≤ m} {hn : 5 ≤ n}
    (W : BaseWiringWitness m n hm hn) {H : SimpleGraph (Fin n)} (D : HamiltonDecomp H s)
    (hs : 0 < s) (hC : D.cycles ⟨0,hs⟩ = cycleGraph n)
    (E O A : SimpleGraph (Fin n)) (F : CutFacts m D.cycles E O A)
    (blue : (blueGraph m W.blue E).Preconnected)
    (red : (redGraph m W.red O A).Preconnected) :
    IsHamiltonCycleGraph (blueGraph m W.blue E) ∧ IsHamiltonCycleGraph (redGraph m W.red O A) := by
  obtain ⟨vb,vr⟩ := vertical_sub_carriers W F
  have hsep := horizontal_disjoint_from_carriers W D hs hC F
  have assemble {cut : ℕ → SimpleGraph (Fin n)} (G : SimpleGraph (Fin m × Fin n))
      (old : IsHamiltonCycleGraph G) (sub : ∀ i, cut i ≤ cutGraph E O A i)
      (zero : cut 0 = ⊥) (verts : vert m cut ≤ G) (horizs : Disjoint (horiz m cut) G)
      (hc : (carrierGraph m G cut).Preconnected) : IsHamiltonCycleGraph (carrierGraph m G cut) := by
    apply SlabColors.hamilton_of_preconnected_degree old.1 hc
    intro v
    rw [carrier_degree G cut zero (fun j hj _ _ _ h1 h2 => F.thin hj (sub j h1) (sub j h2))
      (fun i hi _ _ h1 h2 => F.separate hi (sub i h1) (sub (i+1) h2)) verts horizs]
    exact SlabColors.cycle_neighbor_count old v
  exact ⟨assemble W.blue W.blue_isCycle (fun _ => le_sup_left) (by simp [blueCut]) vb
      (hsep.mono le_sup_left le_sup_left) blue,
    assemble W.red W.red_isCycle (fun _ => le_sup_right) (by simp [redCut]) vr
      (hsep.mono le_sup_right le_sup_right) red⟩

end Bermond.SlabPart
