-- Copyright (C) Dave Goel 2026--now.
-- SPDX-License-Identifier: Apache-2.0
module

public import Bermond.Proofs.Sec2SlabColorsDegree
public import Bermond.Proofs.Sec2SlabPartDefs

@[expose] public section

namespace Bermond.SlabPart

open SimpleGraph

variable {m : ℕ} {V : Type*}

private theorem switch_count {W : Type*} [Finite W] (G R A : SimpleGraph W)
    (hr : R ≤ G) (ha : Disjoint A G) (v : W) :
    (((G \ R) ⊔ A).neighborSet v).ncard + (R.neighborSet v).ncard =
      (G.neighborSet v).ncard + (A.neighborSet v).ncard := by
  rw [neighborSet_sup,neighborSet_sdiff,Set.ncard_union_eq]
  · have eq := Set.ncard_sdiff_add_ncard_of_subset (show R.neighborSet v ⊆ G.neighborSet v from
        fun _ h => hr h)
    omega
  · exact Set.disjoint_left.mpr fun w h ha' => (SimpleGraph.disjoint_left.mp ha v w ha') h.1

private def fullRows (m : ℕ) (V : Type*) : SimpleGraph (Fin m × V) :=
  (⊥ : SimpleGraph (Fin m)) □ (⊤ : SimpleGraph V)

private theorem fullRows_ncard (i : Fin m) (x : V) :
    ((fullRows m V).neighborSet (i,x)).ncard = ((⊤ : SimpleGraph V).neighborSet x).ncard := by
  symm
  apply Set.ncard_congr (fun y _ => (i,y))
  · intro y hy
    exact Or.inr ⟨hy,rfl⟩
  · intro y z _ _ he
    exact congrArg Prod.snd he
  · rintro ⟨j,y⟩ (⟨h,_⟩ | ⟨h,hj⟩)
    · exact False.elim h
    · exact ⟨y,h,Prod.ext hj rfl⟩

private theorem full_strip (cut : ℕ → SimpleGraph V) :
    SlabColors.stripGraph m ⊤ cut =
      ((fullRows m V) \ horiz m cut) ⊔ vert m cut := by
  ext p q
  simp only [SlabColors.stripGraph,SlabColors.Horizontal,horiz,vert,fullRows,sup_adj,sdiff_adj,
    boxProd_adj,bot_adj,false_and,false_or]
  grind

/-- Each scheduled switch removes and adds equally many neighbors at each vertex.
Use the complete horizontal layers to count the two matching slots in each row. -/
theorem carrier_degree [Fintype V] (G : SimpleGraph (Fin m × V)) (cut : ℕ → SimpleGraph V)
    (hzero : cut 0 = ⊥) (thin : ∀ j < m, SlabColors.Thin (cut j))
    (sep : ∀ i, i+1 < m → ∀ ⦃x y⦄, (cut i).Adj x y → ¬ (cut (i+1)).Adj x y)
    (hvert : vert m cut ≤ G) (hhoriz : Disjoint (horiz m cut) G) (v : Fin m × V) :
    ((carrierGraph m G cut).neighborSet v).ncard = (G.neighborSet v).ncard := by
  have sub : horiz m cut ≤ fullRows m V := by
    intro p q h
    obtain ⟨he, h | ⟨_,h⟩⟩ := h <;> exact Or.inr ⟨h.ne,he⟩
  have dis : Disjoint (vert m cut) (fullRows m V) := by
    apply SimpleGraph.disjoint_left.mpr
    intro p q hv
    rintro (⟨h,_⟩ | ⟨_,h⟩)
    · exact h
    · obtain ⟨_, ⟨h',_⟩ | ⟨h',_⟩⟩ := hv <;> rw [h] at h' <;> omega
  rcases v with ⟨i,x⟩
  have hc := SlabColors.strip_neighbor_count (⊤ : SimpleGraph V) cut hzero
    (fun _ _ => le_top) thin sep i x
  rw [full_strip, ← fullRows_ncard i x] at hc
  have c₁ := switch_count (fullRows m V) (horiz m cut) (vert m cut) sub dis (i,x)
  have c₂ := switch_count G (vert m cut) (horiz m cut) hvert hhoriz (i,x)
  rw [hc] at c₁
  change (((G \ vert m cut) ⊔ horiz m cut).neighborSet (i,x)).ncard = _
  omega

end Bermond.SlabPart
