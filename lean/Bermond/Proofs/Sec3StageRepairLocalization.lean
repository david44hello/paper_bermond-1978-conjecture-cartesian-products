-- Copyright (C) Dave Goel 2026--now.
-- SPDX-License-Identifier: Apache-2.0
module

public import Bermond.Proofs.Sec3StageRepairSites
public import Bermond.Proofs.Sec3CircleExist

/-! # From the two localization conclusions to an actual compatible exchange -/

@[expose] public section

namespace Bermond
namespace StageRepair

abbrev Rule (K : ℕ) := Bool → Bool → Fin (K+1) → Fin (K+1) → Fin (K+1) → Fin (K+1) → Bool

def label {N : ℕ} (K : ℕ) (D : Finset (Fin N)) (x : Fin N) : Fin (K+1) :=
  ⟨min K (D.filter fun z => z < x).card, by omega⟩

def predicted {N K : ℕ} (r : Rule K) (D : Finset (Fin N)) (s : Fin N → Bool)
    (p y : Sym2 (Fin N)) : Prop :=
  ∀ a b c d, p = s(a,b) → y = s(c,d) → a < b → c < d →
    (pairInterlace p y ↔ r (decide (s a = s b)) (decide (s c = s d))
      (label K D a) (label K D b) (label K D c) (label K D d) = true)

/-- Conclusion of Lemma 3.4(2), at one pair of circles. -/
def Comparison {L N : ℕ} [NeZero L] [NeZero N] {σ : Fin L → Bool} {U : Edges L}
    (circ : SwitchedFreeCircle σ U N) (V : Edges L) : Prop :=
  ∃ (D E : Finset (Fin N)) (r : Rule 16), D.card ≤ 16 ∧ E.card ≤ 16 ∧
    ∀ p y, ¬ p.IsDiag → ¬ y.IsDiag → Disjoint p.toFinset y.toFinset →
      Disjoint p.toFinset E → Disjoint y.toFinset E →
      let T := insert (Sym2.map circ.order p) (insert (Sym2.map circ.order y) V)
      IsMatching T → (signedCrossingMatrix σ T).det = 0 → predicted r D circ.portSign p y

/-- Last implication of Lemma 3.4(3), after fixing the obstacle and free circle. -/
def Visibility {n s N : ℕ} (H : Fin s → SimpleGraph (Fin n)) (C : Fin N ↪ Fin n)
    (bits : Fin N → Bool) (colors : Finset (Fin s)) (P : Edges N) (K q : ℕ) : Prop :=
  ∀ I : Finset (Fin s), I ⊆ colors →
    (∀ i ∈ I, ∃ (D E : Finset (Fin N)) (r : Rule K), D.card ≤ K ∧ E.card ≤ K ∧
      ∀ p y, p ∈ P → Sym2.map C y ∈ (H i).edgeSet → Disjoint p.toFinset y.toFinset →
        Disjoint p.toFinset E → Disjoint y.toFinset E → predicted r D bits p y) → 10*I.card < q

theorem nearby_circle {L N : ℕ} [NeZero L] [NeZero N] {σ : Fin L → Bool} {U : Edges L}
    (circ : SwitchedFreeCircle σ U N) (hn : 9 ≤ N) (V : Edges L) (hm : IsMatching V)
    (hd : (signedCrossingMatrix σ V).det = 1) (close : symmDiffCard U V ≤ 4) :
    ∃ (K : ℕ) (_ : NeZero K), Nonempty (SwitchedFreeCircle σ V K) := by
  obtain ⟨ex,he,safe⟩ := sites_avoided circ V close
  obtain ⟨x,hx⟩ : ∃ x : Fin N, x ∉ ex := by
    by_contra! all
    have eq : ex = Finset.univ := Finset.eq_univ_of_forall all
    simp [eq] at he
    omega
  let F := Finset.univ \ matchingVerts V
  have hp : F.Nonempty := ⟨_,Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,safe x hx⟩⟩
  let : NeZero F.card := ⟨Finset.card_ne_zero.mpr hp⟩
  exact ⟨F.card,inferInstance,switchedFreeCircle_exists σ V hm hd rfl⟩

/-- The comparison excludes sixteen sites. A further eight cover the endpoints
of all chords added since U. The per-color exception budget covers ineligible
edges of the input cycle (forbidden edges and the small complementary arc). -/
theorem scarce_of_localization {n s L N : ℕ} [NeZero L] [NeZero N]
    {σ : Fin L → Bool} {U seed : Edges L} (circ : SwitchedFreeCircle σ U N)
    (C : Fin N ↪ Fin n) (H : Fin s → SimpleGraph (Fin n)) (colors : Finset (Fin s))
    (col : U → Fin s) (inColors : ∀ i : U, i.val ∉ seed → col i ∈ colors)
    (inj : ∀ i j : U, i.val ∉ seed → j.val ∉ seed → col i = col j → i = j)
    (P₀ : Edges N) (P : Edges L) (Y : U → Edges L) (B q : ℕ)
    (hp : ∀ p ∈ P₀, ¬ p.IsDiag ∧ Sym2.map circ.order p ∈ P)
    (exception : ∀ i : U, i.val ∉ seed → ∃ E : Finset (Fin N), E.card ≤ B ∧
      ∀ y, Sym2.map C y ∈ (H (col i)).edgeSet → Disjoint y.toFinset E → Sym2.map circ.order y ∈ Y i)
    (compare : ∀ V, seed ⊆ V → IsMatching V → (signedCrossingMatrix σ V).det = 1 →
      symmDiffCard U V ≤ 4 → Comparison circ V)
    (visible : Visibility H C circ.portSign colors P₀ (24+B) q) : Scarce σ U seed P Y q := by
  classical
  intro I blocked
  have h := visible (I.image col) (by
    rintro j hj
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hj
    exact inColors i (blocked i hi).1) (by
      intro j hj
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hj
      obtain ⟨unlocked,V,hs,hm,hd,hclose,fail⟩ := blocked i hi
      obtain ⟨D,E,r,hD,hE,rule⟩ := compare V hs hm hd hclose
      obtain ⟨touch,ht,safe⟩ := sites_avoided circ V hclose
      obtain ⟨deny,hdn,allow⟩ := exception i unlocked
      let clamp (v : Fin (24+B+1)) : Fin 17 := ⟨min 16 v.val,by omega⟩
      let r' : Rule (24+B) := fun a b x y z w => r a b (clamp x) (clamp y) (clamp z) (clamp w)
      refine ⟨D,E ∪ touch ∪ deny,r',by omega,?_,?_⟩
      · have := Finset.card_union_le E touch
        have := Finset.card_union_le (E ∪ touch) deny
        omega
      · intro p y hp0 hy hpy hpe hye
        have ea : E ⊆ E ∪ touch ∪ deny := Finset.subset_union_left.trans Finset.subset_union_left
        have et : touch ⊆ E ∪ touch ∪ deny := Finset.subset_union_right.trans Finset.subset_union_left
        have ed : deny ⊆ E ∪ touch ∪ deny := Finset.subset_union_right
        obtain ⟨hnd,hP⟩ := hp p hp0
        have ynd : ¬ y.IsDiag := fun hd => (H (col i)).not_isDiag_of_mem_edgeSet hy hd.map
        obtain ⟨match',sing⟩ := free_pair circ.order hm safe hnd ynd hpy (hpe.mono_right et)
          (hye.mono_right et) hP (allow y hy (hye.mono_right ed)) fail
        have res := rule p y hnd ynd hpy (hpe.mono_right ea) (hye.mono_right ea) match' sing
        have lab (x : Fin N) : clamp (label (24+B) D x) = label 16 D x := by
          apply Fin.ext
          dsimp [clamp,label]
          omega
        simpa only [predicted,r',lab] using res)
  rwa [Finset.card_image_of_injOn (fun i hi j hj h => inj i j (blocked i hi).1 (blocked j hj).1 h)] at h

end StageRepair
end Bermond

