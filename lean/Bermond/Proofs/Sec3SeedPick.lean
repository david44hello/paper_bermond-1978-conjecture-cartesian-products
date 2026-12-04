-- Copyright (C) Dave Goel 2026--now.
-- SPDX-License-Identifier: Apache-2.0
module

public import Bermond.Proofs.Sec3SeedSelect
public import Bermond.Proofs.Sec3SeedAux

@[expose] public section

namespace Bermond
namespace SeedWindows
open SeedDet

theorem pair_match {V : Type*} [DecidableEq V] {e g : Sym2 V} (he : ¬ e.IsDiag)
    (hg : ¬ g.IsDiag) (hd : ∀ v ∈ e, v ∉ g) : IsMatching {e,g} := by
  constructor
  · intro a ha
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl <;> assumption
  · intro a ha b hb hn v hva hvb
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> first
      | exact hn rfl
      | exact hd v hva hvb
      | exact hd v hvb hva

theorem verts_mem {V : Type*} [DecidableEq V] {S : Finset (Sym2 V)} {v : V} :
    v ∈ matchingVerts S ↔ ∃ e ∈ S, v ∈ e := by simp [matchingVerts]

theorem verts_pair_le {V : Type*} [DecidableEq V] (a b : Sym2 V) :
    (matchingVerts {a,b}).card ≤ 4 := by
  classical
  simp only [matchingVerts, Finset.biUnion_insert, Finset.singleton_biUnion]
  have bound (v : Sym2 V) : v.toFinset.card ≤ 2 := by rw [v.card_toFinset]; split <;> decide
  exact (Finset.card_union_le ..).trans (Nat.add_le_add (bound a) (bound b))

theorem match_union {V : Type*} [DecidableEq V] {S T : Finset (Sym2 V)} (hS : IsMatching S)
    (hT : IsMatching T) (hf : ∀ e ∈ T, ∀ v ∈ e, v ∉ matchingVerts S) :
    IsMatching (S ∪ T) ∧ Disjoint S T := by
  constructor
  · constructor
    · intro e he
      rcases Finset.mem_union.mp he with h | h
      · exact hS.1 _ h
      · exact hT.1 _ h
    · intro a ha b hb hn v hva hvb
      rcases Finset.mem_union.mp ha with ha | ha <;> rcases Finset.mem_union.mp hb with hb | hb
      · exact hS.2 _ ha _ hb hn v hva hvb
      · exact hf _ hb _ hvb (verts_mem.mpr ⟨_,ha,hva⟩)
      · exact hf _ ha _ hva (verts_mem.mpr ⟨_,hb,hvb⟩)
      · exact hT.2 _ ha _ hb hn v hva hvb
  · apply Finset.disjoint_left.mpr
    intro e hs ht
    exact hf e ht _ (Sym2.out_fst_mem _) (verts_mem.mpr ⟨_,hs,Sym2.out_fst_mem _⟩)

structure Pick {n s : ℕ} [NeZero n] {H : SimpleGraph (Fin n)} (D : HamiltonDecomp H s)
    (φ : Fin n → Fin n) (start base : ℕ) (R : Rule (n-4))
    (X : Finset (Fin (n-4))) (J : Finset (Fin s)) (F B : Finset (Sym2 (Fin n))) where
  e : Chord (n-4)
  g : Chord (n-4)
  t : ℕ
  j : Fin s
  ht : t < 30000
  edge : physical n e = edgeAt φ start (base+t)
  aux : physical n g ∈ (D.cycles j).edgeSet
  color : 2 ≤ j.val
  unused : j ∉ J
  window_ok : physical n e ∉ B
  aux_ok : physical n g ∉ F
  e_free : ∀ v ∈ e, v ∉ X
  g_free : ∀ v ∈ g, v ∉ X
  ne : e ≠ g
  matched : IsMatching {e,g}
  good : R.score e g = 1

theorem pick {n s : ℕ} [NeZero n] [NeZero (n-4)] (hn : 8 ≤ n) (hs : 128 ≤ s)
    (hns : n ≤ 6*s) {H : SimpleGraph (Fin n)} (D : HamiltonDecomp H s)
    {C : SimpleGraph (Fin n)} (φ : SimpleGraph.cycleGraph n ≃g C) (p : Path φ)
    (hC : Disjoint C (SimpleGraph.cycleGraph n)) (base : ℕ) (hb : base+30000 ≤ 90040)
    (R : Rule (n-4)) (X : Finset (Fin (n-4))) (hX : X.card ≤ 4) (J : Finset (Fin s))
    (hJ : J.card ≤ 1) (F B : Finset (Sym2 (Fin n))) (hF : IsMatching F) (hB : B.card ≤ 2) :
    Nonempty (Pick D φ p.start base R X J F B) := by
  classical
  have dense (z : Fin (n-4)) (_ : z ∉ X) :
      2*SeedBounds.width (n-4)+X.card+4 < ((auxGraph D J F).neighborSet z).ncard := by
    have := aux_degree D J hJ F hF z
    unfold SeedBounds.width
    omega
  obtain ⟨i,z,w,hfree,hwindow,hz,hw,ha,hze,hwe,good⟩ :=
    select hn φ p hC base hb R (auxGraph D J F) X hX B hB dense
  obtain ⟨haux,j,hcolor,hunused,hg⟩ := ha
  let e := p.sample base hb i
  let g := s(z,w)
  have he : ¬e.IsDiag := p.chord_nd _ (by have := i.isLt; omega)
  have hd : ∀ v ∈ e, v ∉ g := by
    intro v hve hvg
    rcases Sym2.mem_iff.mp hvg with rfl | rfl <;> contradiction
  have hne : e ≠ g := by
    intro h
    apply hze
    change z ∈ e
    rw [h]
    exact Sym2.mem_mk_left z w
  have hnd : ¬g.IsDiag := by
    intro h
    exact hg.ne (congrArg (workingColEquiv n) (Sym2.mk_isDiag_iff.mp h))
  refine ⟨{ e := e, g := g, t := 2*i.val, j := j, ht := by have := i.isLt; omega
            edge := p.lift_chord _ (by have := i.isLt; omega), aux := hg, color := hcolor, unused := hunused
            window_ok := hwindow, aux_ok := haux, e_free := hfree, g_free := ?_
            ne := hne, matched := pair_match he hnd hd, good := good }⟩
  intro v hv
  rcases Sym2.mem_iff.mp hv with rfl | rfl <;> assumption

end SeedWindows
end Bermond
