-- Copyright (C) Dave Goel 2026--now.
-- SPDX-License-Identifier: Apache-2.0
module

public import Bermond.Proofs.Sec3StageRepairAugment
public import Bermond.Defs.Stage1

/-! # Freshness and edit budgets for a pair on the switched free circle -/

@[expose] public section

namespace Bermond
namespace StageRepair

variable {α β : Type*} [DecidableEq α] [DecidableEq β]

theorem mem_sites {x : α} {S : Finset (Sym2 α)} :
    x ∈ matchingVerts S ↔ ∃ e ∈ S, x ∈ e := by simp [matchingVerts]

theorem sites_card (S : Finset (Sym2 α)) : (matchingVerts S).card ≤ 2*S.card := by
  apply (Finset.card_biUnion_le ..).trans
  calc
    (∑ e ∈ S, e.toFinset.card) ≤ ∑ _e ∈ S, 2 := Finset.sum_le_sum fun e _ => by
      rw [Sym2.card_toFinset]; split <;> decide
    _ = _ := by simp [Nat.mul_comm]

theorem matching_map_iff {f : α → β} (hf : Function.Injective f) (S : Finset (Sym2 α)) :
    IsMatching (S.image (Sym2.map f)) ↔ IsMatching S := by
  constructor
  · intro h
    refine ⟨fun e he hdiag => h.1 _ (Finset.mem_image_of_mem _ he) hdiag.map,?_⟩
    intro e he g hg hne v hv hv'
    exact h.2 _ (Finset.mem_image_of_mem _ he) _ (Finset.mem_image_of_mem _ hg)
      ((Sym2.map.injective hf).ne hne) (f v) (Sym2.mem_map.mpr ⟨v,hv,rfl⟩)
      (Sym2.mem_map.mpr ⟨v,hv',rfl⟩)
  · intro h
    refine ⟨?_,?_⟩
    · intro e he
      obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp he
      exact fun hd => h.1 a ha ((Sym2.isDiag_map hf).mp hd)
    · intro e he g hg hne v hv hv'
      obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp he
      obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hg
      obtain ⟨x,hx,rfl⟩ := Sym2.mem_map.mp hv
      obtain ⟨y,hy,hyx⟩ := Sym2.mem_map.mp hv'
      exact h.2 a ha b hb (fun heq => hne (congrArg _ heq)) x hx (hf hyx ▸ hy)

theorem insert_matching {S : Finset (Sym2 α)} {p : Sym2 α} (hm : IsMatching S)
    (hn : ¬ p.IsDiag) (fresh : ∀ x ∈ p, x ∉ matchingVerts S) : IsMatching (insert p S) := by
  refine ⟨fun e he => (Finset.mem_insert.mp he).elim (fun eq => eq ▸ hn) (hm.1 e),?_⟩
  intro e he g hg hne x hx hgx
  rcases Finset.mem_insert.mp he with rfl | hE <;> rcases Finset.mem_insert.mp hg with rfl | hG
  · exact hne rfl
  · exact fresh x hx (mem_sites.mpr ⟨_,hG,hgx⟩)
  · exact fresh x hgx (mem_sites.mpr ⟨_,hE,hx⟩)
  · exact hm.2 _ hE _ hG hne x hx hgx

theorem sites_edits (U V : Finset (Sym2 α)) :
    symmDiffCard (matchingVerts U) (matchingVerts V) ≤ 2*symmDiffCard U V := by
  apply le_trans _ (sites_card ((U \ V) ∪ (V \ U)))
  apply Finset.card_le_card
  intro x hx
  rcases Finset.mem_union.mp hx with h | h
  · obtain ⟨e,he,hx⟩ := mem_sites.mp (Finset.mem_sdiff.mp h).1
    exact mem_sites.mpr ⟨e,Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨he,
      fun hv => (Finset.mem_sdiff.mp h).2 (mem_sites.mpr ⟨_,hv,hx⟩)⟩),hx⟩
  · obtain ⟨e,he,hx⟩ := mem_sites.mp (Finset.mem_sdiff.mp h).1
    exact mem_sites.mpr ⟨e,Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨he,
      fun hv => (Finset.mem_sdiff.mp h).2 (mem_sites.mpr ⟨_,hv,hx⟩)⟩),hx⟩

theorem sites_avoided {N L : ℕ} [NeZero N] [NeZero L] {σ : Fin L → Bool} {U : Edges L}
    (circ : SwitchedFreeCircle σ U N) (V : Edges L) (near : symmDiffCard U V ≤ 4) :
    ∃ exc : Finset (Fin N), exc.card ≤ 8 ∧
      ∀ z, z ∉ exc → circ.order z ∉ matchingVerts V := by
  classical
  let exc := Finset.univ.filter fun i => circ.order i ∈ matchingVerts V
  refine ⟨exc,?_,fun z hz h => hz (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)⟩
  have sub : exc.image circ.order ⊆ matchingVerts (V \ U) := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨e,he,hin⟩ := mem_sites.mp (Finset.mem_filter.mp hi).2
    exact mem_sites.mpr ⟨e,Finset.mem_sdiff.mpr ⟨he,fun h =>
      (circ.range_eq_free _).mp ⟨i,rfl⟩ (mem_sites.mpr ⟨_,h,hin⟩)⟩,hin⟩
  have cnt := Finset.card_le_card sub
  rw [Finset.card_image_of_injective _ circ.order.injective] at cnt
  have hd : (V \ U).card ≤ symmDiffCard U V := Finset.card_le_card Finset.subset_union_right
  have bound := sites_card (V \ U)
  omega

theorem free_pair {L N : ℕ} {σ : Fin L → Bool} (o : Fin N ↪ Fin L) {V P Y : Edges L}
    (hm : IsMatching V) {exc : Finset (Fin N)} (safe : ∀ i, i ∉ exc → o i ∉ matchingVerts V)
    {p y : Sym2 (Fin N)} (hp : ¬ p.IsDiag) (hy : ¬ y.IsDiag)
    (hpy : Disjoint p.toFinset y.toFinset) (hpe : Disjoint p.toFinset exc)
    (hye : Disjoint y.toFinset exc) (hP : Sym2.map o p ∈ P) (hY : Sym2.map o y ∈ Y)
    (fail : ¬ ∃ T, TwoInsert σ V P Y T) :
    IsMatching (insert (Sym2.map o p) (insert (Sym2.map o y) V)) ∧
    (signedCrossingMatrix σ (insert (Sym2.map o p) (insert (Sym2.map o y) V))).det = 0 := by
  classical
  have fresh {e : Sym2 (Fin N)} (he : Disjoint e.toFinset exc) :
      ∀ x ∈ Sym2.map o e, x ∉ matchingVerts V := by
    intro x hx
    obtain ⟨z,hz,rfl⟩ := Sym2.mem_map.mp hx
    exact safe _ (Finset.disjoint_left.mp he (Sym2.mem_toFinset.mpr hz))
  have notin {e : Sym2 (Fin N)} (he : Disjoint e.toFinset exc) : Sym2.map o e ∉ V := by
    obtain ⟨a,b⟩ := e
    exact fun h => fresh he (o a) (by simp) (mem_sites.mpr ⟨_,h,by simp⟩)
  have apart : ∀ x ∈ Sym2.map o p, x ∉ Sym2.map o y := by
    intro x hx hy
    obtain ⟨a,ha,rfl⟩ := Sym2.mem_map.mp hx
    obtain ⟨b,hb,eq⟩ := Sym2.mem_map.mp hy
    exact Finset.disjoint_left.mp hpy (Sym2.mem_toFinset.mpr ha)
      (Sym2.mem_toFinset.mpr (o.injective eq ▸ hb))
  have insertY := insert_matching hm (fun h => hy ((Sym2.isDiag_map o.injective).mp h)) (fresh hye)
  have both := insert_matching insertY (p := Sym2.map o p)
    (fun h => hp ((Sym2.isDiag_map o.injective).mp h)) (by
      intro x hx hin
      obtain ⟨e,he,hex⟩ := mem_sites.mp hin
      rcases Finset.mem_insert.mp he with rfl | he
      · exact apart x hx hex
      · exact fresh hpe x hx (mem_sites.mpr ⟨_,he,hex⟩))
  refine ⟨both,?_⟩
  by_contra h
  apply fail
  refine ⟨_,_,hP,_,hY,notin hpe,notin hye,?_,rfl,both,F2_one _ h⟩
  intro eq
  obtain ⟨a,b⟩ := p
  have hmem : o a ∈ Sym2.map o s(a,b) := by simp
  exact apart (o a) hmem (eq ▸ hmem)

end StageRepair
end Bermond

