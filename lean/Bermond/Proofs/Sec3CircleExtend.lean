-- Copyright (C) Dave Goel 2026--now.
-- SPDX-License-Identifier: Apache-2.0
module

public import Bermond.Proofs.Sec3LocalTwoGaps
public import Bermond.Proofs.Sec2SlabSupport
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! # Compressing further switches onto any actual switched free circle -/

@[expose] public section

namespace Bermond.CircleExtend

open SimpleGraph LocalOne LocalTwo

variable {L N : ℕ} [NeZero L] [NeZero N] {σ : Fin L → Bool} {U : Finset (Sym2 (Fin L))}
variable (C : SwitchedFreeCircle σ U N) (Q : Finset (Sym2 (Fin N)))

/-- Add the physical copies of the new chords to the old matching. -/
def expand := U ∪ Q.image (Sym2.map C.order)

def slot (d : Bool) (k : Fin 3) : Fin 3 :=
  if k = 0 then (if d then 0 else 1) else (if d then 1 else 0)

/-- Physical half-edge for a compressed port. An arc midpoint uses the outgoing end. -/
def place (a : HalfEdge N) : HalfEdge L := (C.order a.1,slot (C.sign a.1) a.2)

private theorem place_in (i : Fin N) : place C (i,0) = ent C i := by rfl
private theorem place_out (i : Fin N) : place C (i,1) = extHalf C i := by rfl

private theorem slot_ne : ∀ (d : Bool) (k : Fin 3), slot d k ≠ 2 := by decide
private theorem slot_inj : ∀ (d : Bool) (k l : Fin 3), k ≠ 2 → l ≠ 2 →
    (slot d k ≠ slot d l ↔ k ≠ l) := by decide

private theorem sign_rule : ∀ (s t d e : Bool) (k l : Fin 3), k ≠ 2 → l ≠ 2 →
    ((s = t ∧ slot d k = slot e l) ∨ (s ≠ t ∧ slot d k ≠ slot e l) ↔
     ((d == s) = (e == t) ∧ k = l) ∨ ((d == s) ≠ (e == t) ∧ k ≠ l)) := by decide

private theorem unmap {x y : Fin N} {e : Sym2 (Fin N)}
    (h : Sym2.map C.order e = s(C.order x,C.order y)) : e = s(x,y) := by
  induction e using Sym2.inductionOn with
  | _ a b =>
    rcases Sym2.eq_iff.mp h with ⟨h,k⟩ | ⟨h,k⟩
    · exact Sym2.eq_iff.mpr (.inl ⟨C.order.injective h,C.order.injective k⟩)
    · exact Sym2.eq_iff.mpr (.inr ⟨C.order.injective h,C.order.injective k⟩)

private theorem free (i : Fin N) : C.order i ∉ matchingVerts U :=
  (C.range_eq_free _).mp ⟨i,rfl⟩

private theorem old_avoids (i : Fin N) {e : Sym2 (Fin L)} (he : e ∈ U) : C.order i ∉ e :=
  fun hm => free C i (Finset.mem_biUnion.mpr ⟨_,he,Sym2.mem_toFinset.mpr hm⟩)

private theorem pair_iff (i j : Fin N) :
    s(C.order i,C.order j) ∈ expand C Q ↔ s(i,j) ∈ Q := by
  constructor
  · intro h
    rcases Finset.mem_union.mp h with h | h
    · exact (old_avoids C i h (Sym2.mem_mk_left ..)).elim
    obtain ⟨e,he,eq⟩ := Finset.mem_image.mp h
    exact unmap C eq ▸ he
  · exact fun h => Finset.mem_union_right _ (Finset.mem_image_of_mem _ h)

private theorem untouched_iff (i : Fin N) :
    (∀ e ∈ expand C Q, C.order i ∉ e) ↔ ∀ e ∈ Q, i ∉ e := by
  constructor
  · intro h e he hi
    exact h _ (Finset.mem_union_right U (Finset.mem_image_of_mem _ he)) (Sym2.mem_map.mpr ⟨_,hi,rfl⟩)
  · intro h e he hi
    rcases Finset.mem_union.mp he with he | he
    · exact old_avoids C i he hi
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp he
    obtain ⟨j,hj,eq⟩ := Sym2.mem_map.mp hi
    exact h _ hq (C.order.injective eq ▸ hj)

theorem port_iff {a b : HalfEdge N} (ha : a.2 ≠ 2) (hb : b.2 ≠ 2) :
    portAdj σ (expand C Q) (place C a) (place C b) ↔ portAdj C.portSign Q a b := by
  rcases a with ⟨i,k⟩
  rcases b with ⟨j,l⟩
  change k ≠ 2 at ha
  change l ≠ 2 at hb
  dsimp only [portAdj,place]
  simp only [C.order.injective.eq_iff,
    pair_iff,untouched_iff,sign_rule _ _ _ _ _ _ ha hb, SwitchedFreeCircle.portSign]
  by_cases h : i = j
  · subst j; simp [slot_inj _ _ _ ha hb,slot_ne,ha,hb]
  · simp [h,slot_ne,ha,hb]

private theorem gap_le : gapGraph σ U ≤ switchedGraph σ (expand C Q) := by
  intro a b h
  refine ⟨h.1.1,?_⟩
  rcases h.1.2 with arc | ⟨hn,hu | hm⟩
  · exact Or.inl arc
  · exact (h.2.elim (fun e => e hu.1) (fun e => e.elim hn.1 hn.2)).elim
  · exact Or.inr ⟨hn,Or.inr ⟨Finset.mem_union_left _ hm.1,hm.2⟩⟩

private theorem represent (z : HalfEdge L) (hz : z.1 ∉ matchingVerts U) (h2 : z.2 ≠ 2) :
    ∃ a : HalfEdge N, a.2 ≠ 2 ∧ place C a = z := by
  obtain ⟨x,k⟩ := z
  obtain ⟨i,hi⟩ := (C.range_eq_free x).mpr hz
  subst x
  change k ≠ 2 at h2
  fin_cases k
  · cases hs : C.sign i
    · exact ⟨(i,1),by simp,by simp [place,slot,hs]⟩
    · exact ⟨(i,0),by simp,by simp [place,slot,hs]⟩
  · cases hs : C.sign i
    · exact ⟨(i,0),by simp,by simp [place,slot,hs]⟩
    · exact ⟨(i,1),by simp,by simp [place,slot,hs]⟩
  · exact (h2 rfl).elim

private theorem port_ne {K : ℕ} {τ : Fin K → Bool} {R : Finset (Sym2 (Fin K))}
    {a b : HalfEdge K} (h : portAdj τ R a b) : a ≠ b := by
  rintro rfl
  rcases h.2 with hu | hm
  · exact hu.2.1 rfl
  · exact hm.2.1 rfl

/-- A physical edge after extension either survives in its old gap, or is one
of the joins specified by the new matching on the free circle. -/
theorem physical_edge {v w : HalfEdge L} :
    (switchedGraph σ (expand C Q)).Adj v w ↔ (gapGraph σ U).Adj v w ∨
      ∃ a b : HalfEdge N, place C a = v ∧ place C b = w ∧ portAdj C.portSign Q a b := by
  constructor
  · rintro ⟨hn,arc | ⟨h2,hu | hm⟩⟩
    · left; refine ⟨⟨hn,Or.inl arc⟩,?_⟩
      rcases arc with ⟨_,rfl⟩ | ⟨h,_⟩ | ⟨h,_⟩ | ⟨_,rfl⟩ <;> simp_all
    · have hf : v.1 ∉ matchingVerts U := by
        rintro h
        obtain ⟨e,he,hi⟩ := Finset.mem_biUnion.mp h
        exact hu.2.2 e (Finset.mem_union_left _ he) (Sym2.mem_toFinset.mp hi)
      obtain ⟨a,ha,ea⟩ := represent C v hf h2.1
      obtain ⟨b,hb,eb⟩ := represent C w (hu.1 ▸ hf) h2.2
      exact Or.inr ⟨a,b,ea,eb,(port_iff C Q ha hb).mp (ea ▸ eb ▸ ⟨h2,Or.inl hu⟩)⟩
    · rcases Finset.mem_union.mp hm.1 with he | he
      · exact Or.inl ⟨⟨hn,Or.inr ⟨h2,Or.inr ⟨he,hm.2⟩⟩⟩,Or.inl hm.2.1⟩
      · obtain ⟨e,_,eq⟩ := Finset.mem_image.mp he
        have sites {x} (hx : x ∈ s(v.1,w.1)) : x ∉ matchingVerts U := by
          rw [← eq] at hx
          obtain ⟨i,_,rfl⟩ := Sym2.mem_map.mp hx
          exact free C i
        obtain ⟨a,ha,ea⟩ := represent C v (sites (Sym2.mem_mk_left ..)) h2.1
        obtain ⟨b,hb,eb⟩ := represent C w (sites (Sym2.mem_mk_right ..)) h2.2
        right; refine ⟨a,b,ea,eb,(port_iff C Q ha hb).mp ?_⟩
        rw [ea,eb]; exact ⟨h2,Or.inr hm⟩
  · rintro (h | ⟨a,b,rfl,rfl,h⟩)
    · exact gap_le C Q h
    · have hp := (port_iff C Q h.1.1 h.1.2).mpr h
      exact ⟨port_ne hp,Or.inr hp⟩

private theorem preconnected_image {A B : Type*} (G : SimpleGraph A) (H : SimpleGraph B)
    (f : A → B) (hG : G.Preconnected) (edge : ∀ a b, G.Adj a b → H.Reachable (f a) (f b))
    (cover : ∀ b, ∃ a, H.Reachable b (f a)) : H.Preconnected := by
  intro x y
  obtain ⟨a,ha⟩ := cover x
  obtain ⟨b,hb⟩ := cover y
  obtain ⟨w⟩ := hG a b
  have lift {u v} (p : G.Walk u v) : H.Reachable (f u) (f v) := by
    induction p with
    | nil => rfl
    | cons e _ ih => exact (edge _ _ e).trans ih
  exact ha.trans ((lift w).trans hb.symm)

private def anchor (a : HalfEdge N) : Fin N := if a.2 = 0 then a.1-1 else a.1

private theorem abstract_anchor (a : HalfEdge N) :
    (switchedGraph C.portSign Q).Reachable (anchor a,1) a := by
  obtain ⟨i,k⟩ := a
  have h₁ (j : Fin N) : (switchedGraph C.portSign Q).Adj (j,1) (j,2) :=
    ⟨by simp,Or.inl (Or.inl ⟨rfl,rfl⟩)⟩
  have h₂ (j : Fin N) : (switchedGraph C.portSign Q).Adj (j,2) (j+1,0) :=
    ⟨by simp,Or.inl (Or.inr (Or.inr (Or.inl ⟨rfl,rfl⟩)))⟩
  fin_cases k
  · simpa [anchor] using (h₁ (i-1)).reachable.trans (h₂ (i-1)).reachable
  · rfl
  · exact (h₁ i).reachable

private theorem physical_anchor (hN : 2 ≤ N) (a : HalfEdge N) :
    (gapGraph σ U).Reachable (extHalf C (anchor a)) (place C a) := by
  obtain ⟨i,k⟩ := a
  fin_cases k
  · simpa [anchor,place_in] using step_reachable C hN (i-1)
  · rfl
  · rfl

private theorem in_gap (hN : 2 ≤ N) (base : (switchedGraph σ U).Preconnected) (v : HalfEdge L) :
    ∃ i, (gapGraph σ U).Reachable v (extHalf C i) := by
  let P (v : HalfEdge L) := ∃ i, (gapGraph σ U).Reachable v (extHalf C i)
  have prop {a b : HalfEdge L} (e : (switchedGraph σ U).Adj a b) (hb : P b) : P a := by
    by_cases h : a.1 ≠ b.1 ∨ a.2 = 2 ∨ b.2 = 2
    · obtain ⟨i,hi⟩ := hb
      exact ⟨i,(show (gapGraph σ U).Adj a b from ⟨e,h⟩).reachable.trans hi⟩
    push Not at h
    have hf : a.1 ∉ matchingVerts U := by
      intro hx
      obtain ⟨z,hz,hh⟩ := Finset.mem_biUnion.mp hx
      rcases e.2 with arc | ⟨_,hu | hm⟩
      · rcases arc with ⟨_,eq⟩ | ⟨eq,_⟩ | ⟨eq,_⟩ | ⟨_,eq⟩
        · exact h.2.2 (congrArg Prod.snd eq)
        · exact h.2.1 eq
        · exact h.2.1 eq
        · exact h.2.2 (congrArg Prod.snd eq)
      · exact hu.2.2 _ hz (Sym2.mem_toFinset.mp hh)
      · exact hm.2.1 h.1
    obtain ⟨t,_,rfl⟩ := represent C a hf h.2.1
    exact ⟨anchor t,(physical_anchor C hN t).symm⟩
  obtain ⟨w⟩ := base v (extHalf C 0)
  have go {a b} (p : (switchedGraph σ U).Walk a b) (hb : P b) : P a := by
    induction p with
    | nil => exact hb
    | cons e _ ih => exact prop e (ih hb)
  exact go w ⟨0,.refl _⟩

/-- The compressed and physical extensions have the same connectedness. -/
theorem preconnected_iff (hN : 2 ≤ N) (hm : IsMatching U) (base : (switchedGraph σ U).Preconnected) :
    (switchedGraph σ (expand C Q)).Preconnected ↔ (switchedGraph C.portSign Q).Preconnected := by
  classical
  choose g hg using in_gap C hN base
  have unique {v i} (h : (gapGraph σ U).Reachable v (extHalf C i)) : g v = i := by
    have ends := gap_ends C hN hm (g v) (z := extHalf C i)
      (by cases h : C.sign i <;> simp [extHalf,exitHalf,h]) (free C i) ((hg v).symm.trans h)
    rcases ends with h | h
    · exact (C.order.injective (congrArg Prod.fst h)).symm
    · exact ((entry_ne_exit C _ _) h.symm).elim
  have tag a : g (place C a) = anchor a := unique (physical_anchor C hN a).symm
  constructor
  · intro h
    apply preconnected_image _ _ (fun v => (g v,1)) h
    · intro v w e
      rcases (physical_edge C Q).mp e with hg' | ⟨a,b,rfl,rfl,he⟩
      · rw [unique (hg'.reachable.trans (hg w))]
      · rw [tag,tag]
        exact (abstract_anchor C Q a).trans ((show (switchedGraph C.portSign Q).Adj a b from
          ⟨port_ne he,Or.inr he⟩).reachable.trans (abstract_anchor C Q b).symm)
    · intro a; exact ⟨place C a,tag a ▸ (abstract_anchor C Q a).symm⟩
  · intro h
    apply preconnected_image _ _ (place C) h
    · rintro ⟨i,k⟩ ⟨j,l⟩ ⟨_,arc | hp⟩
      · rcases arc with ⟨rfl,eq⟩ | ⟨rfl,eq⟩ | ⟨rfl,eq⟩ | ⟨rfl,eq⟩
        all_goals cases eq
        · rfl
        · rfl
        · exact (step_reachable C hN i).mono (gap_le C Q)
        · change (switchedGraph σ (expand C Q)).Reachable (ent C i) (extHalf C (i-1))
          simpa using ((step_reachable C hN (i-1)).mono (gap_le C Q)).symm
      · exact ((physical_edge C Q).mpr (Or.inr ⟨_,_,rfl,rfl,hp⟩)).reachable
    · intro v
      exact ⟨(g v,1),(hg v).mono (gap_le C Q)⟩

/-- The circuit-nullity theorem in both directions over the two-element field. -/
theorem det_one_iff_connected {K : ℕ} [NeZero K]
    (s : Fin K → Bool) (R : Finset (Sym2 (Fin K))) (hm : IsMatching R) :
    (signedCrossingMatrix s R).det = 1 ↔ (switchedGraph s R).Preconnected := by
  refine ⟨switched_preconnected_of_det_one s R hm,?_⟩
  intro h
  have hsub := h.subsingleton_connectedComponent
  have hc : Nat.card (switchedGraph s R).ConnectedComponent = 1 := Nat.card_eq_one_iff_unique.mpr
    ⟨hsub,inferInstance⟩
  have hn := (lem_2_2_signed_circuit_nullity_proved s R hm).2
  rw [hc] at hn
  let A := signedCrossingMatrix s R
  change 1 = 1 + f2Nullity A at hn
  have hz : Module.finrank (ZMod 2) A.mulVecLin.ker = 0 := by change f2Nullity _ = 0; omega
  have hk := Submodule.finrank_eq_zero.mp hz
  have hu := Matrix.mulVec_injective_iff_isUnit.mp (show Function.Injective A.mulVec from
    LinearMap.ker_eq_bot.mp hk)
  have hd : A.det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det A).mp hu).ne_zero
  exact (show ∀ z : ZMod 2, z ≠ 0 → z = 1 by decide) _ hd

/-- Exact determinant compression over the actual free circle. -/
theorem det_eq (hN : 2 ≤ N) (hm : IsMatching U) (hd : (signedCrossingMatrix σ U).det = 1)
    (hq : IsMatching Q) (he : IsMatching (expand C Q)) :
    (signedCrossingMatrix σ (expand C Q)).det = (signedCrossingMatrix C.portSign Q).det := by
  have eq := (det_one_iff_connected σ _ he).trans ((preconnected_iff C Q hN hm
    (switched_preconnected_of_det_one _ _ hm hd)).trans (det_one_iff_connected _ _ hq).symm)
  exact (show ∀ a b : ZMod 2, (a = 1 ↔ b = 1) → a = b by decide) _ _ eq

end Bermond.CircleExtend
