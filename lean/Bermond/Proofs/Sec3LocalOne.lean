-- Copyright (C) Dave Goel 2026--now.
-- SPDX-License-Identifier: Apache-2.0
module

public import Bermond.Defs.Stage1

/-! # Neighbors of surviving free ports on a switched circle -/

@[expose] public section

namespace Bermond
namespace LocalOne

open SimpleGraph

variable {L N : ℕ} [NeZero L] [NeZero N] {σ : Fin L → Bool} {U : Finset (Sym2 (Fin L))}

/-- The first original port in the indicated traversal direction. -/
def flank (x : Fin L) (forward : Bool) := if forward then x+1 else x-1

def exitHalf (x : Fin L) (forward : Bool) : HalfEdge L :=
  (x, if forward then 1 else 0)

def entryHalf (x : Fin L) (forward : Bool) : HalfEdge L :=
  (x, if forward then 0 else 1)

private def mid (x : Fin L) (forward : Bool) : HalfEdge L :=
  (if forward then x else x-1, 2)

/-- Internal vertices of a step may be midpoints or matched half-edges. -/
def Allowed (U : Finset (Sym2 (Fin L))) (a : HalfEdge L) : Prop :=
  a.2 = 2 ∨ a.1 ∈ matchingVerts U

private theorem path_two_steps {W : Type*} {G : SimpleGraph W} {s t m d : W}
    (P : W → Prop) (p : G.Walk s t) (hp : p.IsPath) (hst : s ≠ t) (hmt : m ≠ t)
    (hstart : ∀ z, G.Adj s z → z = m ∨ (z ≠ t ∧ ¬ P z))
    (hmid : ∀ z, G.Adj m z → z = s ∨ z = d) (hd : ¬ P d)
    (inside : ∀ z ∈ p.support.tail.dropLast, P z) : t = d := by
  cases p with
  | nil => exact (hst rfl).elim
  | cons h q =>
    obtain rfl | ⟨hne,hbad⟩ := hstart _ h
    · cases q with
      | nil => exact (hmt rfl).elim
      | cons e r =>
        obtain rfl | rfl := hmid _ e
        · exact ((Walk.cons_isPath_iff ..).mp hp |>.2 (by simp)).elim
        · cases r with
          | nil => rfl
          | cons f w =>
            exact (hd (inside _ (by simp [List.dropLast_cons_of_ne_nil]))).elim
    · cases q with
      | nil => exact (hne rfl).elim
      | cons e r => exact (hbad (inside _ (by simp [List.dropLast_cons_of_ne_nil]))).elim

private theorem exit_neighbors {x : Fin L} (hx : x ∉ matchingVerts U) (b : Bool)
    {z : HalfEdge L} (h : (switchedGraph σ U).Adj (exitHalf x b) z) :
    z = mid x b ∨ (z.1 = x ∧ z.2 ≠ 2) := by
  rcases h.2 with ha | ⟨hn,hu | hm⟩
  · left
    cases b <;> simpa [arcAdj,exitHalf,mid] using ha
  · exact Or.inr ⟨hu.1.symm,hn.2⟩
  · exact False.elim (hx (Finset.mem_biUnion.mpr ⟨_,hm.1,by simp [exitHalf]⟩))

private theorem mid_neighbors {x : Fin L} {b : Bool} {z : HalfEdge L}
    (h : (switchedGraph σ U).Adj (mid x b) z) :
    z = exitHalf x b ∨ z = entryHalf (flank x b) b := by
  rcases h.2 with ha | hp
  · cases b <;> simpa [arcAdj,mid,flank,exitHalf,entryHalf,or_comm] using ha
  · exact (hp.1.1 rfl).elim

/-- A step cannot pass through the adjacent original free port. The exact
arrival half-edge records the orientation at the far end of this intact arc. -/
theorem forced_arrival {x : Fin L} {b : Bool} {t : HalfEdge L}
    (hx : x ∉ matchingVerts U) (hf : flank x b ∉ matchingVerts U)
    (hxt : x ≠ t.1) (ht : t.2 ≠ 2)
    (p : (switchedGraph σ U).Walk (exitHalf x b) t) (hp : p.IsPath)
    (inside : ∀ z ∈ p.support.tail.dropLast, Allowed U z) :
    t = entryHalf (flank x b) b := by
  apply path_two_steps (m := mid x b) (Allowed U) p hp
  · exact fun he => hxt (congrArg Prod.fst he)
  · exact fun he => ht (congrArg Prod.snd he.symm)
  · intro z hz
    rcases exit_neighbors hx b hz with h | ⟨h,h2⟩
    · exact Or.inl h
    · exact Or.inr ⟨fun eq => hxt (h.symm.trans (congrArg Prod.fst eq)),
        fun hbad => hbad.elim h2 (by rwa [h])⟩
  · exact fun _ h => mid_neighbors h
  · rintro (h | h)
    · cases b <;> simp [entryHalf] at h
    · exact hf h
  · exact inside

private theorem order_ne_next (circ : SwitchedFreeCircle σ U N) (hN : 2 ≤ N) (i : Fin N) :
    circ.order i ≠ circ.order (i+1) := by
  intro eq
  have h : (1 : Fin N) = 0 := by
    apply add_left_cancel (a := i)
    simpa only [add_zero] using (circ.order.injective eq).symm
  have hh := congrArg Fin.val h
  simp [Nat.mod_eq_of_lt (show 1 < N by omega)] at hh

/-- On an original arc with two free ends, the next port is its old neighbor
and has the same traversal direction on the switched free circle. -/
theorem forced_successor (circ : SwitchedFreeCircle σ U N) (hN : 2 ≤ N) (i : Fin N)
    (hf : flank (circ.order i) (circ.sign i) ∉ matchingVerts U) :
    circ.order (i+1) = flank (circ.order i) (circ.sign i) ∧ circ.sign (i+1) = circ.sign i := by
  obtain ⟨p,hp,_,hinside⟩ := circ.step_path i
  have h := forced_arrival (b := circ.sign i) (t := entryHalf (circ.order (i+1)) (circ.sign (i+1)))
    ((circ.range_eq_free _).mp ⟨_,rfl⟩) hf (order_ne_next circ hN i)
    (by cases circ.sign (i+1) <;> simp [entryHalf]) p hp hinside
  refine ⟨congrArg Prod.fst h,?_⟩
  have hs := congrArg Prod.snd h
  cases a : circ.sign (i+1) <;> cases b : circ.sign i <;> simp_all [entryHalf]

/-- Reversing a step preserves precisely the internal vertices used by
`SwitchedFreeCircle.step_path`. -/
theorem mem_step_interior_reverse {W : Type*} {G : SimpleGraph W} {x y : W}
    (p : G.Walk x y) (z : W) :
    z ∈ p.reverse.support.tail.dropLast ↔ z ∈ p.support.tail.dropLast := by
  rw [Walk.support_reverse,List.tail_reverse,List.dropLast_reverse,List.mem_reverse,List.tail_dropLast]

/-- The same local conclusion holds when walking a step backward from its entry. -/
theorem forced_predecessor (circ : SwitchedFreeCircle σ U N) (hN : 2 ≤ N) (i : Fin N)
    (hf : flank (circ.order (i+1)) (!(circ.sign (i+1))) ∉ matchingVerts U) :
    circ.order i = flank (circ.order (i+1)) (!(circ.sign (i+1))) ∧ circ.sign i = circ.sign (i+1) := by
  obtain ⟨p,hp,_,hinside⟩ := circ.step_path i
  let t := exitHalf (circ.order i) (circ.sign i)
  have hs : exitHalf (circ.order (i+1)) (!(circ.sign (i+1))) =
      entryHalf (circ.order (i+1)) (circ.sign (i+1)) := by
    cases circ.sign (i+1) <;> simp [exitHalf,entryHalf]
  have path : ∃ q : (switchedGraph σ U).Walk (exitHalf (circ.order (i+1)) (!(circ.sign (i+1)))) t,
      q.IsPath ∧ ∀ z ∈ q.support.tail.dropLast, Allowed U z := by
    rw [hs]
    refine ⟨p.reverse,p.isPath_reverse_iff.mpr hp,?_⟩
    intro z hz
    exact hinside z ((mem_step_interior_reverse p z).mp hz)
  obtain ⟨q,hq,hins⟩ := path
  have h := forced_arrival (b := !(circ.sign (i+1))) (t := t)
    ((circ.range_eq_free _).mp ⟨_,rfl⟩) hf (order_ne_next circ hN i).symm
    (by cases h : circ.sign i <;> simp [t,exitHalf,h]) q hq hins
  refine ⟨congrArg Prod.fst h,?_⟩
  have he := congrArg Prod.snd h
  cases a : circ.sign i <;> cases b : circ.sign (i+1) <;> simp_all [t,exitHalf,entryHalf]

end LocalOne

-- Preserve the frozen binder names. The local path argument already works
-- without the ambient length bound or matching hypothesis.
set_option linter.unusedVariables false in
/-- A surviving original four-site test is a strict chord on the switched free circle. -/
theorem lem_3_4_part1_strict_chord_floor_proved {M_len N : ℕ} [NeZero M_len] [NeZero N]
    (hM_len : 4 ≤ M_len) (hN : 4 ≤ N)
    (σ : Fin M_len → Bool) (U : Finset (Sym2 (Fin M_len))) (hU : IsMatching U)
    (circ : SwitchedFreeCircle σ U N)
    (u v : Fin M_len)
    (hnonperim : v ≠ u - 1 ∧ v ≠ u ∧ v ≠ u + 1)
    (hfree : ({u - 1, u, u + 1, v} : Finset (Fin M_len)) ∩ matchingVerts U = ∅) :
    ∃ iu iv : Fin N,
      circ.order iu = u ∧ circ.order iv = v ∧
      ¬ IsPerimeterEdge circ.order s(u, v) := by
  have free {z} (hz : z ∈ ({u-1,u,u+1,v} : Finset (Fin M_len))) : z ∉ matchingVerts U := by
    intro h
    have := Finset.mem_inter.mpr ⟨hz,h⟩
    simp only [hfree,Finset.notMem_empty] at this
  obtain ⟨iu,hu⟩ := (circ.range_eq_free u).mpr (free (by simp))
  obtain ⟨iv,hv⟩ := (circ.range_eq_free v).mpr (free (by simp))
  refine ⟨iu,iv,hu,hv,?_⟩
  rintro ⟨i,eq⟩
  have safe (b : Bool) : LocalOne.flank u b ∉ matchingVerts U := by
    apply free
    cases b <;> simp [LocalOne.flank]
  have strict (b : Bool) : v ≠ LocalOne.flank u b := by
    cases b
    · exact hnonperim.1
    · exact hnonperim.2.2
  rcases Sym2.eq_iff.mp eq with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
  · have h := LocalOne.forced_successor circ (by omega) i (by rw [← h₁]; apply safe)
    exact strict _ (h₂.trans (by simpa only [← h₁] using h.1))
  · have h := LocalOne.forced_predecessor circ (by omega) i (by rw [← h₁]; apply safe)
    exact strict _ (h₂.trans (by simpa only [← h₁] using h.1))

end Bermond
