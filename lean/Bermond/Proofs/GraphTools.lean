-- Copyright (C) Dave Goel 2026--now.
-- SPDX-License-Identifier: Apache-2.0
module

public import Bermond.Defs.Core
public import Bermond.Proofs.Sec6Harvest
public import Mathlib.Combinatorics.Hall.Basic
public import Mathlib.Tactic.Linarith

/-!
# Combinatorial Graph Toolbox: Dirac's Theorem, Hall Matching, Integral Bipartite Flow

Unconditional from-scratch proofs (zero external hypotheses):
- `dirac_hamilton_cycle`: Dirac's theorem (1952) — every simple graph on `n ≥ 3`
  vertices with `∀ v, n ≤ 2 * (G.neighborSet v).ncard` contains a Hamilton cycle;
- `bipartite_hall_matching`: Hall's marriage theorem wrapper for balanced
  bipartite relations;
- `bipartite_integral_regular_flow`: integral `D`-regular capacitated bipartite
  max-flow min-cut via augmenting paths (supporting Lemma 4.1 `lem:port-flow`).
-/

@[expose] public section

namespace Bermond

/-! ## Helper: `ListStep` for Paths and Cycles -/

private def ListStep {V : Type*} (R : V → V → Prop) (L : List V) : Prop :=
  ∀ (i : ℕ) (h : i + 1 < L.length), R (L[i]'(by omega)) (L[i + 1]'h)

private lemma listStep_append {V : Type*} {R : V → V → Prop} {l₁ l₂ : List V}
    (h1 : ListStep R l₁) (h2 : ListStep R l₂)
    (hjoin : ∀ (hne1 : l₁ ≠ []) (hne2 : l₂ ≠ []), R (l₁.getLast hne1) (l₂.head hne2)) :
    ListStep R (l₁ ++ l₂) := by
  intro i hi
  rw [List.length_append] at hi
  by_cases hlt : i + 1 < l₁.length
  · rw [List.getElem_append_left (by omega), List.getElem_append_left hlt]
    exact h1 i hlt
  · by_cases heq : i + 1 = l₁.length
    · have hne1 : l₁ ≠ [] := by intro h; subst h; simp at heq
      have hne2 : l₂ ≠ [] := by intro h; subst h; simp at hi; omega
      have hL : (l₁ ++ l₂)[i]'(by rw [List.length_append]; omega) = l₁.getLast hne1 := by
        rw [List.getElem_append_left (by omega), List.getLast_eq_getElem]; congr 1; omega
      have hR : (l₁ ++ l₂)[i + 1]'(by rw [List.length_append]; omega) = l₂.head hne2 := by
        rw [List.getElem_append_right (by omega), List.head_eq_getElem]; congr 1; omega
      rw [hL, hR]; exact hjoin hne1 hne2
    · rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
      have hstep := h2 (i - l₁.length) (by omega)
      convert hstep using 2; omega

private lemma listStep_reverse {V : Type*} {R : V → V → Prop}
    (hsym : ∀ x y, R x y → R y x) {l : List V} (hl : ListStep R l) :
    ListStep R l.reverse := by
  intro i hi
  rw [List.length_reverse] at hi
  rw [List.getElem_reverse, List.getElem_reverse]
  apply hsym
  have hstep := hl (l.length - 1 - (i + 1)) (by omega)
  convert hstep using 2; omega

private lemma listStep_take {V : Type*} {R : V → V → Prop} {l : List V}
    (hl : ListStep R l) (k : ℕ) : ListStep R (l.take k) := by
  intro i hi
  rw [List.length_take] at hi
  rw [List.getElem_take, List.getElem_take]
  exact hl i (by omega)

private lemma listStep_drop {V : Type*} {R : V → V → Prop} {l : List V}
    (hl : ListStep R l) (k : ℕ) : ListStep R (l.drop k) := by
  intro i hi
  rw [List.length_drop] at hi
  rw [List.getElem_drop, List.getElem_drop]
  have hstep := hl (k + i) (by omega)
  convert hstep using 2

private lemma listStep_cons {V : Type*} {R : V → V → Prop} {a : V} {l : List V}
    (hhead : ∀ hne : l ≠ [], R a (l.head hne)) (hl : ListStep R l) :
    ListStep R (a :: l) := by
  intro i hi
  cases i with
  | zero =>
    have hne : l ≠ [] := by intro h; subst h; simp at hi
    simpa [List.head_eq_getElem] using hhead hne
  | succ j => exact hl j (by simpa using hi)

/-! ## Dirac's Theorem (1952) -/

/-- **Dirac's Theorem (1952)** (cyclic list form): every simple graph `G` on `n ≥ 3`
vertices with `∀ v, n ≤ 2 * (G.neighborSet v).ncard` has a spanning nodup cyclic list
whose consecutive cyclic pairs are adjacent in `G`. -/
theorem dirac_hamilton_list {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hn : 3 ≤ Fintype.card V)
    (hdirac : ∀ v : V, Fintype.card V ≤ 2 * (G.neighborSet v).ncard) :
    ∃ L : List V, L.Nodup ∧ (∀ v : V, v ∈ L) ∧
      ∀ (i : ℕ) (hi : i < L.length),
        G.Adj (L[i]'hi) (L[(i + 1) % L.length]'(Nat.mod_lt _ (by omega))) := by
  classical
  set n := Fintype.card V
  have hdeg_card : ∀ v : V, n ≤ 2 * (Finset.univ.filter fun w => G.Adj v w).card := by
    intro v
    have h := hdirac v
    have hnc : (G.neighborSet v).ncard = (Finset.univ.filter fun w => G.Adj v w).card := by
      rw [Set.ncard_eq_toFinset_card']
      congr 1; ext w; simp
    omega
  -- A valid path is a nonempty nodup list with `ListStep G.Adj P`.
  let IsValidPath (P : List V) : Prop := P ≠ [] ∧ P.Nodup ∧ ListStep G.Adj P
  -- Every valid path has length `≤ n`:
  have hlen_le : ∀ P : List V, IsValidPath P → P.length ≤ n := by
    intro P ⟨_, hnd, _⟩
    rw [← List.toFinset_card_of_nodup hnd]
    exact Finset.card_le_univ _
  -- There exists at least one valid path (a singleton):
  have hex_path : ∃ P : List V, IsValidPath P := by
    have hpos : 0 < Fintype.card V := by omega
    obtain ⟨v₀⟩ := Fintype.card_pos_iff.mp hpos
    exact ⟨[v₀], List.cons_ne_nil _ _, List.nodup_singleton v₀, fun _ h => by simp at h⟩
  -- Pick a valid path `P` of MAXIMUM length among all valid paths:
  have hex_max : ∃ P : List V, IsValidPath P ∧ ∀ P' : List V, IsValidPath P' → P'.length ≤ P.length := by
    let S : Finset ℕ := (Finset.range (n + 1)).filter fun k => ∃ P : List V, IsValidPath P ∧ P.length = k
    obtain ⟨P₀, hP₀⟩ := hex_path
    have hSne : S.Nonempty := ⟨P₀.length, Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hlen_le P₀ hP₀)), P₀, hP₀, rfl⟩⟩
    let M := S.max' hSne
    have hM_mem : M ∈ S := Finset.max'_mem S hSne
    rcases (Finset.mem_filter.mp hM_mem).2 with ⟨P, hP, hPlen⟩
    refine ⟨P, hP, fun P' hP' => ?_⟩
    rw [hPlen]
    exact Finset.le_max' S P'.length (Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hlen_le P' hP')), P', hP', rfl⟩)
  obtain ⟨P, ⟨hPne, hPnd, hPstep⟩, hPmax⟩ := hex_max
  have hPlen_pos : 0 < P.length := List.length_pos_iff.mpr hPne
  -- All neighbors of `P.head` and `P.getLast` lie in `P`:
  have hnbr_head_in : ∀ w : V, G.Adj (P.head hPne) w → w ∈ P := by
    intro w hw
    by_contra hnot
    have hvalid : IsValidPath (w :: P) :=
      ⟨List.cons_ne_nil _ _, List.nodup_cons.mpr ⟨hnot, hPnd⟩,
       listStep_cons (fun _ => hw.symm) hPstep⟩
    have hle := hPmax (w :: P) hvalid
    simp at hle
  have hnbr_last_in : ∀ w : V, G.Adj (P.getLast hPne) w → w ∈ P := by
    intro w hw
    by_contra hnot
    have hvalid : IsValidPath (P ++ [w]) :=
      ⟨List.append_ne_nil_of_left_ne_nil hPne _,
       List.nodup_append.mpr ⟨hPnd, List.nodup_singleton w, fun a ha b hb => by
         simp only [List.mem_singleton] at hb; subst hb; intro heq; exact hnot (heq ▸ ha)⟩,
       listStep_append hPstep (fun _ h => by simp at h) (fun _ _ => by simpa using hw)⟩
    have hle := hPmax (P ++ [w]) hvalid
    simp at hle
  -- `P.length ≥ 3` (in fact `2 * (P.length - 1) ≥ n`, so `P.length ≥ 3`):
  have hPlen_ge : n ≤ 2 * (P.length - 1) := by
    have hsub : (Finset.univ.filter fun w => G.Adj (P.head hPne) w) ⊆ P.toFinset.erase (P.head hPne) := by
      intro w hw
      have hadj : G.Adj (P.head hPne) w := (Finset.mem_filter.mp hw).2
      exact Finset.mem_erase.mpr ⟨(G.ne_of_adj hadj).symm, List.mem_toFinset.mpr (hnbr_head_in w hadj)⟩
    have hcard_le : (Finset.univ.filter fun w => G.Adj (P.head hPne) w).card ≤ P.length - 1 := by
      calc (Finset.univ.filter fun w => G.Adj (P.head hPne) w).card
          ≤ (P.toFinset.erase (P.head hPne)).card := Finset.card_le_card hsub
        _ = P.toFinset.card - 1 := Finset.card_erase_of_mem (List.mem_toFinset.mpr (List.head_mem hPne))
        _ = P.length - 1 := by rw [List.toFinset_card_of_nodup hPnd]
    have hd := hdeg_card (P.head hPne)
    omega
  have hPlen3 : 3 ≤ P.length := by omega
  -- Close `P` into a cycle `Q` on the same vertices via Pigeonhole on `Fin (P.length - 1)`:
  let L1 := P.length - 1
  have hL1_pos : 0 < L1 := by omega
  have hL1_lt_n : L1 < n := by have := hlen_le P ⟨hPne, hPnd, hPstep⟩; omega
  let A : Finset (Fin L1) := Finset.univ.filter fun j => G.Adj (P.head hPne) (P[j.1 + 1]'(by omega))
  let B : Finset (Fin L1) := Finset.univ.filter fun j => G.Adj (P.getLast hPne) (P[j.1]'(by omega))
  have hA_card : (Finset.univ.filter fun w => G.Adj (P.head hPne) w).card ≤ A.card := by
    have hsub : (Finset.univ.filter fun w => G.Adj (P.head hPne) w) ⊆
        A.image (fun j : Fin L1 => P[j.1 + 1]'(by omega)) := by
      intro w hw
      have hadj : G.Adj (P.head hPne) w := (Finset.mem_filter.mp hw).2
      obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp (hnbr_head_in w hadj)
      have hk_ne0 : k ≠ 0 := by
        intro hk0; subst hk0
        rw [← List.head_eq_getElem hPne] at hget
        exact G.loopless.irrefl _ (hget ▸ hadj)
      refine Finset.mem_image.mpr ⟨⟨k - 1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · convert hadj using 1; rw [← hget]; congr 1; dsimp only; omega
      · rw [← hget]; congr 1; dsimp only; omega
    exact le_trans (Finset.card_le_card hsub) Finset.card_image_le
  have hB_card : (Finset.univ.filter fun w => G.Adj (P.getLast hPne) w).card ≤ B.card := by
    have hsub : (Finset.univ.filter fun w => G.Adj (P.getLast hPne) w) ⊆
        B.image (fun j : Fin L1 => P[j.1]'(by omega)) := by
      intro w hw
      have hadj : G.Adj (P.getLast hPne) w := (Finset.mem_filter.mp hw).2
      obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp (hnbr_last_in w hadj)
      have hk_ne : k ≠ P.length - 1 := by
        intro hkl; subst hkl
        rw [← List.getLast_eq_getElem hPne] at hget
        exact G.loopless.irrefl _ (hget ▸ hadj)
      refine Finset.mem_image.mpr ⟨⟨k, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · rwa [hget]
      · exact hget
    exact le_trans (Finset.card_le_card hsub) Finset.card_image_le
  have hAB_inter : (A ∩ B).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hdisj : Disjoint A B := Finset.disjoint_iff_inter_eq_empty.mpr hemp
    have hle : A.card + B.card ≤ L1 := by
      rw [← Finset.card_union_of_disjoint hdisj]
      simpa using Finset.card_le_univ (A ∪ B)
    have hd1 := hdeg_card (P.head hPne)
    have hd2 := hdeg_card (P.getLast hPne)
    omega
  obtain ⟨j, hj⟩ := hAB_inter
  have hjA : G.Adj (P.head hPne) (P[j.1 + 1]'(by omega)) := (Finset.mem_filter.mp (Finset.mem_inter.mp hj).1).2
  have hjB : G.Adj (P.getLast hPne) (P[j.1]'(by omega)) := (Finset.mem_filter.mp (Finset.mem_inter.mp hj).2).2
  have hj_lt : j.1 < L1 := j.2
  -- Form the closed cycle `Q := (P.take (j + 1)).reverse ++ P.drop (j + 1)` on the exact same vertices!
  let Q : List V := (P.take (j.1 + 1)).reverse ++ P.drop (j.1 + 1)
  have hQ_len : Q.length = P.length := by
    simp only [Q, List.length_append, List.length_reverse, List.length_take, List.length_drop]; omega
  have hQ_ne : Q ≠ [] := fun h => hPne (List.eq_nil_of_length_eq_zero (by rw [← hQ_len, h]; rfl))
  have hQ_perm : Q.Perm P := by
    have h1 : (P.take (j.1 + 1)).reverse.Perm (P.take (j.1 + 1)) := List.reverse_perm _
    have h2 : Q.Perm (P.take (j.1 + 1) ++ P.drop (j.1 + 1)) := h1.append_right _
    rwa [List.take_append_drop] at h2
  have hQ_nd : Q.Nodup := hQ_perm.nodup_iff.mpr hPnd
  have hQ_step : ListStep G.Adj Q := by
    apply listStep_append
    · exact listStep_reverse (fun _ _ h => h.symm) (listStep_take hPstep (j.1 + 1))
    · exact listStep_drop hPstep (j.1 + 1)
    · intro hne1 hne2
      have hL : (P.take (j.1 + 1)).reverse.getLast hne1 = P.head hPne := by
        rw [List.getLast_reverse, List.head_eq_getElem, List.head_eq_getElem, List.getElem_take]
      have hR : (P.drop (j.1 + 1)).head hne2 = P[j.1 + 1]'(by omega) := by
        rw [List.head_eq_getElem, List.getElem_drop]
      rw [hL, hR]; exact hjA
  have hQ_wrap : G.Adj (Q.getLast hQ_ne) (Q.head hQ_ne) := by
    have hne1 : (P.take (j.1 + 1)).reverse ≠ [] := by
      intro h; have h0 := congrArg List.length h
      rw [List.length_reverse, List.length_take, List.length_nil] at h0; omega
    have hne2 : P.drop (j.1 + 1) ≠ [] := by
      intro h; have := congrArg List.length h; simp at this; omega
    have hL : Q.getLast hQ_ne = P.getLast hPne := by
      rw [show Q.getLast hQ_ne = (P.drop (j.1 + 1)).getLast hne2 from List.getLast_append_of_ne_nil _ hne2]
      rw [List.getLast_eq_getElem, List.getLast_eq_getElem, List.getElem_drop]
      congr 1; simp; omega
    have hR : Q.head hQ_ne = P[j.1]'(by omega) := by
      rw [show Q.head hQ_ne = (P.take (j.1 + 1)).reverse.head hne1 from List.head_append_of_ne_nil hne1]
      rw [List.head_reverse, List.getLast_eq_getElem, List.getElem_take]
      congr 1; simp; omega
    rw [hL, hR]; exact hjB
  -- Claim 3: `Q` spans `V` (`∀ w : V, w ∈ Q`)!
  have hQ_mem : ∀ w : V, w ∈ Q := by
    intro w
    by_contra hw_not
    -- `w` has a neighbor `u ∈ Q` because `deg(w) ≥ n / 2` and `|V \ Q| = n - Q.length < n / 2`!
    have hex_nbr : ∃ u ∈ Q, G.Adj w u := by
      by_contra hnone
      push Not at hnone
      have hsub : (Finset.univ.filter fun u => G.Adj w u) ⊆ (Finset.univ \ Q.toFinset).erase w := by
        intro u hu
        have hadj : G.Adj w u := (Finset.mem_filter.mp hu).2
        refine Finset.mem_erase.mpr ⟨(G.ne_of_adj hadj).symm, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ?_⟩⟩
        intro huQ
        exact hnone u (List.mem_toFinset.mp huQ) hadj
      have hcard_le : (Finset.univ.filter fun u => G.Adj w u).card ≤ n - Q.length - 1 := by
        calc (Finset.univ.filter fun u => G.Adj w u).card
            ≤ ((Finset.univ \ Q.toFinset).erase w).card := Finset.card_le_card hsub
          _ = (Finset.univ \ Q.toFinset).card - 1 := Finset.card_erase_of_mem
              (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h => hw_not (List.mem_toFinset.mp h)⟩)
          _ = n - Q.length - 1 := by
              rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
                List.toFinset_card_of_nodup hQ_nd]
      have hdw := hdeg_card w
      omega
    obtain ⟨u, huQ, hwu⟩ := hex_nbr
    obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp huQ
    -- Rotate `Q` to start at `Q[k] = u`, then prepend `w`: valid path of length `Q.length + 1 > P.length`!
    let Qrot : List V := Q.drop k ++ Q.take k
    have hQrot_perm : Qrot.Perm Q := List.perm_append_comm.trans (by rw [List.take_append_drop])
    have hQrot_nd : Qrot.Nodup := hQrot_perm.nodup_iff.mpr hQ_nd
    have hQrot_ne : Qrot ≠ [] := by
      intro h; have := congrArg List.length h
      simp [Qrot] at this; omega
    have hQrot_head : Qrot.head hQrot_ne = u := by
      have hne_d : Q.drop k ≠ [] := by intro h; have := congrArg List.length h; simp at this; omega
      rw [show Qrot.head hQrot_ne = (Q.drop k).head hne_d from List.head_append_of_ne_nil hne_d]
      rw [List.head_eq_getElem, List.getElem_drop]; simpa using hget
    have hQrot_step : ListStep G.Adj Qrot := by
      apply listStep_append (listStep_drop hQ_step k) (listStep_take hQ_step k)
      intro hne1 hne2
      have hL : (Q.drop k).getLast hne1 = Q.getLast hQ_ne := by
        rw [List.getLast_eq_getElem, List.getLast_eq_getElem, List.getElem_drop]
        congr 1; simp; omega
      have hR : (Q.take k).head hne2 = Q.head hQ_ne := by
        rw [List.head_eq_getElem, List.head_eq_getElem, List.getElem_take]
      rw [hL, hR]; exact hQ_wrap
    have hvalid : IsValidPath (w :: Qrot) :=
      ⟨List.cons_ne_nil _ _,
       List.nodup_cons.mpr ⟨fun hw => hw_not (hQrot_perm.subset hw), hQrot_nd⟩,
       listStep_cons (fun _ => hQrot_head ▸ hwu) hQrot_step⟩
    have hle := hPmax (w :: Qrot) hvalid
    have hQrot_len : Qrot.length = Q.length := hQrot_perm.length_eq
    simp only [List.length_cons, hQrot_len, hQ_len] at hle
    omega
  refine ⟨Q, hQ_nd, hQ_mem, fun i hi => ?_⟩
  by_cases hlt : i + 1 < Q.length
  · have hmod : (i + 1) % Q.length = i + 1 := Nat.mod_eq_of_lt hlt
    have hg2 : Q[(i + 1) % Q.length]'(Nat.mod_lt _ (by omega)) = Q[i + 1]'hlt := by
      congr 1
    rw [hg2]; exact hQ_step i hlt
  · have hi_last : i = Q.length - 1 := by omega
    have hmod : (i + 1) % Q.length = 0 := by
      have : i + 1 = Q.length := by omega
      rw [this, Nat.mod_self]
    have hg1 : Q[i]'hi = Q.getLast hQ_ne := by rw [List.getLast_eq_getElem]; congr 1
    have hg2 : Q[(i + 1) % Q.length]'(Nat.mod_lt _ (by omega)) = Q.head hQ_ne := by
      rw [List.head_eq_getElem]; congr 1
    rw [hg1, hg2]; exact hQ_wrap

/-- **Dirac's Theorem (1952)** (subgraph form): every simple graph `G` on `n ≥ 3`
vertices with `∀ v, n ≤ 2 * (G.neighborSet v).ncard` contains a Hamilton cycle subgraph. -/
theorem dirac_hamilton_cycle {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hn : 3 ≤ Fintype.card V)
    (hdirac : ∀ v : V, Fintype.card V ≤ 2 * (G.neighborSet v).ncard) :
    ∃ C : SimpleGraph V, C ≤ G ∧ IsHamiltonCycleGraph C := by
  obtain ⟨L, hnd, hmem, hstep⟩ := dirac_hamilton_list G hn hdirac
  have hlen : L.length = Fintype.card V := by
    have hto : L.toFinset = Finset.univ := by ext v; simp [hmem v]
    rw [← List.toFinset_card_of_nodup hnd, hto, Finset.card_univ]
  have : NeZero L.length := ⟨by omega⟩
  have hstep_fin : ∀ i : Fin L.length, G.Adj (L.get i) (L.get (i + 1)) := by
    intro i
    have h1 : (1 : Fin L.length).1 = 1 := by change 1 % L.length = 1; exact Nat.mod_eq_of_lt (by omega)
    have hsucc : (i + 1).1 = (i.1 + 1) % L.length := by rw [Fin.val_add, h1]
    have hg1 : L.get i = L[i.1]'i.2 := rfl
    have hg2 : L.get (i + 1) = L[(i.1 + 1) % L.length]'(Nat.mod_lt _ (by omega)) := by
      simp [List.get_eq_getElem, hsucc]
    rw [hg1, hg2]; exact hstep i.1 i.2
  have hget_inj : Function.Injective L.get := List.nodup_iff_injective_get.mp hnd
  let C : SimpleGraph V := {
    Adj := fun u v => ∃ i : Fin L.length, (u = L.get i ∧ v = L.get (i + 1)) ∨ (u = L.get (i + 1) ∧ v = L.get i)
    symm := ⟨fun _ _ ⟨i, h⟩ => ⟨i, h.elim (fun ⟨h1, h2⟩ => Or.inr ⟨h2, h1⟩) (fun ⟨h1, h2⟩ => Or.inl ⟨h2, h1⟩)⟩⟩
    loopless := ⟨fun u ⟨i, h⟩ => by
      rcases h with ⟨rfl, h2⟩ | ⟨rfl, h2⟩
      · exact G.loopless.irrefl _ (h2 ▸ hstep_fin i)
      · exact G.loopless.irrefl _ (h2.symm ▸ hstep_fin i)⟩
  }
  have hCle : C ≤ G := by
    rintro u v ⟨i, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact hstep_fin i
    · exact (hstep_fin i).symm
  refine ⟨C, hCle, isHamiltonCycleGraph_of_list L hn hnd hmem ?_⟩
  intro i j
  have h1 : (1 : Fin L.length).1 = 1 := by change 1 % L.length = 1; exact Nat.mod_eq_of_lt (by omega)
  have hcyc_iff : (SimpleGraph.cycleGraph L.length).Adj i j ↔ j = i + 1 ∨ i = j + 1 := by
    obtain ⟨k, hk⟩ : ∃ k, L.length = k + 2 := ⟨L.length - 2, by omega⟩
    have hsub : ∀ {m : ℕ} [NeZero m] (hm : m = k + 2) (a b : Fin m),
        (SimpleGraph.cycleGraph m).Adj a b ↔ b = a + 1 ∨ a = b + 1 := by
      intro m _ hm; subst hm; intro a b
      rw [SimpleGraph.cycleGraph_adj]
      constructor
      · rintro (h | h)
        · right; have := congrArg (fun x => x + b) h; simpa [sub_add_cancel, add_comm] using this
        · left; have := congrArg (fun x => x + a) h; simpa [sub_add_cancel, add_comm] using this
      · rintro (rfl | rfl)
        · right; simp
        · left; simp
    exact hsub hk i j
  rw [hcyc_iff]
  constructor
  · rintro ⟨t, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
    · left; rw [hget_inj h1, hget_inj h2]
    · right; rw [hget_inj h1, hget_inj h2]
  · rintro (rfl | rfl)
    · exact ⟨i, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨j, Or.inr ⟨rfl, rfl⟩⟩

/-! ## Hall's Marriage Theorem Wrapper -/

/-- Balanced bipartite Hall matching: if `|A| = |B|` and every `S ⊆ A` has at least
`|S|` neighbors in `B`, then there exists a bijection `f : A ≃ B` with `∀ a, R a (f a)`. -/
theorem bipartite_hall_matching {A B : Type*} [Fintype A] [Fintype B] [DecidableEq B]
    (hcard : Fintype.card A = Fintype.card B) (R : A → B → Prop)
    (hhall : ∀ S : Finset A,
      letI := Classical.decPred fun b : B => ∃ a ∈ S, R a b
      S.card ≤ (Finset.univ.filter fun b : B => ∃ a ∈ S, R a b).card) :
    ∃ f : A ≃ B, ∀ a : A, R a (f a) := by
  classical
  let t : A → Finset B := fun a => Finset.univ.filter fun b => R a b
  have hcond : ∀ s : Finset A, s.card ≤ (s.biUnion t).card := by
    intro s
    have heq : s.biUnion t = Finset.univ.filter fun b : B => ∃ a ∈ s, R a b := by
      ext b; simp [t]
    rw [heq]
    have h := hhall s
    have hcard_eq : (Finset.univ.filter fun b : B => ∃ a ∈ s, R a b).card =
        (@Finset.filter B (fun b : B => ∃ a ∈ s, R a b) (Classical.decPred _) Finset.univ).card := by
      congr 1; ext b; simp
    rwa [hcard_eq]
  obtain ⟨g, hginj, hgt⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective t).mp hcond
  have hbij : Function.Bijective g :=
    (Fintype.bijective_iff_injective_and_card g).mpr ⟨hginj, hcard⟩
  refine ⟨Equiv.ofBijective g hbij, fun a => ?_⟩
  have hmem : g a ∈ t a := hgt a
  exact (Finset.mem_filter.mp hmem).2

/-! ## Integral `D`-Regular Capacitated Bipartite Max-Flow Min-Cut -/

/-- **Integral `D`-regular bipartite max-flow min-cut:**
Given equinumerous finite parts `A, C'`, integer capacities `cap : A → C' → ℕ`,
and target degree `D : ℕ`, if every cut `(S, T)` satisfies
`D * |S| ≤ D * |T| + ∑_{a ∈ S, c ∉ T} cap a c`,
then there exists an integral flow `f : A → C' → ℕ` with `f a c ≤ cap a c`,
`∀ a, ∑ c, f a c = D`, and `∀ c, ∑ a, f a c = D`. -/
theorem bipartite_integral_regular_flow {A C' : Type*}
    [Fintype A] [Fintype C'] [DecidableEq A] [DecidableEq C']
    (hcard : Fintype.card A = Fintype.card C')
    (cap : A → C' → ℕ) (D : ℕ)
    (hcut : ∀ (S : Finset A) (T : Finset C'),
      D * S.card ≤ D * T.card + ∑ a ∈ S, ∑ c ∈ Finset.univ \ T, cap a c) :
    ∃ f : A → C' → ℕ,
      (∀ a c, f a c ≤ cap a c) ∧
      (∀ a : A, ∑ c : C', f a c = D) ∧
      (∀ c : C', ∑ a : A, f a c = D) := by
  classical
  let IsValid (f : A → C' → ℕ) : Prop :=
    (∀ a c, f a c ≤ cap a c) ∧ (∀ a, ∑ c, f a c ≤ D) ∧ (∀ c, ∑ a, f a c ≤ D)
  let tot (f : A → C' → ℕ) : ℕ := ∑ a : A, ∑ c : C', f a c
  have htot_le : ∀ f, IsValid f → tot f ≤ D * Fintype.card A := by
    intro f ⟨_, hrow, _⟩
    calc tot f = ∑ a : A, ∑ c : C', f a c := rfl
      _ ≤ ∑ _a : A, D := Finset.sum_le_sum fun a _ => hrow a
      _ = D * Fintype.card A := by simp [mul_comm]
  -- Augmenting step: if `IsValid f` and `tot f < D * |A|`, there exists `f'` with `IsValid f'` and `tot f' = tot f + 1`.
  have haug : ∀ f, IsValid f → tot f < D * Fintype.card A →
      ∃ f', IsValid f' ∧ tot f' = tot f + 1 := by
    intro f ⟨hcap, hrow, hcol⟩ hlt
    let Res : (A ⊕ C') → (A ⊕ C') → Prop := fun x y =>
      match x, y with
      | Sum.inl a, Sum.inr c => f a c < cap a c
      | Sum.inr c, Sum.inl a => 0 < f a c
      | _, _ => False
    let UnsatA : Finset A := Finset.univ.filter fun a => ∑ c, f a c < D
    have hUnsatA_ne : UnsatA.Nonempty := by
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty] at hemp
      have hall : ∀ a : A, ∑ c, f a c = D := by
        intro a
        have hnot : a ∉ UnsatA := hemp ▸ Finset.notMem_empty a
        simp only [UnsatA, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hnot
        exact le_antisymm (hrow a) hnot
      have htot_eq : tot f = D * Fintype.card A := by
        simp [tot, hall, mul_comm]
      omega
    let RA : Finset A := Finset.univ.filter fun a =>
      ∃ a₀ ∈ UnsatA, Relation.ReflTransGen Res (Sum.inl a₀) (Sum.inl a)
    let RC : Finset C' := Finset.univ.filter fun c =>
      ∃ a₀ ∈ UnsatA, Relation.ReflTransGen Res (Sum.inl a₀) (Sum.inr c)
    -- If NO vertex of `RC` is unsaturated, `(RA, RC)` violates `hcut`!
    have hex_unsatC : ∃ c₁ ∈ RC, ∑ a, f a c₁ < D := by
      by_contra hnone
      push Not at hnone
      have hcol_RC : ∀ c ∈ RC, ∑ a, f a c = D :=
        fun c hc => le_antisymm (hcol c) (hnone c hc)
      have hfull : ∀ a ∈ RA, ∀ c ∉ RC, f a c = cap a c := by
        intro a ha c hc
        by_contra hne
        have hlt_c : f a c < cap a c := lt_of_le_of_ne (hcap a c) hne
        rcases (Finset.mem_filter.mp ha).2 with ⟨a₀, ha₀, hreach⟩
        apply hc
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, a₀, ha₀,
          Relation.ReflTransGen.tail hreach hlt_c⟩
      have hzero : ∀ a ∉ RA, ∀ c ∈ RC, f a c = 0 := by
        intro a ha c hc
        by_contra hne
        have hpos_f : 0 < f a c := Nat.pos_of_ne_zero hne
        rcases (Finset.mem_filter.mp hc).2 with ⟨a₀, ha₀, hreach⟩
        apply ha
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, a₀, ha₀,
          Relation.ReflTransGen.tail hreach hpos_f⟩
      have hsum_RC : D * RC.card = ∑ a ∈ RA, ∑ c ∈ RC, f a c := by
        calc D * RC.card = ∑ c ∈ RC, D := by simp [mul_comm]
          _ = ∑ c ∈ RC, ∑ a : A, f a c := Finset.sum_congr rfl fun c hc => (hcol_RC c hc).symm
          _ = ∑ c ∈ RC, ∑ a ∈ RA, f a c := by
              refine Finset.sum_congr rfl fun c hc => (Finset.sum_subset (Finset.subset_univ RA) ?_).symm
              intro a _ ha; exact hzero a ha c hc
          _ = ∑ a ∈ RA, ∑ c ∈ RC, f a c := Finset.sum_comm
      have hsum_RA_lt : ∑ a ∈ RA, ∑ c : C', f a c < D * RA.card := by
        obtain ⟨a₀, ha₀⟩ := hUnsatA_ne
        have ha₀_RA : a₀ ∈ RA := Finset.mem_filter.mpr ⟨Finset.mem_univ _, a₀, ha₀, Relation.ReflTransGen.refl⟩
        have hlt₀ : ∑ c, f a₀ c < D := (Finset.mem_filter.mp ha₀).2
        calc ∑ a ∈ RA, ∑ c : C', f a c
            < ∑ _a ∈ RA, D := Finset.sum_lt_sum (fun a _ => hrow a) ⟨a₀, ha₀_RA, hlt₀⟩
          _ = D * RA.card := by simp [mul_comm]
      have hsplit_RA : ∑ a ∈ RA, ∑ c : C', f a c =
          (∑ a ∈ RA, ∑ c ∈ RC, f a c) + ∑ a ∈ RA, ∑ c ∈ Finset.univ \ RC, cap a c := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun a ha => ?_
        have hpart : (∑ c ∈ RC, f a c) + ∑ c ∈ Finset.univ \ RC, f a c = ∑ c : C', f a c := by
          rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset (Finset.subset_univ RC)]
        rw [← hpart]
        congr 1
        refine Finset.sum_congr rfl fun c hc => hfull a ha c (Finset.mem_sdiff.mp hc).2
      have hcut_RA := hcut RA RC
      omega
    obtain ⟨c₁, hc₁_RC, hc₁_lt⟩ := hex_unsatC
    rcases (Finset.mem_filter.mp hc₁_RC).2 with ⟨a₀, ha₀_Unsat, hreach⟩
    -- Extract a shortest (hence `Nodup`) residual list from `Sum.inl a₀` to `Sum.inr c₁`:
    have hex_list : ∃ (P : List (A ⊕ C')) (hne : P ≠ []), P.Nodup ∧ ListStep Res P ∧
        P.head hne = Sum.inl a₀ ∧ P.getLast hne = Sum.inr c₁ := by
      -- First build ANY list from `hreach`:
      have hwalk : ∀ y, Relation.ReflTransGen Res (Sum.inl a₀) y →
          ∃ P : List (A ⊕ C'), ∃ hne : P ≠ [], ListStep Res P ∧
            P.head hne = Sum.inl a₀ ∧ P.getLast hne = y := by
        intro y hy
        induction hy with
        | refl => exact ⟨[Sum.inl a₀], List.cons_ne_nil _ _, fun _ h => by simp at h, rfl, rfl⟩
        | @tail b c _ hbc ih =>
          rcases ih with ⟨P, hne, hst, hhd, hlst⟩
          refine ⟨P ++ [c], List.append_ne_nil_of_left_ne_nil hne _,
            listStep_append hst (fun _ h => by simp at h) (fun _ _ => by rw [hlst]; simpa using hbc),
            by rw [List.head_append_of_ne_nil hne, hhd], by simp⟩
      obtain ⟨P₀, hne₀, hst₀, hhd₀, hlst₀⟩ := hwalk (Sum.inr c₁) hreach
      -- Shorten any non-nodup list by removing a repeated sub-loop (induction on `P.length`):
      have hshort : ∀ k : ℕ, ∀ P : List (A ⊕ C'), P.length ≤ k →
          ∀ hne : P ≠ [], ListStep Res P → P.head hne = Sum.inl a₀ → P.getLast hne = Sum.inr c₁ →
          ∃ Q : List (A ⊕ C'), ∃ hneQ : Q ≠ [], Q.Nodup ∧ ListStep Res Q ∧
            Q.head hneQ = Sum.inl a₀ ∧ Q.getLast hneQ = Sum.inr c₁ := by
        intro k
        induction k with
        | zero => intro P hlen hne; exfalso; exact hne (List.eq_nil_of_length_eq_zero (by omega))
        | succ k ih =>
          intro P hlen hne hst hhd hlst
          by_cases hnd : P.Nodup
          · exact ⟨P, hne, hnd, hst, hhd, hlst⟩
          · -- Not nodup ⇒ `∃ i < j < P.length, P[i] = P[j]`, cut `(i, j]` to get strictly shorter `P'`!
            have hex_dup : ∃ (i j : ℕ) (hij : i < j) (hj : j < P.length), P[i]'(by omega) = P[j]'hj := by
              rw [List.nodup_iff_injective_get] at hnd
              unfold Function.Injective at hnd
              push Not at hnd
              rcases hnd with ⟨i, j, heq, hneij⟩
              by_cases hltij : i.1 < j.1
              · exact ⟨i.1, j.1, hltij, j.2, heq⟩
              · exact ⟨j.1, i.1, by have : i.1 ≠ j.1 := fun h => hneij (Fin.ext h); omega, i.2, heq.symm⟩
            obtain ⟨i, j, hij, hj, hPij⟩ := hex_dup
            let P' : List (A ⊕ C') := P.take i ++ P.drop j
            have hne' : P' ≠ [] := by
              intro h; have := congrArg List.length h; simp [P'] at this; omega
            have hlen' : P'.length ≤ k := by simp [P']; omega
            have hst' : ListStep Res P' := by
              apply listStep_append (listStep_take hst i) (listStep_drop hst j)
              intro h1 h2
              have hL : (P.take i).getLast h1 = P[i - 1]'(by omega) := by
                rw [List.getLast_eq_getElem, List.getElem_take]; congr 1; simp; omega
              have hR : (P.drop j).head h2 = P[j]'hj := by
                rw [List.head_eq_getElem, List.getElem_drop]; congr 1
              rw [hL, hR, ← hPij]
              have hipos : 0 < i := by
                by_contra h0; have : i = 0 := by omega
                subst this; simp at h1
              have hstep := hst (i - 1) (by omega)
              convert hstep using 2; omega
            have hhd' : P'.head hne' = Sum.inl a₀ := by
              by_cases hi0 : i = 0
              · subst hi0
                have hdrop : P' = P.drop j := by simp [P']
                rw [List.head_eq_getElem]
                have : P'[0]'(List.length_pos_iff.mpr hne') = P[j]'hj := by simp [P']
                rw [this, ← hPij, ← List.head_eq_getElem hne, hhd]
              · have hne1 : P.take i ≠ [] := by
                  intro h; have hlen0 := congrArg List.length h
                  rw [List.length_take, List.length_nil] at hlen0; omega
                rw [show P'.head hne' = (P.take i).head hne1 from List.head_append_of_ne_nil hne1]
                rw [List.head_eq_getElem, List.getElem_take, ← List.head_eq_getElem hne, hhd]
            have hlst' : P'.getLast hne' = Sum.inr c₁ := by
              have hne2 : P.drop j ≠ [] := by intro h; have := congrArg List.length h; simp at this; omega
              rw [show P'.getLast hne' = (P.drop j).getLast hne2 from List.getLast_append_of_ne_nil _ hne2]
              rw [List.getLast_eq_getElem, List.getElem_drop]
              have heq : j + ((P.drop j).length - 1) = P.length - 1 := by simp; omega
              rw [← hlst, List.getLast_eq_getElem]; congr 1
            exact ih P' hlen' hne' hst' hhd' hlst'
      obtain ⟨Q, hneQ, hndQ, hstQ, hhdQ, hlstQ⟩ := hshort P₀.length P₀ (le_refl _) hne₀ hst₀ hhd₀ hlst₀
      exact ⟨Q, hneQ, hndQ, hstQ, hhdQ, hlstQ⟩
    obtain ⟨P, hPne, hPnd, hPstep, hPhd, hPlst⟩ := hex_list
    -- Define the indicator of forward `(inl a → inr c)` and backward `(inr c → inl a)` steps in `P`:
    let isFwd (a : A) (c : C') : Prop :=
      ∃ (k : ℕ) (hk : k + 1 < P.length), P[k]'(by omega) = Sum.inl a ∧ P[k + 1]'hk = Sum.inr c
    let isBwd (a : A) (c : C') : Prop :=
      ∃ (k : ℕ) (hk : k + 1 < P.length), P[k]'(by omega) = Sum.inr c ∧ P[k + 1]'hk = Sum.inl a
    have hP_inj : ∀ {i j : ℕ} (hi : i < P.length) (hj : j < P.length),
        P[i]'hi = P[j]'hj → i = j := fun {i j} hi hj heq =>
      congrArg Fin.val (List.nodup_iff_injective_getElem.mp hPnd (a₁ := ⟨i, hi⟩) (a₂ := ⟨j, hj⟩) heq)
    -- Because `P` is `Nodup`, `isFwd a c` and `isBwd a c` are mutually exclusive!
    have hnot_both : ∀ a c, ¬ (isFwd a c ∧ isBwd a c) := by
      rintro a c ⟨⟨k₁, hk₁, ha₁, hc₁⟩, ⟨k₂, hk₂, hc₂, ha₂⟩⟩
      have hka : k₁ = k₂ + 1 := hP_inj (by omega) hk₂ (ha₁.trans ha₂.symm)
      have hkc : k₁ + 1 = k₂ := hP_inj hk₁ (by omega) (hc₁.trans hc₂.symm)
      omega
    -- Define the augmented flow `f'`:
    let f' : A → C' → ℕ := fun a c =>
      if isFwd a c then f a c + 1
      else if isBwd a c then f a c - 1
      else f a c
    have hcap' : ∀ a c, f' a c ≤ cap a c := by
      intro a c; unfold f'
      split_ifs with hf hb
      · rcases hf with ⟨k, hk, ha, hc⟩
        have hstep := hPstep k hk; rw [ha, hc] at hstep; exact hstep
      · exact le_trans (Nat.sub_le _ 1) (hcap a c)
      · exact hcap a c
    -- Track net change at every `a : A` and every `c : C'` using `P`'s nodup alternation:
    have hf_step_val : ∀ a c, (f' a c : ℤ) - (f a c : ℤ) =
        (if isFwd a c then 1 else 0) - (if isBwd a c then 1 else 0) := by
      intro a c; unfold f'
      by_cases hf : isFwd a c
      · have hnb : ¬ isBwd a c := fun hb => hnot_both a c ⟨hf, hb⟩
        simp only [hf, hnb, ↓reduceIte]; omega
      · by_cases hb : isBwd a c
        · have hpos : 0 < f a c := by
            rcases hb with ⟨k, hk, hc, ha⟩
            have hstep := hPstep k hk; rw [hc, ha] at hstep; exact hstep
          simp only [hf, hb, ↓reduceIte]; omega
        · simp only [hf, hb, ↓reduceIte]; omega
    -- At each `a : A`: `isFwd a c` holds for a unique `c` iff `Sum.inl a ∈ P` (since `P` ends at `Sum.inr c₁`),
    -- and `isBwd a c` holds for a unique `c` iff `Sum.inl a ∈ P ∧ a ≠ a₀` (since `P` starts at `Sum.inl a₀`)!
    have hrow_diff : ∀ a : A, (∑ c : C', (f' a c : ℤ)) - (∑ c : C', (f a c : ℤ)) =
        if a = a₀ then 1 else 0 := by
      intro a
      rw [← Finset.sum_sub_distrib]
      simp_rw [hf_step_val]
      rw [Finset.sum_sub_distrib]
      have hfwd_sum : (∑ c : C', (if isFwd a c then (1 : ℤ) else 0)) = if Sum.inl a ∈ P then 1 else 0 := by
        by_cases hm : Sum.inl a ∈ P
        · obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp hm
          have hklast : k + 1 < P.length := by
            by_contra hge
            have hkeq : k = P.length - 1 := by omega
            have h1 : P.getLast hPne = Sum.inl a := by rw [List.getLast_eq_getElem]; simpa [hkeq] using hget
            rw [hPlst] at h1; cases h1
          have hstep := hPstep k hklast
          rw [hget] at hstep
          rcases hnext : P[k + 1]'hklast with a' | c'
          · rw [hnext] at hstep; exact hstep.elim
          · have huniq : ∀ c : C', isFwd a c ↔ c = c' := by
              intro c; constructor
              · rintro ⟨k', hk', ha', hc'⟩
                have hkeq : k' = k := hP_inj (by omega) hk (ha'.trans hget.symm)
                subst hkeq; exact Sum.inr.inj (hc'.symm.trans hnext)
              · rintro rfl; exact ⟨k, hklast, hget, hnext⟩
            simp only [hm, ↓reduceIte, huniq, Finset.sum_ite_eq', Finset.mem_univ]
        · have hnone : ∀ c : C', ¬ isFwd a c := fun c ⟨k, hk, ha, _⟩ => hm (ha ▸ List.getElem_mem _)
          simp [hm, hnone]
      have hbwd_sum : (∑ c : C', (if isBwd a c then (1 : ℤ) else 0)) =
          if Sum.inl a ∈ P ∧ a ≠ a₀ then 1 else 0 := by
        by_cases hm : Sum.inl a ∈ P ∧ a ≠ a₀
        · obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp hm.1
          have hk0 : 0 < k := by
            by_contra h0
            have hk_eq : k = 0 := by omega
            subst hk_eq
            have h1 : P.head hPne = Sum.inl a := by rw [List.head_eq_getElem]; exact hget
            rw [hPhd] at h1; exact hm.2 (Sum.inl.inj h1).symm
          have hstep := hPstep (k - 1) (by omega)
          have hget' : P[k - 1 + 1]'(by omega) = Sum.inl a := by convert hget using 2; omega
          rw [hget'] at hstep
          rcases hprev : P[k - 1]'(by omega) with a' | c'
          · rw [hprev] at hstep; exact hstep.elim
          · have huniq : ∀ c : C', isBwd a c ↔ c = c' := by
              intro c; constructor
              · rintro ⟨k', hk', hc', ha'⟩
                have hkeq : k' + 1 = k := hP_inj hk' hk (ha'.trans hget.symm)
                have hkeq' : k' = k - 1 := by omega
                subst hkeq'; exact Sum.inr.inj (hc'.symm.trans hprev)
              · rintro rfl; exact ⟨k - 1, by omega, hprev, hget'⟩
            simp [hm, huniq]
        · have hnone : ∀ c : C', ¬ isBwd a c := by
            intro c ⟨k, hk, _, ha⟩
            have hmem : Sum.inl a ∈ P := ha ▸ List.getElem_mem _
            have ha0 : a = a₀ := by by_contra hne; exact hm ⟨hmem, hne⟩
            subst ha0
            have h0 : P[0]'(List.length_pos_iff.mpr hPne) = Sum.inl a := by rw [← List.head_eq_getElem hPne, hPhd]
            have := hP_inj hk (List.length_pos_iff.mpr hPne) (ha.trans h0.symm)
            omega
          simp [hm, hnone]
      rw [hfwd_sum, hbwd_sum]
      by_cases ha0 : a = a₀
      · subst ha0
        have hm : Sum.inl a ∈ P := hPhd ▸ List.head_mem hPne
        simp [hm]
      · by_cases hm : Sum.inl a ∈ P <;> simp [ha0, hm]
    have hcol_diff : ∀ c : C', (∑ a : A, (f' a c : ℤ)) - (∑ a : A, (f a c : ℤ)) =
        if c = c₁ then 1 else 0 := by
      intro c
      rw [← Finset.sum_sub_distrib]
      simp_rw [hf_step_val]
      rw [Finset.sum_sub_distrib]
      have hfwd_sum : (∑ a : A, (if isFwd a c then (1 : ℤ) else 0)) = if Sum.inr c ∈ P then 1 else 0 := by
        by_cases hm : Sum.inr c ∈ P
        · obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp hm
          have hk0 : 0 < k := by
            by_contra h0
            have hk_eq : k = 0 := by omega
            subst hk_eq
            have h1 : P.head hPne = Sum.inr c := by rw [List.head_eq_getElem]; exact hget
            rw [hPhd] at h1; cases h1
          have hstep := hPstep (k - 1) (by omega)
          have hget' : P[k - 1 + 1]'(by omega) = Sum.inr c := by convert hget using 2; omega
          rw [hget'] at hstep
          rcases hprev : P[k - 1]'(by omega) with a' | c'
          · have huniq : ∀ a : A, isFwd a c ↔ a = a' := by
              intro a; constructor
              · rintro ⟨k', hk', ha', hc'⟩
                have hkeq : k' + 1 = k := hP_inj hk' hk (hc'.trans hget.symm)
                have hkeq' : k' = k - 1 := by omega
                subst hkeq'; exact Sum.inl.inj (ha'.symm.trans hprev)
              · rintro rfl; exact ⟨k - 1, by omega, hprev, hget'⟩
            simp only [hm, ↓reduceIte, huniq, Finset.sum_ite_eq', Finset.mem_univ]
          · rw [hprev] at hstep; exact hstep.elim
        · have hnone : ∀ a : A, ¬ isFwd a c := fun a ⟨k, hk, _, hc⟩ => hm (hc ▸ List.getElem_mem _)
          simp [hm, hnone]
      have hbwd_sum : (∑ a : A, (if isBwd a c then (1 : ℤ) else 0)) =
          if Sum.inr c ∈ P ∧ c ≠ c₁ then 1 else 0 := by
        by_cases hm : Sum.inr c ∈ P ∧ c ≠ c₁
        · obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp hm.1
          have hklast : k + 1 < P.length := by
            by_contra hge
            have hkeq : k = P.length - 1 := by omega
            have h1 : P.getLast hPne = Sum.inr c := by rw [List.getLast_eq_getElem]; simpa [hkeq] using hget
            rw [hPlst] at h1; exact hm.2 (Sum.inr.inj h1).symm
          have hstep := hPstep k hklast
          rw [hget] at hstep
          rcases hnext : P[k + 1]'hklast with a' | c'
          · have huniq : ∀ a : A, isBwd a c ↔ a = a' := by
              intro a; constructor
              · rintro ⟨k', hk', hc', ha'⟩
                have hkeq : k' = k := hP_inj (by omega) hk (hc'.trans hget.symm)
                subst hkeq; exact Sum.inl.inj (ha'.symm.trans hnext)
              · rintro rfl; exact ⟨k, hklast, hget, hnext⟩
            simp [hm, huniq]
          · rw [hnext] at hstep; exact hstep.elim
        · have hnone : ∀ a : A, ¬ isBwd a c := by
            intro a ⟨k, hk, hc, _⟩
            have hmem : Sum.inr c ∈ P := hc ▸ List.getElem_mem _
            have hc1 : c = c₁ := by by_contra hne; exact hm ⟨hmem, hne⟩
            subst hc1
            have hlast : P[P.length - 1]'(by omega) = Sum.inr c := by rw [← List.getLast_eq_getElem hPne, hPlst]
            have := hP_inj (by omega) (by omega) (hc.trans hlast.symm)
            omega
          simp [hm, hnone]
      rw [hfwd_sum, hbwd_sum]
      by_cases hc1 : c = c₁
      · subst hc1
        have hm : Sum.inr c ∈ P := hPlst ▸ List.getLast_mem hPne
        simp [hm]
      · by_cases hm : Sum.inr c ∈ P <;> simp [hc1, hm]
    have hrow' : ∀ a, ∑ c, f' a c ≤ D := by
      intro a
      have hd := hrow_diff a
      by_cases ha0 : a = a₀
      · subst ha0
        have hlt₀ : ∑ c, f a c < D := (Finset.mem_filter.mp ha₀_Unsat).2
        simp only [↓reduceIte] at hd
        have : ((∑ c, f' a c : ℕ) : ℤ) = ((∑ c, f a c : ℕ) : ℤ) + 1 := by
          push_cast; linarith
        omega
      · simp only [ha0, ↓reduceIte] at hd
        have : ((∑ c, f' a c : ℕ) : ℤ) = ((∑ c, f a c : ℕ) : ℤ) := by
          push_cast; linarith
        have := hrow a; omega
    have hcol' : ∀ c, ∑ a, f' a c ≤ D := by
      intro c
      have hd := hcol_diff c
      by_cases hc1 : c = c₁
      · subst hc1
        simp only [↓reduceIte] at hd
        have : ((∑ a, f' a c : ℕ) : ℤ) = ((∑ a, f a c : ℕ) : ℤ) + 1 := by
          push_cast; linarith
        omega
      · simp only [hc1, ↓reduceIte] at hd
        have : ((∑ a, f' a c : ℕ) : ℤ) = ((∑ a, f a c : ℕ) : ℤ) := by
          push_cast; linarith
        have := hcol c; omega
    have htot' : tot f' = tot f + 1 := by
      have hsum : ∑ a : A, ((∑ c : C', (f' a c : ℤ)) - (∑ c : C', (f a c : ℤ))) = 1 := by
        simp_rw [hrow_diff]; simp
      rw [Finset.sum_sub_distrib] at hsum
      have : ((tot f' : ℕ) : ℤ) - ((tot f : ℕ) : ℤ) = 1 := by
        dsimp only [tot]; push_cast; exact hsum
      omega
    exact ⟨f', ⟨hcap', hrow', hcol'⟩, htot'⟩
  -- Iterate `haug` from the zero flow up to `tot f = D * |A|`:
  have hreach : ∀ k : ℕ, k ≤ D * Fintype.card A → ∃ f, IsValid f ∧ tot f = k := by
    intro k
    induction k with
    | zero =>
      intro _
      exact ⟨fun _ _ => 0, ⟨fun _ _ => Nat.zero_le _, fun _ => by simp, fun _ => by simp⟩, by simp [tot]⟩
    | succ k ih =>
      intro hk
      obtain ⟨f, hf, htk⟩ := ih (by omega)
      obtain ⟨f', hf', htk'⟩ := haug f hf (by omega)
      exact ⟨f', hf', by omega⟩
  obtain ⟨f, ⟨hcap, hrow, hcol⟩, htot_eq⟩ := hreach (D * Fintype.card A) (le_refl _)
  refine ⟨f, hcap, ?_, ?_⟩
  · intro a
    by_contra hne
    have hlt_a : ∑ c, f a c < D := lt_of_le_of_ne (hrow a) hne
    have hlt_tot : tot f < D * Fintype.card A := by
      calc tot f < ∑ _a : A, D := Finset.sum_lt_sum (fun x _ => hrow x) ⟨a, Finset.mem_univ a, hlt_a⟩
        _ = D * Fintype.card A := by simp [mul_comm]
    omega
  · intro c
    by_contra hne
    have hlt_c : ∑ a, f a c < D := lt_of_le_of_ne (hcol c) hne
    have htot_swap : tot f = ∑ c' : C', ∑ a : A, f a c' := Finset.sum_comm
    have hlt_tot : tot f < D * Fintype.card C' := by
      rw [htot_swap]
      calc ∑ c' : C', ∑ a : A, f a c'
          < ∑ _c' : C', D := Finset.sum_lt_sum (fun x _ => hcol x) ⟨c, Finset.mem_univ c, hlt_c⟩
        _ = D * Fintype.card C' := by simp [mul_comm]
    rw [← hcard] at hlt_tot
    omega

end Bermond
