-- Copyright (C) Dave Goel 2026--now.
-- SPDX-License-Identifier: Apache-2.0
module

public import Bermond.Proofs.Sec3GreedyCycle
public import Bermond.Proofs.Sec3GreedyFamilies
public import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-! # Deterministic completion of the greedy matching from the tracked cutoff -/

@[expose] public section

namespace Bermond.Greedy.Tail

variable {n s C_forb : ℕ} [NeZero n] {c₁ f_min κ : ℝ}
variable (st : Stage1Setup n s c₁ f_min κ C_forb)

/-- The tracked edge-count inequalities at the cutoff. -/
def CutoffEdges (δ : ℝ) (C : State n) : Prop :=
  ∀ j ∈ st.C_colors,
    |(inducedEdgeCount (st.decomp.cycles j) (free st C) : ℝ) -
      n * (((free st C).card : ℝ) / n)^2| ≤ δ

/-- A valid extension of a cutoff state satisfying `P`, with `k` slots left
from the original `h`. -/
structure At (P : State n → Prop) (h k : ℕ) (M : State n) : Prop where
  valid : Valid st M
  size : M.card + k = st.targetSize
  cutoff : ∃ C, P C ∧ Valid st C ∧ C.card + h = st.targetSize ∧ C ⊆ M

theorem at_cutoff {P : State n → Prop} {h : ℕ} {C : State n} (hc : Valid st C)
    (hs : C.card+h = st.targetSize) (hp : P C) : At st P h h C :=
  ⟨hc,hs,C,hp,hc,hs,Finset.Subset.rfl⟩

theorem At.next {P : State n → Prop} {h k : ℕ} {M : State n} (hm : At st P h (k+1) M)
    {e} (he : e ∈ eligibleNextEdges st M) : At st P h k (insert e M) := by
  obtain ⟨C,hp,hc,hs,sub⟩ := hm.cutoff
  refine ⟨valid_insert st hm.valid he,?_,C,hp,hc,hs,sub.trans (Finset.subset_insert ..)⟩
  rw [Finset.card_insert_of_notMem (fresh st he)]
  have := hm.size
  omega

theorem free_subset {C M : State n} (sub : C ⊆ M) : free st M ⊆ free st C := by
  intro v hv
  refine Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hv).1,?_⟩
  intro h
  obtain ⟨e,he,he'⟩ := Finset.mem_biUnion.mp h
  exact (Finset.mem_sdiff.mp hv).2 (Finset.mem_biUnion.mpr ⟨e,Finset.image_mono (toW st) sub he,he'⟩)

/-- The exact input for deterministic observable stability. -/
theorem free_loss {C M : State n} (hc : Valid st C) (hm : Valid st M) (sub : C ⊆ M) :
    (free st C \ free st M).card = 2*(M.card-C.card) := by
  have a := free_card st hc.matching
  have b := free_card st hm.matching
  have t := Finset.card_sdiff_add_card_eq_card (free_subset st sub)
  have := Finset.card_le_card sub
  omega

omit [NeZero n] in
/-- Removing `r` vertices from a Hamilton color destroys at most `2*r` edges. -/
theorem cycle_edge_loss {G : SimpleGraph (Fin n)} (cycle : IsHamiltonCycleGraph G)
    {F F' : Finset (Fin n)} (sub : F' ⊆ F) :
    inducedEdgeCount G F ≤ inducedEdgeCount G F' + (F \ F').card*2 := by
  classical
  have identify (S : Finset (Fin n)) :
      live G.edgeFinset Sym2.toFinset S = pool G S := by
    ext e
    simp only [live,Finset.mem_filter,SimpleGraph.mem_edgeFinset,mem_pool]
    exact and_congr_right fun _ => ⟨fun h v hv => h (Sym2.mem_toFinset.mpr hv),
      fun h v hv => h v (Sym2.mem_toFinset.mp hv)⟩
  have thin (v : Fin n) : (G.edgeFinset.filter fun e => v ∈ e.toFinset).card ≤ 2 := by
    simp only [Sym2.mem_toFinset,← SimpleGraph.incidenceFinset_eq_filter,
      SimpleGraph.card_incidenceFinset_eq_degree,degree_two G cycle,le_refl]
  have h := live_tail G.edgeFinset Sym2.toFinset F (F \ F') 2 (fun v _ => thin v)
  have eq : F \ (F \ F') = F' := by
    ext v
    simp only [Finset.mem_sdiff]
    exact ⟨fun hh => by by_contra hv; exact hh.2 ⟨hh.1,hv⟩, fun hv => ⟨sub hv,fun hh => hh.2 hv⟩⟩
  simpa only [eq,identify,pool_card] using h

theorem four_per_insertion {C M : State n} (hc : Valid st C) (hm : Valid st M) (sub : C ⊆ M)
    (j : Fin s) : inducedEdgeCount (st.decomp.cycles j) (free st C) ≤
      inducedEdgeCount (st.decomp.cycles j) (free st M) + 4*(M.card-C.card) := by
  have h := cycle_edge_loss (st.decomp.isCycle j) (free_subset st sub)
  rw [free_loss st hc hm sub] at h
  omega

theorem target_le_order (hf : 0 ≤ f_min) : st.targetSize ≤ n := by
  have h := st.hfree_floor
  change f_min*(n:ℝ) ≤ (n:ℝ)-2*(st.targetSize:ℝ) at h
  have hz : 0 ≤ f_min*(n:ℝ) := mul_nonneg hf (Nat.cast_nonneg _)
  exact_mod_cast (show (st.targetSize:ℝ) ≤ n by linarith [show (0:ℝ) ≤ st.targetSize by positivity])

/-- The four core sites give the finite-size loss in the free fraction. -/
theorem cutoff_density {C : State n} (hc : Valid st C) (hs : C.card ≤ st.targetSize)
    (large : 16 ≤ f_min*(n:ℝ)) : 3*f_min/4 ≤ ((free st C).card : ℝ)/n := by
  have hn : (0:ℝ) < n := by exact_mod_cast NeZero.pos n
  have cn := free_card st hc.matching
  have hw := st.hW_pos
  have eq : (free st C).card + 2*C.card + 4 = n := by omega
  have eq' : ((free st C).card : ℝ) + 2*(C.card:ℝ) + 4 = n := by exact_mod_cast eq
  have hs' : (C.card:ℝ) ≤ st.targetSize := by exact_mod_cast hs
  have lim := st.hfree_floor
  change f_min*(n:ℝ) ≤ (n:ℝ)-2*(st.targetSize:ℝ) at lim
  apply (le_div_iff₀ hn).mpr
  nlinarith

/-- The paper's `a₀ = f_min²/4` works on every continuation, with both fixed
losses from the forbidden edges and the restricted doubled-color arc. -/
theorem choice_floor {C M : State n} {δ : ℝ} {h : ℕ} (hf : 0 < f_min)
    (hc : Valid st C) (hm : Valid st M) (sub : C ⊆ M) (sz : C.card+h = st.targetSize)
    (track : CutoffEdges st δ C) (large : 16 ≤ f_min*(n:ℝ))
    (err : δ + 2*C_forb ≤ f_min^2*(n:ℝ)/16)
    (short : 4*(h:ℝ) ≤ f_min^2*(n:ℝ)/4)
    {j : Fin s} (hj : j ∈ active st M) :
    f_min^2/4*(n:ℝ) ≤ (choices st M j).card := by
  have hs : C.card ≤ st.targetSize := by omega
  have hd := cutoff_density st hc hs large
  have sq := pow_le_pow_left₀ (show (0:ℝ) ≤ 3*f_min/4 by positivity) hd 2
  have sqn := mul_le_mul_of_nonneg_left sq (Nat.cast_nonneg n : (0:ℝ) ≤ n)
  have raw := (abs_le.mp (track j (Finset.mem_filter.mp hj).1)).1
  have hnat := four_per_insertion st hc hm sub j
  have fixed := choice_approx st hj
  have size := active_card st hm
  have lim : M.card - C.card ≤ h := by omega
  have drop : (inducedEdgeCount (st.decomp.cycles j) (free st C) : ℝ) ≤
      inducedEdgeCount (st.decomp.cycles j) (free st M) + 4*(h:ℝ) := by
    exact_mod_cast (hnat.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ lim) _))
  have fixed' : (inducedEdgeCount (st.decomp.cycles j) (free st M) : ℝ) ≤
      (choices st M j).card + 2*(C_forb:ℝ) := by exact_mod_cast fixed
  nlinarith

theorem floors {P : State n → Prop} {h k : ℕ} {M : State n} {δ : ℝ}
    (hm : At st P h k M) (track : ∀ C, Valid st C → C.card+h = st.targetSize → P C → CutoffEdges st δ C) (hf : 0 < f_min)
    (large : 16 ≤ f_min*(n:ℝ)) (err : δ + 2*C_forb ≤ f_min^2*(n:ℝ)/16)
    (short : 4*(h:ℝ) ≤ f_min^2*(n:ℝ)/4) :
    (∀ j ∈ active st M, f_min^2/4*(n:ℝ) ≤ (choices st M j).card) ∧
      f_min^2/4*(n:ℝ)*k ≤ (eligibleNextEdges st M).card := by
  obtain ⟨C,hp,hc,sz,sub⟩ := hm.cutoff
  have per (j) (hj : j ∈ active st M) := choice_floor st hf hc hm.valid sub sz (track C hc sz hp)
    large err short hj
  refine ⟨per,?_⟩
  have card : (active st M).card = k := by have := active_card st hm.valid; have := hm.size; omega
  have sum := Finset.sum_le_sum per
  simpa only [Finset.sum_const, nsmul_eq_mul, ← Nat.cast_sum, sum_choices, card,
    mul_comm (k:ℝ)] using sum

/-- The printed floor cutoff meets the finite tail-loss condition. -/
theorem floor_short {ε : ℝ} (hf : 0 ≤ f_min) (hε : 0 ≤ ε) (small : ε ≤ f_min^2/16) :
    4*(⌊ε*(st.targetSize:ℝ)⌋₊:ℝ) ≤ f_min^2*(n:ℝ)/4 := by
  have le := Nat.floor_le (mul_nonneg hε (Nat.cast_nonneg st.targetSize))
  have q : (st.targetSize:ℝ) ≤ n := by exact_mod_cast target_le_order st hf
  have h := mul_le_mul_of_nonneg_left q hε
  have h' := mul_le_mul_of_nonneg_right small (Nat.cast_nonneg n : (0:ℝ) ≤ n)
  linarith

end Bermond.Greedy.Tail
