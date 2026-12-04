-- Copyright (C) Dave Goel 2026--now.
-- SPDX-License-Identifier: Apache-2.0
module

public import Bermond.Proofs.Sec4AbsStep4
public import Bermond.Proofs.Sec4AbsNibbleBase
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Section 4: Cycle Breaking & Chain-Rule Cycle/Closing-Path Bounds (Lemma 4.2 Step 3D)

Pure combinatorial and second-moment bounds on the Copy-`0` rainbow matching
`M_raw ⊆ H₁` extracted from the Rödl nibble matching `M_tilde ⊆ H_tilde`:
1. **`break_directed_cycles`:** Deterministic deletion of one triple per directed
   cycle of `directedUnionGraph mate M_raw` (at the minimum `Fin k`-vertex of each
   cycle), yielding an acyclic `M₁ ⊆ M_raw` with:
   - `|M_raw \ M₁| ≤ (# short cycles of length 2..L) + k / L`,
   - every `B₀` cycle-closing pair `(a, β)` in `M₁` is already realized by either
     a short `M_raw`-path of length `1..L` or a long `M₁`-path of length `> L`
     (and at most `2 * (k / L)` long closing pairs exist per color `β`).
2. **`expect_short_cycles_le`:** Under any `FinProb` satisfying the chain-rule
   bound `P(F ⊆ M_raw) ≤ (C_cr / k)^|F|`, `E[# short cycles of length 2..L] ≤ ∑_{ℓ=2}^L (2 * C_cr)^ℓ`.
3. **`expect_sq_closing_paths_le`:** Under the same chain-rule bound, for every
   `β : Fin k` and `1 ≤ ℓ ≤ L`, `E[X_{β, ℓ}²] ≤ 2 * (2 * C_cr)^ℓ + 4 * (2 * C_cr)^{2ℓ}`.
-/

@[expose] public section

namespace Bermond

open scoped Classical

private lemma rb_eq_of_fst {k : ℕ} {B : Type*} [DecidableEq B]
    {H : Tripartite3Graph (Fin k) (Fin k) B} {M : Finset (Fin k × Fin k × B)}
    (hM : H.IsRainbowMatching M) {t₁ t₂} (h1 : t₁ ∈ M) (h2 : t₂ ∈ M) (h : t₁.1 = t₂.1) : t₁ = t₂ := by
  by_contra hne; exact (hM.2 t₁ h1 t₂ h2 hne).1 h

private lemma rb_eq_of_snd_snd {k : ℕ} {B : Type*} [DecidableEq B]
    {H : Tripartite3Graph (Fin k) (Fin k) B} {M : Finset (Fin k × Fin k × B)}
    (hM : H.IsRainbowMatching M) {t₁ t₂} (h1 : t₁ ∈ M) (h2 : t₂ ∈ M) (h : t₁.2.2 = t₂.2.2) : t₁ = t₂ := by
  by_contra hne; exact (hM.2 t₁ h1 t₂ h2 hne).2.2 h

private lemma mem_filter_any {α : Type*} {s : Finset α} {p : α → Prop} {d : DecidablePred p} {a : α} :
    a ∈ @Finset.filter α p d s ↔ a ∈ s ∧ p a := by
  let _ := d; exact Finset.mem_filter

private lemma filter_subset_any {α : Type*} {s : Finset α} {p : α → Prop} {d : DecidablePred p} :
    @Finset.filter α p d s ⊆ s := by
  let _ := d; exact Finset.filter_subset p s

/-! ## Deterministic Cycle-Breaking & Path-Start Decomposition -/

section CycleBreaking

/-- Helper: partial forward step `nextA mate M a` along `a →_{M} b = mate a' → a'`. -/
noncomputable def nextA {k : ℕ} {B : Type*} [Fintype B] [DecidableEq B]
    (mate : Fin k → B) (M : Finset (Fin k × Fin k × B)) (a : Fin k) : Option (Fin k) := by
  classical
  exact
    if h : ∃ a' : Fin k, ∃ c : Fin k, (a, c, mate a') ∈ M then
      some (Classical.choose h)
    else
      none

lemma nextA_eq_some_iff {k : ℕ} {B : Type*} [Fintype B] [DecidableEq B]
    (mate : Fin k → B) (hmate_inj : Function.Injective mate)
    {H : Tripartite3Graph (Fin k) (Fin k) B} {M : Finset (Fin k × Fin k × B)}
    (hM : H.IsRainbowMatching M) (a a' : Fin k) :
    nextA mate M a = some a' ↔ ∃ c : Fin k, (a, c, mate a') ∈ M := by
  classical
  unfold nextA
  split_ifs with h
  · constructor
    · intro heq
      have h1 : Classical.choose h = a' := Option.some.inj heq
      rw [← h1]; exact Classical.choose_spec h
    · rintro ⟨c, hc⟩
      congr 1
      rcases Classical.choose_spec h with ⟨c₀, hc₀⟩
      have heq := rb_eq_of_fst hM hc₀ hc rfl
      have hmb : mate (Classical.choose h) = mate a' := (Prod.mk.inj (Prod.mk.inj heq).2).2
      exact hmate_inj hmb
  · constructor
    · intro heq; cases heq
    · intro hex; exact absurd ⟨a', hex⟩ h

lemma nextA_inj {k : ℕ} {B : Type*} [Fintype B] [DecidableEq B]
    (mate : Fin k → B) (hmate_inj : Function.Injective mate)
    {H : Tripartite3Graph (Fin k) (Fin k) B} {M : Finset (Fin k × Fin k × B)}
    (hM : H.IsRainbowMatching M) {a₁ a₂ a' : Fin k}
    (h1 : nextA mate M a₁ = some a') (h2 : nextA mate M a₂ = some a') :
    a₁ = a₂ := by
  rcases (nextA_eq_some_iff mate hmate_inj hM a₁ a').mp h1 with ⟨c₁, hc₁⟩
  rcases (nextA_eq_some_iff mate hmate_inj hM a₂ a').mp h2 with ⟨c₂, hc₂⟩
  exact (Prod.mk.inj (rb_eq_of_snd_snd hM hc₁ hc₂ rfl)).1

/-- Iterate `nextA` for `r` steps starting from `a`. -/
noncomputable def nextAIter {k : ℕ} {B : Type*} [Fintype B] [DecidableEq B]
    (mate : Fin k → B) (M : Finset (Fin k × Fin k × B)) : ℕ → Fin k → Option (Fin k)
  | 0, a => some a
  | r + 1, a => (nextAIter mate M r a).bind (nextA mate M)

lemma nextAIter_succ_left {k : ℕ} {B : Type*} [Fintype B] [DecidableEq B]
    (mate : Fin k → B) (M : Finset (Fin k × Fin k × B)) (r : ℕ) (a : Fin k) :
    nextAIter mate M (r + 1) a = (nextA mate M a).bind (nextAIter mate M r) := by
  induction r with
  | zero =>
    cases h : nextA mate M a <;> simp [nextAIter, h]
  | succ r ih =>
    simp only [nextAIter] at ih ⊢
    rw [ih]
    cases nextA mate M a <;> rfl

lemma nextAIter_add {k : ℕ} {B : Type*} [Fintype B] [DecidableEq B]
    (mate : Fin k → B) (M : Finset (Fin k × Fin k × B)) (r₁ r₂ : ℕ) (a : Fin k) :
    nextAIter mate M (r₁ + r₂) a = (nextAIter mate M r₁ a).bind (nextAIter mate M r₂) := by
  induction r₂ with
  | zero =>
    simp only [Nat.add_zero, nextAIter]
    cases nextAIter mate M r₁ a <;> rfl
  | succ r₂ ih =>
    rw [← Nat.add_assoc, nextAIter, ih]
    cases nextAIter mate M r₁ a <;> rfl

/-- Two-step adjacency in `directedUnionGraph mate M` between `Fin k` vertices is `nextA`. -/
lemma directedUnion_A_reach_iff {k : ℕ} {B : Type*} [Fintype B] [DecidableEq B]
    (mate : Fin k → B) (hmate_inj : Function.Injective mate)
    {H : Tripartite3Graph (Fin k) (Fin k) B} {M : Finset (Fin k × Fin k × B)}
    (hM : H.IsRainbowMatching M) (a₁ a₂ : Fin k) :
    Relation.TransGen (Tripartite3Graph.directedUnionGraph mate M).Adj (Sum.inl a₁) (Sum.inl a₂) ↔
      ∃ r : ℕ, 0 < r ∧ nextAIter mate M r a₁ = some a₂ := by
  constructor
  · intro h
    have hgen2 : ∀ {x y : Fin k ⊕ B},
        Relation.TransGen (Tripartite3Graph.directedUnionGraph mate M).Adj x y →
        (∀ a₁ a₂, x = Sum.inl a₁ → y = Sum.inl a₂ → ∃ r : ℕ, 0 < r ∧ nextAIter mate M r a₁ = some a₂) ∧
        (∀ b a₂, x = Sum.inr b → y = Sum.inl a₂ → ∃ a' : Fin k, mate a' = b ∧
          ∃ r : ℕ, nextAIter mate M r a' = some a₂) := by
      intro x y hxy
      induction hxy using Relation.TransGen.head_induction_on with
      | single h1 =>
        constructor
        · intro a₁ a₂ hx hy; subst hx hy; cases h1
        · intro b a₂ hx hy; subst hx hy; exact ⟨a₂, h1, 0, rfl⟩
      | @head u w huw hwy ih =>
        constructor
        · intro a₁ a₂ hx hy; subst hx hy
          rcases w with aw | bw
          · cases huw
          · rcases huw with ⟨c, hc⟩
            rcases ih.2 bw a₂ rfl rfl with ⟨a', hma', r, hiter⟩
            have hnext : nextA mate M a₁ = some a' :=
              (nextA_eq_some_iff mate hmate_inj hM a₁ a').mpr ⟨c, hma'.symm ▸ hc⟩
            exact ⟨r + 1, by omega, by rw [nextAIter_succ_left, hnext]; exact hiter⟩
        · intro b a₂ hx hy; subst hx hy
          rcases w with aw | bw
          · have hma : mate aw = b := huw
            rcases ih.1 aw a₂ rfl rfl with ⟨r, _, hiter⟩
            exact ⟨aw, hma, r, hiter⟩
          · cases huw
    exact (hgen2 h).1 a₁ a₂ rfl rfl
  · rintro ⟨r, hr, hiter⟩
    induction r generalizing a₁ with
    | zero => omega
    | succ r ih =>
      rw [nextAIter_succ_left] at hiter
      cases h1 : nextA mate M a₁ with
      | none => rw [h1] at hiter; cases hiter
      | some a' =>
        rw [h1] at hiter
        rcases (nextA_eq_some_iff mate hmate_inj hM a₁ a').mp h1 with ⟨c, hc⟩
        have hstep : Relation.TransGen (Tripartite3Graph.directedUnionGraph mate M).Adj (Sum.inl a₁) (Sum.inl a') :=
          Relation.TransGen.head (show (Tripartite3Graph.directedUnionGraph mate M).Adj (Sum.inl a₁) (Sum.inr (mate a')) from ⟨c, hc⟩)
            (Relation.TransGen.single (show (Tripartite3Graph.directedUnionGraph mate M).Adj (Sum.inr (mate a')) (Sum.inl a') from rfl))
        cases r with
        | zero =>
          simp only [nextAIter] at hiter
          cases Option.some.inj hiter; exact hstep
        | succ r' =>
          exact Relation.TransGen.trans hstep (ih a' (by omega) hiter)

/-- **Deterministic Cycle Breaking & Path-Start Accounting (`break_directed_cycles`):**
Given any rainbow matching `M_raw ⊆ Hstar` with `∀ t ∈ M_raw, t.2.2 ∈ B₁` (`Disjoint B₀ B₁`),
deleting one edge per directed cycle of `directedUnionGraph mate M_raw` produces an
**acyclic** rainbow matching `M₁ ⊆ M_raw` such that:
1. `(M_raw \ M₁).card ≤ (# short cycles of length 2..L in M_raw) + k / L`, where a
   short cycle of length `ℓ` is witnessed by `a ∈ Fin k` with `nextAIter mate M_raw ℓ a = some a`
   and `a` minimal on its cycle;
2. For every `β : Fin k`, the number of `M₁`-closing pairs
   `{a | pathStartA mate M₁ a ∈ B₀ ∧ (a, β, pathStartA mate M₁ a) ∈ Hstar.edges}.card`
   is at most `(# short closing pairs of length 1..L in M_raw for β) + 2 * (k / L)`. -/
theorem break_directed_cycles {k : ℕ} {B : Type*} [Fintype B] [DecidableEq B]
    (mate : Fin k → B) (hmate_inj : Function.Injective mate)
    (Hstar : Tripartite3Graph (Fin k) (Fin k) B)
    (hcodeg : Hstar.CodegLe 2)
    (hno_mate : ∀ t ∈ Hstar.edges, t.2.2 ≠ mate t.1)
    (B₀ B₁ : Finset B) (_hdisj01 : Disjoint B₀ B₁)
    (M_raw : Finset (Fin k × Fin k × B))
    (hM_rb : Hstar.IsRainbowMatching M_raw)
    (_hM_B1 : ∀ t ∈ M_raw, t.2.2 ∈ B₁)
    (L : ℕ) (hL : 1 ≤ L) :
    ∃ M₁ : Finset (Fin k × Fin k × B),
      M₁ ⊆ M_raw ∧
      Hstar.IsRainbowMatching M₁ ∧
      Tripartite3Graph.IsAcyclicUnion mate M₁ ∧
      (M_raw \ M₁).card ≤
        (Finset.univ.filter fun a : Fin k =>
          ∃ ℓ ∈ Finset.Icc 2 L, nextAIter mate M_raw ℓ a = some a ∧
            ∀ r : ℕ, 0 < r → r < ℓ → nextAIter mate M_raw r a ≠ some a).card +
        k / L ∧
      (∀ β : Fin k,
        (Finset.univ.filter fun a : Fin k =>
          pathStartA mate M₁ a ∈ B₀ ∧ (a, β, pathStartA mate M₁ a) ∈ Hstar.edges).card ≤
        (Finset.univ.filter fun q : Fin k × Fin k =>
          mate q.1 ∈ B₀ ∧ (q.2, β, mate q.1) ∈ Hstar.edges ∧
          ∃ ℓ ∈ Finset.Icc 1 L, nextAIter mate M_raw ℓ q.1 = some q.2 ∧
            ∀ r₁ r₂ : ℕ, r₁ < r₂ → r₂ ≤ ℓ → nextAIter mate M_raw r₁ q.1 ≠ nextAIter mate M_raw r₂ q.1).card +
        2 * (k / L)) := by
  let G_raw := Tripartite3Graph.directedUnionGraph mate M_raw
  let CycA : Finset (Fin k) := Finset.univ.filter fun a => Relation.TransGen G_raw.Adj (Sum.inl a) (Sum.inl a)
  -- For each `a ∈ CycA`, its minimal return time `per a ≥ 2`:
  have hper_ex : ∀ a ∈ CycA, ∃ ℓ : ℕ, 0 < ℓ ∧ nextAIter mate M_raw ℓ a = some a := fun a ha =>
    (directedUnion_A_reach_iff mate hmate_inj hM_rb a a).mp (Finset.mem_filter.mp ha).2
  let per (a : Fin k) : ℕ := if h : a ∈ CycA then Nat.find (hper_ex a h) else 0
  have hper_spec : ∀ a ∈ CycA, 2 ≤ per a ∧ nextAIter mate M_raw (per a) a = some a ∧
      ∀ r : ℕ, 0 < r → r < per a → nextAIter mate M_raw r a ≠ some a := by
    intro a ha
    have h1 := Nat.find_spec (hper_ex a ha)
    have hmin : ∀ r, 0 < r → r < per a → nextAIter mate M_raw r a ≠ some a := by
      intro r hr hlt heq
      simp only [per, ha, ↓reduceDIte] at hlt
      exact Nat.find_min (hper_ex a ha) hlt ⟨hr, heq⟩
    have hne1 : per a ≠ 1 := by
      intro h1eq
      have hiter := h1.2
      have : Nat.find (hper_ex a ha) = 1 := by simpa [per, ha] using h1eq
      rw [this] at hiter
      have hnext : nextA mate M_raw a = some a := by simpa [nextAIter] using hiter
      rcases (nextA_eq_some_iff mate hmate_inj hM_rb a a).mp hnext with ⟨c, hc⟩
      exact hno_mate _ (hM_rb.1 hc) rfl
    have hpos : 0 < per a := by simp only [per, ha, ↓reduceDIte]; exact h1.1
    refine ⟨by omega, ?_, hmin⟩
    simp only [per, ha, ↓reduceDIte]; exact h1.2
  -- Define `CycMins`: minimal `Fin k` vertex on each cycle of `CycA`:
  let CycMins : Finset (Fin k) := CycA.filter fun a =>
    ∀ r : ℕ, r < per a → ∀ a', nextAIter mate M_raw r a = some a' → a ≤ a'
  let M₁ : Finset (Fin k × Fin k × B) := M_raw.filter fun t => t.1 ∉ CycMins
  have hM1_sub : M₁ ⊆ M_raw := Finset.filter_subset _ _
  have hM1_rb : Hstar.IsRainbowMatching M₁ :=
    ⟨Finset.Subset.trans hM1_sub hM_rb.1,
     fun t₁ h1 t₂ h2 => hM_rb.2 t₁ (hM1_sub h1) t₂ (hM1_sub h2)⟩
  -- Helper: any `a ∈ CycA` reaches a vertex `a_min ∈ CycMins` on its cycle:
  have hex_min_on_cyc : ∀ a ∈ CycA, ∃ r < per a, ∃ am ∈ CycMins, nextAIter mate M_raw r a = some am := by
    intro a ha
    have hps := hper_spec a ha
    -- Orbit `{a' | ∃ r < per a, nextAIter r a = some a'}` is nonempty (contains `a` at `r = 0`):
    let Orb : Finset (Fin k) := Finset.univ.filter fun a' => ∃ r < per a, nextAIter mate M_raw r a = some a'
    have hOrb_ne : Orb.Nonempty := ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, 0, by omega, rfl⟩⟩
    let am : Fin k := Orb.min' hOrb_ne
    have ham_mem : am ∈ Orb := Finset.min'_mem Orb hOrb_ne
    rcases (Finset.mem_filter.mp ham_mem).2 with ⟨r₀, hr₀, hiter0⟩
    -- Notice `nextAIter (per a) am = some am` and every `nextAIter s am` (`s < per a`) lies in `Orb`!
    have hiter_in_Orb : ∀ s : ℕ, ∃ a', nextAIter mate M_raw s am = some a' ∧ a' ∈ Orb := by
      intro s
      -- Write `(r₀ + s) = q * per a + rem` with `rem < per a`:
      have hmod : ∀ n : ℕ, nextAIter mate M_raw (n % per a) a = nextAIter mate M_raw n a := by
        intro n
        have hstep_per : ∀ m : ℕ, nextAIter mate M_raw (m + per a) a = nextAIter mate M_raw m a := by
          intro m; rw [Nat.add_comm, nextAIter_add, hps.2.1]; rfl
        have hmul : ∀ q r' : ℕ, nextAIter mate M_raw (r' + per a * q) a = nextAIter mate M_raw r' a := by
          intro q; induction q with
          | zero => intro r'; simp
          | succ q ihq => intro r'; rw [Nat.mul_succ, ← Nat.add_assoc, hstep_per, ihq]
        have hdiv := Nat.div_add_mod n (per a)
        have := hmul (n / per a) (n % per a)
        rw [show n % per a + per a * (n / per a) = n by omega] at this
        exact this.symm
      have hcomb : nextAIter mate M_raw (r₀ + s) a = nextAIter mate M_raw s am := by
        rw [nextAIter_add, hiter0]; rfl
      have hrem_lt : (r₀ + s) % per a < per a := Nat.mod_lt _ (by omega)
      -- Show `nextAIter m a` is ALWAYS `some _` for any `m` (by induction on `m` using `hps.2.1`):
      have htot : ∀ m : ℕ, m ≤ per a → (nextAIter mate M_raw m a).isSome := by
        intro m hm
        have hEq : nextAIter mate M_raw (per a) a = (nextAIter mate M_raw m a).bind (nextAIter mate M_raw (per a - m)) := by
          rw [← nextAIter_add, Nat.add_sub_of_le hm]
        rw [hps.2.1] at hEq
        cases hval : nextAIter mate M_raw m a with
        | none => rw [hval] at hEq; cases hEq
        | some _ => rfl
      have hsome := htot ((r₀ + s) % per a) (le_of_lt hrem_lt)
      cases hval : nextAIter mate M_raw ((r₀ + s) % per a) a with
      | none => rw [hval] at hsome; cases hsome
      | some a' =>
        refine ⟨a', ?_, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (r₀ + s) % per a, hrem_lt, hval⟩⟩
        rw [← hcomb, ← hmod (r₀ + s), hval]
    have ham_per_ret : nextAIter mate M_raw (per a) am = some am := by
      have hcomb : nextAIter mate M_raw (r₀ + per a) a = nextAIter mate M_raw (per a) am := by
        rw [nextAIter_add, hiter0]; rfl
      have hstep : nextAIter mate M_raw (per a + r₀) a = nextAIter mate M_raw r₀ a := by
        rw [nextAIter_add, hps.2.1]; rfl
      rw [Nat.add_comm] at hcomb
      rw [← hcomb, hstep, hiter0]
    have ham_cyc : am ∈ CycA := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (directedUnion_A_reach_iff mate hmate_inj hM_rb am am).mpr ⟨per a, by omega, ham_per_ret⟩⟩
    have ham_min : am ∈ CycMins := Finset.mem_filter.mpr ⟨ham_cyc, fun s _ a' ha' => by
      rcases hiter_in_Orb s with ⟨a'', ha'', hmem⟩
      rw [ha'] at ha''; cases Option.some.inj ha''
      exact Finset.min'_le Orb a' hmem⟩
    exact ⟨r₀, hr₀, am, ham_min, hiter0⟩
  -- (1) `M₁` is ACYCLIC (`IsAcyclicUnion mate M₁`):
  have hM1_acyc : Tripartite3Graph.IsAcyclicUnion mate M₁ := by
    intro v hvv
    -- Reduce any cycle in `G_{M₁}` to an `A`-vertex cycle `Sum.inl a`:
    have hex_a : ∃ a : Fin k, Relation.TransGen (Tripartite3Graph.directedUnionGraph mate M₁).Adj (Sum.inl a) (Sum.inl a) := by
      rcases v with a | b
      · exact ⟨a, hvv⟩
      · rcases Relation.TransGen.head'_iff.mp hvv with ⟨w, hbw, hwb⟩
        rcases w with a | b'
        · exact ⟨a, Relation.TransGen.tail' hwb hbw⟩
        · cases hbw
    rcases hex_a with ⟨a, ha1⟩
    -- Every `nextA mate M₁` step is also a `nextA mate M_raw` step and avoids `CycMins`:
    have hstep_sub : ∀ x y, nextA mate M₁ x = some y → x ∉ CycMins ∧ nextA mate M_raw x = some y := by
      intro x y hxy
      rcases (nextA_eq_some_iff mate hmate_inj hM1_rb x y).mp hxy with ⟨c, hc⟩
      rcases Finset.mem_filter.mp hc with ⟨hc_raw, hnx⟩
      exact ⟨hnx, (nextA_eq_some_iff mate hmate_inj hM_rb x y).mpr ⟨c, hc_raw⟩⟩
    have hiter_sub : ∀ r x y, nextAIter mate M₁ r x = some y →
        nextAIter mate M_raw r x = some y ∧
        (∀ s < r, ∀ z, nextAIter mate M₁ s x = some z → z ∉ CycMins) := by
      intro r; induction r with
      | zero => intro x y h; exact ⟨h, fun s hs => by omega⟩
      | succ r ih =>
        intro x y h
        rw [nextAIter_succ_left] at h
        cases h1 : nextA mate M₁ x with
        | none => rw [h1] at h; cases h
        | some x' =>
          rw [h1] at h
          rcases hstep_sub x x' h1 with ⟨hnx, h1raw⟩
          rcases ih x' y h with ⟨hraw, havoid⟩
          refine ⟨by rw [nextAIter_succ_left, h1raw]; exact hraw, fun s hs z hz => ?_⟩
          cases s with
          | zero => simp only [nextAIter] at hz; cases Option.some.inj hz; exact hnx
          | succ s' =>
            rw [nextAIter_succ_left, h1] at hz
            exact havoid s' (by omega) z hz
    rcases (directedUnion_A_reach_iff mate hmate_inj hM1_rb a a).mp ha1 with ⟨r, hr, hiter1⟩
    rcases hiter_sub r a a hiter1 with ⟨hiter_raw, havoid⟩
    have ha_cyc : a ∈ CycA := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (directedUnion_A_reach_iff mate hmate_inj hM_rb a a).mpr ⟨r, hr, hiter_raw⟩⟩
    rcases hex_min_on_cyc a ha_cyc with ⟨r₀, _, am, ham_min, hiter0⟩
    -- Notice `nextAIter mate M₁ (r * (r₀ + 1))` hits `am` at step `r₀`!
    have htot1 : ∀ m : ℕ, ∃ z, nextAIter mate M₁ m a = some z ∧ nextAIter mate M_raw m a = some z := by
      intro m
      -- Write `m = q * r + rem` with `rem < r`:
      have hrem_some : ∀ s ≤ r, (nextAIter mate M₁ s a).isSome := by
        intro s hs
        have hEq : nextAIter mate M₁ r a = (nextAIter mate M₁ s a).bind (nextAIter mate M₁ (r - s)) := by
          rw [← nextAIter_add, Nat.add_sub_of_le hs]
        rw [hiter1] at hEq
        cases hv : nextAIter mate M₁ s a with
        | none => rw [hv] at hEq; cases hEq
        | some _ => rfl
      have hmul1 : ∀ q s : ℕ, nextAIter mate M₁ (s + r * q) a = nextAIter mate M₁ s a := by
        intro q; induction q with
        | zero => intro s; simp
        | succ q ihq =>
          intro s; rw [Nat.mul_succ, ← Nat.add_assoc, Nat.add_comm (s + r * q) r, nextAIter_add, hiter1]; exact ihq s
      have hmod1 : nextAIter mate M₁ m a = nextAIter mate M₁ (m % r) a := by
        have hdiv := Nat.div_add_mod m r
        have := hmul1 (m / r) (m % r)
        rwa [show m % r + r * (m / r) = m by omega] at this
      have hsome := hrem_some (m % r) (le_of_lt (Nat.mod_lt m hr))
      cases hv : nextAIter mate M₁ (m % r) a with
      | none => rw [hv] at hsome; cases hsome
      | some z =>
        refine ⟨z, hmod1.trans hv, ?_⟩
        exact (hiter_sub m a z (hmod1.trans hv)).1
    rcases htot1 r₀ with ⟨z, hz1, hzraw⟩
    rw [hiter0] at hzraw; cases Option.some.inj hzraw
    -- Now `nextAIter mate M₁ r₀ a = some am`, AND `nextAIter mate M₁ (r₀ + 1) a = some _` means `nextA mate M₁ am = some _`!
    rcases htot1 (r₀ + 1) with ⟨z', hz'1, _⟩
    rw [nextAIter, hz1] at hz'1
    exact (hstep_sub am z' hz'1).1 ham_min
  -- (2) Count deletions `(M_raw \ M₁).card ≤ (# short cycle mins) + k / L`:
  have hdel_le : (M_raw \ M₁).card ≤
      (Finset.univ.filter fun a : Fin k =>
        ∃ ℓ ∈ Finset.Icc 2 L, nextAIter mate M_raw ℓ a = some a ∧
          ∀ r : ℕ, 0 < r → r < ℓ → nextAIter mate M_raw r a ≠ some a).card + k / L := by
    have hle_mins : (M_raw \ M₁).card ≤ CycMins.card := by
      refine Finset.card_le_card_of_injOn (fun t => t.1) ?_ ?_
      · intro t ht
        rcases Finset.mem_sdiff.mp ht with ⟨htr, hnt1⟩
        by_contra hnm; exact hnt1 (Finset.mem_filter.mpr ⟨htr, hnm⟩)
      · intro t₁ h1 t₂ h2 heq
        exact rb_eq_of_fst hM_rb (Finset.mem_sdiff.mp h1).1 (Finset.mem_sdiff.mp h2).1 heq
    -- Split `CycMins` into `per a ≤ L` (`ShortM`) and `L < per a` (`LongM`):
    let ShortM := CycMins.filter fun a => per a ≤ L
    let LongM := CycMins.filter fun a => L < per a
    have hsplit_card : CycMins.card = ShortM.card + LongM.card := by
      rw [← Finset.card_union_of_disjoint]
      · congr 1; ext a; simp only [ShortM, LongM, Finset.mem_union, Finset.mem_filter]
        constructor
        · intro ha; by_cases h : per a ≤ L; exact Or.inl ⟨ha, h⟩; exact Or.inr ⟨ha, by omega⟩
        · rintro (⟨ha, _⟩ | ⟨ha, _⟩) <;> exact ha
      · rw [Finset.disjoint_left]; intro a h1 h2
        have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
    have hShort_le : ShortM.card ≤ (Finset.univ.filter fun a : Fin k =>
        ∃ ℓ ∈ Finset.Icc 2 L, nextAIter mate M_raw ℓ a = some a ∧
          ∀ r : ℕ, 0 < r → r < ℓ → nextAIter mate M_raw r a ≠ some a).card := by
      refine Finset.card_le_card fun a ha => ?_
      rcases Finset.mem_filter.mp ha with ⟨haM, hple⟩
      have hps := hper_spec a (Finset.mem_filter.mp haM).1
      rw [mem_filter_any]
      exact ⟨Finset.mem_univ _, per a, Finset.mem_Icc.mpr ⟨hps.1, hple⟩, hps.2.1, hps.2.2⟩
    -- For `LongM`, the `L`-step prefixes `{nextAIter r a | r < L}` for `a ∈ LongM` are pairwise disjoint,
    -- each of size `L`, inside `Fin k`, so `L * LongM.card ≤ k`, hence `LongM.card ≤ k / L`!
    have hLong_le : LongM.card ≤ k / L := by
      -- Map `(a ∈ LongM, r : Fin L)` injectively into `Fin k` via `nextAIter mate M_raw r.1 a`!
      have hval_ex : ∀ a ∈ LongM, ∀ r : Fin L, ∃ a' : Fin k, nextAIter mate M_raw r.1 a = some a' := by
        intro a ha r
        have hps := hper_spec a (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).1
        have hlt : r.1 < per a := lt_trans r.2 (Finset.mem_filter.mp ha).2
        have hEq : nextAIter mate M_raw (per a) a =
            (nextAIter mate M_raw r.1 a).bind (nextAIter mate M_raw (per a - r.1)) := by
          rw [← nextAIter_add, Nat.add_sub_of_le (le_of_lt hlt)]
        rw [hps.2.1] at hEq
        cases hv : nextAIter mate M_raw r.1 a with
        | none => rw [hv] at hEq; cases hEq
        | some a' => exact ⟨a', rfl⟩
      let fMap : (LongM ×ˢ (Finset.univ : Finset (Fin L))) → Fin k := fun q =>
        if h : q.1.1 ∈ LongM then Classical.choose (hval_ex q.1.1 h q.1.2) else q.1.1
      -- Even simpler: use `Finset.card_le_card_of_injOn` on `LongM ×ˢ Finset.univ`!
      let gMap : Fin k × Fin L → Fin k := fun q =>
        if h : q.1 ∈ LongM then Classical.choose (hval_ex q.1 h q.2) else q.1
      have hg_spec : ∀ a (ha : a ∈ LongM) (r : Fin L), nextAIter mate M_raw r.1 a = some (gMap (a, r)) := by
        intro a ha r; simp only [gMap, ha, ↓reduceDIte]; exact Classical.choose_spec (hval_ex a ha r)
      have hcard_prod : (LongM ×ˢ (Finset.univ : Finset (Fin L))).card ≤ (Finset.univ : Finset (Fin k)).card := by
        refine Finset.card_le_card_of_injOn gMap (fun _ _ => Finset.mem_univ _) ?_
        rintro ⟨a₁, r₁⟩ h1 ⟨a₂, r₂⟩ h2 heq
        have ha1 : a₁ ∈ LongM := (Finset.mem_product.mp h1).1
        have ha2 : a₂ ∈ LongM := (Finset.mem_product.mp h2).1
        have h1s := hg_spec a₁ ha1 r₁
        have h2s := hg_spec a₂ ha2 r₂
        rw [heq] at h1s
        -- Step backwards by `min r₁.1 r₂.1` using injectivity of `nextA`:
        have hiter_inj : ∀ d x₁ x₂ y, nextAIter mate M_raw d x₁ = some y → nextAIter mate M_raw d x₂ = some y → x₁ = x₂ := by
          intro d; induction d with
          | zero => intro x₁ x₂ y h1' h2'; simp only [nextAIter] at h1' h2'; exact Option.some.inj (h1'.trans h2'.symm)
          | succ d ihd =>
            intro x₁ x₂ y h1' h2'
            simp only [nextAIter] at h1' h2'
            cases hv1 : nextAIter mate M_raw d x₁ with
            | none => rw [hv1] at h1'; cases h1'
            | some z₁ =>
              cases hv2 : nextAIter mate M_raw d x₂ with
              | none => rw [hv2] at h2'; cases h2'
              | some z₂ =>
                rw [hv1] at h1'; rw [hv2] at h2'
                have hz : z₁ = z₂ := nextA_inj mate hmate_inj hM_rb h1' h2'
                exact ihd x₁ x₂ z₁ hv1 (hz ▸ hv2)
        -- First show `a₁ = a₂` (both are in `CycMins`, so minimal on their cycle!):
        have ha_eq : a₁ = a₂ := by
          have hreach12 : ∀ a b, a ∈ LongM → b ∈ LongM →
              (∃ s₁ < per a, ∃ s₂ < per b, nextAIter mate M_raw s₁ a = nextAIter mate M_raw s₂ b) → a ≤ b := by
            intro a b ha hb ⟨s₁, hs₁, s₂, hs₂, heq'⟩
            have hps_a := hper_spec a (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).1
            have hps_b := hper_spec b (Finset.mem_filter.mp (Finset.mem_filter.mp hb).1).1
            -- Advance both by `per a - s₁`? Even simpler: `nextAIter (per b - s₂) (nextAIter s₁ a) = some b`!
            have hstep : nextAIter mate M_raw (s₁ + (per b - s₂)) a = some b := by
              rw [nextAIter_add, heq', ← nextAIter_add, Nat.add_sub_of_le (le_of_lt hs₂), hps_b.2.1]
            -- Reduce `s₁ + (per b - s₂)` modulo `per a`:
            have hmod_a : ∀ n : ℕ, nextAIter mate M_raw (n % per a) a = nextAIter mate M_raw n a := by
              intro n
              have hstep_per : ∀ m : ℕ, nextAIter mate M_raw (m + per a) a = nextAIter mate M_raw m a := by
                intro m; rw [Nat.add_comm, nextAIter_add, hps_a.2.1]; rfl
              have hmul : ∀ q r' : ℕ, nextAIter mate M_raw (r' + per a * q) a = nextAIter mate M_raw r' a := by
                intro q; induction q with
                | zero => intro r'; simp
                | succ q ihq => intro r'; rw [Nat.mul_succ, ← Nat.add_assoc, hstep_per, ihq]
              have hdiv := Nat.div_add_mod n (per a)
              have := hmul (n / per a) (n % per a)
              rw [show n % per a + per a * (n / per a) = n by omega] at this
              exact this.symm
            have hrem_eq : nextAIter mate M_raw ((s₁ + (per b - s₂)) % per a) a = some b := by
              rw [hmod_a]; exact hstep
            exact (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).2 _ (Nat.mod_lt _ (by omega)) b hrem_eq
          have hr1_lt : r₁.1 < per a₁ := lt_trans r₁.2 (Finset.mem_filter.mp ha1).2
          have hr2_lt : r₂.1 < per a₂ := lt_trans r₂.2 (Finset.mem_filter.mp ha2).2
          exact le_antisymm (hreach12 a₁ a₂ ha1 ha2 ⟨r₁.1, hr1_lt, r₂.1, hr2_lt, h1s.trans h2s.symm⟩)
            (hreach12 a₂ a₁ ha2 ha1 ⟨r₂.1, hr2_lt, r₁.1, hr1_lt, h2s.trans h1s.symm⟩)
        subst ha_eq
        -- Now `nextAIter r₁.1 a₁ = nextAIter r₂.1 a₁` with `r₁.1, r₂.1 < L < per a₁`, so `r₁ = r₂`!
        have hr_eq : r₁ = r₂ := by
          have hps := hper_spec a₁ (Finset.mem_filter.mp (Finset.mem_filter.mp ha1).1).1
          have hr1_lt : r₁.1 < per a₁ := lt_trans r₁.2 (Finset.mem_filter.mp ha1).2
          have hr2_lt : r₂.1 < per a₁ := lt_trans r₂.2 (Finset.mem_filter.mp ha1).2
          by_contra hne
          rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
          · have hback := hiter_inj r₁.1 a₁ (by
              -- `nextAIter (r₂ - r₁) a₁ = some z`:
              exact Classical.choose (hval_ex a₁ ha1 ⟨r₂.1 - r₁.1, by omega⟩)) _ h1s (by
                have := Classical.choose_spec (hval_ex a₁ ha1 ⟨r₂.1 - r₁.1, by omega⟩)
                have hadd : nextAIter mate M_raw ((r₂.1 - r₁.1) + r₁.1) a₁ = some (gMap (a₁, r₂)) := by
                  rw [Nat.sub_add_cancel (le_of_lt hlt)]; exact h2s
                rw [nextAIter_add, this] at hadd; exact hadd)
            have hret : nextAIter mate M_raw (r₂.1 - r₁.1) a₁ = some a₁ := by
              have hs := Classical.choose_spec (hval_ex a₁ ha1 ⟨r₂.1 - r₁.1, by omega⟩)
              rwa [← hback] at hs
            exact hps.2.2 (r₂.1 - r₁.1) (by omega) (by omega) hret
          · have hback := hiter_inj r₂.1 a₁ (Classical.choose (hval_ex a₁ ha1 ⟨r₁.1 - r₂.1, by omega⟩)) _ h2s (by
                have := Classical.choose_spec (hval_ex a₁ ha1 ⟨r₁.1 - r₂.1, by omega⟩)
                have hadd : nextAIter mate M_raw ((r₁.1 - r₂.1) + r₂.1) a₁ = some (gMap (a₁, r₂)) := by
                  rw [Nat.sub_add_cancel (le_of_lt hlt)]; exact h1s
                rw [nextAIter_add, this] at hadd; exact hadd)
            have hret : nextAIter mate M_raw (r₁.1 - r₂.1) a₁ = some a₁ := by
              have hs := Classical.choose_spec (hval_ex a₁ ha1 ⟨r₁.1 - r₂.1, by omega⟩)
              rwa [← hback] at hs
            exact hps.2.2 (r₁.1 - r₂.1) (by omega) (by omega) hret
        exact Prod.ext rfl hr_eq
      rw [Finset.card_product, Finset.card_univ, Finset.card_univ, Fintype.card_fin, Fintype.card_fin] at hcard_prod
      exact Nat.le_div_iff_mul_le (by omega) |>.mpr hcard_prod
    omega
  -- (3) Closing-pair bound for every color `β : Fin k`:
  have hclose_bound : ∀ β : Fin k,
      (Finset.univ.filter fun a : Fin k =>
        pathStartA mate M₁ a ∈ B₀ ∧ (a, β, pathStartA mate M₁ a) ∈ Hstar.edges).card ≤
      (Finset.univ.filter fun q : Fin k × Fin k =>
        mate q.1 ∈ B₀ ∧ (q.2, β, mate q.1) ∈ Hstar.edges ∧
        ∃ ℓ ∈ Finset.Icc 1 L, nextAIter mate M_raw ℓ q.1 = some q.2 ∧
          ∀ r₁ r₂ : ℕ, r₁ < r₂ → r₂ ≤ ℓ → nextAIter mate M_raw r₁ q.1 ≠ nextAIter mate M_raw r₂ q.1).card +
      2 * (k / L) := by
    intro β
    let CloseSet : Finset (Fin k) := Finset.univ.filter fun a =>
      pathStartA mate M₁ a ∈ B₀ ∧ (a, β, pathStartA mate M₁ a) ∈ Hstar.edges
    -- For every `a ∈ CloseSet`, trace its unique acyclic path in `G_{M₁}` from `Sum.inr (pathStartA mate M₁ a)` to `Sum.inl a`:
    have hpath_ex : ∀ a ∈ CloseSet, ∃ (a₀ : Fin k) (ℓ : ℕ),
        mate a₀ = pathStartA mate M₁ a ∧ 1 ≤ ℓ ∧
        nextAIter mate M₁ ℓ a₀ = some a ∧
        ∀ r₁ r₂ : ℕ, r₁ < r₂ → r₂ ≤ ℓ → nextAIter mate M₁ r₁ a₀ ≠ nextAIter mate M₁ r₂ a₀ := by
      intro a ha
      rcases (Finset.mem_filter.mp ha).2 with ⟨hyB0, hyH⟩
      have hspec := pathStartA_spec mate hM1_rb hM1_acyc a
      -- Peel off the first step from `Sum.inr (pathStartA mate M₁ a)` (it cannot be `Sum.inl a` directly):
      rcases Relation.ReflTransGen.cases_head hspec.2 with hEq | ⟨w, h1, h2⟩
      · cases hEq
      · rcases w with a₀ | b'
        · have hma₀ : mate a₀ = pathStartA mate M₁ a := h1
          rcases Relation.ReflTransGen.cases_head h2 with hEq2 | ⟨w', h1', h2'⟩
          · have ha0a : a₀ = a := Sum.inl.inj hEq2
            subst ha0a
            exact absurd hma₀.symm (hno_mate _ hyH)
          · have htr : Relation.TransGen (Tripartite3Graph.directedUnionGraph mate M₁).Adj (Sum.inl a₀) (Sum.inl a) :=
              Relation.TransGen.head' h1' h2'
            rcases (directedUnion_A_reach_iff mate hmate_inj hM1_rb a₀ a).mp htr with ⟨ℓ, hℓpos, hiter⟩
            refine ⟨a₀, ℓ, hma₀, hℓpos, hiter, fun r₁ r₂ hr12 hr2 heq => ?_⟩
            -- If `nextAIter r₁ a₀ = nextAIter r₂ a₀`, both are `some z`, giving a cycle in `G_{M₁}`!
            have hsome : (nextAIter mate M₁ r₁ a₀).isSome := by
              have hEq' : nextAIter mate M₁ ℓ a₀ = (nextAIter mate M₁ r₁ a₀).bind (nextAIter mate M₁ (ℓ - r₁)) := by
                rw [← nextAIter_add, Nat.add_sub_of_le (by omega)]
              rw [hiter] at hEq'
              cases hv : nextAIter mate M₁ r₁ a₀ with
              | none => rw [hv] at hEq'; cases hEq'
              | some _ => rfl
            cases hv : nextAIter mate M₁ r₁ a₀ with
            | none => rw [hv] at hsome; cases hsome
            | some z =>
              have hcyc : nextAIter mate M₁ (r₂ - r₁) z = some z := by
                have hadd : nextAIter mate M₁ (r₁ + (r₂ - r₁)) a₀ = (nextAIter mate M₁ r₁ a₀).bind (nextAIter mate M₁ (r₂ - r₁)) :=
                  nextAIter_add mate M₁ r₁ (r₂ - r₁) a₀
                rw [Nat.add_sub_of_le (le_of_lt hr12), ← heq, hv] at hadd
                exact hadd.symm
              exact hM1_acyc (Sum.inl z) ((directedUnion_A_reach_iff mate hmate_inj hM1_rb z z).mpr ⟨r₂ - r₁, by omega, hcyc⟩)
        · cases h1
    -- Split `CloseSet` into short (`ℓ ≤ L`) and long (`L < ℓ`):
    let ShortC := CloseSet.filter fun a =>
      ∃ a₀ : Fin k, mate a₀ = pathStartA mate M₁ a ∧
        ∃ ℓ ∈ Finset.Icc 1 L, nextAIter mate M₁ ℓ a₀ = some a ∧
          ∀ r₁ r₂ : ℕ, r₁ < r₂ → r₂ ≤ ℓ → nextAIter mate M₁ r₁ a₀ ≠ nextAIter mate M₁ r₂ a₀
    let LongC := CloseSet \ ShortC
    have hsplit_C : CloseSet.card = ShortC.card + LongC.card := by
      have hsub : ShortC ⊆ CloseSet := filter_subset_any
      have hle := Finset.card_le_card hsub
      dsimp only [LongC]
      rw [Finset.card_sdiff_of_subset hsub]; omega
    -- `ShortC` injects via `a ↦ (a₀, a)` into the short `M_raw`-closing pairs!
    have hShortC_le : ShortC.card ≤ (Finset.univ.filter fun q : Fin k × Fin k =>
        mate q.1 ∈ B₀ ∧ (q.2, β, mate q.1) ∈ Hstar.edges ∧
        ∃ ℓ ∈ Finset.Icc 1 L, nextAIter mate M_raw ℓ q.1 = some q.2 ∧
          ∀ r₁ r₂ : ℕ, r₁ < r₂ → r₂ ≤ ℓ → nextAIter mate M_raw r₁ q.1 ≠ nextAIter mate M_raw r₂ q.1).card := by
      have hiter_mono : ∀ r x y, nextAIter mate M₁ r x = some y → nextAIter mate M_raw r x = some y := by
        intro r; induction r with
        | zero => intro x y h; exact h
        | succ r ih =>
          intro x y h; rw [nextAIter_succ_left] at h ⊢
          cases h1 : nextA mate M₁ x with
          | none => rw [h1] at h; cases h
          | some x' =>
            rw [h1] at h
            rcases (nextA_eq_some_iff mate hmate_inj hM1_rb x x').mp h1 with ⟨c, hc⟩
            have h1' : nextA mate M_raw x = some x' :=
              (nextA_eq_some_iff mate hmate_inj hM_rb x x').mpr ⟨c, hM1_sub hc⟩
            rw [h1']; exact ih x' y h
      have hShort_mem : ∀ a ∈ ShortC,
          a ∈ CloseSet ∧
          ∃ a₀ : Fin k, mate a₀ = pathStartA mate M₁ a ∧
            ∃ ℓ ∈ Finset.Icc 1 L, nextAIter mate M₁ ℓ a₀ = some a ∧
              ∀ r₁ r₂ : ℕ, r₁ < r₂ → r₂ ≤ ℓ → nextAIter mate M₁ r₁ a₀ ≠ nextAIter mate M₁ r₂ a₀ := by
        intro a ha; dsimp only [ShortC] at ha; rwa [mem_filter_any] at ha
      let mapA : Fin k → Fin k × Fin k := fun a =>
        if h : a ∈ ShortC then (Classical.choose (hShort_mem a h).2, a) else (a, a)
      refine Finset.card_le_card_of_injOn mapA ?_ ?_
      · intro a ha
        have ha' : a ∈ ShortC := ha
        simp only [mapA, ha', ↓reduceDIte]
        set a₀ := Classical.choose (hShort_mem a ha').2
        rcases Classical.choose_spec (hShort_mem a ha').2 with ⟨hma₀, ℓ, hℓ, hiter1, hdist1⟩
        have haCl := (hShort_mem a ha').1
        rcases (Finset.mem_filter.mp haCl).2 with ⟨hyB0, hyH⟩
        rw [Finset.mem_coe, mem_filter_any]
        refine ⟨Finset.mem_univ _, hma₀ ▸ hyB0, hma₀ ▸ hyH, ℓ, hℓ, hiter_mono ℓ a₀ a hiter1, ?_⟩
        intro r₁ r₂ hr12 hr2 heq
        have hsome1 : ∀ r ≤ ℓ, ∃ z, nextAIter mate M₁ r a₀ = some z := by
          intro r hr
          have hEq' : nextAIter mate M₁ ℓ a₀ = (nextAIter mate M₁ r a₀).bind (nextAIter mate M₁ (ℓ - r)) := by
            rw [← nextAIter_add, Nat.add_sub_of_le hr]
          rw [hiter1] at hEq'
          cases hv : nextAIter mate M₁ r a₀ with
          | none => rw [hv] at hEq'; cases hEq'
          | some z => exact ⟨z, rfl⟩
        rcases hsome1 r₁ (by omega) with ⟨z₁, hz₁⟩
        rcases hsome1 r₂ hr2 with ⟨z₂, hz₂⟩
        have hr1' := hiter_mono r₁ a₀ z₁ hz₁
        have hr2' := hiter_mono r₂ a₀ z₂ hz₂
        rw [hr1', hr2'] at heq
        exact hdist1 r₁ r₂ hr12 hr2 (hz₁.trans (heq.trans hz₂.symm))
      · intro a₁ h1 a₂ h2 heq
        have h1' : a₁ ∈ ShortC := h1
        have h2' : a₂ ∈ ShortC := h2
        simp only [mapA, h1', h2', ↓reduceDIte] at heq
        exact (Prod.mk.inj heq).2
    -- `LongC.card ≤ 2 * (k / L)`: each `a ∈ LongC` has a start `a₀` with `L < ℓ`, and distinct starts `a₀`
    -- have pairwise disjoint `L`-step prefixes in `M₁` (since `nextA mate M₁` is injective and `M₁` is acyclic),
    -- so at most `k / L` distinct starts `a₀` occur, and by `Hstar.CodegLe 2` at most `2` vertices `a ∈ LongC` share `mate a₀`!
    have hLongC_le : LongC.card ≤ 2 * (k / L) := by
      let LongStarts : Finset (Fin k) := LongC.attach.image fun a =>
        Classical.choose (hpath_ex a.1 (Finset.mem_sdiff.mp a.2).1)
      have hstart_long : ∀ a₀ ∈ LongStarts, ∃ (a : Fin k) (ℓ : ℕ),
          L < ℓ ∧ nextAIter mate M₁ ℓ a₀ = some a ∧
          (∀ u, ¬ (Tripartite3Graph.directedUnionGraph mate M₁).Adj u (Sum.inr (mate a₀))) := by
        intro a₀ ha₀
        rcases Finset.mem_image.mp ha₀ with ⟨⟨a, haL⟩, _, rfl⟩
        rcases Finset.mem_sdiff.mp haL with ⟨haCl, hnaSh⟩
        rcases Classical.choose_spec (hpath_ex a haCl) with ⟨ℓ, hma₀, hℓ1, hiter1, hdist1⟩
        have hℓgt : L < ℓ := by
          by_contra hle; push Not at hle
          apply hnaSh
          dsimp only [ShortC]; rw [mem_filter_any]
          exact ⟨haCl, _, hma₀, ℓ, Finset.mem_Icc.mpr ⟨hℓ1, hle⟩, hiter1, hdist1⟩
        exact ⟨a, ℓ, hℓgt, hiter1, by rw [hma₀]; exact (pathStartA_spec mate hM1_rb hM1_acyc a).1⟩
      -- Bound `LongStarts.card ≤ k / L` by injecting `LongStarts × Fin L` into `Fin k`!
      have hval1 : ∀ a₀ ∈ LongStarts, ∀ r : Fin L, ∃ z : Fin k, nextAIter mate M₁ r.1 a₀ = some z := by
        intro a₀ ha₀ r
        rcases hstart_long a₀ ha₀ with ⟨a, ℓ, hℓgt, hiter1, _⟩
        have hEq' : nextAIter mate M₁ ℓ a₀ = (nextAIter mate M₁ r.1 a₀).bind (nextAIter mate M₁ (ℓ - r.1)) := by
          rw [← nextAIter_add, Nat.add_sub_of_le (by omega)]
        rw [hiter1] at hEq'
        cases hv : nextAIter mate M₁ r.1 a₀ with
        | none => rw [hv] at hEq'; cases hEq'
        | some z => exact ⟨z, rfl⟩
      let gStart : Fin k × Fin L → Fin k := fun q =>
        if h : q.1 ∈ LongStarts then Classical.choose (hval1 q.1 h q.2) else q.1
      have hgStart_spec : ∀ a₀ (ha₀ : a₀ ∈ LongStarts) (r : Fin L),
          nextAIter mate M₁ r.1 a₀ = some (gStart (a₀, r)) := fun a₀ ha₀ r => by
        simp only [gStart, ha₀, ↓reduceDIte]; exact Classical.choose_spec (hval1 a₀ ha₀ r)
      have hLS_le : LongStarts.card ≤ k / L := by
        have hprod : (LongStarts ×ˢ (Finset.univ : Finset (Fin L))).card ≤ (Finset.univ : Finset (Fin k)).card := by
          refine Finset.card_le_card_of_injOn gStart (fun _ _ => Finset.mem_univ _) ?_
          rintro ⟨a₁, r₁⟩ h1 ⟨a₂, r₂⟩ h2 heq
          have ha1 : a₁ ∈ LongStarts := (Finset.mem_product.mp h1).1
          have ha2 : a₂ ∈ LongStarts := (Finset.mem_product.mp h2).1
          have h1s := hgStart_spec a₁ ha1 r₁
          have h2s := hgStart_spec a₂ ha2 r₂
          rw [heq] at h1s
          -- Helper: injectivity of `nextAIter mate M₁ d`:
          have hiter_inj : ∀ d x₁ x₂ y, nextAIter mate M₁ d x₁ = some y → nextAIter mate M₁ d x₂ = some y → x₁ = x₂ := by
            intro d; induction d with
            | zero => intro x₁ x₂ y h1' h2'; simp only [nextAIter] at h1' h2'; exact Option.some.inj (h1'.trans h2'.symm)
            | succ d ihd =>
              intro x₁ x₂ y h1' h2'; simp only [nextAIter] at h1' h2'
              cases hv1 : nextAIter mate M₁ d x₁ with
              | none => rw [hv1] at h1'; cases h1'
              | some z₁ =>
                cases hv2 : nextAIter mate M₁ d x₂ with
                | none => rw [hv2] at h2'; cases h2'
                | some z₂ =>
                  rw [hv1] at h1'; rw [hv2] at h2'
                  exact ihd x₁ x₂ z₁ hv1 (nextA_inj mate hmate_inj hM1_rb h1' h2' ▸ hv2)
          -- Helper: `a₀ ∈ LongStarts` has NO `nextA` predecessor (since `mate a₀` has no incoming edge in `G_{M₁}`)!
          have hno_pred : ∀ a₀ ∈ LongStarts, ∀ x, nextA mate M₁ x ≠ some a₀ := by
            intro a₀ ha₀ x hx
            rcases hstart_long a₀ ha₀ with ⟨_, _, _, _, hnoin⟩
            rcases (nextA_eq_some_iff mate hmate_inj hM1_rb x a₀).mp hx with ⟨c, hc⟩
            exact hnoin (Sum.inl x) ⟨c, hc⟩
          -- Show `r₁.1 = r₂.1` (otherwise the larger index gives a `nextA`-predecessor of the smaller start!):
          have hr_eq : r₁ = r₂ := by
            by_contra hne
            rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
            · rcases hval1 a₂ ha2 ⟨r₂.1 - r₁.1, by omega⟩ with ⟨z, hz⟩
              have hback : a₁ = z := hiter_inj r₁.1 a₁ z _ h1s (by
                have hadd : nextAIter mate M₁ ((r₂.1 - r₁.1) + r₁.1) a₂ = some (gStart (a₂, r₂)) := by
                  rw [Nat.sub_add_cancel (le_of_lt hlt)]; exact h2s
                rw [nextAIter_add, hz] at hadd; exact hadd)
              subst hback
              -- Since `r₂.1 - r₁.1 ≥ 1`, `nextAIter (r₂ - r₁) a₂ = some a₁` gives a `nextA` predecessor of `a₁`!
              obtain ⟨d, hd⟩ : ∃ d, r₂.1 - r₁.1 = d + 1 := ⟨r₂.1 - r₁.1 - 1, by omega⟩
              have hz' : nextAIter mate M₁ (d + 1) a₂ = some a₁ := by simpa [← hd] using hz
              rw [nextAIter] at hz'
              cases hv : nextAIter mate M₁ d a₂ with
              | none => rw [hv] at hz'; cases hz'
              | some x => rw [hv] at hz'; exact hno_pred a₁ ha1 x hz'
            · rcases hval1 a₁ ha1 ⟨r₁.1 - r₂.1, by omega⟩ with ⟨z, hz⟩
              have hback : a₂ = z := hiter_inj r₂.1 a₂ z _ h2s (by
                have hadd : nextAIter mate M₁ ((r₁.1 - r₂.1) + r₂.1) a₁ = some (gStart (a₂, r₂)) := by
                  rw [Nat.sub_add_cancel (le_of_lt hlt)]; exact h1s
                rw [nextAIter_add, hz] at hadd; exact hadd)
              subst hback
              obtain ⟨d, hd⟩ : ∃ d, r₁.1 - r₂.1 = d + 1 := ⟨r₁.1 - r₂.1 - 1, by omega⟩
              have hz' : nextAIter mate M₁ (d + 1) a₁ = some a₂ := by simpa [← hd] using hz
              rw [nextAIter] at hz'
              cases hv : nextAIter mate M₁ d a₁ with
              | none => rw [hv] at hz'; cases hz'
              | some x => rw [hv] at hz'; exact hno_pred a₂ ha2 x hz'
          subst hr_eq
          exact Prod.ext (hiter_inj r₁.1 a₁ a₂ _ h1s h2s) rfl
        rw [Finset.card_product, Finset.card_univ, Finset.card_univ, Fintype.card_fin, Fintype.card_fin] at hprod
        exact Nat.le_div_iff_mul_le (by omega) |>.mpr hprod
      -- Each `a₀ ∈ LongStarts` covers at most `2` elements `a ∈ LongC` (since `(a, β, mate a₀) ∈ Hstar.edges` and `CodegLe 2`):
      have hsub_fib : LongC ⊆ LongStarts.biUnion fun a₀ => Finset.univ.filter fun a : Fin k => (a, β, mate a₀) ∈ Hstar.edges := by
        intro a ha
        have haCl := (Finset.mem_sdiff.mp ha).1
        set a₀ := Classical.choose (hpath_ex a haCl)
        rcases Classical.choose_spec (hpath_ex a haCl) with ⟨_, hma₀, _, _, _⟩
        refine Finset.mem_biUnion.mpr ⟨a₀, Finset.mem_image.mpr ⟨⟨a, ha⟩, Finset.mem_attach _ _, rfl⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hma₀ ▸ (Finset.mem_filter.mp haCl).2.2⟩⟩
      have hfib_le2 : ∀ a₀ ∈ LongStarts, (Finset.univ.filter fun a : Fin k => (a, β, mate a₀) ∈ Hstar.edges).card ≤ 2 := by
        intro a₀ _
        have hle : (Finset.univ.filter fun a : Fin k => (a, β, mate a₀) ∈ Hstar.edges).card ≤
            (Hstar.edges.filter fun t => t.2.1 = β ∧ t.2.2 = mate a₀).card :=
          Finset.card_le_card_of_injOn (fun a => (a, β, mate a₀))
            (fun a ha => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp ha).2, rfl, rfl⟩)
            (fun _ _ _ _ h => (Prod.mk.inj h).1)
        exact le_trans hle (hcodeg.2.2 β (mate a₀))
      calc LongC.card ≤ _ := Finset.card_le_card hsub_fib
        _ ≤ ∑ a₀ ∈ LongStarts, _ := Finset.card_biUnion_le
        _ ≤ ∑ _a₀ ∈ LongStarts, 2 := Finset.sum_le_sum hfib_le2
        _ = 2 * LongStarts.card := by simp [mul_comm]
        _ ≤ 2 * (k / L) := Nat.mul_le_mul_left 2 hLS_le
    dsimp only [CloseSet] at hsplit_C; omega
  exact ⟨M₁, hM1_sub, hM1_rb, hM1_acyc, hdel_le, hclose_bound⟩

end CycleBreaking

/-! ## Chain-Rule Moment Bounds for Short Cycles & Closing Paths -/

section ChainRuleMoments

/-- **Expected short cycles (`expect_short_cycles_le`):**
Under any distribution `μ` on rainbow matchings `M_raw : Ω → Finset (Fin k × Fin k × B)`
in `Hstar` satisfying `CodegLe 2` and the chain-rule bound `μ.prob (F ⊆ M_raw) ≤ (C_cr / k)^|F|`,
the expected number of short-cycle vertices of period `2 ≤ ℓ ≤ L` is at most `∑ ℓ ∈ Icc 2 L, (2 * C_cr)^ℓ`. -/
theorem expect_short_cycles_le {Ω : Type*} [Fintype Ω] {k : ℕ} {B : Type*} [Fintype B] [DecidableEq B]
    (μ : FinProb Ω) (mate : Fin k → B) (hmate_inj : Function.Injective mate)
    (Hstar : Tripartite3Graph (Fin k) (Fin k) B) (hcodeg : Hstar.CodegLe 2)
    (M_raw : Ω → Finset (Fin k × Fin k × B))
    (hM_rb : ∀ ω, Hstar.IsRainbowMatching (M_raw ω))
    (C_cr : ℝ) (hC_nn : 0 ≤ C_cr) (hk_pos : (0 : ℝ) < (k : ℝ))
    (hCR : ∀ F : Finset (Fin k × Fin k × B), F ⊆ Hstar.edges →
      μ.prob (fun ω => F ⊆ M_raw ω) ≤ (C_cr / (k : ℝ)) ^ F.card)
    (L : ℕ) :
    μ.expect (fun ω =>
      ((Finset.univ.filter fun a : Fin k =>
        ∃ ℓ ∈ Finset.Icc 2 L, nextAIter mate (M_raw ω) ℓ a = some a ∧
          ∀ r : ℕ, 0 < r → r < ℓ → nextAIter mate (M_raw ω) r a ≠ some a).card : ℝ)) ≤
      ∑ ℓ ∈ Finset.Icc 2 L, (2 * C_cr) ^ ℓ := by
  -- For each `ℓ ∈ Icc 2 L`, define candidate simple `ℓ`-cycles as `ℓ`-tuples of triples in `Hstar.edges`:
  let CandCyc (ℓ : ℕ) : Finset (Fin ℓ → Fin k × Fin k × B) :=
    Finset.univ.filter fun f =>
      (∀ j : Fin ℓ, f j ∈ Hstar.edges) ∧
      (∀ j : Fin ℓ, (f j).2.2 = mate (f ⟨(j.1 + 1) % ℓ, Nat.mod_lt _ (Nat.pos_of_ne_zero (by
        intro h; subst h; exact Fin.elim0 j))⟩).1) ∧
      Function.Injective (fun j : Fin ℓ => (f j).1)
  -- Wait: for every `ω`, each `a` with minimal period `ℓ ∈ Icc 2 L` determines a realized `f ∈ CandCyc ℓ`!
  have hpoint : ∀ ω : Ω,
      ((Finset.univ.filter fun a : Fin k =>
        ∃ ℓ ∈ Finset.Icc 2 L, nextAIter mate (M_raw ω) ℓ a = some a ∧
          ∀ r : ℕ, 0 < r → r < ℓ → nextAIter mate (M_raw ω) r a ≠ some a).card : ℝ) ≤
      ∑ ℓ ∈ Finset.Icc 2 L, ∑ f ∈ CandCyc ℓ,
        if (Finset.univ.image f) ⊆ M_raw ω then (1 : ℝ) else 0 := by
    intro ω
    have hnat : (Finset.univ.filter fun a : Fin k =>
        ∃ ℓ ∈ Finset.Icc 2 L, nextAIter mate (M_raw ω) ℓ a = some a ∧
          ∀ r : ℕ, 0 < r → r < ℓ → nextAIter mate (M_raw ω) r a ≠ some a).card ≤
        ∑ ℓ ∈ Finset.Icc 2 L, ((CandCyc ℓ).filter fun f => Finset.univ.image f ⊆ M_raw ω).card := by
      have hsub : (Finset.univ.filter fun a : Fin k =>
          ∃ ℓ ∈ Finset.Icc 2 L, nextAIter mate (M_raw ω) ℓ a = some a ∧
            ∀ r : ℕ, 0 < r → r < ℓ → nextAIter mate (M_raw ω) r a ≠ some a) ⊆
          (Finset.Icc 2 L).biUnion fun ℓ =>
            Finset.univ.filter fun a : Fin k =>
              nextAIter mate (M_raw ω) ℓ a = some a ∧
              ∀ r : ℕ, 0 < r → r < ℓ → nextAIter mate (M_raw ω) r a ≠ some a := by
        intro a ha
        rw [mem_filter_any] at ha
        rcases ha.2 with ⟨ℓ, hℓ, h1, h2⟩
        exact Finset.mem_biUnion.mpr ⟨ℓ, hℓ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2⟩⟩
      refine le_trans (Finset.card_le_card hsub) (le_trans Finset.card_biUnion_le ?_)
      refine Finset.sum_le_sum fun ℓ hℓ => ?_
      have hℓpos : 0 < ℓ := by have := (Finset.mem_Icc.mp hℓ).1; omega
      -- Inject each `a` with minimal period `ℓ` into `(CandCyc ℓ).filter (image f ⊆ M_raw ω)` via `j ↦ unique triple at step j`:
      let S_ℓ := Finset.univ.filter fun a : Fin k =>
        nextAIter mate (M_raw ω) ℓ a = some a ∧
        ∀ r : ℕ, 0 < r → r < ℓ → nextAIter mate (M_raw ω) r a ≠ some a
      have hex_f : ∀ a ∈ S_ℓ, ∃ f ∈ (CandCyc ℓ).filter (fun f => Finset.univ.image f ⊆ M_raw ω),
          (f ⟨0, hℓpos⟩).1 = a := by
        intro a ha
        rcases (Finset.mem_filter.mp ha).2 with ⟨hret, hmin⟩
        have hstep_ex : ∀ r ≤ ℓ, ∃ z, nextAIter mate (M_raw ω) r a = some z := by
          intro r hr
          have hEq : nextAIter mate (M_raw ω) ℓ a =
              (nextAIter mate (M_raw ω) r a).bind (nextAIter mate (M_raw ω) (ℓ - r)) := by
            rw [← nextAIter_add, Nat.add_sub_of_le hr]
          rw [hret] at hEq
          cases hv : nextAIter mate (M_raw ω) r a with
          | none => rw [hv] at hEq; cases hEq
          | some z => exact ⟨z, rfl⟩
        let vAt (j : Fin ℓ) : Fin k := Classical.choose (hstep_ex j.1 (le_of_lt j.2))
        have hvAt_spec : ∀ j : Fin ℓ, nextAIter mate (M_raw ω) j.1 a = some (vAt j) := fun j =>
          Classical.choose_spec (hstep_ex j.1 (le_of_lt j.2))
        have hv0 : vAt ⟨0, hℓpos⟩ = a := Option.some.inj (hvAt_spec ⟨0, hℓpos⟩).symm
        have hnext_v : ∀ j : Fin ℓ,
            ∃ c : Fin k, (vAt j, c, mate (vAt ⟨(j.1 + 1) % ℓ, Nat.mod_lt _ hℓpos⟩)) ∈ M_raw ω := by
          intro j
          refine (nextA_eq_some_iff mate hmate_inj (hM_rb ω) _ _).mp ?_
          have h1 : nextAIter mate (M_raw ω) (j.1 + 1) a = nextA mate (M_raw ω) (vAt j) := by
            rw [nextAIter, hvAt_spec j]; rfl
          rw [← h1]
          by_cases hlast : j.1 + 1 = ℓ
          · have hmod0 : (j.1 + 1) % ℓ = 0 := by rw [hlast, Nat.mod_self]
            have hEq' : (⟨(j.1 + 1) % ℓ, Nat.mod_lt _ hℓpos⟩ : Fin ℓ) = ⟨0, hℓpos⟩ := Fin.ext hmod0
            rw [hEq', hv0, hlast, hret]
          · have hlt : j.1 + 1 < ℓ := by omega
            have hmod : (j.1 + 1) % ℓ = j.1 + 1 := Nat.mod_eq_of_lt hlt
            have hspec := hvAt_spec ⟨(j.1 + 1) % ℓ, Nat.mod_lt _ hℓpos⟩
            simpa [hmod] using hspec
        let f : Fin ℓ → Fin k × Fin k × B := fun j =>
          (vAt j, Classical.choose (hnext_v j), mate (vAt ⟨(j.1 + 1) % ℓ, Nat.mod_lt _ hℓpos⟩))
        have hf_M : ∀ j : Fin ℓ, f j ∈ M_raw ω := fun j => Classical.choose_spec (hnext_v j)
        have hf_inj : Function.Injective (fun j : Fin ℓ => (f j).1) := by
          intro j₁ j₂ heq
          change vAt j₁ = vAt j₂ at heq
          have hiter_eq : nextAIter mate (M_raw ω) j₁.1 a = nextAIter mate (M_raw ω) j₂.1 a := by
            rw [hvAt_spec j₁, hvAt_spec j₂, heq]
          have hiter_inj : ∀ d x₁ x₂ y, nextAIter mate (M_raw ω) d x₁ = some y →
              nextAIter mate (M_raw ω) d x₂ = some y → x₁ = x₂ := by
            intro d; induction d with
            | zero => intro x₁ x₂ y h1' h2'; simp only [nextAIter] at h1' h2'; exact Option.some.inj (h1'.trans h2'.symm)
            | succ d ihd =>
              intro x₁ x₂ y h1' h2'; simp only [nextAIter] at h1' h2'
              cases hv1 : nextAIter mate (M_raw ω) d x₁ with
              | none => rw [hv1] at h1'; cases h1'
              | some z₁ =>
                cases hv2 : nextAIter mate (M_raw ω) d x₂ with
                | none => rw [hv2] at h2'; cases h2'
                | some z₂ =>
                  rw [hv1] at h1'; rw [hv2] at h2'
                  exact ihd x₁ x₂ z₁ hv1 (nextA_inj mate hmate_inj (hM_rb ω) h1' h2' ▸ hv2)
          by_contra hne
          rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
          · rcases hstep_ex (j₂.1 - j₁.1) (by omega) with ⟨z, hz⟩
            have hadd : nextAIter mate (M_raw ω) ((j₂.1 - j₁.1) + j₁.1) a = some (vAt j₁) := by
              rw [Nat.sub_add_cancel (le_of_lt hlt), ← hiter_eq, hvAt_spec j₁]
            rw [nextAIter_add, hz] at hadd
            have hza : a = z := hiter_inj j₁.1 a z (vAt j₁) (hvAt_spec j₁) hadd
            exact hmin (j₂.1 - j₁.1) (by omega) (by omega) (hza ▸ hz)
          · rcases hstep_ex (j₁.1 - j₂.1) (by omega) with ⟨z, hz⟩
            have hadd : nextAIter mate (M_raw ω) ((j₁.1 - j₂.1) + j₂.1) a = some (vAt j₂) := by
              rw [Nat.sub_add_cancel (le_of_lt hlt), hiter_eq, hvAt_spec j₂]
            rw [nextAIter_add, hz] at hadd
            have hza : a = z := hiter_inj j₂.1 a z (vAt j₂) (hvAt_spec j₂) hadd
            exact hmin (j₁.1 - j₂.1) (by omega) (by omega) (hza ▸ hz)
        refine ⟨f, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          fun j => (hM_rb ω).1 (hf_M j), fun j => rfl, hf_inj⟩,
          fun t ht => by rcases Finset.mem_image.mp ht with ⟨j, _, rfl⟩; exact hf_M j⟩, hv0⟩
      let pickF : Fin k → (Fin ℓ → Fin k × Fin k × B) := fun a =>
        if h : a ∈ S_ℓ then Classical.choose (hex_f a h)
        else fun _ => (a, a, mate a)
      refine Finset.card_le_card_of_injOn pickF ?_ ?_
      · intro a ha
        have ha' : a ∈ S_ℓ := ha
        simp only [pickF, ha', ↓reduceDIte]
        exact (Classical.choose_spec (hex_f a ha')).1
      · intro a₁ h1 a₂ h2 heq
        have h1' : a₁ ∈ S_ℓ := h1
        have h2' : a₂ ∈ S_ℓ := h2
        have s1 := (Classical.choose_spec (hex_f a₁ h1')).2
        have s2 := (Classical.choose_spec (hex_f a₂ h2')).2
        simp only [pickF, h1', h2', ↓reduceDIte] at heq
        rw [← s1, ← s2, heq]
    have hcast : ((Finset.univ.filter fun a : Fin k =>
        ∃ ℓ ∈ Finset.Icc 2 L, nextAIter mate (M_raw ω) ℓ a = some a ∧
          ∀ r : ℕ, 0 < r → r < ℓ → nextAIter mate (M_raw ω) r a ≠ some a).card : ℝ) ≤
        ∑ ℓ ∈ Finset.Icc 2 L, (((CandCyc ℓ).filter fun f => Finset.univ.image f ⊆ M_raw ω).card : ℝ) := by
      exact_mod_cast hnat
    refine le_trans hcast (le_of_eq ?_)
    refine Finset.sum_congr rfl fun ℓ _ => ?_
    rw [Finset.card_filter, Nat.cast_sum]
    exact Finset.sum_congr rfl fun f _ => by split_ifs <;> norm_num
  -- Bound `(CandCyc ℓ).card ≤ (2 * k)^ℓ`:
  have hCand_card : ∀ ℓ ∈ Finset.Icc 2 L, ((CandCyc ℓ).card : ℝ) ≤ (2 * (k : ℝ)) ^ ℓ := by
    intro ℓ hℓ
    have hℓpos : 0 < ℓ := by have := (Finset.mem_Icc.mp hℓ).1; omega
    -- Each `f ∈ CandCyc ℓ` is determined by `verts := fun j => (f j).1 : Fin ℓ → Fin k`
    -- and for each `j`, `c_j := (f j).2.1` among the `≤ 2` colors with `(verts j, c_j, mate (verts (j+1))) ∈ Hstar.edges`!
    have hnat : (CandCyc ℓ).card ≤ (2 * k) ^ ℓ := by
      have hpart : CandCyc ℓ ⊆ (Finset.univ : Finset (Fin ℓ → Fin k)).biUnion fun vs =>
          (CandCyc ℓ).filter fun f => (fun j => (f j).1) = vs := fun f hf =>
        Finset.mem_biUnion.mpr ⟨fun j => (f j).1, Finset.mem_univ _, Finset.mem_filter.mpr ⟨hf, rfl⟩⟩
      have hfib : ∀ vs : Fin ℓ → Fin k,
          ((CandCyc ℓ).filter fun f => (fun j => (f j).1) = vs).card ≤ 2 ^ ℓ := by
        intro vs
        let colsOf (j : Fin ℓ) : Finset (Fin k) :=
          Finset.univ.filter fun c => (vs j, c, mate (vs ⟨(j.1 + 1) % ℓ, Nat.mod_lt _ hℓpos⟩)) ∈ Hstar.edges
        have hcol_le2 : ∀ j : Fin ℓ, (colsOf j).card ≤ 2 := by
          intro j
          have hle : (colsOf j).card ≤ (Hstar.edges.filter fun t =>
              t.1 = vs j ∧ t.2.2 = mate (vs ⟨(j.1 + 1) % ℓ, Nat.mod_lt _ hℓpos⟩)).card :=
            Finset.card_le_card_of_injOn (fun c => (vs j, c, mate (vs ⟨(j.1 + 1) % ℓ, Nat.mod_lt _ hℓpos⟩)))
              (fun c hc => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hc).2, rfl, rfl⟩)
              (fun _ _ _ _ h => (Prod.mk.inj (Prod.mk.inj h).2).1)
          exact le_trans hle (hcodeg.2.1 _ _)
        have hinj : ((CandCyc ℓ).filter fun f => (fun j => (f j).1) = vs).card ≤
            (Fintype.piFinset colsOf).card := by
          refine Finset.card_le_card_of_injOn (fun f j => (f j).2.1) ?_ ?_
          · intro f hf
            rcases Finset.mem_filter.mp hf with ⟨hfC, hvs⟩
            rcases (Finset.mem_filter.mp hfC).2 with ⟨hfH, hfmate, _⟩
            rw [Finset.mem_coe, Fintype.mem_piFinset]; intro j
            have h1 : (f j).1 = vs j := congrFun hvs j
            have h2 : (f j).2.2 = mate (vs ⟨(j.1 + 1) % ℓ, Nat.mod_lt _ hℓpos⟩) := by
              rw [hfmate j, congrFun hvs _]
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
            have htrip : f j = (vs j, (f j).2.1, mate (vs ⟨(j.1 + 1) % ℓ, Nat.mod_lt _ hℓpos⟩)) := by
              refine Prod.ext h1 (Prod.ext rfl h2)
            exact htrip ▸ hfH j
          · intro f₁ h1 f₂ h2 hceq
            rcases Finset.mem_filter.mp h1 with ⟨h1C, hvs1⟩
            rcases Finset.mem_filter.mp h2 with ⟨h2C, hvs2⟩
            funext j
            refine Prod.ext ((congrFun hvs1 j).trans (congrFun hvs2 j).symm) (Prod.ext (congrFun hceq j) ?_)
            rw [(Finset.mem_filter.mp h1C).2.2.1 j, (Finset.mem_filter.mp h2C).2.2.1 j,
              congrFun hvs1 _, congrFun hvs2 _]
        calc ((CandCyc ℓ).filter fun f => (fun j => (f j).1) = vs).card
            ≤ (Fintype.piFinset colsOf).card := hinj
          _ = ∏ j : Fin ℓ, (colsOf j).card := Fintype.card_piFinset colsOf
          _ ≤ ∏ _j : Fin ℓ, 2 := Finset.prod_le_prod fun j _ => hcol_le2 j
          _ = 2 ^ ℓ := by simp
      calc (CandCyc ℓ).card ≤ _ := Finset.card_le_card hpart
        _ ≤ ∑ vs : Fin ℓ → Fin k, ((CandCyc ℓ).filter fun f => (fun j => (f j).1) = vs).card := Finset.card_biUnion_le
        _ ≤ ∑ _vs : Fin ℓ → Fin k, 2 ^ ℓ := Finset.sum_le_sum fun vs _ => hfib vs
        _ = k ^ ℓ * 2 ^ ℓ := by simp [Fintype.card_pi]
        _ = (2 * k) ^ ℓ := by rw [mul_pow]; ring
    exact_mod_cast hnat
  -- Take expectation and apply `hCR` on each `f ∈ CandCyc ℓ` (`(Finset.univ.image f).card = ℓ`):
  calc μ.expect _
      ≤ μ.expect (fun ω => ∑ ℓ ∈ Finset.Icc 2 L, ∑ f ∈ CandCyc ℓ,
          if Finset.univ.image f ⊆ M_raw ω then (1 : ℝ) else 0) := μ.expect_mono hpoint
    _ = ∑ ℓ ∈ Finset.Icc 2 L, ∑ f ∈ CandCyc ℓ, μ.prob (fun ω => Finset.univ.image f ⊆ M_raw ω) := by
        rw [μ.expect_sum]
        refine Finset.sum_congr rfl fun ℓ _ => ?_
        rw [μ.expect_sum]
        exact Finset.sum_congr rfl fun f _ => (FinProb.prob_eq_expect_ite μ _).symm
    _ ≤ ∑ ℓ ∈ Finset.Icc 2 L, ∑ _f ∈ CandCyc ℓ, (C_cr / (k : ℝ)) ^ ℓ := by
        refine Finset.sum_le_sum fun ℓ _ => Finset.sum_le_sum fun f hf => ?_
        rcases (Finset.mem_filter.mp hf).2 with ⟨hfH, _, hfinj⟩
        have hsubH : Finset.univ.image f ⊆ Hstar.edges := fun t ht => by
          rcases Finset.mem_image.mp ht with ⟨j, _, rfl⟩; exact hfH j
        have hcard : (Finset.univ.image f).card = ℓ := by
          rw [Finset.card_image_of_injective _ (fun j₁ j₂ h => hfinj (congrArg Prod.fst h))]; simp
        simpa [hcard] using hCR (Finset.univ.image f) hsubH
    _ = ∑ ℓ ∈ Finset.Icc 2 L, ((CandCyc ℓ).card : ℝ) * (C_cr / (k : ℝ)) ^ ℓ :=
        Finset.sum_congr rfl fun ℓ _ => by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ ℓ ∈ Finset.Icc 2 L, (2 * (k : ℝ)) ^ ℓ * (C_cr / (k : ℝ)) ^ ℓ :=
        Finset.sum_le_sum fun ℓ hℓ => mul_le_mul_of_nonneg_right (hCand_card ℓ hℓ) (by positivity)
    _ = ∑ ℓ ∈ Finset.Icc 2 L, (2 * C_cr) ^ ℓ :=
        Finset.sum_congr rfl fun ℓ _ => by
          rw [← mul_pow]; congr 1; field_simp [ne_of_gt hk_pos]

/-- **Second-moment bound for short closing paths (`expect_sq_closing_paths_le`):**
For any fixed color `β : Fin k` and `1 ≤ ℓ`, letting `X_{β, ℓ}(ω)` be the number of
pairs `(a₀, a_ℓ)` with `mate a₀ ∈ B₀`, `(a_ℓ, β, mate a₀) ∈ Hstar.edges`, and a simple
length-`ℓ` `nextA`-path from `a₀` to `a_ℓ` in `M_raw ω`:
`E[X_{β, ℓ}²] ≤ 2 * (2 * C_cr)^ℓ + 4 * (2 * C_cr)^{2ℓ}`. -/
theorem expect_sq_closing_paths_le {Ω : Type*} [Fintype Ω] {k : ℕ} {B : Type*} [Fintype B] [DecidableEq B]
    (μ : FinProb Ω) (mate : Fin k → B) (hmate_inj : Function.Injective mate)
    (Hstar : Tripartite3Graph (Fin k) (Fin k) B) (hcodeg : Hstar.CodegLe 2)
    (B₀ : Finset B)
    (M_raw : Ω → Finset (Fin k × Fin k × B))
    (hM_rb : ∀ ω, Hstar.IsRainbowMatching (M_raw ω))
    (hM_noB0 : ∀ ω, ∀ t ∈ M_raw ω, t.2.2 ∉ B₀)
    (C_cr : ℝ) (hC_nn : 0 ≤ C_cr) (hk_pos : (0 : ℝ) < (k : ℝ))
    (hCR : ∀ F : Finset (Fin k × Fin k × B), F ⊆ Hstar.edges →
      μ.prob (fun ω => F ⊆ M_raw ω) ≤ (C_cr / (k : ℝ)) ^ F.card)
    (β : Fin k) (ℓ : ℕ) (hℓ : 1 ≤ ℓ) :
    let X (ω : Ω) : ℝ :=
      ((Finset.univ.filter fun q : Fin k × Fin k =>
        mate q.1 ∈ B₀ ∧ (q.2, β, mate q.1) ∈ Hstar.edges ∧
        nextAIter mate (M_raw ω) ℓ q.1 = some q.2 ∧
        ∀ r₁ r₂ : ℕ, r₁ < r₂ → r₂ ≤ ℓ → nextAIter mate (M_raw ω) r₁ q.1 ≠ nextAIter mate (M_raw ω) r₂ q.1).card : ℝ)
    μ.expect (fun ω => X ω ^ 2) ≤ 2 * (2 * C_cr) ^ ℓ + 4 * (2 * C_cr) ^ (2 * ℓ) := by
  intro X
  have hℓpos : 0 < ℓ := by omega
  -- Candidate length-`ℓ` closing paths `(f : Fin ℓ → Fin k × Fin k × B, a_last : Fin k)`:
  let CandPath : Finset ((Fin ℓ → Fin k × Fin k × B) × Fin k) :=
    Finset.univ.filter fun p =>
      (∀ j : Fin ℓ, p.1 j ∈ Hstar.edges) ∧
      mate (p.1 ⟨0, hℓpos⟩).1 ∈ B₀ ∧
      (p.2, β, mate (p.1 ⟨0, hℓpos⟩).1) ∈ Hstar.edges ∧
      (∀ j : Fin ℓ, (p.1 j).2.2 =
        if h : j.1 + 1 < ℓ then mate (p.1 ⟨j.1 + 1, h⟩).1 else mate p.2) ∧
      Function.Injective (fun j : Fin ℓ => (p.1 j).1) ∧
      (∀ j : Fin ℓ, (p.1 j).1 ≠ p.2)
  -- Define the realized subset `RealP ω ⊆ CandPath`:
  let RealP (ω : Ω) : Finset ((Fin ℓ → Fin k × Fin k × B) × Fin k) :=
    CandPath.filter fun p => Finset.univ.image p.1 ⊆ M_raw ω
  -- (A) For every `ω`, `X ω ≤ (RealP ω).card`:
  have hX_le_real : ∀ ω, X ω ≤ ((RealP ω).card : ℝ) := by
    intro ω
    let S_ω := Finset.univ.filter fun q : Fin k × Fin k =>
      mate q.1 ∈ B₀ ∧ (q.2, β, mate q.1) ∈ Hstar.edges ∧
      nextAIter mate (M_raw ω) ℓ q.1 = some q.2 ∧
      ∀ r₁ r₂ : ℕ, r₁ < r₂ → r₂ ≤ ℓ → nextAIter mate (M_raw ω) r₁ q.1 ≠ nextAIter mate (M_raw ω) r₂ q.1
    have hex_p : ∀ q ∈ S_ω, ∃ p ∈ RealP ω, (p.1 ⟨0, hℓpos⟩).1 = q.1 ∧ p.2 = q.2 := by
      intro q hq
      rcases (Finset.mem_filter.mp hq).2 with ⟨hmB0, hcl, hiter, hdist⟩
      have hstep_ex : ∀ r ≤ ℓ, ∃ z, nextAIter mate (M_raw ω) r q.1 = some z := by
        intro r hr
        have hEq : nextAIter mate (M_raw ω) ℓ q.1 =
            (nextAIter mate (M_raw ω) r q.1).bind (nextAIter mate (M_raw ω) (ℓ - r)) := by
          rw [← nextAIter_add, Nat.add_sub_of_le hr]
        rw [hiter] at hEq
        cases hv : nextAIter mate (M_raw ω) r q.1 with
        | none => rw [hv] at hEq; cases hEq
        | some z => exact ⟨z, rfl⟩
      let vAt (j : Fin ℓ) : Fin k := Classical.choose (hstep_ex j.1 (le_of_lt j.2))
      have hvAt_spec : ∀ j : Fin ℓ, nextAIter mate (M_raw ω) j.1 q.1 = some (vAt j) := fun j =>
        Classical.choose_spec (hstep_ex j.1 (le_of_lt j.2))
      have hv0 : vAt ⟨0, hℓpos⟩ = q.1 := Option.some.inj (hvAt_spec ⟨0, hℓpos⟩).symm
      have hnext_v : ∀ j : Fin ℓ,
          ∃ c : Fin k, (vAt j, c, if h : j.1 + 1 < ℓ then mate (vAt ⟨j.1 + 1, h⟩) else mate q.2) ∈ M_raw ω := by
        intro j
        split_ifs with hlt
        · refine (nextA_eq_some_iff mate hmate_inj (hM_rb ω) _ _).mp ?_
          have h1 : nextAIter mate (M_raw ω) (j.1 + 1) q.1 = nextA mate (M_raw ω) (vAt j) := by
            rw [nextAIter, hvAt_spec j]; rfl
          rw [← h1]; exact hvAt_spec ⟨j.1 + 1, hlt⟩
        · refine (nextA_eq_some_iff mate hmate_inj (hM_rb ω) _ _).mp ?_
          have hlast : j.1 + 1 = ℓ := by omega
          have h1 : nextAIter mate (M_raw ω) ℓ q.1 = nextA mate (M_raw ω) (vAt j) := by
            rw [← hlast, nextAIter, hvAt_spec j]; rfl
          rw [← h1]; exact hiter
      let f : Fin ℓ → Fin k × Fin k × B := fun j =>
        (vAt j, Classical.choose (hnext_v j), if h : j.1 + 1 < ℓ then mate (vAt ⟨j.1 + 1, h⟩) else mate q.2)
      have hf_M : ∀ j : Fin ℓ, f j ∈ M_raw ω := fun j => Classical.choose_spec (hnext_v j)
      have hf_inj : Function.Injective (fun j : Fin ℓ => (f j).1) := by
        intro j₁ j₂ heq; change vAt j₁ = vAt j₂ at heq
        by_contra hne
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
        · exact hdist j₁.1 j₂.1 hlt (le_of_lt j₂.2) (by rw [hvAt_spec j₁, hvAt_spec j₂, heq])
        · exact hdist j₂.1 j₁.1 hlt (le_of_lt j₁.2) (by rw [hvAt_spec j₁, hvAt_spec j₂, heq])
      have hf_ne_last : ∀ j : Fin ℓ, (f j).1 ≠ q.2 := by
        intro j heq; change vAt j = q.2 at heq
        exact hdist j.1 ℓ j.2 le_rfl (by rw [hvAt_spec j, heq, hiter])
      have hp_cand : (f, q.2) ∈ CandPath := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j => (hM_rb ω).1 (hf_M j), ?_, ?_, fun j => rfl, hf_inj, hf_ne_last⟩
        · change mate (vAt ⟨0, hℓpos⟩) ∈ B₀; rwa [hv0]
        · change (q.2, β, mate (vAt ⟨0, hℓpos⟩)) ∈ Hstar.edges; rwa [hv0]
      refine ⟨(f, q.2), Finset.mem_filter.mpr ⟨hp_cand, fun t ht => ?_⟩, hv0, rfl⟩
      rcases Finset.mem_image.mp ht with ⟨j, _, rfl⟩; exact hf_M j
    let pickP : Fin k × Fin k → (Fin ℓ → Fin k × Fin k × B) × Fin k := fun q =>
      if h : q ∈ S_ω then Classical.choose (hex_p q h)
      else (fun _ => (q.1, q.1, mate q.1), q.2)
    have hnat : S_ω.card ≤ (RealP ω).card := by
      refine Finset.card_le_card_of_injOn pickP ?_ ?_
      · intro q hq
        have hq' : q ∈ S_ω := hq
        simp only [pickP, hq', ↓reduceDIte]
        exact (Classical.choose_spec (hex_p q hq')).1
      · intro q₁ h1 q₂ h2 heq
        have h1' : q₁ ∈ S_ω := h1
        have h2' : q₂ ∈ S_ω := h2
        have s1 := (Classical.choose_spec (hex_p q₁ h1')).2
        have s2 := (Classical.choose_spec (hex_p q₂ h2')).2
        simp only [pickP, h1', h2', ↓reduceDIte] at heq
        exact Prod.ext (s1.1.symm.trans ((congrArg (fun p => (p.1 ⟨0, hℓpos⟩).1) heq).trans s2.1))
          (s1.2.symm.trans ((congrArg Prod.snd heq).trans s2.2))
    dsimp only [X]; exact_mod_cast hnat
  -- (B) Any two distinct realized paths `p₁, p₂ ∈ RealP ω` (`p₁ ≠ p₂`) have DISJOINT triple images!
  have hreal_disj : ∀ ω, ∀ p₁ ∈ RealP ω, ∀ p₂ ∈ RealP ω, p₁ ≠ p₂ →
      Disjoint (Finset.univ.image p₁.1) (Finset.univ.image p₂.1) := by
    intro ω p₁ h1 p₂ h2 hne
    rcases Finset.mem_filter.mp h1 with ⟨hp1C, hp1M⟩
    rcases Finset.mem_filter.mp h2 with ⟨hp2C, hp2M⟩
    rcases (Finset.mem_filter.mp hp1C).2 with ⟨_, h1B0, _, h1step, _, _⟩
    rcases (Finset.mem_filter.mp hp2C).2 with ⟨_, h2B0, _, h2step, _, _⟩
    -- Helper: if `p₁.1 j₁ = p₂.1 j₂`, step backward to `j₁ = j₂ = 0` (`p₁.1 0 = p₂.1 0`), then step forward to `p₁ = p₂`!
    rw [Finset.disjoint_left]
    intro t ht1 ht2
    rcases Finset.mem_image.mp ht1 with ⟨j₁, _, rfl⟩
    rcases Finset.mem_image.mp ht2 with ⟨j₂, _, hteq⟩
    have hstep_prev : ∀ (p : (Fin ℓ → Fin k × Fin k × B) × Fin k),
        p ∈ RealP ω → ∀ (j : Fin ℓ), (h : 0 < j.1) →
          nextA mate (M_raw ω) (p.1 ⟨j.1 - 1, by omega⟩).1 = some (p.1 j).1 := by
      intro p hp j hj
      have hpM : ∀ r : Fin ℓ, p.1 r ∈ M_raw ω := fun r => (Finset.mem_filter.mp hp).2 (Finset.mem_image_of_mem _ (Finset.mem_univ r))
      have hpS := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2.2.2.2.1 ⟨j.1 - 1, by omega⟩
      have hlt : j.1 - 1 + 1 < ℓ := by omega
      simp only [hlt, ↓reduceDIte] at hpS
      have hidx : (⟨j.1 - 1 + 1, hlt⟩ : Fin ℓ) = j := Fin.ext (by dsimp only; omega)
      rw [hidx] at hpS
      refine (nextA_eq_some_iff mate hmate_inj (hM_rb ω) _ _).mpr ⟨(p.1 ⟨j.1 - 1, by omega⟩).2.1, ?_⟩
      rw [← hpS]; exact hpM ⟨j.1 - 1, by omega⟩
    -- Walk backward from `(j₁, j₂)` while keeping `(p₁.1 r₁).1 = (p₂.1 r₂).1`!
    have hback : ∀ d : ℕ, ∀ (r₁ r₂ : Fin ℓ), r₁.1 + r₂.1 = d → (p₁.1 r₁).1 = (p₂.1 r₂).1 →
        (p₁.1 ⟨0, hℓpos⟩).1 = (p₂.1 ⟨0, hℓpos⟩).1 := by
      intro d
      induction d using Nat.strong_induction_on with
      | _ d ihd =>
        intro r₁ r₂ hsum hveq
        by_cases h10 : r₁.1 = 0
        · by_cases h20 : r₂.1 = 0
          · have hr1 : r₁ = ⟨0, hℓpos⟩ := Fin.ext h10
            have hr2 : r₂ = ⟨0, hℓpos⟩ := Fin.ext h20
            subst hr1; subst hr2; exact hveq
          · -- `r₂.1 > 0` means `p₂.1 (r₂ - 1)` has `B`-vertex `mate (p₂.1 r₂).1 = mate (p₁.1 0).1 ∈ B₀`, contradicting `hM_noB0`!
            exfalso
            have hr1 : r₁ = ⟨0, hℓpos⟩ := Fin.ext h10
            have hprev := hstep_prev p₂ h2 r₂ (by omega)
            rcases (nextA_eq_some_iff mate hmate_inj (hM_rb ω) _ _).mp hprev with ⟨c, hc⟩
            exact hM_noB0 ω _ hc (by change mate (p₂.1 r₂).1 ∈ B₀; rw [← hveq, hr1]; exact h1B0)
        · by_cases h20 : r₂.1 = 0
          · exfalso
            have hr2 : r₂ = ⟨0, hℓpos⟩ := Fin.ext h20
            have hprev := hstep_prev p₁ h1 r₁ (by omega)
            rcases (nextA_eq_some_iff mate hmate_inj (hM_rb ω) _ _).mp hprev with ⟨c, hc⟩
            exact hM_noB0 ω _ hc (by change mate (p₁.1 r₁).1 ∈ B₀; rw [hveq, hr2]; exact h2B0)
          · have hp1 := hstep_prev p₁ h1 r₁ (by omega)
            have hp2 := hstep_prev p₂ h2 r₂ (by omega)
            have hpeq := nextA_inj mate hmate_inj (hM_rb ω) hp1 (hveq.symm ▸ hp2)
            exact ihd ((r₁.1 - 1) + (r₂.1 - 1)) (by omega) ⟨r₁.1 - 1, by omega⟩ ⟨r₂.1 - 1, by omega⟩ rfl hpeq
    have h0eq : (p₁.1 ⟨0, hℓpos⟩).1 = (p₂.1 ⟨0, hℓpos⟩).1 :=
      hback (j₁.1 + j₂.1) j₁ j₂ rfl (congrArg Prod.fst hteq).symm
    -- Now walk forward from `0` to deduce `p₁.1 j = p₂.1 j` for all `j : Fin ℓ` and `p₁.2 = p₂.2`, contradicting `hne`!
    have hforw : ∀ n : ℕ, (hn : n < ℓ) → p₁.1 ⟨n, hn⟩ = p₂.1 ⟨n, hn⟩ := by
      intro n
      induction n with
      | zero =>
        intro hn
        have hm1 : p₁.1 ⟨0, hn⟩ ∈ M_raw ω := hp1M (Finset.mem_image_of_mem _ (Finset.mem_univ _))
        have hm2 : p₂.1 ⟨0, hn⟩ ∈ M_raw ω := hp2M (Finset.mem_image_of_mem _ (Finset.mem_univ _))
        exact rb_eq_of_fst (hM_rb ω) hm1 hm2 h0eq
      | succ n ihn =>
        intro hn
        have hprev := ihn (by omega)
        have hb1 := h1step ⟨n, by omega⟩
        have hb2 := h2step ⟨n, by omega⟩
        simp only [hn, ↓reduceDIte] at hb1 hb2
        have hva : (p₁.1 ⟨n + 1, hn⟩).1 = (p₂.1 ⟨n + 1, hn⟩).1 :=
          hmate_inj (hb1.symm.trans ((congrArg (fun x => x.2.2) hprev).trans hb2))
        have hm1 : p₁.1 ⟨n + 1, hn⟩ ∈ M_raw ω := hp1M (Finset.mem_image_of_mem _ (Finset.mem_univ _))
        have hm2 : p₂.1 ⟨n + 1, hn⟩ ∈ M_raw ω := hp2M (Finset.mem_image_of_mem _ (Finset.mem_univ _))
        exact rb_eq_of_fst (hM_rb ω) hm1 hm2 hva
    have hf_eq : p₁.1 = p₂.1 := funext fun j => hforw j.1 j.2
    have hlast_eq : p₁.2 = p₂.2 := by
      have hb1 := h1step ⟨ℓ - 1, by omega⟩
      have hb2 := h2step ⟨ℓ - 1, by omega⟩
      have hnot : ¬ (ℓ - 1 + 1 < ℓ) := by omega
      simp only [hnot, ↓reduceDIte] at hb1 hb2
      exact hmate_inj (hb1.symm.trans ((congrArg (fun x => x.2.2) (congrFun hf_eq ⟨ℓ - 1, by omega⟩)).trans hb2))
    exact hne (Prod.ext hf_eq hlast_eq)
  -- (C) Count `CandPath.card ≤ 2 * (2 * k)^ℓ`:
  have hCand_card : (CandPath.card : ℝ) ≤ 2 * (2 * (k : ℝ)) ^ ℓ := by
    have hnat : CandPath.card ≤ 2 * (2 * k) ^ ℓ := by
      -- Map `p ∈ CandPath` to `(a_last := p.2, middle vertices j = 1..ℓ-1)` (`k * k^{ℓ-1} = k^ℓ` choices):
      -- wait: simpler! Partition by `p.2 : Fin k` and `v_mid : Fin (ℓ - 1) → Fin k` (`k^ℓ` choices)!
      -- Even simpler: partition by `(fun j : Fin ℓ => if j.1 = 0 then p.2 else (p.1 j).1) : Fin ℓ → Fin k` (`k^ℓ` choices)!
      -- Given `v : Fin ℓ → Fin k` (where `v 0 = a_last`, `v j = (p.1 j).1` for `j > 0`):
      --   * At most `2` choices of `a₀ = (p.1 0).1` (since `(v 0, β, mate a₀) ∈ Hstar.edges`, `CodegLe 2`, `hmate_inj`)!
      --   * Given `a₀`, for each `j : Fin ℓ`, `(p.1 j).1` and `(p.1 j).2.2` are fixed, so at most `2` choices of `(p.1 j).2.1` (`CodegLe 2`)!
      -- Total per `v : Fin ℓ → Fin k`: at most `2 * 2^ℓ`! Total overall: `k^ℓ * 2 * 2^ℓ = 2 * (2 * k)^ℓ`!!
      let keyOf (p : (Fin ℓ → Fin k × Fin k × B) × Fin k) : Fin ℓ → Fin k :=
        fun j => if j.1 = 0 then p.2 else (p.1 j).1
      have hpart : CandPath ⊆ (Finset.univ : Finset (Fin ℓ → Fin k)).biUnion fun v =>
          CandPath.filter fun p => keyOf p = v := fun p hp =>
        Finset.mem_biUnion.mpr ⟨keyOf p, Finset.mem_univ _, Finset.mem_filter.mpr ⟨hp, rfl⟩⟩
      have hfib : ∀ v : Fin ℓ → Fin k, (CandPath.filter fun p => keyOf p = v).card ≤ 2 * 2 ^ ℓ := by
        intro v
        let A0s : Finset (Fin k) := Finset.univ.filter fun a₀ => (v ⟨0, hℓpos⟩, β, mate a₀) ∈ Hstar.edges
        have hA0_le2 : A0s.card ≤ 2 := by
          have hle : A0s.card ≤ (Hstar.edges.filter fun t => t.1 = v ⟨0, hℓpos⟩ ∧ t.2.1 = β).card :=
            Finset.card_le_card_of_injOn (fun a₀ => (v ⟨0, hℓpos⟩, β, mate a₀))
              (fun a₀ ha => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp ha).2, rfl, rfl⟩)
              (fun _ _ _ _ h => hmate_inj (Prod.mk.inj (Prod.mk.inj h).2).2)
          exact le_trans hle (hcodeg.1 _ _)
        have hsubA0 : (CandPath.filter fun p => keyOf p = v) ⊆ A0s.biUnion fun a₀ =>
            (CandPath.filter fun p => keyOf p = v).filter fun p => (p.1 ⟨0, hℓpos⟩).1 = a₀ := by
          intro p hp
          rcases Finset.mem_filter.mp hp with ⟨hpC, hkv⟩
          have hv0 : v ⟨0, hℓpos⟩ = p.2 := by rw [← hkv]; simp [keyOf]
          exact Finset.mem_biUnion.mpr ⟨(p.1 ⟨0, hℓpos⟩).1,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv0 ▸ (Finset.mem_filter.mp hpC).2.2.2.1⟩,
            Finset.mem_filter.mpr ⟨hp, rfl⟩⟩
        have heachA0 : ∀ a₀ ∈ A0s,
            ((CandPath.filter fun p => keyOf p = v).filter fun p => (p.1 ⟨0, hℓpos⟩).1 = a₀).card ≤ 2 ^ ℓ := by
          intro a₀ _
          let aOf (j : Fin ℓ) : Fin k := if j.1 = 0 then a₀ else v j
          let bOf (j : Fin ℓ) : B :=
            if h : j.1 + 1 < ℓ then mate (v ⟨j.1 + 1, h⟩) else mate (v ⟨0, hℓpos⟩)
          let colsOf (j : Fin ℓ) : Finset (Fin k) :=
            Finset.univ.filter fun c => (aOf j, c, bOf j) ∈ Hstar.edges
          have hcol_le2 : ∀ j : Fin ℓ, (colsOf j).card ≤ 2 := by
            intro j
            have hle : (colsOf j).card ≤ (Hstar.edges.filter fun t => t.1 = aOf j ∧ t.2.2 = bOf j).card :=
              Finset.card_le_card_of_injOn (fun c => (aOf j, c, bOf j))
                (fun c hc => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hc).2, rfl, rfl⟩)
                (fun _ _ _ _ h => (Prod.mk.inj (Prod.mk.inj h).2).1)
            exact le_trans hle (hcodeg.2.1 _ _)
          have hinj : ((CandPath.filter fun p => keyOf p = v).filter fun p => (p.1 ⟨0, hℓpos⟩).1 = a₀).card ≤
              (Fintype.piFinset colsOf).card := by
            refine Finset.card_le_card_of_injOn (fun p j => (p.1 j).2.1) ?_ ?_
            · intro p hp
              rcases Finset.mem_filter.mp hp with ⟨hp1, ha0eq⟩
              rcases Finset.mem_filter.mp hp1 with ⟨hpC, hkv⟩
              rcases (Finset.mem_filter.mp hpC).2 with ⟨hpH, _, _, hpstep, _, _⟩
              rw [Finset.mem_coe, Fintype.mem_piFinset]; intro j
              have h1 : (p.1 j).1 = aOf j := by
                dsimp only [aOf]; split_ifs with hj0
                · have hj : j = ⟨0, hℓpos⟩ := Fin.ext hj0; rw [hj, ha0eq]
                · have := congrFun hkv j; simp [keyOf, hj0] at this; exact this
              have h2 : (p.1 j).2.2 = bOf j := by
                rw [hpstep j]; dsimp only [bOf]; split_ifs with hlt
                · have := congrFun hkv ⟨j.1 + 1, hlt⟩
                  simp [keyOf] at this; rw [this]
                · have := congrFun hkv ⟨0, hℓpos⟩; simp [keyOf] at this; rw [this]
              refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
              have htrip : p.1 j = (aOf j, (p.1 j).2.1, bOf j) := Prod.ext h1 (Prod.ext rfl h2)
              exact htrip ▸ hpH j
            · intro p₁ h1 p₂ h2 hceq
              rcases Finset.mem_filter.mp h1 with ⟨h11, ha1⟩
              rcases Finset.mem_filter.mp h11 with ⟨h1C, hkv1⟩
              rcases Finset.mem_filter.mp h2 with ⟨h21, ha2⟩
              rcases Finset.mem_filter.mp h21 with ⟨h2C, hkv2⟩
              have hlast : p₁.2 = p₂.2 := by
                have e1 := congrFun hkv1 ⟨0, hℓpos⟩; have e2 := congrFun hkv2 ⟨0, hℓpos⟩
                simp [keyOf] at e1 e2; exact e1.trans e2.symm
              refine Prod.ext ?_ hlast
              funext j
              refine Prod.ext ?_ (Prod.ext (congrFun hceq j) ?_)
              · by_cases hj0 : j.1 = 0
                · have hj : j = ⟨0, hℓpos⟩ := Fin.ext hj0; rw [hj, ha1, ha2]
                · have e1 := congrFun hkv1 j; have e2 := congrFun hkv2 j
                  simp [keyOf, hj0] at e1 e2; exact e1.trans e2.symm
              · rw [(Finset.mem_filter.mp h1C).2.2.2.2.1 j, (Finset.mem_filter.mp h2C).2.2.2.2.1 j]
                split_ifs with hlt
                · have e1 := congrFun hkv1 ⟨j.1 + 1, hlt⟩; have e2 := congrFun hkv2 ⟨j.1 + 1, hlt⟩
                  simp [keyOf] at e1 e2; rw [e1, e2]
                · rw [hlast]
          calc _ ≤ (Fintype.piFinset colsOf).card := hinj
            _ = ∏ j : Fin ℓ, (colsOf j).card := Fintype.card_piFinset colsOf
            _ ≤ ∏ _j : Fin ℓ, 2 := Finset.prod_le_prod fun j _ => hcol_le2 j
            _ = 2 ^ ℓ := by simp
        calc (CandPath.filter fun p => keyOf p = v).card
            ≤ _ := Finset.card_le_card hsubA0
          _ ≤ ∑ a₀ ∈ A0s, _ := Finset.card_biUnion_le
          _ ≤ ∑ _a₀ ∈ A0s, 2 ^ ℓ := Finset.sum_le_sum heachA0
          _ = A0s.card * 2 ^ ℓ := by simp
          _ ≤ 2 * 2 ^ ℓ := Nat.mul_le_mul_right _ hA0_le2
      calc CandPath.card ≤ _ := Finset.card_le_card hpart
        _ ≤ ∑ v : Fin ℓ → Fin k, (CandPath.filter fun p => keyOf p = v).card := Finset.card_biUnion_le
        _ ≤ ∑ _v : Fin ℓ → Fin k, (2 * 2 ^ ℓ) := Finset.sum_le_sum fun v _ => hfib v
        _ = k ^ ℓ * (2 * 2 ^ ℓ) := by simp [Fintype.card_pi]
        _ = 2 * (2 * k) ^ ℓ := by rw [mul_pow]; ring
    exact_mod_cast hnat
  -- (D) Expand `(RealP ω).card ^ 2 = (RealP ω).card + ∑_{p₁ ≠ p₂, disj} 1_{p₁, p₂ realized}` and apply `hCR`!
  let DisjPairs := (CandPath ×ˢ CandPath).filter fun q =>
    Disjoint (Finset.univ.image q.1.1) (Finset.univ.image q.2.1)
  have hsq_point : ∀ ω : Ω, X ω ^ 2 ≤
      (∑ p ∈ CandPath, if Finset.univ.image p.1 ⊆ M_raw ω then (1 : ℝ) else 0) +
      (∑ q ∈ DisjPairs, if Finset.univ.image q.1.1 ∪ Finset.univ.image q.2.1 ⊆ M_raw ω then (1 : ℝ) else 0) := by
    intro ω
    have hX_nn : 0 ≤ X ω := Nat.cast_nonneg _
    have hsq1 : X ω ^ 2 ≤ ((RealP ω).card : ℝ) ^ 2 := pow_le_pow_left₀ hX_nn (hX_le_real ω) 2
    have hreal_sq : ((RealP ω).card : ℝ) ^ 2 =
        (∑ p ∈ CandPath, if Finset.univ.image p.1 ⊆ M_raw ω then (1 : ℝ) else 0) +
        (∑ q ∈ DisjPairs, if Finset.univ.image q.1.1 ∪ Finset.univ.image q.2.1 ⊆ M_raw ω then (1 : ℝ) else 0) := by
      have h1 : ((RealP ω).card : ℝ) = ∑ p ∈ CandPath, if Finset.univ.image p.1 ⊆ M_raw ω then (1 : ℝ) else 0 := by
        dsimp only [RealP]; rw [Finset.card_filter, Nat.cast_sum]
        exact Finset.sum_congr rfl fun p _ => by split_ifs <;> norm_num
      -- Wait: `((RealP ω).card)^2 = (RealP ω ×ˢ RealP ω).card = diag + off-diag`!
      -- Notice every off-diagonal pair `(p₁, p₂) ∈ RealP ω ×ˢ RealP ω` with `p₁ ≠ p₂` lies in `DisjPairs`,
      -- AND no diagonal pair `(p, p)` lies in `DisjPairs` (since `ℓ ≥ 1`, `image p.1` is nonempty)!
      have hnat_eq : (RealP ω).card * (RealP ω).card =
          (RealP ω).card + (DisjPairs.filter fun q => Finset.univ.image q.1.1 ∪ Finset.univ.image q.2.1 ⊆ M_raw ω).card := by
        rw [← Finset.card_product]
        let Diag := (RealP ω ×ˢ RealP ω).filter fun q => q.1 = q.2
        let Off := (RealP ω ×ˢ RealP ω).filter fun q => q.1 ≠ q.2
        have hpart : RealP ω ×ˢ RealP ω = Diag ∪ Off := by
          ext q; simp only [Diag, Off, Finset.mem_union, Finset.mem_filter]
          constructor
          · intro hq; by_cases h : q.1 = q.2; exact Or.inl ⟨hq, h⟩; exact Or.inr ⟨hq, h⟩
          · rintro (⟨hq, _⟩ | ⟨hq, _⟩) <;> exact hq
        have hdisjDO : Disjoint Diag Off := by
          rw [Finset.disjoint_left]; intro q h1 h2
          exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
        have hDiag_card : Diag.card = (RealP ω).card := by
          have hEq : Diag = (RealP ω).image fun p => (p, p) := by
            ext ⟨p₁, p₂⟩; simp only [Diag, Finset.mem_filter, Finset.mem_product, Finset.mem_image]
            constructor
            · rintro ⟨⟨h1, _⟩, rfl⟩; exact ⟨p₁, h1, rfl⟩
            · rintro ⟨p, hp, heq⟩; rcases Prod.mk.inj heq with ⟨rfl, rfl⟩; exact ⟨⟨hp, hp⟩, rfl⟩
          rw [hEq, Finset.card_image_of_injective _ fun _ _ h => (Prod.mk.inj h).1]
        have hOff_eq : Off = DisjPairs.filter fun q => Finset.univ.image q.1.1 ∪ Finset.univ.image q.2.1 ⊆ M_raw ω := by
          ext ⟨p₁, p₂⟩
          simp only [Off, DisjPairs, RealP, Finset.mem_filter, Finset.mem_product, Finset.union_subset_iff]
          constructor
          · rintro ⟨⟨⟨h1C, h1M⟩, ⟨h2C, h2M⟩⟩, hne⟩
            exact ⟨⟨⟨h1C, h2C⟩, hreal_disj ω p₁ (Finset.mem_filter.mpr ⟨h1C, h1M⟩)
              p₂ (Finset.mem_filter.mpr ⟨h2C, h2M⟩) hne⟩, h1M, h2M⟩
          · rintro ⟨⟨⟨h1C, h2C⟩, hdisj⟩, h1M, h2M⟩
            refine ⟨⟨⟨h1C, h1M⟩, ⟨h2C, h2M⟩⟩, fun heq => ?_⟩
            subst heq
            have hne_img : (Finset.univ.image p₁.1).Nonempty := ⟨p₁.1 ⟨0, hℓpos⟩, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
            rcases hne_img with ⟨t, ht⟩
            exact Finset.disjoint_left.mp hdisj ht ht
        rw [hpart, Finset.card_union_of_disjoint hdisjDO, hDiag_card, hOff_eq]
      have h2 : ((DisjPairs.filter fun q => Finset.univ.image q.1.1 ∪ Finset.univ.image q.2.1 ⊆ M_raw ω).card : ℝ) =
          ∑ q ∈ DisjPairs, if Finset.univ.image q.1.1 ∪ Finset.univ.image q.2.1 ⊆ M_raw ω then (1 : ℝ) else 0 := by
        rw [Finset.card_filter, Nat.cast_sum]
        exact Finset.sum_congr rfl fun q _ => by split_ifs <;> norm_num
      rw [sq, ← Nat.cast_mul, hnat_eq, Nat.cast_add, h1, h2]
    linarith
  -- Take expectation and apply `hCR` on `CandPath` (`card = ℓ`) and `DisjPairs` (`card = 2 * ℓ`):
  have hE1 : ∑ p ∈ CandPath, μ.prob (fun ω => Finset.univ.image p.1 ⊆ M_raw ω) ≤ 2 * (2 * C_cr) ^ ℓ := by
    calc ∑ p ∈ CandPath, μ.prob (fun ω => Finset.univ.image p.1 ⊆ M_raw ω)
        ≤ ∑ _p ∈ CandPath, (C_cr / (k : ℝ)) ^ ℓ := Finset.sum_le_sum fun p hp => by
            rcases (Finset.mem_filter.mp hp).2 with ⟨hpH, _, _, _, hpinj, _⟩
            have hsubH : Finset.univ.image p.1 ⊆ Hstar.edges := fun t ht => by
              rcases Finset.mem_image.mp ht with ⟨j, _, rfl⟩; exact hpH j
            have hcard : (Finset.univ.image p.1).card = ℓ := by
              rw [Finset.card_image_of_injective _ (fun j₁ j₂ h => hpinj (congrArg Prod.fst h))]; simp
            simpa [hcard] using hCR (Finset.univ.image p.1) hsubH
      _ = (CandPath.card : ℝ) * (C_cr / (k : ℝ)) ^ ℓ := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (2 * (2 * (k : ℝ)) ^ ℓ) * (C_cr / (k : ℝ)) ^ ℓ := mul_le_mul_of_nonneg_right hCand_card (by positivity)
      _ = 2 * (2 * C_cr) ^ ℓ := by
          rw [mul_assoc, ← mul_pow]; congr 2; field_simp [ne_of_gt hk_pos]
  have hE2 : ∑ q ∈ DisjPairs, μ.prob (fun ω => Finset.univ.image q.1.1 ∪ Finset.univ.image q.2.1 ⊆ M_raw ω) ≤
      4 * (2 * C_cr) ^ (2 * ℓ) := by
    have hDisj_card : (DisjPairs.card : ℝ) ≤ (2 * (2 * (k : ℝ)) ^ ℓ) ^ 2 := by
      have hnat : DisjPairs.card ≤ CandPath.card * CandPath.card := by
        rw [← Finset.card_product]; exact Finset.card_le_card (Finset.filter_subset _ _)
      have hcast : (DisjPairs.card : ℝ) ≤ (CandPath.card : ℝ) ^ 2 := by rw [sq]; exact_mod_cast hnat
      exact le_trans hcast (pow_le_pow_left₀ (Nat.cast_nonneg _) hCand_card 2)
    calc ∑ q ∈ DisjPairs, μ.prob (fun ω => Finset.univ.image q.1.1 ∪ Finset.univ.image q.2.1 ⊆ M_raw ω)
        ≤ ∑ _q ∈ DisjPairs, (C_cr / (k : ℝ)) ^ (2 * ℓ) := Finset.sum_le_sum fun q hq => by
            rcases Finset.mem_filter.mp hq with ⟨hqprod, hdisj⟩
            rcases Finset.mem_product.mp hqprod with ⟨h1C, h2C⟩
            rcases (Finset.mem_filter.mp h1C).2 with ⟨h1H, _, _, _, h1inj, _⟩
            rcases (Finset.mem_filter.mp h2C).2 with ⟨h2H, _, _, _, h2inj, _⟩
            have hsubH : Finset.univ.image q.1.1 ∪ Finset.univ.image q.2.1 ⊆ Hstar.edges :=
              Finset.union_subset
                (fun t ht => by rcases Finset.mem_image.mp ht with ⟨j, _, rfl⟩; exact h1H j)
                (fun t ht => by rcases Finset.mem_image.mp ht with ⟨j, _, rfl⟩; exact h2H j)
            have hc1 : (Finset.univ.image q.1.1).card = ℓ := by
              rw [Finset.card_image_of_injective _ (fun j₁ j₂ h => h1inj (congrArg Prod.fst h))]; simp
            have hc2 : (Finset.univ.image q.2.1).card = ℓ := by
              rw [Finset.card_image_of_injective _ (fun j₁ j₂ h => h2inj (congrArg Prod.fst h))]; simp
            have hcard : (Finset.univ.image q.1.1 ∪ Finset.univ.image q.2.1).card = 2 * ℓ := by
              rw [Finset.card_union_of_disjoint hdisj, hc1, hc2]; omega
            simpa [hcard] using hCR (Finset.univ.image q.1.1 ∪ Finset.univ.image q.2.1) hsubH
      _ = (DisjPairs.card : ℝ) * (C_cr / (k : ℝ)) ^ (2 * ℓ) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (2 * (2 * (k : ℝ)) ^ ℓ) ^ 2 * (C_cr / (k : ℝ)) ^ (2 * ℓ) :=
          mul_le_mul_of_nonneg_right hDisj_card (by positivity)
      _ = 4 * (2 * C_cr) ^ (2 * ℓ) := by
          have h1 : (2 * (2 * (k : ℝ)) ^ ℓ) ^ 2 = 4 * (2 * (k : ℝ)) ^ (2 * ℓ) := by
            rw [mul_pow, ← pow_mul]; ring
          rw [h1, mul_assoc, ← mul_pow]; congr 2; field_simp [ne_of_gt hk_pos]
  calc μ.expect (fun ω => X ω ^ 2)
      ≤ μ.expect (fun ω =>
          (∑ p ∈ CandPath, if Finset.univ.image p.1 ⊆ M_raw ω then (1 : ℝ) else 0) +
          (∑ q ∈ DisjPairs, if Finset.univ.image q.1.1 ∪ Finset.univ.image q.2.1 ⊆ M_raw ω then (1 : ℝ) else 0)) :=
        μ.expect_mono hsq_point
    _ = (∑ p ∈ CandPath, μ.prob (fun ω => Finset.univ.image p.1 ⊆ M_raw ω)) +
        (∑ q ∈ DisjPairs, μ.prob (fun ω => Finset.univ.image q.1.1 ∪ Finset.univ.image q.2.1 ⊆ M_raw ω)) := by
        rw [μ.expect_add, μ.expect_sum, μ.expect_sum]
        congr 1
        · exact Finset.sum_congr rfl fun p _ => (FinProb.prob_eq_expect_ite μ _).symm
        · exact Finset.sum_congr rfl fun q _ => (FinProb.prob_eq_expect_ite μ _).symm
    _ ≤ 2 * (2 * C_cr) ^ ℓ + 4 * (2 * C_cr) ^ (2 * ℓ) := add_le_add hE1 hE2

end ChainRuleMoments

end Bermond
