-- Copyright (C) Dave Goel 2026--now.
-- SPDX-License-Identifier: Apache-2.0
module

public import Bermond.Defs.NearComplete
public import Bermond.Proofs.Sec1Prelims
public import Bermond.Proofs.Sec6Harvest
public import Mathlib.Tactic.Linarith

/-!
# Section 6.2 (Part 1): Three-Row Template and Deterministic Embedding

Defines the abstract `3`-row cyclic-exchange template on
`Label s d := Fin s ⊕ Fin s ⊕ Fin d` (`H_pair ⊔ L ⊔ E`) and proves Part (1) of
Lemma 6.2 (`lem:three-row`): for any simple `2s`-regular graph `H` on
`n = 2s + d` vertices with `1 ≤ d < n / 25`, there exists a bijection
`φ : Label s d ≃ V` mapping `D₀, D₁, D` into `E(H)` and (when `d ≥ 2`) the `d`
exchanged pairs into `E(Hᶜ)`, yielding a simple `2s`-regular auxiliary host `H'`
(`H' = H` when `d = 1`) with `X ≤ H'` and `H' \ X = H \ D`.
-/

@[expose] public section

namespace Bermond

/-! ## Abstract Three-Row Template on `Label s d` -/

abbrev ThreeRowLabel (s d : ℕ) := Fin s ⊕ Fin s ⊕ Fin d

def lblH {s d : ℕ} (i : Fin s) : ThreeRowLabel s d := Sum.inl i
def lblL {s d : ℕ} (i : Fin s) : ThreeRowLabel s d := Sum.inr (Sum.inl i)
def lblE {s d : ℕ} (j : Fin d) : ThreeRowLabel s d := Sum.inr (Sum.inr j)

lemma lblH_injective {s d : ℕ} : Function.Injective (@lblH s d) := fun _ _ h => Sum.inl.inj h
lemma lblL_injective {s d : ℕ} : Function.Injective (@lblL s d) :=
  fun _ _ h => Sum.inl.inj (Sum.inr.inj h)
lemma lblE_injective {s d : ℕ} : Function.Injective (@lblE s d) :=
  fun _ _ h => Sum.inr.inj (Sum.inr.inj h)

/-- Index `i_j ∈ Fin s` of the last element of list `L^{(j)}` (`L^{(j)} = [L_j]` for
`j < d - 1` and `L^{(d - 1)} = [L_{d - 1}, ..., L_{s - 1}]`). -/
def lastIdx {s d : ℕ} (hds : d ≤ s) (j : Fin d) : Fin s :=
  if j.1 + 1 < d then ⟨j.1, by have := j.2; omega⟩ else ⟨s - 1, by have := j.2; omega⟩

lemma lastIdx_injective {s d : ℕ} (hds : d ≤ s) : Function.Injective (lastIdx hds) := by
  intro j₁ j₂ h
  have hv := congrArg Fin.val h
  unfold lastIdx at hv
  have h1 := j₁.2; have h2 := j₂.2
  apply Fin.ext
  by_cases c1 : j₁.1 + 1 < d <;> by_cases c2 : j₂.1 + 1 < d
  · simp only [c1, c2, ↓reduceIte] at hv; exact hv
  · simp only [c1, c2, ↓reduceIte] at hv; change j₁.1 = s - 1 at hv; omega
  · simp only [c1, c2, ↓reduceIte] at hv; change s - 1 = j₂.1 at hv; omega
  · omega

/-- Cyclic shift `j ↦ (j + 1) mod d` on `Fin d`. -/
def shiftE {d : ℕ} (hd : 1 ≤ d) (j : Fin d) : Fin d :=
  ⟨(j.1 + 1) % d, Nat.mod_lt _ (by omega)⟩

lemma shiftE_bijective {d : ℕ} (hd : 1 ≤ d) : Function.Bijective (shiftE hd) := by
  have hinj : Function.Injective (shiftE hd) := by
    intro j₁ j₂ h
    have hv := congrArg Fin.val h
    change (j₁.1 + 1) % d = (j₂.1 + 1) % d at hv
    have h1 := j₁.2; have h2 := j₂.2
    apply Fin.ext
    by_cases c1 : j₁.1 + 1 < d <;> by_cases c2 : j₂.1 + 1 < d
    · rw [Nat.mod_eq_of_lt c1, Nat.mod_eq_of_lt c2] at hv; omega
    · have : j₂.1 + 1 = d := by omega
      rw [Nat.mod_eq_of_lt c1, this, Nat.mod_self] at hv; omega
    · have : j₁.1 + 1 = d := by omega
      rw [this, Nat.mod_self, Nat.mod_eq_of_lt c2] at hv; omega
    · omega
  exact ⟨hinj, Finite.injective_iff_surjective.mp hinj⟩

/-- Row-0 involution `F₀`: swaps `lblH i ↔ lblL i` and fixes `lblE j`. -/
def F0Lbl (s d : ℕ) : Equiv.Perm (ThreeRowLabel s d) where
  toFun
    | Sum.inl i => lblL i
    | Sum.inr (Sum.inl i) => lblH i
    | Sum.inr (Sum.inr j) => lblE j
  invFun
    | Sum.inl i => lblL i
    | Sum.inr (Sum.inl i) => lblH i
    | Sum.inr (Sum.inr j) => lblE j
  left_inv x := by rcases x with i | (i | j) <;> rfl
  right_inv x := by rcases x with i | (i | j) <;> rfl

/-- Entering light set `S₀ = H_pair` on Row 0. -/
def S0Lbl (s d : ℕ) : Finset (ThreeRowLabel s d) :=
  Finset.univ.image lblH

lemma S0Lbl_card (s d : ℕ) : (S0Lbl s d).card = s := by
  unfold S0Lbl
  rw [Finset.card_image_of_injective _ lblH_injective, Finset.card_fin]

lemma F0Lbl_isPureRow (s d : ℕ) : IsPureRowPermutation (S0Lbl s d) (F0Lbl s d) := by
  constructor
  · intro x hx
    rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
    intro h; cases h
  · intro x hx
    rcases x with i | (i | j)
    · refine ⟨lblL i, ⟨?_, ⟨1, rfl⟩⟩, ?_⟩
      · intro hmem; rcases Finset.mem_image.mp hmem with ⟨_, _, h⟩; cases h
      · rintro y ⟨hy_not, ⟨z, hz⟩⟩
        have hF2 : ∀ k : ℤ, (F0Lbl s d ^ k) (lblH i) = lblH i ∨ (F0Lbl s d ^ k) (lblH i) = lblL i := by
          intro k
          induction k using Int.induction_on with
          | zero => left; rfl
          | succ n ih =>
            rw [add_comm, zpow_add, Equiv.Perm.mul_apply, zpow_one]
            rcases ih with h | h <;> rw [h]
            · right; rfl
            · left; rfl
          | pred n ih =>
            rw [sub_eq_add_neg, add_comm, zpow_add, zpow_neg_one, Equiv.Perm.mul_apply]
            have hinv : (F0Lbl s d)⁻¹ = F0Lbl s d := by ext w; rcases w with a | (a | b) <;> rfl
            rw [hinv]
            rcases ih with h | h <;> rw [h]
            · right; rfl
            · left; rfl
        rcases hF2 z with h | h
        · change (F0Lbl s d ^ z) (lblH i) = y at hz
          rw [h] at hz; subst hz; exact absurd (Finset.mem_image_of_mem lblH (Finset.mem_univ i)) hy_not
        · change (F0Lbl s d ^ z) (lblH i) = y at hz
          rw [← hz, h]
    · refine ⟨lblL i, ⟨?_, Equiv.Perm.SameCycle.refl _ _⟩, ?_⟩
      · intro hmem; rcases Finset.mem_image.mp hmem with ⟨_, _, h⟩; cases h
      · rintro y ⟨hy_not, ⟨z, hz⟩⟩
        have hF2 : ∀ k : ℤ, (F0Lbl s d ^ k) (lblL i) = lblL i ∨ (F0Lbl s d ^ k) (lblL i) = lblH i := by
          intro k
          induction k using Int.induction_on with
          | zero => left; rfl
          | succ n ih =>
            rw [add_comm, zpow_add, Equiv.Perm.mul_apply, zpow_one]
            rcases ih with h | h <;> rw [h]
            · right; rfl
            · left; rfl
          | pred n ih =>
            rw [sub_eq_add_neg, add_comm, zpow_add, zpow_neg_one, Equiv.Perm.mul_apply]
            have hinv : (F0Lbl s d)⁻¹ = F0Lbl s d := by ext w; rcases w with a | (a | b) <;> rfl
            rw [hinv]
            rcases ih with h | h <;> rw [h]
            · right; rfl
            · left; rfl
        rcases hF2 z with h | h
        · change (F0Lbl s d ^ z) (lblL i) = y at hz
          rw [← hz, h]
        · change (F0Lbl s d ^ z) (lblL i) = y at hz
          rw [h] at hz; subst hz; exact absurd (Finset.mem_image_of_mem lblH (Finset.mem_univ i)) hy_not
    · exact absurd rfl hx

/-- Row-1 permutation `B`: fixes `H_pair`, rotates each singleton `[L_j, e_j]` (`j < d - 1`)
and the tail cycle `(L_{d - 1}, L_d, ..., L_{s - 1}, e_{d - 1})`. -/
def BLbl {s d : ℕ} (hd : 1 ≤ d) (hds : d ≤ s) : Equiv.Perm (ThreeRowLabel s d) where
  toFun
    | Sum.inl i => lblH i
    | Sum.inr (Sum.inl i) =>
        if hi : i.1 + 1 < d then lblE ⟨i.1, by omega⟩
        else if hi2 : i.1 + 1 < s then lblL ⟨i.1 + 1, hi2⟩
        else lblE ⟨d - 1, by omega⟩
    | Sum.inr (Sum.inr j) => lblL ⟨j.1, by omega⟩
  invFun
    | Sum.inl i => lblH i
    | Sum.inr (Sum.inl i) =>
        if hi : i.1 < d then lblE ⟨i.1, hi⟩
        else lblL ⟨i.1 - 1, by omega⟩
    | Sum.inr (Sum.inr j) => lblL (lastIdx hds j)
  left_inv x := by
    rcases x with i | (i | j)
    · rfl
    · have hi_lt := i.2
      by_cases h1 : i.1 + 1 < d
      · simp only [h1, ↓reduceDIte, lblE, lastIdx, lblL]
        simp
      · by_cases h2 : i.1 + 1 < s
        · simp only [h1, h2, ↓reduceDIte, lblL]
          simp
        · simp only [h1, h2, ↓reduceDIte, lblE, lastIdx, lblL]
          have hnot : ¬ (d - 1 + 1 < d) := by omega
          congr 1; congr 1; apply Fin.ext; simp [hnot]; omega
    · have hj_lt := j.2
      simp only [lblL, hj_lt, ↓reduceDIte, lblE]
  right_inv x := by
    rcases x with i | (i | j)
    · rfl
    · have hi_lt := i.2
      by_cases h1 : i.1 < d
      · simp only [h1, ↓reduceDIte, lblE, lblL]
      · simp only [h1, ↓reduceDIte, lblL]
        have hnot1 : ¬ (i.1 - 1 + 1 < d) := by omega
        have h2 : i.1 - 1 + 1 < s := by omega
        simp only [hnot1, h2, ↓reduceDIte]
        congr 1; congr 1; apply Fin.ext; simp; omega
    · have hj_lt := j.2
      simp only [lblL, lastIdx]
      by_cases h1 : j.1 + 1 < d
      · simp only [h1, ↓reduceIte, ↓reduceDIte, lblE]
      · simp only [h1, ↓reduceIte]
        have hnot1 : ¬ (s - 1 + 1 < d) := by omega
        have hnot2 : ¬ (s - 1 + 1 < s) := by omega
        simp only [hnot1, hnot2, ↓reduceDIte, lblE]
        congr 1; congr 1; apply Fin.ext; simp; omega

/-- Entering light set `S₁ = L` on Row 1. -/
def S1Lbl (s d : ℕ) : Finset (ThreeRowLabel s d) :=
  Finset.univ.image lblL

lemma S1Lbl_card (s d : ℕ) : (S1Lbl s d).card = s := by
  unfold S1Lbl
  rw [Finset.card_image_of_injective _ lblL_injective, Finset.card_fin]

/-- Canonical `E`-representative of each nontrivial `BLbl`-orbit. -/
private def orbitRepE {s d : ℕ} (hd : 1 ≤ d) (x : ThreeRowLabel s d) : Fin d :=
  match x with
  | Sum.inl _ => ⟨0, by omega⟩
  | Sum.inr (Sum.inl i) => if hi : i.1 + 1 < d then ⟨i.1, by omega⟩ else ⟨d - 1, by omega⟩
  | Sum.inr (Sum.inr j) => j

private lemma BLbl_orbitRepE_preserved {s d : ℕ} (hd : 1 ≤ d) (hds : d ≤ s)
    (x : ThreeRowLabel s d) (hx : ∀ i, x ≠ lblH i) :
    orbitRepE hd (BLbl hd hds x) = orbitRepE hd x := by
  rcases x with i | (i | j)
  · exact absurd rfl (hx i)
  · unfold BLbl orbitRepE
    by_cases h1 : i.1 + 1 < d
    · simp [h1, lblE]
    · by_cases h2 : i.1 + 1 < s
      · have hnot : ¬ (i.1 + 1 + 1 < d) := by omega
        simp [h1, h2, lblL, hnot]
      · simp [h1, h2, lblE]
  · unfold BLbl orbitRepE
    have hj_lt := j.2
    by_cases h1 : j.1 + 1 < d
    · simp [lblL, h1]
    · apply Fin.ext; simp [lblL, h1]; omega

private lemma BLbl_pow_orbitRepE {s d : ℕ} (hd : 1 ≤ d) (hds : d ≤ s)
    (x : ThreeRowLabel s d) (hx : ∀ i, x ≠ lblH i) (z : ℤ) :
    orbitRepE hd ((BLbl hd hds ^ z) x) = orbitRepE hd x := by
  have hnotH : ∀ k : ℤ, ∀ i, (BLbl hd hds ^ k) x ≠ lblH i := by
    intro k i hEq
    have hfix : ∀ t : ℤ, (BLbl hd hds ^ t) (lblH i) = lblH i := by
      intro t
      induction t using Int.induction_on with
      | zero => rfl
      | succ n ih => rw [add_comm, zpow_add, Equiv.Perm.mul_apply, zpow_one, ih]; rfl
      | pred n ih =>
        rw [sub_eq_add_neg, add_comm, zpow_add, zpow_neg_one, Equiv.Perm.mul_apply, ih]; rfl
    exact hx i ((BLbl hd hds ^ k).injective (hEq.trans (hfix k).symm))
  induction z using Int.induction_on with
  | zero => rfl
  | succ n ih =>
    rw [add_comm, zpow_add, Equiv.Perm.mul_apply, zpow_one,
      BLbl_orbitRepE_preserved hd hds _ (hnotH n), ih]
  | pred n ih =>
    rw [sub_eq_add_neg, add_comm, zpow_add, zpow_neg_one, Equiv.Perm.mul_apply]
    have hinv_rep : ∀ y, (∀ i, y ≠ lblH i) → orbitRepE hd ((BLbl hd hds)⁻¹ y) = orbitRepE hd y := by
      intro y hy
      have hy' : ∀ i, (BLbl hd hds)⁻¹ y ≠ lblH i := by
        intro i h
        have h2 : y = BLbl hd hds (lblH i) := by
          rw [← h]; exact ((BLbl hd hds).apply_symm_apply y).symm
        exact hy i h2
      have h3 := (BLbl_orbitRepE_preserved hd hds ((BLbl hd hds)⁻¹ y) hy').symm
      simpa using h3
    rw [hinv_rep _ (hnotH (-n)), ih]

private lemma BLbl_sameCycle_orbitRepE {s d : ℕ} (hd : 1 ≤ d) (hds : d ≤ s)
    (x : ThreeRowLabel s d) (hx : ∀ i, x ≠ lblH i) :
    (BLbl hd hds).SameCycle x (lblE (orbitRepE hd x)) := by
  rcases x with i | (i | j)
  · exact absurd rfl (hx i)
  · by_cases h1 : i.1 + 1 < d
    · refine ⟨1, ?_⟩
      simp [BLbl, orbitRepE, h1, lblE]
    · -- Walk forward `s - i.1` steps from `lblL i` to `lblE ⟨d - 1, _⟩`:
      have hwalk : ∀ t : ℕ, ∀ k : Fin s, d - 1 ≤ k.1 → (hkt : k.1 + t < s) →
          (BLbl hd hds ^ (t : ℤ)) (lblL k) = lblL ⟨k.1 + t, hkt⟩ := by
        intro t
        induction t with
        | zero => intro k _ _; simp [lblL]
        | succ t ih =>
          intro k hk hkt
          have heq : ((t + 1 : ℕ) : ℤ) = (t : ℤ) + 1 := by omega
          rw [heq, zpow_add, Equiv.Perm.mul_apply, zpow_one]
          have hstep : BLbl hd hds (lblL k) = lblL ⟨k.1 + 1, by omega⟩ := by
            have hnot : ¬ (k.1 + 1 < d) := by omega
            have hlt : k.1 + 1 < s := by omega
            simp [BLbl, lblL, hnot, hlt]
          rw [hstep, ih ⟨k.1 + 1, by omega⟩ (by change d - 1 ≤ k.1 + 1; omega) (by change k.1 + 1 + t < s; omega)]
          exact congrArg lblL (Fin.ext (by change (k.1 + 1) + t = k.1 + (t + 1); omega))
      have hi_lt := i.2
      refine ⟨((s - i.1 : ℕ) : ℤ), ?_⟩
      have hpos : s - i.1 = (s - 1 - i.1) + 1 := by omega
      rw [hpos]
      have heq : (((s - 1 - i.1) + 1 : ℕ) : ℤ) = (1 : ℤ) + ((s - 1 - i.1 : ℕ) : ℤ) := by omega
      rw [heq, zpow_add, Equiv.Perm.mul_apply, zpow_one]
      change (BLbl hd hds) ((BLbl hd hds ^ ((s - 1 - i.1 : ℕ) : ℤ)) (lblL i)) = _
      rw [hwalk (s - 1 - i.1) i (by omega) (by omega)]
      have hlast : (⟨i.1 + (s - 1 - i.1), by omega⟩ : Fin s) = ⟨s - 1, by omega⟩ :=
        Fin.ext (by simp; omega)
      rw [hlast]
      have hnot1 : ¬ (s - 1 + 1 < d) := by omega
      have hnot2 : ¬ (s - 1 + 1 < s) := by omega
      simp [BLbl, lblL, orbitRepE, h1, hnot1, hnot2]
  · exact Equiv.Perm.SameCycle.refl _ _

lemma BLbl_isPureRow {s d : ℕ} (hd : 1 ≤ d) (hds : d ≤ s) :
    IsPureRowPermutation (S1Lbl s d) (BLbl hd hds) := by
  constructor
  · intro x hx
    rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
    unfold BLbl
    by_cases h1 : i.1 + 1 < d
    · simp [lblL, lblE, h1]
    · by_cases h2 : i.1 + 1 < s
      · change (if hi : i.1 + 1 < d then lblE ⟨i.1, by omega⟩
          else if hi2 : i.1 + 1 < s then lblL ⟨i.1 + 1, hi2⟩ else lblE ⟨d - 1, by omega⟩) ≠ lblL i
        simp only [h1, h2, ↓reduceDIte]
        intro h
        have := congrArg Fin.val (lblL_injective h)
        simp at this
      · simp [lblL, lblE, h1, h2]
  · intro x hx
    have hnotH : ∀ i, x ≠ lblH i := by
      intro i rfl; exact hx rfl
    refine ⟨lblE (orbitRepE hd x), ⟨?_, BLbl_sameCycle_orbitRepE hd hds x hnotH⟩, ?_⟩
    · intro hmem; rcases Finset.mem_image.mp hmem with ⟨_, _, h⟩; cases h
    · rintro y ⟨hy_not, ⟨z, hz⟩⟩
      have hy_notH : ∀ i, y ≠ lblH i := by
        intro i rfl
        have hfix : ∀ t : ℤ, (BLbl hd hds ^ t) (lblH i) = lblH i := by
          intro t
          induction t using Int.induction_on with
          | zero => rfl
          | succ n ih => rw [add_comm, zpow_add, Equiv.Perm.mul_apply, zpow_one, ih]; rfl
          | pred n ih =>
            rw [sub_eq_add_neg, add_comm, zpow_add, zpow_neg_one, Equiv.Perm.mul_apply, ih]; rfl
        have hxEq : x = lblH i := by
          have h1 : ((BLbl hd hds ^ (-z)) * (BLbl hd hds ^ z)) x = (BLbl hd hds ^ (-z)) (lblH i) := by
            rw [Equiv.Perm.mul_apply, hz]
          rw [← zpow_add, neg_add_cancel, zpow_zero, Equiv.Perm.one_apply, hfix (-z)] at h1
          exact h1
        exact hnotH i hxEq
      rcases y with i | (i | j)
      · exact absurd rfl (hy_notH i)
      · exact absurd (Finset.mem_image_of_mem lblL (Finset.mem_univ i)) hy_not
      · have hrep := BLbl_pow_orbitRepE hd hds x hnotH z
        rw [hz] at hrep
        exact congrArg lblE hrep

/-- Light Row-2 endpoint map `σ(i) = B(L_i)`. -/
def sigmaLbl {s d : ℕ} (hd : 1 ≤ d) (hds : d ≤ s) (i : Fin s) : ThreeRowLabel s d :=
  BLbl hd hds (lblL i)

/-- Physical dark Row-2 partner `σ_D(i)`: agrees with `σ(i)` off `{lastIdx j}`,
and cyclically shifts `e_j ↦ e_{j + 1}` on `lastIdx j`. -/
def sigmaDLbl {s d : ℕ} (hd : 1 ≤ d) (_hds : d ≤ s) (i : Fin s) : ThreeRowLabel s d :=
  if hi : i.1 + 1 < d then lblE (shiftE hd ⟨i.1, by omega⟩)
  else if hi2 : i.1 + 1 < s then lblL ⟨i.1 + 1, hi2⟩
  else lblE (shiftE hd ⟨d - 1, by omega⟩)

lemma sigmaLbl_injective {s d : ℕ} (hd : 1 ≤ d) (hds : d ≤ s) :
    Function.Injective (sigmaLbl hd hds) :=
  (BLbl hd hds).injective.comp lblL_injective

lemma sigmaDLbl_injective {s d : ℕ} (hd : 1 ≤ d) (hds : d ≤ s) :
    Function.Injective (sigmaDLbl hd hds) := by
  intro i₁ i₂ h
  unfold sigmaDLbl at h
  have h1 := i₁.2; have h2 := i₂.2
  by_cases c1 : i₁.1 + 1 < d <;> by_cases c2 : i₂.1 + 1 < d
  · simp only [c1, c2, ↓reduceDIte] at h
    have hsh := (shiftE_bijective hd).1 (lblE_injective h)
    exact Fin.ext (by simpa using congrArg Fin.val hsh)
  · simp only [c1, c2, ↓reduceDIte] at h
    by_cases d2 : i₂.1 + 1 < s
    · simp only [d2, ↓reduceDIte] at h; cases h
    · simp only [d2, ↓reduceDIte] at h
      have hsh := (shiftE_bijective hd).1 (lblE_injective h)
      have hv := congrArg Fin.val hsh
      simp at hv; omega
  · simp only [c1, c2, ↓reduceDIte] at h
    by_cases d1 : i₁.1 + 1 < s
    · simp only [d1, ↓reduceDIte] at h; cases h
    · simp only [d1, ↓reduceDIte] at h
      have hsh := (shiftE_bijective hd).1 (lblE_injective h)
      have hv := congrArg Fin.val hsh
      simp at hv; omega
  · simp only [c1, c2, ↓reduceDIte] at h
    by_cases d1 : i₁.1 + 1 < s <;> by_cases d2 : i₂.1 + 1 < s
    · simp only [d1, d2, ↓reduceDIte] at h
      have hv := congrArg Fin.val (lblL_injective h)
      apply Fin.ext; simp at hv; omega
    · simp only [d1, d2, ↓reduceDIte] at h; cases h
    · simp only [d1, d2, ↓reduceDIte] at h; cases h
    · apply Fin.ext; omega

lemma sigmaLbl_ne_lblH {s d : ℕ} (hd : 1 ≤ d) (hds : d ≤ s) (i k : Fin s) :
    sigmaLbl hd hds i ≠ lblH k := by
  unfold sigmaLbl BLbl
  by_cases h1 : i.1 + 1 < d
  · simp [lblL, lblE, lblH, h1]
  · by_cases h2 : i.1 + 1 < s <;> simp [lblL, lblE, lblH, h1, h2]

lemma sigmaDLbl_ne_lblH {s d : ℕ} (hd : 1 ≤ d) (hds : d ≤ s) (i k : Fin s) :
    sigmaDLbl hd hds i ≠ lblH k := by
  unfold sigmaDLbl
  by_cases h1 : i.1 + 1 < d
  · simp [lblE, lblH, h1]
  · by_cases h2 : i.1 + 1 < s <;> simp [lblL, lblE, lblH, h1, h2]

lemma sigmaDLbl_eq_sigmaLbl_of_d_eq_one {s : ℕ} (hds : 1 ≤ s) (i : Fin s) :
    sigmaDLbl (le_refl 1) hds i = sigmaLbl (le_refl 1) hds i := by
  unfold sigmaDLbl sigmaLbl BLbl shiftE
  have h1 : ¬ (i.1 + 1 < 1) := by omega
  by_cases h2 : i.1 + 1 < s <;> simp [lblL, lblE, h1, h2]

/-- Matching graph `{ {lblH i, f i} | i : Fin s }` for `f : Fin s → ThreeRowLabel s d`
(guarded by `u ≠ v` so it is automatically loopless). -/
def matchingGraphOf {s d : ℕ} (f : Fin s → ThreeRowLabel s d) :
    SimpleGraph (ThreeRowLabel s d) where
  Adj u v := u ≠ v ∧ ∃ i : Fin s, (u = lblH i ∧ v = f i) ∨ (u = f i ∧ v = lblH i)
  symm := ⟨fun _ _ ⟨hne, i, h⟩ => ⟨hne.symm, i,
    h.elim (fun ⟨h1, h2⟩ => Or.inr ⟨h2, h1⟩) (fun ⟨h1, h2⟩ => Or.inl ⟨h2, h1⟩)⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ => hne rfl⟩

/-- Abstract Row-0, Row-1, Row-2 graphs on `ThreeRowLabel s d`. -/
def D0Lbl (s d : ℕ) : SimpleGraph (ThreeRowLabel s d) :=
  harvestedGraph (S0Lbl s d) (F0Lbl s d)

def D1Lbl {s d : ℕ} (hd : 1 ≤ d) (hds : d ≤ s) : SimpleGraph (ThreeRowLabel s d) :=
  harvestedGraph (S1Lbl s d) (BLbl hd hds)

def XLbl {s d : ℕ} (hd : 1 ≤ d) (hds : d ≤ s) : SimpleGraph (ThreeRowLabel s d) :=
  matchingGraphOf (sigmaLbl hd hds)

def DLbl {s d : ℕ} (hd : 1 ≤ d) (hds : d ≤ s) : SimpleGraph (ThreeRowLabel s d) :=
  matchingGraphOf (sigmaDLbl hd hds)

/-- Physical union `T_phys = D₀ ⊔ D₁ ⊔ D` on `ThreeRowLabel s d`. -/
def TPhysLbl {s d : ℕ} (hd : 1 ≤ d) (hds : d ≤ s) : SimpleGraph (ThreeRowLabel s d) :=
  D0Lbl s d ⊔ D1Lbl hd hds ⊔ DLbl hd hds

lemma matchingGraphOf_isLinearForest_and_ncard {s d : ℕ}
    (f : Fin s → ThreeRowLabel s d)
    (hf_inj : Function.Injective f)
    (hf_ne : ∀ i k : Fin s, f i ≠ lblH k) :
    IsLinearForest (matchingGraphOf f) ∧ (matchingGraphOf f).edgeSet.ncard = s := by
  have huniq_nbr : ∀ u v₁ v₂ : ThreeRowLabel s d,
      (matchingGraphOf f).Adj u v₁ → (matchingGraphOf f).Adj u v₂ → v₁ = v₂ := by
    intro u v₁ v₂ ⟨_, i₁, h1⟩ ⟨_, i₂, h2⟩
    rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h2 with ⟨h3, rfl⟩ | ⟨h3, rfl⟩
    · rw [lblH_injective h3]
    · exact absurd h3.symm (hf_ne i₂ i₁)
    · exact absurd h3 (hf_ne i₁ i₂)
    · rw [hf_inj h3]
  have hdeg2 : ∀ v a b c, (matchingGraphOf f).Adj v a → (matchingGraphOf f).Adj v b →
      (matchingGraphOf f).Adj v c → a = b ∨ a = c ∨ b = c :=
    fun v a b _ ha hb _ => Or.inl (huniq_nbr v a b ha hb)
  have hacyc : (matchingGraphOf f).IsAcyclic := by
    intro v c hc
    cases c with
    | nil => exact hc.ne_nil rfl
    | @cons _ b _ hvb w =>
      cases w with
      | nil => exact (matchingGraphOf f).loopless.irrefl v hvb
      | @cons _ e _ hbe w' =>
        have hve : e = v := huniq_nbr b e v hbe hvb.symm
        subst hve
        have hnodup := hc.isTrail.edges_nodup
        simp only [SimpleGraph.Walk.edges_cons, List.nodup_cons, List.mem_cons] at hnodup
        exact hnodup.1 (Or.inl Sym2.eq_swap)
  refine ⟨⟨hacyc, hdeg2⟩, ?_⟩
  let g : Fin s → Sym2 (ThreeRowLabel s d) := fun i => s(lblH i, f i)
  have hg_inj : Function.Injective g := by
    intro i₁ i₂ h
    rw [Sym2.eq_iff] at h
    rcases h with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact lblH_injective h1
    · exact absurd h1.symm (hf_ne i₂ i₁)
  have hrange : (matchingGraphOf f).edgeSet = Set.range g := by
    ext e
    induction e using Sym2.ind with
    | _ u v =>
      simp only [SimpleGraph.mem_edgeSet, matchingGraphOf, Set.mem_range, g]
      constructor
      · rintro ⟨_, i, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
        · exact ⟨i, rfl⟩
        · exact ⟨i, Sym2.eq_swap⟩
      · rintro ⟨i, hEq⟩
        rw [Sym2.eq_iff] at hEq
        rcases hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨(hf_ne i i).symm, i, Or.inl ⟨rfl, rfl⟩⟩
        · exact ⟨hf_ne i i, i, Or.inr ⟨rfl, rfl⟩⟩
  rw [hrange, Set.ncard_range_of_injective hg_inj, Nat.card_eq_fintype_card, Fintype.card_fin]

open Classical in
lemma TPhysLbl_deg_le_four {s d : ℕ} (hd : 1 ≤ d) (hds : d ≤ s)
    (u : ThreeRowLabel s d) :
    (Finset.univ.filter fun v => (TPhysLbl hd hds).Adj u v).card ≤ 4 := by
  classical
  have hsub : (Finset.univ.filter fun v => (TPhysLbl hd hds).Adj u v) ⊆
      (Finset.univ.filter fun v => (D0Lbl s d).Adj u v) ∪
      (Finset.univ.filter fun v => (D1Lbl hd hds).Adj u v) ∪
      (Finset.univ.filter fun v => (DLbl hd hds).Adj u v) := by
    intro v hv
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, TPhysLbl, SimpleGraph.sup_adj,
      Finset.mem_union] at hv ⊢
    tauto
  have hD0 : (Finset.univ.filter fun v => (D0Lbl s d).Adj u v).card ≤ 1 := by
    refine Finset.card_le_one.mpr ?_
    intro a ha b hb
    have ha' : (D0Lbl s d).Adj u a := (Finset.mem_filter.mp ha).2
    have hb' : (D0Lbl s d).Adj u b := (Finset.mem_filter.mp hb).2
    have hinv : (F0Lbl s d).symm = F0Lbl s d := by ext x; rcases x with i | (i | j) <;> rfl
    have haEq : a = F0Lbl s d u := by
      rcases ha'.2 with ⟨_, rfl⟩ | ⟨_, h⟩
      · rfl
      · rw [← hinv]; exact ((F0Lbl s d).symm_apply_eq.mpr h).symm
    have hbEq : b = F0Lbl s d u := by
      rcases hb'.2 with ⟨_, rfl⟩ | ⟨_, h⟩
      · rfl
      · rw [← hinv]; exact ((F0Lbl s d).symm_apply_eq.mpr h).symm
    exact haEq.trans hbEq.symm
  have hD1 : (Finset.univ.filter fun v => (D1Lbl hd hds).Adj u v).card ≤ 2 := by
    have hsub1 : (Finset.univ.filter fun v => (D1Lbl hd hds).Adj u v) ⊆
        {BLbl hd hds u, (BLbl hd hds).symm u} := by
      intro v hv
      have hv' : (D1Lbl hd hds).Adj u v := (Finset.mem_filter.mp hv).2
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rcases hv'.2 with ⟨_, rfl⟩ | ⟨_, h⟩
      · exact Or.inl rfl
      · exact Or.inr ((BLbl hd hds).eq_symm_apply.mpr h.symm)
    exact le_trans (Finset.card_le_card hsub1) (Finset.card_le_two)
  have hD2 : (Finset.univ.filter fun v => (DLbl hd hds).Adj u v).card ≤ 1 := by
    refine Finset.card_le_one.mpr ?_
    intro a ha b hb
    have ha' : (DLbl hd hds).Adj u a := (Finset.mem_filter.mp ha).2
    have hb' : (DLbl hd hds).Adj u b := (Finset.mem_filter.mp hb).2
    rcases ha'.2 with ⟨i₁, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ <;>
    rcases hb'.2 with ⟨i₂, ⟨h3, rfl⟩ | ⟨h3, rfl⟩⟩
    · rw [lblH_injective h3]
    · exact absurd h3.symm (sigmaDLbl_ne_lblH hd hds i₂ i₁)
    · exact absurd h3 (sigmaDLbl_ne_lblH hd hds i₁ i₂)
    · rw [sigmaDLbl_injective hd hds h3]
  calc (Finset.univ.filter fun v => (TPhysLbl hd hds).Adj u v).card
      ≤ ((Finset.univ.filter fun v => (D0Lbl s d).Adj u v) ∪
         (Finset.univ.filter fun v => (D1Lbl hd hds).Adj u v) ∪
         (Finset.univ.filter fun v => (DLbl hd hds).Adj u v)).card := Finset.card_le_card hsub
    _ ≤ ((Finset.univ.filter fun v => (D0Lbl s d).Adj u v) ∪
         (Finset.univ.filter fun v => (D1Lbl hd hds).Adj u v)).card +
        (Finset.univ.filter fun v => (DLbl hd hds).Adj u v).card := Finset.card_union_le _ _
    _ ≤ (Finset.univ.filter fun v => (D0Lbl s d).Adj u v).card +
        (Finset.univ.filter fun v => (D1Lbl hd hds).Adj u v).card +
        (Finset.univ.filter fun v => (DLbl hd hds).Adj u v).card := by
        linarith [Finset.card_union_le
          (Finset.univ.filter fun v => (D0Lbl s d).Adj u v)
          (Finset.univ.filter fun v => (D1Lbl hd hds).Adj u v)]
    _ ≤ 4 := by omega

/-! ## Part 1: Deterministic Embedding `φ : ThreeRowLabel s d ≃ V` into `H` -/

/-- Complement adjacency of a simple graph `H`: `u ≠ v ∧ ¬ H.Adj u v`. -/
private abbrev compAdj {V : Type*} (H : SimpleGraph V) (u v : V) : Prop :=
  u ≠ v ∧ ¬ H.Adj u v

private lemma comp_deg_eq {V : Type*} [Fintype V] [DecidableEq V]
    {s d : ℕ} (H : SimpleGraph V) [DecidableRel H.Adj]
    (hn : Fintype.card V = 2 * s + d)
    (hreg : H.IsRegularOfDegree (2 * s)) (u : V) :
    (Finset.univ.filter fun v => compAdj H u v).card = d - 1 := by
  classical
  have hpart : (Finset.univ.filter fun v => H.Adj u v) ∪
      (Finset.univ.filter fun v => compAdj H u v) = Finset.univ.erase u := by
    ext v
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, and_true,
      Finset.mem_erase, compAdj]
    constructor
    · rintro (h | ⟨hne, _⟩)
      · exact (H.ne_of_adj h).symm
      · exact hne.symm
    · intro hne
      by_cases hH : H.Adj u v
      · exact Or.inl hH
      · exact Or.inr ⟨hne.symm, hH⟩
  have hdisj : Disjoint (Finset.univ.filter fun v => H.Adj u v)
      (Finset.univ.filter fun v => compAdj H u v) := by
    rw [Finset.disjoint_left]
    intro v h1 h2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, compAdj] at h1 h2
    exact h2.2 h1
  have hHcard : (Finset.univ.filter fun v => H.Adj u v).card = 2 * s := by
    have hdeg := hreg u
    simpa [SimpleGraph.degree, SimpleGraph.neighborFinset] using hdeg
  have htot := Finset.card_union_of_disjoint hdisj
  rw [hpart, Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ, hn, hHcard] at htot
  omega

/-- Greedy existence of one complement edge `(u, v)` disjoint from any forbidden set `Forb`
with `4 * (d - 1) ≥ Forb.card` when `2 ≤ d` and `25 * d < n`. -/
private lemma exists_comp_edge_outside {V : Type*} [Fintype V] [DecidableEq V]
    {s d : ℕ} (H : SimpleGraph V) [DecidableRel H.Adj]
    (hn : Fintype.card V = 2 * s + d)
    (hd2 : 2 ≤ d) (hd_small : 25 * d < Fintype.card V)
    (hreg : H.IsRegularOfDegree (2 * s))
    (Forb : Finset V) (hForb : Forb.card ≤ 4 * (d - 1)) :
    ∃ u v : V, u ∉ Forb ∧ v ∉ Forb ∧ compAdj H u v := by
  classical
  -- Count directed complement edges `(u, v)` with `u ∉ Forb ∧ v ∉ Forb`:
  let allPairs := (Finset.univ : Finset (V × V)).filter fun p => compAdj H p.1 p.2
  let badLeft := (Finset.univ : Finset (V × V)).filter fun p => p.1 ∈ Forb ∧ compAdj H p.1 p.2
  let badRight := (Finset.univ : Finset (V × V)).filter fun p => p.2 ∈ Forb ∧ compAdj H p.1 p.2
  let goodPairs := (Finset.univ : Finset (V × V)).filter fun p =>
    p.1 ∉ Forb ∧ p.2 ∉ Forb ∧ compAdj H p.1 p.2
  have hall_card : allPairs.card = Fintype.card V * (d - 1) := by
    have hbij : allPairs = Finset.univ.biUnion fun u : V =>
        (Finset.univ.filter fun v => compAdj H u v).map
          ⟨fun v => (u, v), fun _ _ h => (Prod.mk.inj h).2⟩ := by
      ext ⟨u, v⟩
      simp only [allPairs, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
        Finset.mem_map]
      exact ⟨fun h => ⟨u, v, h, rfl⟩, fun ⟨_, _, h, heq⟩ => by
        rcases Prod.mk.inj heq with ⟨rfl, rfl⟩; exact h⟩
    rw [hbij, Finset.card_biUnion]
    · simp only [Finset.card_map, comp_deg_eq H hn hreg, Finset.sum_const, Finset.card_univ, smul_eq_mul]
    · intro u₁ _ u₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro ⟨a, b⟩ h1 h2
      simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      rcases h1 with ⟨_, _, heq1⟩
      rcases h2 with ⟨_, _, heq2⟩
      exact hne ((Prod.mk.inj heq1).1.trans (Prod.mk.inj heq2).1.symm)
  have hbadL_card : badLeft.card = Forb.card * (d - 1) := by
    have hbij : badLeft = Forb.biUnion fun u : V =>
        (Finset.univ.filter fun v => compAdj H u v).map
          ⟨fun v => (u, v), fun _ _ h => (Prod.mk.inj h).2⟩ := by
      ext ⟨u, v⟩
      simp only [badLeft, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
        Finset.mem_map]
      exact ⟨fun ⟨hu, h⟩ => ⟨u, hu, v, h, rfl⟩, fun ⟨_, hu, _, h, heq⟩ => by
        rcases Prod.mk.inj heq with ⟨rfl, rfl⟩; exact ⟨hu, h⟩⟩
    rw [hbij, Finset.card_biUnion]
    · simp only [Finset.card_map, comp_deg_eq H hn hreg, Finset.sum_const, smul_eq_mul]
    · intro u₁ _ u₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro ⟨a, b⟩ h1 h2
      simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      rcases h1 with ⟨_, _, heq1⟩
      rcases h2 with ⟨_, _, heq2⟩
      exact hne ((Prod.mk.inj heq1).1.trans (Prod.mk.inj heq2).1.symm)
  have hbadR_card : badRight.card = Forb.card * (d - 1) := by
    have hbij : badRight = Forb.biUnion fun v : V =>
        (Finset.univ.filter fun u => compAdj H v u).map
          ⟨fun u => (u, v), fun _ _ h => (Prod.mk.inj h).1⟩ := by
      ext ⟨u, v⟩
      simp only [badRight, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
        Finset.mem_map]
      exact ⟨fun ⟨hv, hne, hH⟩ => ⟨v, hv, u, ⟨hne.symm, fun h => hH h.symm⟩, rfl⟩,
        fun ⟨_, hv, _, ⟨hne, hH⟩, heq⟩ => by
          rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
          exact ⟨hv, hne.symm, fun h => hH h.symm⟩⟩
    rw [hbij, Finset.card_biUnion]
    · simp only [Finset.card_map, comp_deg_eq H hn hreg, Finset.sum_const, smul_eq_mul]
    · intro v₁ _ v₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro ⟨a, b⟩ h1 h2
      simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      rcases h1 with ⟨_, _, heq1⟩
      rcases h2 with ⟨_, _, heq2⟩
      exact hne ((Prod.mk.inj heq1).2.trans (Prod.mk.inj heq2).2.symm)
  have hcov : allPairs ⊆ goodPairs ∪ badLeft ∪ badRight := by
    intro p hp
    simp only [allPairs, goodPairs, badLeft, badRight, Finset.mem_union, Finset.mem_filter,
      Finset.mem_univ, true_and] at hp ⊢
    by_cases h1 : p.1 ∈ Forb
    · exact Or.inl (Or.inr ⟨h1, hp⟩)
    · by_cases h2 : p.2 ∈ Forb
      · exact Or.inr ⟨h2, hp⟩
      · exact Or.inl (Or.inl ⟨h1, h2, hp⟩)
  have hcard_le : allPairs.card ≤ goodPairs.card + badLeft.card + badRight.card := by
    calc allPairs.card ≤ (goodPairs ∪ badLeft ∪ badRight).card := Finset.card_le_card hcov
      _ ≤ (goodPairs ∪ badLeft).card + badRight.card := Finset.card_union_le _ _
      _ ≤ goodPairs.card + badLeft.card + badRight.card := by
          linarith [Finset.card_union_le goodPairs badLeft]
  have hgood_pos : 0 < goodPairs.card := by
    have hmul : 2 * Forb.card ≤ 8 * (d - 1) := by omega
    have hbad_le : badLeft.card + badRight.card ≤ 8 * (d - 1) * (d - 1) := by
      rw [hbadL_card, hbadR_card, ← Nat.add_mul]
      exact Nat.mul_le_mul_right (d - 1) (by omega)
    have hgt : 8 * (d - 1) * (d - 1) < Fintype.card V * (d - 1) := by
      apply Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
    omega
  obtain ⟨⟨u, v⟩, huv⟩ := Finset.card_pos.mp hgood_pos
  simp only [goodPairs, Finset.mem_filter, Finset.mem_univ, true_and] at huv
  exact ⟨u, v, huv.1, huv.2.1, huv.2.2⟩

/-- Greedy selection of `d` pairwise vertex-disjoint complement edges `(a j, b j)` with
`H.Adj (b j) (a (shiftE j))` for all `j : Fin d` (`2 ≤ d`). -/
private lemma exists_disjoint_comp_cycle {V : Type*} [Fintype V] [DecidableEq V]
    {s d : ℕ} (H : SimpleGraph V) [DecidableRel H.Adj]
    (hn : Fintype.card V = 2 * s + d)
    (hd2 : 2 ≤ d) (hd_small : 25 * d < Fintype.card V)
    (hreg : H.IsRegularOfDegree (2 * s)) :
    ∃ a b : Fin d → V,
      Function.Injective a ∧ Function.Injective b ∧
      (∀ j₁ j₂ : Fin d, a j₁ ≠ b j₂) ∧
      (∀ j : Fin d, compAdj H (a j) (b j)) ∧
      (∀ j : Fin d, H.Adj (b j) (a (shiftE (by omega : 1 ≤ d) j))) := by
  classical
  -- Inductively build `k` pairs for `0 ≤ k ≤ d`:
  have hstep : ∀ k : ℕ, k ≤ d →
      ∃ a b : Fin k → V,
        Function.Injective a ∧ Function.Injective b ∧
        (∀ j₁ j₂ : Fin k, a j₁ ≠ b j₂) ∧
        (∀ j : Fin k, compAdj H (a j) (b j)) ∧
        (∀ (j : Fin k) (hj : j.1 + 1 < k), H.Adj (b j) (a ⟨j.1 + 1, hj⟩)) ∧
        (k = d → ∀ (hk0 : 0 < k) (hkl : k - 1 < k), H.Adj (b ⟨k - 1, hkl⟩) (a ⟨0, hk0⟩)) := by
    intro k hk
    induction k with
    | zero =>
      refine ⟨Fin.elim0, Fin.elim0, fun x => x.elim0, fun x => x.elim0,
        fun x => x.elim0, fun x => x.elim0, fun x => x.elim0, fun h => by omega⟩
    | succ k ih =>
      obtain ⟨a, b, ha_inj, hb_inj, hab_ne, hcomp, hchain, _⟩ := ih (by omega)
      let prevSet : Finset V := Finset.univ.image a ∪ Finset.univ.image b
      let forbPrev : Finset V :=
        if hpos : 0 < k then Finset.univ.filter fun w => compAdj H (b ⟨k - 1, by omega⟩) w
        else ∅
      let forbFirst : Finset V :=
        if hlast : k + 1 = d then
          if hpos : 0 < k then Finset.univ.filter fun w => compAdj H (a ⟨0, hpos⟩) w
          else ∅
        else ∅
      let Forb : Finset V := prevSet ∪ forbPrev ∪ forbFirst
      have hForb_card : Forb.card ≤ 4 * (d - 1) := by
        have h1 : prevSet.card ≤ 2 * k := by
          calc prevSet.card ≤ (Finset.univ.image a).card + (Finset.univ.image b).card :=
                Finset.card_union_le _ _
            _ ≤ k + k := by
                have := Finset.card_image_le (f := a) (s := Finset.univ)
                have := Finset.card_image_le (f := b) (s := Finset.univ)
                simp only [Finset.card_fin] at *; omega
            _ = 2 * k := by omega
        have h2 : forbPrev.card ≤ d - 1 := by
          unfold forbPrev
          split_ifs
          · rw [comp_deg_eq H hn hreg]
          · simp
        have h3 : forbFirst.card ≤ d - 1 := by
          unfold forbFirst
          split_ifs
          · rw [comp_deg_eq H hn hreg]
          · simp
          · simp
        calc Forb.card ≤ (prevSet ∪ forbPrev).card + forbFirst.card := Finset.card_union_le _ _
          _ ≤ prevSet.card + forbPrev.card + forbFirst.card := by
              linarith [Finset.card_union_le prevSet forbPrev]
          _ ≤ 4 * (d - 1) := by omega
      obtain ⟨u, v, hu_not, hv_not, huv_comp⟩ :=
        exists_comp_edge_outside H hn hd2 hd_small hreg Forb hForb_card
      have hu_not_prev : ∀ j : Fin k, a j ≠ u ∧ b j ≠ u := by
        intro j
        constructor <;> intro heq <;> apply hu_not
        · exact Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, heq⟩)))
        · exact Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, heq⟩)))
      have hv_not_prev : ∀ j : Fin k, a j ≠ v ∧ b j ≠ v := by
        intro j
        constructor <;> intro heq <;> apply hv_not
        · exact Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, heq⟩)))
        · exact Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, heq⟩)))
      let a' : Fin (k + 1) → V := Fin.snoc a u
      let b' : Fin (k + 1) → V := Fin.snoc b v
      refine ⟨a', b', ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro i₁ i₂ h
        cases i₁ using Fin.lastCases with
        | last =>
          cases i₂ using Fin.lastCases with
          | last => rfl
          | cast j₂ => simp [a'] at h; exact absurd h.symm (hu_not_prev j₂).1
        | cast j₁ =>
          cases i₂ using Fin.lastCases with
          | last => simp [a'] at h; exact absurd h (hu_not_prev j₁).1
          | cast j₂ => simp [a'] at h; exact congrArg Fin.castSucc (ha_inj h)
      · intro i₁ i₂ h
        cases i₁ using Fin.lastCases with
        | last =>
          cases i₂ using Fin.lastCases with
          | last => rfl
          | cast j₂ => simp [b'] at h; exact absurd h.symm (hv_not_prev j₂).2
        | cast j₁ =>
          cases i₂ using Fin.lastCases with
          | last => simp [b'] at h; exact absurd h (hv_not_prev j₁).2
          | cast j₂ => simp [b'] at h; exact congrArg Fin.castSucc (hb_inj h)
      · intro i₁ i₂
        cases i₁ using Fin.lastCases with
        | last =>
          cases i₂ using Fin.lastCases with
          | last => simp [a', b']; exact huv_comp.1
          | cast j₂ => simp [a', b']; exact (hu_not_prev j₂).2.symm
        | cast j₁ =>
          cases i₂ using Fin.lastCases with
          | last => simp [a', b']; exact (hv_not_prev j₁).1
          | cast j₂ => simp [a', b']; exact hab_ne j₁ j₂
      · intro i
        cases i using Fin.lastCases with
        | last => simp [a', b']; exact huv_comp
        | cast j => simp [a', b']; exact hcomp j
      · intro j hj
        by_cases hjk : j.1 + 1 < k
        · have hj1 : b' j = b ⟨j.1, by omega⟩ :=
            (congrArg b' (Fin.ext rfl : j = (⟨j.1, by omega⟩ : Fin k).castSucc)).trans
              (by simp only [b', Fin.snoc_castSucc])
          have hj2 : a' ⟨j.1 + 1, hj⟩ = a ⟨j.1 + 1, hjk⟩ :=
            (congrArg a' (Fin.ext rfl : (⟨j.1 + 1, hj⟩ : Fin (k + 1)) = (⟨j.1 + 1, hjk⟩ : Fin k).castSucc)).trans
              (by simp only [a', Fin.snoc_castSucc])
          rw [hj1, hj2]; exact hchain ⟨j.1, by omega⟩ hjk
        · have hpos : 0 < k := by omega
          have hj1 : b' j = b ⟨k - 1, by omega⟩ :=
            (congrArg b' (Fin.ext (by simp; omega) : j = (⟨k - 1, by omega⟩ : Fin k).castSucc)).trans
              (by simp only [b', Fin.snoc_castSucc])
          have hj2 : a' ⟨j.1 + 1, hj⟩ = u :=
            (congrArg a' (Fin.ext (by simp; omega) : (⟨j.1 + 1, hj⟩ : Fin (k + 1)) = Fin.last k)).trans
              (by simp only [a', Fin.snoc_last])
          rw [hj1, hj2]
          have hne : b ⟨k - 1, by omega⟩ ≠ u := (hu_not_prev ⟨k - 1, by omega⟩).2
          have hnot : ¬ compAdj H (b ⟨k - 1, by omega⟩) u := by
            intro hc; apply hu_not
            exact Finset.mem_union_left _ (Finset.mem_union_right _ (by
              simp only [forbPrev, hpos, ↓reduceDIte, Finset.mem_filter, Finset.mem_univ, true_and]; exact hc))
          by_contra hH; exact hnot ⟨hne, hH⟩
      · intro hlast _ _
        have hpos : 0 < k := by omega
        have hlast_eq : (⟨k + 1 - 1, by omega⟩ : Fin (k + 1)) = Fin.last k := Fin.ext (by simp)
        have hzero_eq : (⟨0, by omega⟩ : Fin (k + 1)) = (⟨0, hpos⟩ : Fin k).castSucc := Fin.ext rfl
        rw [hlast_eq, hzero_eq]; simp only [a', b', Fin.snoc_last, Fin.snoc_castSucc]
        have hne : a ⟨0, hpos⟩ ≠ v := (hv_not_prev ⟨0, hpos⟩).1
        have hnot : ¬ compAdj H (a ⟨0, hpos⟩) v := by
          intro hc; apply hv_not
          exact Finset.mem_union_right _ (by
            simp only [forbFirst, hlast, hpos, ↓reduceDIte, Finset.mem_filter, Finset.mem_univ, true_and]; exact hc)
        by_contra hH
        exact hnot ⟨hne, fun h => hH h.symm⟩
  obtain ⟨a, b, ha_inj, hb_inj, hab_ne, hcomp, hchain, hwrap⟩ := hstep d (le_refl d)
  refine ⟨a, b, ha_inj, hb_inj, hab_ne, hcomp, fun j => ?_⟩
  have hj_lt := j.2
  by_cases hlt : j.1 + 1 < d
  · have hsh : shiftE (by omega : 1 ≤ d) j = ⟨j.1 + 1, hlt⟩ := by
      apply Fin.ext; unfold shiftE; exact Nat.mod_eq_of_lt hlt
    rw [hsh]
    exact hchain j hlt
  · have hj_last : j = ⟨d - 1, by omega⟩ := Fin.ext (by simp; omega)
    have hsh : shiftE (by omega : 1 ≤ d) j = ⟨0, by omega⟩ := by
      apply Fin.ext; unfold shiftE
      have : j.1 + 1 = d := by omega
      change (j.1 + 1) % d = 0
      rw [this, Nat.mod_self]
    rw [hsh]
    have hbj : b j = b ⟨d - 1, by omega⟩ := congrArg b hj_last
    rw [hbj]
    exact hwrap rfl (by omega) (by omega)

/-- Extend an injective map on a `Finset` `Fixed` between equinumerous finite types to a full `Equiv`. -/
private lemma exists_equiv_extending {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β]
    (hcard : Fintype.card α = Fintype.card β)
    (S : Finset α) (f : {x // x ∈ S} ↪ β) :
    ∃ φ : α ≃ β, ∀ x (hx : x ∈ S), φ x = f ⟨x, hx⟩ := by
  classical
  let imgS : Finset β := Finset.univ.image f
  have himg_card : imgS.card = S.card := by
    unfold imgS
    rw [Finset.card_image_of_injective _ f.injective, Finset.card_univ, Fintype.card_coe]
  have hcomp_card : (Finset.univ \ S).card = (Finset.univ \ imgS).card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_sdiff_of_subset (Finset.subset_univ _),
      Finset.card_univ, Finset.card_univ, hcard, himg_card]
  have hcard_sub : Fintype.card {x : α // x ∉ S} = Fintype.card {y : β // y ∉ imgS} := by
    have h1 : Fintype.card {x : α // x ∉ S} = (Finset.univ \ S).card := by
      rw [← Fintype.card_coe]
      exact Fintype.card_congr (Equiv.subtypeEquivRight fun x => by simp)
    have h2 : Fintype.card {y : β // y ∉ imgS} = (Finset.univ \ imgS).card := by
      rw [← Fintype.card_coe]
      exact Fintype.card_congr (Equiv.subtypeEquivRight fun y => by simp)
    rw [h1, h2, hcomp_card]
  obtain ⟨eRem⟩ := Fintype.card_eq.mp hcard_sub
  let toFun : α → β := fun x =>
    if hx : x ∈ S then f ⟨x, hx⟩ else (eRem ⟨x, hx⟩).1
  have hinj : Function.Injective toFun := by
    intro x₁ x₂ h
    unfold toFun at h
    by_cases h1 : x₁ ∈ S <;> by_cases h2 : x₂ ∈ S
    · simp only [h1, h2, ↓reduceDIte] at h
      exact congrArg Subtype.val (f.injective h)
    · simp only [h1, h2, ↓reduceDIte] at h
      have hmem : f ⟨x₁, h1⟩ ∈ imgS := Finset.mem_image_of_mem f (Finset.mem_univ _)
      rw [h] at hmem
      exact absurd hmem (eRem ⟨x₂, h2⟩).2
    · simp only [h1, h2, ↓reduceDIte] at h
      have hmem : f ⟨x₂, h2⟩ ∈ imgS := Finset.mem_image_of_mem f (Finset.mem_univ _)
      rw [← h] at hmem
      exact absurd hmem (eRem ⟨x₁, h1⟩).2
    · simp only [h1, h2, ↓reduceDIte] at h
      exact congrArg Subtype.val (eRem.injective (Subtype.ext h))
  have hbij : Function.Bijective toFun :=
    ⟨hinj, (Fintype.bijective_iff_injective_and_card toFun).mpr ⟨hinj, hcard⟩ |>.2⟩
  refine ⟨Equiv.ofBijective toFun hbij, fun x hx => ?_⟩
  change toFun x = f ⟨x, hx⟩
  simp [toFun, hx]

/-- Main Part-1 embedding theorem: for any simple `2s`-regular `H` on `n = 2s + d` vertices
with `1 ≤ d < n / 25`, there exists a bijection `φ : ThreeRowLabel s d ≃ V` sending
`TPhysLbl = D₀ ⊔ D₁ ⊔ D` into `E(H)` and (for `d ≥ 2`) all `d` exchanged pairs
`{lblH (lastIdx j), lblE j}` into `E(Hᶜ)`. -/
theorem exists_three_row_embedding {V : Type} [Fintype V] [DecidableEq V]
    {s d : ℕ} (H : SimpleGraph V) [DecidableRel H.Adj]
    (hn : Fintype.card V = 2 * s + d)
    (hd : 1 ≤ d) (hd_small : 25 * d < Fintype.card V)
    (hreg : H.IsRegularOfDegree (2 * s)) :
    let hds : d ≤ s := by omega
    ∃ φ : ThreeRowLabel s d ≃ V,
      (∀ u v, (TPhysLbl hd hds).Adj u v → H.Adj (φ u) (φ v)) ∧
      (2 ≤ d → ∀ j : Fin d, ¬ H.Adj (φ (lblH (lastIdx hds j))) (φ (lblE j))) := by
  classical
  have hds : d ≤ s := by omega
  have hcard_lbl : Fintype.card (ThreeRowLabel s d) = Fintype.card V := by
    simp only [ThreeRowLabel, Fintype.card_sum, Fintype.card_fin, hn]; omega
  by_cases hd1 : d = 1
  · -- When `d = 1`, `H` is complete (`K_n`), so ANY bijection works!
    obtain ⟨φ⟩ := Fintype.card_eq.mp hcard_lbl
    refine ⟨φ, fun u v huv => ?_, fun hd2 => by omega⟩
    have hcomp0 := comp_deg_eq H hn hreg (φ u)
    have hd0 : d - 1 = 0 := by omega
    rw [hd0] at hcomp0
    have hne : φ u ≠ φ v := fun h => (TPhysLbl hd hds).ne_of_adj huv (φ.injective h)
    by_contra hnotH
    have hmem : φ v ∈ Finset.univ.filter fun w => compAdj H (φ u) w := by
      simp [compAdj, hne, hnotH]
    have hpos : 0 < (Finset.univ.filter fun w => compAdj H (φ u) w).card :=
      Finset.card_pos.mpr ⟨φ v, hmem⟩
    omega
  · -- Case `2 ≤ d`:
    have hd2 : 2 ≤ d := by omega
    obtain ⟨a, b, ha_inj, hb_inj, hab_ne, hcomp, hchain⟩ :=
      exists_disjoint_comp_cycle H hn hd2 hd_small hreg
    let Fixed : Finset (ThreeRowLabel s d) :=
      Finset.univ.image lblE ∪ Finset.univ.image (fun j : Fin d => lblH (lastIdx hds j))
    have hFixed_card : Fixed.card = 2 * d := by
      have hdisj : Disjoint (Finset.univ.image (@lblE s d))
          (Finset.univ.image (fun j : Fin d => lblH (lastIdx hds j))) := by
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        rcases Finset.mem_image.mp hx1 with ⟨_, _, rfl⟩
        rcases Finset.mem_image.mp hx2 with ⟨_, _, h⟩
        cases h
      rw [Finset.card_union_of_disjoint hdisj,
        Finset.card_image_of_injective _ lblE_injective,
        Finset.card_image_of_injective _ (fun j₁ j₂ h => lastIdx_injective hds (lblH_injective h)),
        Finset.card_fin]
      omega
    -- Define the injective map `fFixed : {x // x ∈ Fixed} ↪ V`:
    let fFixedFun : ThreeRowLabel s d → V := fun x =>
      match x with
      | Sum.inr (Sum.inr j) => a j
      | Sum.inl i =>
          if hi : ∃ j : Fin d, lastIdx hds j = i then b (Classical.choose hi) else a ⟨0, by omega⟩
      | _ => a ⟨0, by omega⟩
    have hfE : ∀ j : Fin d, fFixedFun (lblE j) = a j := fun _ => rfl
    have hfH : ∀ j : Fin d, fFixedFun (lblH (lastIdx hds j)) = b j := by
      intro j
      simp only [fFixedFun, lblH]
      have hex : ∃ j' : Fin d, lastIdx hds j' = lastIdx hds j := ⟨j, rfl⟩
      simp only [hex, ↓reduceDIte]
      exact congrArg b (lastIdx_injective hds (Classical.choose_spec hex))
    have hf_inj : Function.Injective (fun x : {x // x ∈ Fixed} => fFixedFun x.1) := by
      intro ⟨x₁, hx₁⟩ ⟨x₂, hx₂⟩ hEq
      have hmem : ∀ x ∈ Fixed, (∃ j : Fin d, x = lblE j) ∨ (∃ j : Fin d, x = lblH (lastIdx hds j)) := by
        intro x hx
        rcases Finset.mem_union.mp hx with h1 | h2
        · rcases Finset.mem_image.mp h1 with ⟨j, _, rfl⟩; exact Or.inl ⟨j, rfl⟩
        · rcases Finset.mem_image.mp h2 with ⟨j, _, rfl⟩; exact Or.inr ⟨j, rfl⟩
      rcases hmem x₁ hx₁ with ⟨j₁, rfl⟩ | ⟨j₁, rfl⟩ <;>
      rcases hmem x₂ hx₂ with ⟨j₂, rfl⟩ | ⟨j₂, rfl⟩
      · dsimp only at hEq; rw [hfE, hfE] at hEq; exact Subtype.ext (congrArg lblE (ha_inj hEq))
      · dsimp only at hEq; rw [hfE, hfH] at hEq; exact absurd hEq (hab_ne j₁ j₂)
      · dsimp only at hEq; rw [hfH, hfE] at hEq; exact absurd hEq.symm (hab_ne j₂ j₁)
      · dsimp only at hEq; rw [hfH, hfH] at hEq; exact Subtype.ext (congrArg (fun j => lblH (lastIdx hds j)) (hb_inj hEq))
    obtain ⟨φ₀, hφ₀⟩ := exists_equiv_extending hcard_lbl Fixed ⟨fun x => fFixedFun x.1, hf_inj⟩
    have hvalid0 : (∀ j : Fin d, φ₀ (lblE j) = a j) ∧
        (∀ j : Fin d, φ₀ (lblH (lastIdx hds j)) = b j) := by
      constructor
      · intro j
        have hm : lblE j ∈ Fixed := Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))
        rw [hφ₀ _ hm]; exact hfE j
      · intro j
        have hm : lblH (lastIdx hds j) ∈ Fixed :=
          Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))
        rw [hφ₀ _ hm]; exact hfH j
    -- Helper: any edge of `TPhysLbl` with both endpoints in `Fixed` is a shifted edge `{lblH (lastIdx j), lblE (shiftE j)}`,
    -- hence already mapped into `E(H)` whenever `φ` agrees with `(a, b)` on `Fixed`!
    have hfixed_good : ∀ (φ : ThreeRowLabel s d ≃ V),
        (∀ j : Fin d, φ (lblE j) = a j) →
        (∀ j : Fin d, φ (lblH (lastIdx hds j)) = b j) →
        ∀ u v : ThreeRowLabel s d, u ∈ Fixed → v ∈ Fixed →
          (TPhysLbl hd hds).Adj u v → H.Adj (φ u) (φ v) := by
      intro φ hφE hφH u v hu hv huv
      have hmem : ∀ x ∈ Fixed, (∃ j : Fin d, x = lblE j) ∨ (∃ j : Fin d, x = lblH (lastIdx hds j)) := by
        intro x hx
        rcases Finset.mem_union.mp hx with h1 | h2
        · rcases Finset.mem_image.mp h1 with ⟨j, _, rfl⟩; exact Or.inl ⟨j, rfl⟩
        · rcases Finset.mem_image.mp h2 with ⟨j, _, rfl⟩; exact Or.inr ⟨j, rfl⟩
      have hnotL : ∀ x ∈ Fixed, ∀ i : Fin s, x ≠ lblL i := by
        intro x hx i
        rcases hmem x hx with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> intro h <;> cases h
      -- Neither `D0Lbl` nor `D1Lbl` has an edge with both endpoints in `Fixed` (every edge of `D0Lbl`/`D1Lbl` touches `L`):
      have hnotD0 : ¬ (D0Lbl s d).Adj u v := by
        intro h0
        rcases h0.2 with ⟨huS, rfl⟩ | ⟨hvS, rfl⟩
        · rcases Finset.mem_image.mp huS with ⟨i, _, rfl⟩
          exact hnotL (F0Lbl s d (lblH i)) hv i rfl
        · rcases Finset.mem_image.mp hvS with ⟨i, _, rfl⟩
          exact hnotL (F0Lbl s d (lblH i)) hu i rfl
      have hnotD1 : ¬ (D1Lbl hd hds).Adj u v := by
        intro h1
        rcases h1.2 with ⟨huS, _⟩ | ⟨hvS, _⟩
        · rcases Finset.mem_image.mp huS with ⟨i, _, rfl⟩; exact hnotL (lblL i) hu i rfl
        · rcases Finset.mem_image.mp hvS with ⟨i, _, rfl⟩; exact hnotL (lblL i) hv i rfl
      have hD : (DLbl hd hds).Adj u v := by
        rcases huv with (h0 | h1) | h2
        · exact absurd h0 hnotD0
        · exact absurd h1 hnotD1
        · exact h2
      rcases hD.2 with ⟨i, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
      · rcases hmem (lblH i) hu with ⟨_, h⟩ | ⟨j, hj⟩
        · cases h
        · have hi_eq : i = lastIdx hds j := lblH_injective hj
          subst hi_eq
          have hsig : sigmaDLbl hd hds (lastIdx hds j) = lblE (shiftE hd j) := by
            unfold sigmaDLbl lastIdx
            have hj_lt := j.2
            by_cases c1 : j.1 + 1 < d
            · simp only [c1, ↓reduceIte, ↓reduceDIte]
            · simp only [c1, ↓reduceIte]
              have c1' : ¬ (s - 1 + 1 < d) := by omega
              have c2' : ¬ (s - 1 + 1 < s) := by omega
              simp only [c1', c2', ↓reduceDIte]
              congr 2; apply Fin.ext; simp; omega
          rw [hsig, hφH j, hφE (shiftE hd j)]
          exact hchain j
      · rcases hmem (lblH i) hv with ⟨_, h⟩ | ⟨j, hj⟩
        · cases h
        · have hi_eq : i = lastIdx hds j := lblH_injective hj
          subst hi_eq
          have hsig : sigmaDLbl hd hds (lastIdx hds j) = lblE (shiftE hd j) := by
            unfold sigmaDLbl lastIdx
            have hj_lt := j.2
            by_cases c1 : j.1 + 1 < d
            · simp only [c1, ↓reduceIte, ↓reduceDIte]
            · simp only [c1, ↓reduceIte]
              have c1' : ¬ (s - 1 + 1 < d) := by omega
              have c2' : ¬ (s - 1 + 1 < s) := by omega
              simp only [c1', c2', ↓reduceDIte]
              congr 2; apply Fin.ext; simp; omega
          rw [hsig, hφH j, hφE (shiftE hd j)]
          exact (hchain j).symm
    -- Strong induction on the number of ordered bad edges of `TPhysLbl`:
    let badEdges (φ : ThreeRowLabel s d ≃ V) : Finset (ThreeRowLabel s d × ThreeRowLabel s d) :=
      Finset.univ.filter fun p => (TPhysLbl hd hds).Adj p.1 p.2 ∧ ¬ H.Adj (φ p.1) (φ p.2)
    have hreduce : ∀ k : ℕ, ∀ φ : ThreeRowLabel s d ≃ V,
        (∀ j : Fin d, φ (lblE j) = a j) →
        (∀ j : Fin d, φ (lblH (lastIdx hds j)) = b j) →
        (badEdges φ).card ≤ k →
        ∃ ψ : ThreeRowLabel s d ≃ V,
          (∀ j : Fin d, ψ (lblE j) = a j) ∧
          (∀ j : Fin d, ψ (lblH (lastIdx hds j)) = b j) ∧
          badEdges ψ = ∅ := by
      intro k
      induction k with
      | zero =>
        intro φ hφE hφH hk0
        exact ⟨φ, hφE, hφH, Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hk0)⟩
      | succ k ih =>
        intro φ hφE hφH hk
        by_cases hemp : badEdges φ = ∅
        · exact ⟨φ, hφE, hφH, hemp⟩
        · obtain ⟨⟨x, y⟩, hxy⟩ := Finset.nonempty_iff_ne_empty.mpr hemp
          simp only [badEdges, Finset.mem_filter, Finset.mem_univ, true_and] at hxy
          rcases hxy with ⟨hTxy, hnotHxy⟩
          -- At least one of `x, y` is non-fixed:
          have hex_nonfix : ∃ u v : ThreeRowLabel s d,
              u ∉ Fixed ∧ (TPhysLbl hd hds).Adj u v ∧ ¬ H.Adj (φ u) (φ v) := by
            by_cases hxF : x ∈ Fixed
            · by_cases hyF : y ∈ Fixed
              · exact absurd (hfixed_good φ hφE hφH x y hxF hyF hTxy) hnotHxy
              · exact ⟨y, x, hyF, hTxy.symm, fun h => hnotHxy h.symm⟩
            · exact ⟨x, y, hxF, hTxy, hnotHxy⟩
          obtain ⟨u, v, hu_notF, hTuv, hnotHuv⟩ := hex_nonfix
          -- Forbidden swap targets `w : ThreeRowLabel s d`:
          let bad1 : Finset (ThreeRowLabel s d) :=
            (Finset.univ.filter fun u' => (TPhysLbl hd hds).Adj u u').biUnion fun u' =>
              (Finset.univ.filter fun z => compAdj H (φ u') z).image φ.symm
          let bad2 : Finset (ThreeRowLabel s d) :=
            (Finset.univ.filter fun z => compAdj H (φ u) z).biUnion fun z =>
              Finset.univ.filter fun w => (TPhysLbl hd hds).Adj w (φ.symm z)
          let ForbW : Finset (ThreeRowLabel s d) := Fixed ∪ {u, v} ∪ bad1 ∪ bad2
          have hbad1_card : bad1.card ≤ 4 * (d - 1) := by
            calc bad1.card
                ≤ ∑ u' ∈ Finset.univ.filter (fun u' => (TPhysLbl hd hds).Adj u u'),
                    ((Finset.univ.filter fun z => compAdj H (φ u') z).image φ.symm).card :=
                  Finset.card_biUnion_le
              _ ≤ ∑ u' ∈ Finset.univ.filter (fun u' => (TPhysLbl hd hds).Adj u u'), (d - 1) := by
                  apply Finset.sum_le_sum; intro u' _
                  calc ((Finset.univ.filter fun z => compAdj H (φ u') z).image φ.symm).card
                      ≤ (Finset.univ.filter fun z => compAdj H (φ u') z).card := Finset.card_image_le
                    _ = d - 1 := comp_deg_eq H hn hreg (φ u')
              _ = (Finset.univ.filter fun u' => (TPhysLbl hd hds).Adj u u').card * (d - 1) := by
                  simp
              _ ≤ 4 * (d - 1) := Nat.mul_le_mul_right (d - 1) (TPhysLbl_deg_le_four hd hds u)
          have hbad2_card : bad2.card ≤ 4 * (d - 1) := by
            calc bad2.card
                ≤ ∑ z ∈ Finset.univ.filter (fun z => compAdj H (φ u) z),
                    (Finset.univ.filter fun w => (TPhysLbl hd hds).Adj w (φ.symm z)).card :=
                  Finset.card_biUnion_le
              _ ≤ ∑ z ∈ Finset.univ.filter (fun z => compAdj H (φ u) z), 4 := by
                  apply Finset.sum_le_sum; intro z _
                  have hsym : (Finset.univ.filter fun w => (TPhysLbl hd hds).Adj w (φ.symm z)) =
                      (Finset.univ.filter fun w => (TPhysLbl hd hds).Adj (φ.symm z) w) := by
                    ext w; simp [SimpleGraph.adj_comm]
                  rw [hsym]
                  exact TPhysLbl_deg_le_four hd hds (φ.symm z)
              _ = (Finset.univ.filter fun z => compAdj H (φ u) z).card * 4 := by simp
              _ = 4 * (d - 1) := by rw [comp_deg_eq H hn hreg (φ u), mul_comm]
          have hForbW_lt : ForbW.card < Fintype.card (ThreeRowLabel s d) := by
            have hcard_le : ForbW.card ≤ Fixed.card + ({u, v} : Finset _).card + bad1.card + bad2.card := by
              calc ForbW.card ≤ (Fixed ∪ {u, v} ∪ bad1).card + bad2.card := Finset.card_union_le _ _
                _ ≤ (Fixed ∪ {u, v}).card + bad1.card + bad2.card := by
                    linarith [Finset.card_union_le (Fixed ∪ {u, v}) bad1]
                _ ≤ Fixed.card + ({u, v} : Finset _).card + bad1.card + bad2.card := by
                    linarith [Finset.card_union_le Fixed ({u, v} : Finset _)]
            have hpair_le : ({u, v} : Finset (ThreeRowLabel s d)).card ≤ 2 := Finset.card_le_two
            rw [hcard_lbl]; omega
          have hexW : ∃ w : ThreeRowLabel s d, w ∉ ForbW := by
            by_contra hall
            push Not at hall
            have huniv : ForbW = Finset.univ := Finset.eq_univ_iff_forall.mpr hall
            rw [huniv, Finset.card_univ] at hForbW_lt
            exact Nat.lt_irrefl _ hForbW_lt
          obtain ⟨w, hw_not⟩ := hexW
          have hw_notF : w ∉ Fixed := fun h => hw_not (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ h)))
          have hw_ne_u : w ≠ u := fun h => hw_not (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ (by simp [h]))))
          have hw_ne_v : w ≠ v := fun h => hw_not (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ (by simp [h]))))
          have hw_not_bad1 : w ∉ bad1 := fun h => hw_not (Finset.mem_union_left _ (Finset.mem_union_right _ h))
          have hw_not_bad2 : w ∉ bad2 := fun h => hw_not (Finset.mem_union_right _ h)
          let φ' : ThreeRowLabel s d ≃ V := (Equiv.swap u w).trans φ
          have hφ'E : ∀ j : Fin d, φ' (lblE j) = a j := by
            intro j
            have hm : lblE j ∈ Fixed := Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))
            have h1 : lblE j ≠ u := fun h => hu_notF (h ▸ hm)
            have h2 : lblE j ≠ w := fun h => hw_notF (h ▸ hm)
            simp [φ', Equiv.swap_apply_of_ne_of_ne h1 h2, hφE j]
          have hφ'H : ∀ j : Fin d, φ' (lblH (lastIdx hds j)) = b j := by
            intro j
            have hm : lblH (lastIdx hds j) ∈ Fixed :=
              Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))
            have h1 : lblH (lastIdx hds j) ≠ u := fun h => hu_notF (h ▸ hm)
            have h2 : lblH (lastIdx hds j) ≠ w := fun h => hw_notF (h ▸ hm)
            simp [φ', Equiv.swap_apply_of_ne_of_ne h1 h2, hφH j]
          -- Every edge incident to `u` (other than `u-w`) or `w` (other than `w-u`) becomes GOOD under `φ'`:
          have hgood_u : ∀ q : ThreeRowLabel s d, q ≠ w → (TPhysLbl hd hds).Adj u q →
              H.Adj (φ' u) (φ' q) := by
            intro q hqw hTuq
            have hqu : q ≠ u := ((TPhysLbl hd hds).ne_of_adj hTuq).symm
            have hφ'u : φ' u = φ w := by simp [φ']
            have hφ'q : φ' q = φ q := by simp [φ', Equiv.swap_apply_of_ne_of_ne hqu hqw]
            rw [hφ'u, hφ'q]
            by_contra hnotH
            apply hw_not_bad1
            refine Finset.mem_biUnion.mpr ⟨q, by simp [hTuq], Finset.mem_image.mpr ⟨φ w, ?_, φ.symm_apply_apply w⟩⟩
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, compAdj]
            exact ⟨fun h => hqw (φ.injective h), fun h => hnotH h.symm⟩
          have hgood_w : ∀ q : ThreeRowLabel s d, q ≠ u → (TPhysLbl hd hds).Adj w q →
              H.Adj (φ' w) (φ' q) := by
            intro q hqu hTwq
            have hqw : q ≠ w := ((TPhysLbl hd hds).ne_of_adj hTwq).symm
            have hφ'w : φ' w = φ u := by simp [φ']
            have hφ'q : φ' q = φ q := by simp [φ', Equiv.swap_apply_of_ne_of_ne hqu hqw]
            rw [hφ'w, hφ'q]
            by_contra hnotH
            apply hw_not_bad2
            refine Finset.mem_biUnion.mpr ⟨φ q, ?_, ?_⟩
            · simp only [Finset.mem_filter, Finset.mem_univ, true_and, compAdj]
              exact ⟨fun h => hqu (φ.injective h.symm), hnotH⟩
            · simp [φ.symm_apply_apply, hTwq]
          have hssub : badEdges φ' ⊂ badEdges φ := by
            rw [Finset.ssubset_iff_of_subset]
            · refine ⟨(u, v), by simp [badEdges, hTuv, hnotHuv], ?_⟩
              simp only [badEdges, Finset.mem_filter, Finset.mem_univ, true_and, not_and, not_not]
              intro _; exact hgood_u v hw_ne_v.symm hTuv
            · intro ⟨p, q⟩ hpq
              simp only [badEdges, Finset.mem_filter, Finset.mem_univ, true_and] at hpq ⊢
              refine ⟨hpq.1, ?_⟩
              by_cases hpu : p = u
              · rw [hpu] at hpq ⊢
                by_cases hqw : q = w
                · rw [hqw] at hpq ⊢
                  have h1 : φ' u = φ w := by simp [φ']
                  have h2 : φ' w = φ u := by simp [φ']
                  rw [h1, h2] at hpq
                  exact fun h => hpq.2 h.symm
                · exact absurd (hgood_u q hqw hpq.1) hpq.2
              · by_cases hpw : p = w
                · rw [hpw] at hpq ⊢
                  by_cases hqu : q = u
                  · rw [hqu] at hpq ⊢
                    have h1 : φ' w = φ u := by simp [φ']
                    have h2 : φ' u = φ w := by simp [φ']
                    rw [h1, h2] at hpq
                    exact fun h => hpq.2 h.symm
                  · exact absurd (hgood_w q hqu hpq.1) hpq.2
                · by_cases hqu : q = u
                  · rw [hqu] at hpq ⊢
                    exact absurd (hgood_u p hpw hpq.1.symm).symm hpq.2
                  · by_cases hqw : q = w
                    · rw [hqw] at hpq ⊢
                      exact absurd (hgood_w p hpu hpq.1.symm).symm hpq.2
                    · have h1 : φ' p = φ p := by simp [φ', Equiv.swap_apply_of_ne_of_ne hpu hpw]
                      have h2 : φ' q = φ q := by simp [φ', Equiv.swap_apply_of_ne_of_ne hqu hqw]
                      rw [h1, h2] at hpq
                      exact hpq.2
          have hlt : (badEdges φ').card < (badEdges φ).card := Finset.card_lt_card hssub
          exact ih φ' hφ'E hφ'H (by omega)
    obtain ⟨ψ, hψE, hψH, hbad0⟩ := hreduce (badEdges φ₀).card φ₀ hvalid0.1 hvalid0.2 (le_refl _)
    refine ⟨ψ, fun u v huv => ?_, fun _ j => ?_⟩
    · by_contra hnotH
      have hmem : (u, v) ∈ badEdges ψ := by simp [badEdges, huv, hnotH]
      rw [hbad0] at hmem
      exact Finset.notMem_empty _ hmem
    · rw [hψH j, hψE j]
      exact fun h => (hcomp j).2 h.symm

end Bermond

