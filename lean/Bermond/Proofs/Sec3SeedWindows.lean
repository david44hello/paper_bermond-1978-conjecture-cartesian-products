-- Copyright (C) Dave Goel 2026--now.
-- SPDX-License-Identifier: Apache-2.0
module

public import Bermond.Defs.Stage1

@[expose] public section

namespace Bermond
namespace SeedWindows

def vertex {n : ℕ} [NeZero n] (φ : Fin n → Fin n) (start t : ℕ) : Fin n :=
  φ ⟨(start+t)%n, Nat.mod_lt _ (NeZero.pos _)⟩

def edgeAt {n : ℕ} [NeZero n] (φ : Fin n → Fin n) (start t : ℕ) : Sym2 (Fin n) :=
  s(vertex φ start t, vertex φ start (t+1))

/-- At most four of five vertex-disjoint intervals can hit the four excluded columns. -/
theorem exists_clear {n : ℕ} [NeZero n] (hn : 450205 ≤ n) (φ : Fin n → Fin n)
    (hi : Function.Injective φ) :
    ∃ start : ℕ, start+90040 < n ∧ ∀ t ≤ 90040, 4 ≤ (vertex φ start t).val := by
  by_contra h
  push Not at h
  have bad (b : Fin 5) : ∃ t ≤ 90040, (vertex φ (b.val*90041) t).val < 4 := by
    exact h _ (by have := b.isLt; omega)
  choose t ht hb using bad
  have bound (b : Fin 5) : b.val*90041 + t b < n := by
    have hb' := b.isLt
    have ht' := ht b
    omega
  let hit (b : Fin 5) : Fin 4 := ⟨(vertex φ (b.val*90041) (t b)).val, hb b⟩
  have hh : Function.Injective hit := by
    intro a b hab
    have eqv : vertex φ (a.val*90041) (t a) = vertex φ (b.val*90041) (t b) :=
      Fin.ext (congrArg (fun i : Fin 4 => i.val) hab)
    have indexEq := congrArg Fin.val (hi eqv)
    dsimp only at indexEq
    rw [Nat.mod_eq_of_lt (bound a), Nat.mod_eq_of_lt (bound b)] at indexEq
    apply Fin.ext
    have := ht a
    have := ht b
    omega
  have hc := Fintype.card_le_of_injective hit hh
  simp at hc

structure Path {n : ℕ} [NeZero n] (φ : Fin n → Fin n) where
  start : ℕ
  fits : start+90040 < n
  safe : ∀ t ≤ 90040, 4 ≤ (vertex φ start t).val
  inj : Function.Injective φ

namespace Path

variable {n : ℕ} [NeZero n] {φ : Fin n → Fin n} (p : Path φ)

def port (t : ℕ) (ht : t ≤ 90040) : Fin (n-4) :=
  ⟨(vertex φ p.start t).val - 4, by have := p.safe t ht; have := (vertex φ p.start t).isLt; omega⟩

theorem phys_port (t : ℕ) (ht : t ≤ 90040) :
    workingColEquiv n (p.port t ht) = vertex φ p.start t := by
  apply Fin.ext
  change (vertex φ p.start t).val - 4 + 4 = _
  have := p.safe t ht
  omega

theorem vertex_inj {i j : ℕ} (hi : i ≤ 90040) (hj : j ≤ 90040)
    (he : vertex φ p.start i = vertex φ p.start j) : i=j := by
  have eqv := congrArg Fin.val (p.inj he)
  dsimp only at eqv
  have := p.fits
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at eqv
  omega

theorem port_inj {i j : ℕ} {hi : i ≤ 90040} {hj : j ≤ 90040}
    (he : p.port i hi = p.port j hj) : i=j := by
  apply p.vertex_inj hi hj
  simpa only [p.phys_port] using congrArg (workingColEquiv n) he

def chord (t : ℕ) (ht : t < 90040) : Sym2 (Fin (n-4)) :=
  s(p.port t (by omega), p.port (t+1) (by omega))

theorem lift_chord (t : ℕ) (ht : t < 90040) :
    Sym2.map (workingColEquiv n) (p.chord t ht) = edgeAt φ p.start t := by
  simp only [chord, Sym2.map_mk, phys_port, edgeAt]

theorem chord_inj {i j : ℕ} {hi : i < 90040} {hj : j < 90040}
    (he : p.chord i hi = p.chord j hj) : i=j := by
  rcases Sym2.eq_iff.mp he with ⟨h,_⟩ | ⟨h,k⟩
  · exact p.port_inj h
  · have := p.port_inj h
    have := p.port_inj k
    omega

theorem chord_nd (t : ℕ) (ht : t < 90040) : ¬(p.chord t ht).IsDiag := by
  intro h
  have := p.port_inj (Sym2.mk_isDiag_iff.mp h)
  omega

/-- Every other edge of a 30000-edge window gives 15000 vertex-disjoint candidates. -/
def sample (base : ℕ) (hb : base+30000 ≤ 90040) : Fin 15000 ↪ Sym2 (Fin (n-4)) where
  toFun i := p.chord (base+2*i.val) (by have := i.isLt; omega)
  inj' := by
    intro i j h
    have := p.chord_inj h
    apply Fin.ext
    omega

def candidates (base : ℕ) (hb : base+30000 ≤ 90040) : Finset (Sym2 (Fin (n-4))) :=
  Finset.univ.map (p.sample base hb)

theorem candidates_card (base : ℕ) (hb : base+30000 ≤ 90040) :
    (p.candidates base hb).card = 15000 := by simp [candidates]

theorem candidates_match (base : ℕ) (hb : base+30000 ≤ 90040) :
    IsMatching (p.candidates base hb) := by
  constructor
  · intro e he
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp he
    exact p.chord_nd _ (by have := i.isLt; omega)
  · intro e he f hf hef v hve hvf
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp he
    obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hf
    apply hef
    apply congrArg (p.sample base hb)
    apply Fin.ext
    rcases Sym2.mem_iff.mp hve with h | h <;> rcases Sym2.mem_iff.mp hvf with k | k <;>
      have eq := p.port_inj (h.symm.trans k) <;> omega

theorem gap_disjoint (a b : ℕ) (ha : a < 30000) (hb : b < 30000) :
    Disjoint (edgeAt φ p.start (a+1)).toFinset (edgeAt φ p.start (60020+b)).toFinset := by
  rw [Finset.disjoint_left]
  intro v h k
  rcases Sym2.mem_iff.mp (Sym2.mem_toFinset.mp h) with h | h <;>
    rcases Sym2.mem_iff.mp (Sym2.mem_toFinset.mp k) with k | k <;>
    have eq := p.vertex_inj (by omega) (by omega) (h.symm.trans k) <;> omega

end Path
end SeedWindows
end Bermond
