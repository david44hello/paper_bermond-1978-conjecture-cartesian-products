-- Copyright (C) Dave Goel 2026--now.
-- SPDX-License-Identifier: Apache-2.0
module

public import Bermond.Proofs.Sec3CircuitBirthComponents

@[expose] public section

namespace Bermond.Greedy.CircuitBirth

open SimpleGraph Finset Classical

variable {N : ℕ} [NeZero N]

def dest (σ : Fin N → Bool) (u v : Fin N) (t : Fin 3) : Fin 3 :=
  if σ u = σ v then t else if t = 0 then 1 else 0

theorem new_link (σ : Fin N → Bool) (M : Finset (Sym2 (Fin N))) {u v : Fin N} (hne : u ≠ v)
    {t : Fin 3} (ht : t = 0 ∨ t = 1) :
    (switchedGraph σ (insert s(u,v) M)).Adj (u,t) (v,dest σ u v t) := by
  refine ⟨fun h => hne (congrArg Prod.fst h), Or.inr ⟨?_, Or.inr ⟨mem_insert_self ..,hne,?_⟩⟩⟩
  all_goals rcases ht with rfl | rfl <;> by_cases h : σ u = σ v <;> simp [dest,h]

omit [NeZero N] in
theorem same_port_shape {x y : HalfEdge N} (hxy : x.1 = y.1)
    (ht : x.2 ≠ 2 ∧ y.2 ≠ 2) (hne : x.2 ≠ y.2) :
    s(x,y) = s((x.1,0),(x.1,1)) := by
  obtain ⟨i,t⟩ := x
  obtain ⟨j,r⟩ := y
  dsimp only at hxy ht hne
  subst j
  have ht' : t = 0 ∨ t = 1 := by omega
  have hr' : r = 0 ∨ r = 1 := by omega
  rcases ht' with rfl | rfl <;> rcases hr' with rfl | rfl <;> simp_all

omit [NeZero N] in
theorem cross_shape (σ : Fin N → Bool) {u v : Fin N} {x y : HalfEdge N}
    (hp : s(x.1,y.1) = s(u,v)) (ht : x.2 ≠ 2 ∧ y.2 ≠ 2)
    (hs : (σ x.1 = σ y.1 ∧ x.2 = y.2) ∨ (σ x.1 ≠ σ y.1 ∧ x.2 ≠ y.2)) :
    s(x,y) = s((u,0),(v,dest σ u v 0)) ∨ s(x,y) = s((u,1),(v,dest σ u v 1)) := by
  obtain ⟨i,t⟩ := x
  obtain ⟨j,r⟩ := y
  dsimp only at hp ht hs
  rcases Sym2.eq_iff.mp hp with ⟨h1,h2⟩ | ⟨h1,h2⟩ <;> subst i <;> subst j
  all_goals
    have ht' : t = 0 ∨ t = 1 := by omega
    have hr' : r = 0 ∨ r = 1 := by omega
    rcases ht' with rfl | rfl <;> rcases hr' with rfl | rfl <;>
      by_cases h : σ u = σ v <;> simp_all [dest, eq_comm]

theorem insertion_switch (σ : Fin N → Bool) (M : Finset (Sym2 (Fin N))) {u v : Fin N}
    (hne : u ≠ v) : Switch (switchedGraph σ M) (switchedGraph σ (insert s(u,v) M))
      (u,0) (v,dest σ u v 0) (u,1) (v,dest σ u v 1) := by
  have shape : s((v,dest σ u v 0),(v,dest σ u v 1)) = s((v,0),(v,1)) := by
    by_cases h : σ u = σ v <;> simp [dest,h]
  refine ⟨new_link σ M hne (Or.inl rfl), new_link σ M hne (Or.inr rfl), ?_, ?_⟩
  · rintro x y ⟨hxy, arc | ⟨ht, ⟨he,hn,hfree⟩ | ⟨hm,hn,hs⟩⟩⟩
    · exact Or.inl ⟨hxy,Or.inl arc⟩
    · by_cases h : x.1 ∈ s(u,v)
      · have sh := same_port_shape he ht hn
        rcases Sym2.mem_iff.mp h with hu | hv
        · exact Or.inr (Or.inl (by simpa only [hu] using sh))
        · exact Or.inr (Or.inr (by rw [shape]; simpa only [hv] using sh))
      · left
        refine ⟨hxy, Or.inr ⟨ht,Or.inl ⟨he,hn,?_⟩⟩⟩
        intro e hmem
        rcases mem_insert.mp hmem with rfl | heM
        · exact h
        · exact hfree e heM
    · exact Or.inl ⟨hxy,Or.inr ⟨ht, Or.inr ⟨mem_insert_of_mem hm,hn,hs⟩⟩⟩
  · rintro x y ⟨hxy, arc | ⟨ht, ⟨he,hn,hfree⟩ | ⟨hm,hn,hs⟩⟩⟩
    · exact Or.inl ⟨hxy,Or.inl arc⟩
    · exact Or.inl ⟨hxy,Or.inr ⟨ht,Or.inl ⟨he,hn,fun e he => hfree e (mem_insert_of_mem he)⟩⟩⟩
    · rcases mem_insert.mp hm with he | he
      · exact Or.inr (cross_shape σ he ht hs)
      · exact Or.inl ⟨hxy,Or.inr ⟨ht,Or.inr ⟨he,hn,hs⟩⟩⟩

end Bermond.Greedy.CircuitBirth
