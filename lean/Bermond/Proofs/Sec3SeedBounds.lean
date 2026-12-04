-- Copyright (C) Dave Goel 2026--now.
-- SPDX-License-Identifier: Apache-2.0
module

public import Bermond.Proofs.Sec3SeedSeparation

@[expose] public section

namespace Bermond.SeedBounds

variable {N : ℕ} [NeZero N]

private def neighbors3 (v : Fin N) : Finset (Fin N) := {v-1,v,v+1}

private theorem tripleCard (v : Fin N) : (neighbors3 v).card ≤ 3 := by
  unfold neighbors3
  grw [Finset.card_insert_le,Finset.card_insert_le]
  simp

omit [NeZero N] in
private theorem incident_count (P : Finset (Sym2 (Fin N))) (Y : Finset (Fin N))
    (hdeg : ∀ v : Fin N, (P.filter fun e => v ∈ e).card ≤ 2) :
    (Y.biUnion fun v => P.filter fun e => v ∈ e).card ≤ Y.card * 2 := by
  calc
    _ ≤ ∑ v ∈ Y, (P.filter fun e => v ∈ e).card := Finset.card_biUnion_le
    _ ≤ ∑ _v ∈ Y, 2 := Finset.sum_le_sum fun v _ => hdeg v
    _ = _ := by simp

private abbrev Key := Fin 16 × Fin 16 × Fin 8
private noncomputable def key (hN : 4 ≤ N) (profile : Sym2 (Fin N) → Fin 8)
    (e : Sym2 (Fin N)) : Key :=
  (bin hN (low e),bin hN (high e),profile e)

private theorem flanks {e : Sym2 (Fin N)} (he : ¬ e.IsDiag)
    (hstr : ¬ IsPerimeterEdge id e) (h0 : low e ≠ 0) :
    let a := low e
    let b := high e
    0 < a.val ∧ a.val + 1 < b.val ∧
    (a-1).val = a.val-1 ∧ (a+1).val = a.val+1 := by
  dsimp only
  have hl := Fin.lt_def.mp (low_lt_high e he)
  have hpos : 0 < (low e).val := by
    by_contra! h
    exact h0 (Fin.ext (by simpa using h))
  have hup : (low e).val + 1 < N := by have := (high e).isLt; omega
  have hstep : (low e + 1).val = (low e).val + 1 := by
    simp [Fin.val_add,Nat.add_mod_mod,Nat.mod_eq_of_lt hup]
  refine ⟨hpos,?_,Fin.val_sub_one_of_ne_zero h0,hstep⟩
  by_contra! hbad
  have eq : low e + 1 = high e := Fin.ext (by omega)
  exact hstr ⟨low e, by simpa only [id_eq,eq] using (ends e).symm⟩

/-- Once a bad chord in a fixed class is chosen, every bad chord of that class
touches one of the three sites centered at its lower endpoint. -/
private theorem touches {e f : Sym2 (Fin N)} (he : ¬e.IsDiag)
    (hstr : ¬ IsPerimeterEdge id e) (h0 : low e ≠ 0)
    (side : ∀ z ∈ neighbors3 (low e), z ∉ e → z ∉ f → (Inside e z ↔ Inside f z)) :
    ∃ z ∈ neighbors3 (low e), z ∈ f := by
  classical
  by_contra! avoid
  obtain ⟨hp,hgap,hminus,hplus⟩ := flanks he hstr h0
  let a := low e
  let l := a-1
  let r := a+1
  have hll : l ∈ neighbors3 (low e) := by simp [neighbors3,l,a]
  have hrr : r ∈ neighbors3 (low e) := by simp [neighbors3,r,a]
  have haa : a ∈ neighbors3 (low e) := by simp [neighbors3,a]
  have hle : l ∉ e := by
    rw [← ends e,Sym2.mem_iff]
    change ¬ (low e - 1 = _ ∨ low e - 1 = _)
    simp only [Fin.ext_iff]
    omega
  have hre : r ∉ e := by
    rw [← ends e,Sym2.mem_iff]
    change ¬ (low e + 1 = _ ∨ low e + 1 = _)
    simp only [Fin.ext_iff]
    omega
  have lf := side l hll hle (avoid _ hll)
  have rf := side r hrr hre (avoid _ hrr)
  have af := avoid _ haa
  have lower := avoid _ hll
  have upper := avoid _ hrr
  rw [← ends f,Sym2.mem_iff] at af lower upper
  simp only [Inside,Fin.lt_def] at lf rf
  simp only [Fin.ext_iff] at af lower upper
  dsimp only [a,l,r] at *
  omega

/-- Uniform packing bound for bad chords. The three-bit profile allows two
previously locked chords as well as the diagonal sign of the candidate. -/
theorem badChord_bound (hN : 4 ≤ N) (A : SimpleGraph (Fin N)) (X : Finset (Fin N))
    (hX : X.card ≤ 4) (P : Finset (Sym2 (Fin N))) (profile : Sym2 (Fin N) → Fin 8)
    (hstrict : ∀ e ∈ P, ¬ e.IsDiag ∧ ¬ IsPerimeterEdge id e)
    (hdeg : ∀ v : Fin N, (P.filter fun e => v ∈ e).card ≤ 2)
    (hdense : ∀ z ∉ X, 2 * width N + X.card + 4 < (A.neighborSet z).ncard)
    (hequal : ∀ e ∈ P, ∀ f ∈ P, profile e = profile f →
      ∀ z ∉ X, ∀ w ∉ X, A.Adj z w → z ∉ e → w ∉ e → z ∉ f → w ∉ f →
      (pairInterlace e s(z,w) ↔ pairInterlace f s(z,w))) :
    P.card ≤ 13000 := by
  classical
  let Y := insert 0 (X.biUnion neighbors3)
  have hy : Y.card ≤ 13 := by
    have h₁ := Finset.card_insert_le (0 : Fin N) (X.biUnion neighbors3)
    have h₂ := Finset.card_biUnion_le (s := X) (t := neighbors3)
    have h₃ : (∑ v ∈ X, (neighbors3 v).card) ≤ ∑ _v ∈ X, 3 :=
      Finset.sum_le_sum fun v _ => tripleCard v
    simp only [Finset.sum_const,smul_eq_mul] at h₃
    dsimp only [Y]; omega
  let exc := P.filter fun e => low e ∈ Y
  have hexc : exc.card ≤ 26 := by
    have sub : exc ⊆ Y.biUnion fun v => P.filter fun e => v ∈ e := by
      intro e he
      obtain ⟨hem,hy⟩ := Finset.mem_filter.mp he
      exact Finset.mem_biUnion.mpr ⟨low e,hy,Finset.mem_filter.mpr ⟨hem,by
        have := Sym2.mem_mk_left (low e) (high e)
        rwa [ends] at this⟩⟩
    have := (Finset.card_le_card sub).trans (incident_count P Y hdeg)
    omega
  let rest := P \ exc
  let classify := key hN profile
  let fiber (k : Key) := rest.filter fun e => classify e = k
  have each (k : Key) : (fiber k).card ≤ 6 := by
    by_cases hempty : (fiber k).Nonempty
    · obtain ⟨e,he⟩ := hempty
      have er := (Finset.mem_filter.mp he).1
      have ep := (Finset.mem_sdiff.mp er).1
      have eout : low e ∉ Y := fun h => (Finset.mem_sdiff.mp er).2 (Finset.mem_filter.mpr ⟨ep,h⟩)
      have e0 : low e ≠ 0 := fun h => eout (by simp [Y,h])
      have away {z} (hz : z ∈ neighbors3 (low e)) : z ∉ X := by
        intro h
        apply eout
        apply Finset.mem_insert_of_mem
        apply Finset.mem_biUnion.mpr
        refine ⟨z,h,?_⟩
        simp only [neighbors3,Finset.mem_insert,Finset.mem_singleton] at hz ⊢
        rcases hz with rfl | rfl | rfl <;> simp
      have sub : fiber k ⊆ (neighbors3 (low e)).biUnion fun v => P.filter fun f => v ∈ f := by
        intro f hh
        have fp := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hh).1).1
        have hkey := (Finset.mem_filter.mp he).2.trans (Finset.mem_filter.mp hh).2.symm
        change (bin hN (low e),bin hN (high e),profile e) =
          (bin hN (low f),bin hN (high f),profile f) at hkey
        obtain ⟨hl,hhi,hpr⟩ := Prod.mk.inj hkey |>.imp_right Prod.mk.inj
        obtain ⟨z,hz,hm⟩ := touches (hstrict _ ep).1 (hstrict _ ep).2 e0
          (fun z hz hze hzf => side_congruence hN A X (hstrict _ ep).1 (hstrict _ fp).1
            hl hhi hdense (hequal e ep f fp hpr) z (away hz) hze hzf)
        exact Finset.mem_biUnion.mpr ⟨z,hz,Finset.mem_filter.mpr ⟨fp,hm⟩⟩
      have hbound := (Finset.card_le_card sub).trans (incident_count P (neighbors3 (low e)) hdeg)
      have := tripleCard (low e)
      omega
    · simp [Finset.not_nonempty_iff_eq_empty.mp hempty]
  have hr : rest.card ≤ 12288 := by
    have keyCount : Fintype.card Key = 2048 := by simp [Key]
    calc _ = ∑ k : Key, (fiber k).card :=
      Finset.card_eq_sum_card_fiberwise (f := classify) (fun _ _ => Finset.mem_univ _)
         _ ≤ ∑ _k : Key, 6 := Finset.sum_le_sum fun k _ => each k
         _ = _ := by simp [keyCount]
  have decomp := Finset.card_sdiff_add_card_eq_card (Finset.filter_subset (fun e => low e ∈ Y) P)
  change rest.card + exc.card = P.card at decomp
  omega

end Bermond.SeedBounds
