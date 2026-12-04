-- Copyright (C) Dave Goel 2026--now.
-- SPDX-License-Identifier: Apache-2.0
module

public import Bermond.Proofs.Sec2BaseFloor
public import Bermond.Proofs.Sec2BaseCaps
public import Bermond.Proofs.Sec2BaseInterior

@[expose] public section

namespace Bermond
namespace BaseWiring
open Dir

/-- Every vertex has the four directed neighbors prescribed by the two cyclic rank functions. -/
theorem certified_all (m n h x : ℤ) (hm : 3 ≤ m) (ho : m % 2 = 1) (hn : 5 ≤ n)
    (hl : 0 ≤ h) (hu : h < m) (xl : 0 ≤ x) (xu : x < n) : certified m n h x := by
  by_cases hb : h=0
  · subst h
    exact cert_floor m n x hm ho hn xl xu
  by_cases ht : m=3
  · subst m
    rcases (show h=1 ∨ h=2 by omega) with rfl | rfl
    · exact cert_oneThree n x hn xl xu
    · exact cert_topThree n x hn xl xu
  have hm5 : 5 ≤ m := by omega
  have cells : h=1 ∨ h=m-1 ∨ h=2 ∨ h=m-2 ∨ (3 ≤ h ∧ h ≤ m-3) := by omega
  rcases cells with rfl | rfl | rfl | rfl | ⟨h₁,h₂⟩
  · exact cert_one m n x hm5 ho hn xl xu
  · exact cert_top m n x hm5 ho hn xl xu
  · exact cert_two m n x hm5 ho hn xl xu
  · exact cert_penult m n x hm5 ho hn xl xu
  · exact cert_middle m n x hm5 ho h h₁ h₂ hn xl xu
/-- Natural-coordinate form used when assembling the two graphs. -/
theorem certified_product {m n : ℕ} (hm_odd : Odd m) (hm : 3 ≤ m) (hn : 5 ≤ n)
    (v : Fin m × Fin n) : certified m n v.1.val v.2.val := by
  obtain ⟨k, hk⟩ := hm_odd
  exact certified_all _ _ _ _ (by omega) (by omega) (by omega) (by omega)
    (by exact_mod_cast v.1.isLt) (by omega) (by exact_mod_cast v.2.isLt)

end BaseWiring
end Bermond
