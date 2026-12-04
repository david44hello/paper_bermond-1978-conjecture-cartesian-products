-- Copyright (C) Dave Goel 2026--now.
-- SPDX-License-Identifier: Apache-2.0
module

public import Bermond.Proofs.Sec2BaseLayout

@[expose] public section

namespace Bermond
namespace BaseWiring
open Dir

set_option maxHeartbeats 4000000

theorem cert_floor (m n x : ℤ) (hm : 3 ≤ m) (ho : m % 2 = 1) (hn : 5 ≤ n) (xl : 0 ≤ x) (xu : x < n) :
    certified m n 0 x := by
  have cells : x=0 ∨ x=1 ∨ x=2 ∨ x=3 ∨ (n=5 ∧ x=4) ∨
      (6 ≤ n ∧ x=4) ∨ (6 ≤ n ∧ x=n-1) ∨ (5 ≤ x ∧ x<n-1) := by omega
  rcases cells with rfl | rfl | rfl | rfl | ⟨rfl,rfl⟩ | ⟨hn6,rfl⟩ | ⟨hn6,rfl⟩ | ⟨hx₁,hx₂⟩
  · by_cases parity_n : n % 2 = 0
    · check_layout down up left right
    · check_layout down up left right
  · by_cases parity_n : n % 2 = 0
    · check_layout right up left down
    · check_layout right up left down
  · by_cases parity_n : n % 2 = 0
    · check_layout right left down up
    · check_layout right left down up
  · by_cases parity_n : n % 2 = 0
    · check_layout down left up right
    · check_layout up left down right
  · check_layout up down left right
  · by_cases parity_n : n % 2 = 0
    · check_layout down up left right
    · check_layout up down left right
  · by_cases parity_n : n % 2 = 0
    · check_layout up down left right
    · check_layout up down left right
  · by_cases parity_n : n % 2 = 0
    · by_cases parity_x : x % 2 = 0
      · check_layout down up left right
      · check_layout up down left right
    · by_cases parity_x : x % 2 = 0
      · check_layout up down left right
      · check_layout down up left right


end BaseWiring
end Bermond
