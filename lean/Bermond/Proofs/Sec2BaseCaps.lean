-- Copyright (C) Dave Goel 2026--now.
-- SPDX-License-Identifier: Apache-2.0
module

public import Bermond.Proofs.Sec2BaseLayout

@[expose] public section

namespace Bermond
namespace BaseWiring
open Dir

set_option maxHeartbeats 4000000

theorem cert_oneThree (n x : ℤ) (hn : 5 ≤ n) (xl : 0 ≤ x) (xu : x < n) :
    certified 3 n 1 x := by
  have cells : x=0 ∨ x=1 ∨ x=2 ∨ x=3 ∨ (n=5 ∧ x=4) ∨
      (6 ≤ n ∧ x=4) ∨ (6 ≤ n ∧ x=n-1) ∨ (5 ≤ x ∧ x<n-1) := by omega
  rcases cells with rfl | rfl | rfl | rfl | ⟨rfl,rfl⟩ | ⟨hn6,rfl⟩ | ⟨hn6,rfl⟩ | ⟨hx₁,hx₂⟩
  · by_cases parity_n : n % 2 = 0
    · check_layout down left right up
    · check_layout down left right up
  · by_cases parity_n : n % 2 = 0
    · check_layout down up right left
    · check_layout down up right left
  · by_cases parity_n : n % 2 = 0
    · check_layout right up down left
    · check_layout up right down left
  · by_cases parity_n : n % 2 = 0
    · check_layout right left up down
    · check_layout left down right up
  · check_layout right down up left
  · by_cases parity_n : n % 2 = 0
    · check_layout down left right up
    · check_layout right down up left
  · by_cases parity_n : n % 2 = 0
    · check_layout right down up left
    · check_layout right down up left
  · by_cases parity_n : n % 2 = 0
    · by_cases parity_x : x % 2 = 0
      · check_layout down left right up
      · check_layout right down up left
    · by_cases parity_x : x % 2 = 0
      · check_layout right down up left
      · check_layout down left right up

theorem cert_one (m n x : ℤ) (hm : 5 ≤ m) (ho : m % 2 = 1) (hn : 5 ≤ n) (xl : 0 ≤ x) (xu : x < n) :
    certified m n 1 x := by
  have cells : x=0 ∨ x=1 ∨ x=2 ∨ x=3 ∨ (n=5 ∧ x=4) ∨
      (6 ≤ n ∧ x=4) ∨ (6 ≤ n ∧ x=n-1) ∨ (5 ≤ x ∧ x<n-1) := by omega
  rcases cells with rfl | rfl | rfl | rfl | ⟨rfl,rfl⟩ | ⟨hn6,rfl⟩ | ⟨hn6,rfl⟩ | ⟨hx₁,hx₂⟩
  · by_cases parity_n : n % 2 = 0
    · check_layout down left right up
    · check_layout down left right up
  · by_cases parity_n : n % 2 = 0
    · check_layout down up right left
    · check_layout down up right left
  · by_cases parity_n : n % 2 = 0
    · check_layout right up down left
    · check_layout up right down left
  · by_cases parity_n : n % 2 = 0
    · check_layout right left up down
    · check_layout left down right up
  · check_layout right down up left
  · by_cases parity_n : n % 2 = 0
    · check_layout down left right up
    · check_layout right down up left
  · by_cases parity_n : n % 2 = 0
    · check_layout right down up left
    · check_layout right down up left
  · by_cases parity_n : n % 2 = 0
    · by_cases parity_x : x % 2 = 0
      · check_layout down left right up
      · check_layout right down up left
    · by_cases parity_x : x % 2 = 0
      · check_layout right down up left
      · check_layout down left right up

theorem cert_topThree (n x : ℤ) (hn : 5 ≤ n) (xl : 0 ≤ x) (xu : x < n) :
    certified 3 n 2 x := by
  have cells : x=0 ∨ x=1 ∨ x=2 ∨ x=3 ∨ (n=5 ∧ x=4) ∨
      (6 ≤ n ∧ x=4) ∨ (6 ≤ n ∧ x=n-1) ∨ (5 ≤ x ∧ x<n-1) := by omega
  rcases cells with rfl | rfl | rfl | rfl | ⟨rfl,rfl⟩ | ⟨hn6,rfl⟩ | ⟨hn6,rfl⟩ | ⟨hx₁,hx₂⟩
  · by_cases parity_n : n % 2 = 0
    · check_layout right up down left
    · check_layout right up down left
  · by_cases parity_n : n % 2 = 0
    · check_layout down left up right
    · check_layout down left up right
  · by_cases parity_n : n % 2 = 0
    · check_layout down right left up
    · check_layout right down left up
  · by_cases parity_n : n % 2 = 0
    · check_layout left up right down
    · check_layout right left down up
  · check_layout up left right down
  · by_cases parity_n : n % 2 = 0
    · check_layout right up down left
    · check_layout up left right down
  · by_cases parity_n : n % 2 = 0
    · check_layout up left right down
    · check_layout up left right down
  · by_cases parity_n : n % 2 = 0
    · by_cases parity_x : x % 2 = 0
      · check_layout right up down left
      · check_layout up left right down
    · by_cases parity_x : x % 2 = 0
      · check_layout up left right down
      · check_layout right up down left

theorem cert_top (m n x : ℤ) (hm : 5 ≤ m) (ho : m % 2 = 1) (hn : 5 ≤ n) (xl : 0 ≤ x) (xu : x < n) :
    certified m n (m-1) x := by
  have cells : x=0 ∨ x=1 ∨ x=2 ∨ x=3 ∨ (n=5 ∧ x=4) ∨
      (6 ≤ n ∧ x=4) ∨ (6 ≤ n ∧ x=n-1) ∨ (5 ≤ x ∧ x<n-1) := by omega
  rcases cells with rfl | rfl | rfl | rfl | ⟨rfl,rfl⟩ | ⟨hn6,rfl⟩ | ⟨hn6,rfl⟩ | ⟨hx₁,hx₂⟩
  · by_cases parity_n : n % 2 = 0
    · check_layout right up down left
    · check_layout right up down left
  · by_cases parity_n : n % 2 = 0
    · check_layout down left up right
    · check_layout down left up right
  · by_cases parity_n : n % 2 = 0
    · check_layout down right left up
    · check_layout right down left up
  · by_cases parity_n : n % 2 = 0
    · check_layout left up right down
    · check_layout right left down up
  · check_layout up left right down
  · by_cases parity_n : n % 2 = 0
    · check_layout right up down left
    · check_layout up left right down
  · by_cases parity_n : n % 2 = 0
    · check_layout up left right down
    · check_layout up left right down
  · by_cases parity_n : n % 2 = 0
    · by_cases parity_x : x % 2 = 0
      · check_layout right up down left
      · check_layout up left right down
    · by_cases parity_x : x % 2 = 0
      · check_layout up left right down
      · check_layout right up down left


end BaseWiring
end Bermond
