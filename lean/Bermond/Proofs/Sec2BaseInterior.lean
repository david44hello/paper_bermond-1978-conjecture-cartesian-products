-- Copyright (C) Dave Goel 2026--now.
-- SPDX-License-Identifier: Apache-2.0
module

public import Bermond.Proofs.Sec2BaseLayout

@[expose] public section

namespace Bermond
namespace BaseWiring
open Dir

set_option maxHeartbeats 4000000

theorem cert_two (m n x : ℤ) (hm : 5 ≤ m) (ho : m % 2 = 1) (hn : 5 ≤ n) (xl : 0 ≤ x) (xu : x < n) :
    certified m n 2 x := by
  have cells : x=0 ∨ x=1 ∨ x=2 ∨ x=3 ∨ (n=5 ∧ x=4) ∨
      (6 ≤ n ∧ x=4) ∨ (6 ≤ n ∧ x=n-1) ∨ (5 ≤ x ∧ x<n-1) := by omega
  rcases cells with rfl | rfl | rfl | rfl | ⟨rfl,rfl⟩ | ⟨hn6,rfl⟩ | ⟨hn6,rfl⟩ | ⟨hx₁,hx₂⟩
  · by_cases parity_n : n % 2 = 0
    · check_layout left up down right
    · check_layout up left down right
  · by_cases parity_n : n % 2 = 0
    · check_layout down up left right
    · check_layout down up left right
  · by_cases parity_n : n % 2 = 0
    · check_layout down right left up
    · check_layout right down left up
  · by_cases parity_n : n % 2 = 0
    · check_layout left right up down
    · check_layout right left down up
  · check_layout right left up down
  · by_cases parity_n : n % 2 = 0
    · check_layout left right down up
    · check_layout right left up down
  · by_cases parity_n : n % 2 = 0
    · check_layout left right up down
    · check_layout right left up down
  · by_cases parity_n : n % 2 = 0
    · by_cases parity_x : x % 2 = 0
      · check_layout left right down up
      · check_layout left right up down
    · by_cases parity_x : x % 2 = 0
      · check_layout right left up down
      · check_layout right left down up

theorem cert_penult (m n x : ℤ) (hm : 5 ≤ m) (ho : m % 2 = 1) (hn : 5 ≤ n) (xl : 0 ≤ x) (xu : x < n) :
    certified m n (m-2) x := by
  have cells : x=0 ∨ x=1 ∨ x=2 ∨ x=3 ∨ (n=5 ∧ x=4) ∨
      (6 ≤ n ∧ x=4) ∨ (6 ≤ n ∧ x=n-1) ∨ (5 ≤ x ∧ x<n-1) := by omega
  rcases cells with rfl | rfl | rfl | rfl | ⟨rfl,rfl⟩ | ⟨hn6,rfl⟩ | ⟨hn6,rfl⟩ | ⟨hx₁,hx₂⟩
  · by_cases parity_n : n % 2 = 0
    · check_layout down left right up
    · check_layout left down right up
  · by_cases parity_n : n % 2 = 0
    · check_layout down up right left
    · check_layout down up right left
  · by_cases parity_n : n % 2 = 0
    · check_layout right up down left
    · check_layout up right down left
  · by_cases parity_n : n % 2 = 0
    · check_layout right left up down
    · check_layout left right down up
  · check_layout left right up down
  · by_cases parity_n : n % 2 = 0
    · check_layout right left down up
    · check_layout left right up down
  · by_cases parity_n : n % 2 = 0
    · check_layout right left up down
    · check_layout left right up down
  · by_cases parity_n : n % 2 = 0
    · by_cases parity_x : x % 2 = 0
      · check_layout right left down up
      · check_layout right left up down
    · by_cases parity_x : x % 2 = 0
      · check_layout left right up down
      · check_layout left right down up

theorem cert_middle (m n x : ℤ) (_hm : 5 ≤ m) (ho : m % 2 = 1) (h : ℤ) (hl : 3 ≤ h) (hu : h ≤ m-3) (hn : 5 ≤ n) (xl : 0 ≤ x) (xu : x < n) :
    certified m n h x := by
  have cells : x=0 ∨ x=1 ∨ x=2 ∨ x=3 ∨ (n=5 ∧ x=4) ∨
      (6 ≤ n ∧ x=4) ∨ (6 ≤ n ∧ x=n-1) ∨ (5 ≤ x ∧ x<n-1) := by omega
  rcases cells with rfl | rfl | rfl | rfl | ⟨rfl,rfl⟩ | ⟨hn6,rfl⟩ | ⟨hn6,rfl⟩ | ⟨hx₁,hx₂⟩
  · by_cases parity_n : n % 2 = 0
    · by_cases parity_h : h % 2 = 0
      · check_layout left up down right
      · check_layout down left right up
    · by_cases parity_h : h % 2 = 0
      · check_layout up left down right
      · check_layout left down right up
  · by_cases parity_n : n % 2 = 0
    · by_cases parity_h : h % 2 = 0
      · check_layout down up left right
      · check_layout down up right left
    · by_cases parity_h : h % 2 = 0
      · check_layout down up left right
      · check_layout down up right left
  · by_cases parity_n : n % 2 = 0
    · by_cases parity_h : h % 2 = 0
      · check_layout down right left up
      · check_layout right up down left
    · by_cases parity_h : h % 2 = 0
      · check_layout right down left up
      · check_layout up right down left
  · by_cases parity_n : n % 2 = 0
    · by_cases parity_h : h % 2 = 0
      · check_layout left right up down
      · check_layout right left up down
    · by_cases parity_h : h % 2 = 0
      · check_layout right left down up
      · check_layout left right down up
  · by_cases parity_h : h % 2 = 0
    · check_layout right left up down
    · check_layout left right up down
  · by_cases parity_n : n % 2 = 0
    · by_cases parity_h : h % 2 = 0
      · check_layout left right down up
      · check_layout right left down up
    · by_cases parity_h : h % 2 = 0
      · check_layout right left up down
      · check_layout left right up down
  · by_cases parity_n : n % 2 = 0
    · by_cases parity_h : h % 2 = 0
      · check_layout left right up down
      · check_layout right left up down
    · by_cases parity_h : h % 2 = 0
      · check_layout right left up down
      · check_layout left right up down
  · by_cases parity_n : n % 2 = 0
    · by_cases parity_x : x % 2 = 0
      · by_cases parity_h : h % 2 = 0
        · check_layout left right down up
        · check_layout right left down up
      · by_cases parity_h : h % 2 = 0
        · check_layout left right up down
        · check_layout right left up down
    · by_cases parity_x : x % 2 = 0
      · by_cases parity_h : h % 2 = 0
        · check_layout right left up down
        · check_layout left right up down
      · by_cases parity_h : h % 2 = 0
        · check_layout right left down up
        · check_layout left right down up


end BaseWiring
end Bermond
