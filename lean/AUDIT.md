# Bermond claim audit
Generated from Lean output.

PROVED: 28.

Every declaration in `Bermond.Statements` is audited via Lean's `#print axioms` and elaborated-signature inspection after Lake (`--no-build`) confirms that all compiled artifacts of `Bermond` are up to date. `PROVED` means the declaration depends strictly on Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero custom axioms and zero open proof holes. `OPEN` and `VIOLATION` fail the check.

| # | Lean name | Paper claim | Status | Cited axioms used |
|---|---|---|---|---|
| 1 | `thm_1_1_bermond_large_rank` | **Theorem 1.1 (`thm:A`):** Uniform asymptotic resolution of Bermond's (1978) conjecture. | PROVED | — |
| 2 | `thm_1_2_fixed_slack` | **Theorem 1.2 (`thm:B`):** Fixed-slack resolution directly from supplied decompositions. | PROVED | — |
| 3 | `cor_1_3_bipartite_large_rank` | **Corollary 1.3 (`cor:C`):** All simple bipartite graphs at large rank. | PROVED | — |
| 4 | `thm_1_4_fixed_odd_cycle` | **Theorem 1.4 (`thm:D`):** Every fixed odd cycle factor `C_m` down to `n = 2s + 1`. | PROVED | — |
| 5 | `claim_1_open_frontier` | **In-text claim (Section 1 / Section 7):** Characterization of the remaining open window for Bermond's conjecture with `1 ≤ r ≤ s` outside Stong's four conditions and outside `s ≥ s₀`. | PROVED | — |
| 6 | `claim_1_bipartite_order_bound` | **In-text claim (Section 1):** Every simple bipartite Hamilton-decomposable graph of rank `s` has order `n ≥ 4s`. | PROVED | — |
| 7 | `claim_1_regime_partition` | **In-text claim (Section 1.2):** Constant coupling `η₀ = 2ξ / (1 - ξ)` partitions `n ≥ 2s + 1` into `n ≥ (2 + η₀)s` and `1 ≤ n - 2s < ξ n`, and `ξ ≤ 1/25` implies `s > 0.48 n` in the near-complete regime. | PROVED | — |
| 8 | `claim_1_r2_cycle_split` | **In-text claim (Section 1.2):** For `r = 2`, `s ≥ 2`, and `n ≥ 2s + 1`, splitting `G = G₁ ⊕ G₂` and `H = H⁽¹⁾ ⊕ H⁽²⁾` into `q₁ = ⌊s/2⌋` and `q₂ = ⌈s/2⌉` cycles yields `n / q_j > 3 = 2 + 1` and decomposes `G □ H` into two cycle-factor products on the same vertex set. | PROVED | — |
| 9 | `claim_1_r_gt_s_swap` | **In-text claim (Section 1.2):** Swapping factors `G □ H ≃g H □ G` preserves Hamilton-decomposability. | PROVED | — |
| 10 | `lem_2_1_base_wiring` | **Lemma 2.1 (`lem:base-wiring`):** Base two-cycle wiring of `C_m □ C_n` for every odd `m ≥ 3` and every `n ≥ 5`. | PROVED | — |
| 11 | `lem_2_2_signed_circuit_nullity` | **Lemma 2.2 (`lem:nullity`):** Signed circuit-nullity identity — switching a matching `M` of port edges on an oriented Hamilton cycle produces a `2`-regular graph with precisely `1 + nullity_{F₂}(A(M))` connected components (including `M = ∅`). | PROVED | — |
| 12 | `thm_2_3_slab_lift` | **Theorem 2.3 (`thm:Kpp`):** Decoupled three-matching slab-lift theorem. | PROVED | — |
| 13 | `thm_3_1_stage1_matching` | **Theorem 3.1 (`thm:stage1`):** Unified full-rank signed-tour matching theorem (with `O(ε n)` and `O(ε n²)` constants strictly independent of `ε`). | PROVED | — |
| 14 | `lem_3_2_even_s_lock_seeds` | **Lemma 3.2 (`lem:seeds`):** Paired even-`s` lock seeds (`L₀ = 90040`, three `30000`-edge windows separated by `10`-edge buffers). | PROVED | — |
| 15 | `lem_3_3_random_greedy` | **Lemma 3.3 (`lem:greedy`):** Full random greedy matching with simultaneous scalar, rectangle, `4`-site quadruple, and `O(√(q log q))` nullity control with probability at least `1/2 - O(n⁻⁴)`. | PROVED | — |
| 16 | `claim_3_alternating_inverse_jacobi` | **In-text claim (Section 3.4):** Alternating inverse `J_U = A_U⁻¹ + a aᵀ` of an even-order invertible symmetric binary matrix `A_U` is alternating and nonsingular, and `(J_U)_{ij} = 1` implies the complementary minor `U \ {i, j}` is nonsingular. | PROVED | — |
| 17 | `lem_3_4_part1_strict_chord_floor` | **Lemma 3.4(1) (`lem:localization` part 1):** Automatic strict-chord floor — every surviving all-free `4`-site test `{u⁻, u, u⁺, v}` on `C_init` yields a strict (non-perimeter) chord `{u, v}` on the switched free circle `C_U`. | PROVED | — |
| 18 | `lem_3_4_part2_common_interval_comparison` | **Lemma 3.4(2) (`lem:localization` part 2):** Direct common-interval circuit comparison — for invertible matchings `U` and `V` differing in at most `4` deletions and insertions in total, there exist at most `16` interval boundaries and `16` excluded sites on `C_U` together with a deterministic Boolean rule such that for every disjoint pair `(p, y)` off the excluded sites whose addition to `V` fails to produce a single circuit (`det A(V ∪ {p', y'}) = 0`), the crossing bit `pairInterlace p y` on `C_U` is determined solely by `samePortSign` bits and the interval labels of the four endpoints. | PROVED | — |
| 19 | `lem_3_4_part3_visibility_exclusion` | **Lemma 3.4(3) (`lem:localization` part 3):** Crossing-independent single-obstacle visibility exclusion (`\|I\| < q / 10` for sufficiently small `ε`, with `C_U : Fin N ↪ Fin n` indexing the free set `F(U) ⊆ Fin n`). | PROVED | — |
| 20 | `claim_4_even_s_contraction` | **In-text claim (Section 4.1):** Uncontracting a full size-`(s - 1)` acyclic rainbow matching `M'_A` in the even-`s` pre-lock/contraction scheme yields an even-path forest `M_A ∪ M_od` whose two `H₂`-edges cyclically alternate with `(f₁, f₂)`. | PROVED | — |
| 21 | `lem_4_1_port_flow` | **Lemma 4.1 (`lem:port-flow`):** Quasirandom fair-coin port-split and exact `D*`-regular integral flow with distinct-witness absorbing triples (including support for `O(1)` forbidden edges such as the even-`s` short-arc exclusion). | PROVED | — |
| 22 | `lem_4_2_acyclic_absorber` | **Lemma 4.2 (`lem:absorber`):** Acyclic rainbow matching via Rödl nibble and pure depth-`1` acyclic absorption. | PROVED | — |
| 23 | `claim_6_harvested_linear_forest` | **In-text claim (Section 6.1):** If `F_t` is a valid pure-row permutation on entering light set `S_t` of size `s`, then the harvested directed set `D_t` is acyclic with no antiparallel pair, so its underlying undirected graph is a simple `s`-edge linear forest. | PROVED | — |
| 24 | `lem_6_1_reversible_pair_lift` | **Lemma 6.1 (`lem:rev-lift`):** Reversible pair lift from `C_{m₀} □ H` to `C_{m₀ + 2b} □ H` for all `b ≥ 0`. | PROVED | — |
| 25 | `lem_6_2_three_row_exchange` | **Lemma 6.2 (`lem:three-row`):** Three-row cyclic exchange and auxiliary host `H'` for every deficit `1 ≤ d < n / 25`. | PROVED | — |
| 26 | `thm_6_3_prescribed_linear_forest` | **Theorem 6.3 (`thm:PFL`):** Prescribed linear forest rainbow Hamilton decomposition for sufficiently large almost-complete `2s`-regular graphs. | PROVED | — |
| 27 | `lem_6_4_regular_typical_orientation` | **Lemma 6.4 (`lem:orientation`):** Regular typical orientation of every sufficiently large almost-complete `2h`-regular graph. | PROVED | — |
| 28 | `claim_7_twin_clique_obstruction` | **In-text claim (Section 7, Open Problem 4):** For every `s ≥ 2`, there exists a connected simple `2s`-regular graph on `4s + 2` vertices that admits no Hamilton decomposition (the twin-clique `2`-edge-cut construction). | PROVED | — |

Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
