<!-- LIVE-LINKS-START -->
**Checked by two separate proof checkers: Lean 4 and nanoda 0.4.32. Statements compared with `lake comparator`. Registered on Palomar: https://palomar-registry.org/entry?id=PALOMAR-2026-12-05-000024&version=1**

23 of 28 checked statements are proved unconditionally (among them the statement on the remaining open-rank range), alongside a self-contained Lean proof of Talagrand's (1995) concentration inequality. Theorems 1.2 and 1.4 and Corollary 1.3 are proved from the theorem of Stong (1991). Theorem 6.3 is proved from Kühn–Osthus–Treglown (2010, Theorem 16) and from the construction of Keevash–Staden (2022) in Case K, in the form in which Section 6.3 uses it, and Theorem 1.1 from these two and the theorem of Stong, all passed as explicit theorem parameters (not formalized in Lean, and no custom axioms). **That Case K input (`KS2022Hypothesis`, used in Theorems 1.1 and 6.3) assumes steps of this paper's own proof argued in Section 6.3 and not verified in Lean:** the reserved eleven-edge segment, the bounds `0.13n` and `0.13h` on the forbidden sets, the probability above `1/3` for a spoke, the discrepancy bounds at each vertex, and the use of Lemma 8.3 of Keevash–Staden (2022) for arcs outside the original host and with path lengths `8|[a,b]|`. The expanded companion lies outside this formalization.

| Check | What it tells the reader | Result |
| --- | --- | --- |
| Lean 4 | The kernel accepted all 28 proofs with no custom axioms. | Passed |
| nanoda 0.4.32 | An independent kernel checked the exported proofs of all 28 declarations. | Passed |
| Comparator | The 15 selected registry statements and the 28-target companion suite match their separate Lean statements. | Passed |
| Palomar | Public registry entry for 15 selected statements (version 2 update prepared for `v4` scope wording). | https://palomar-registry.org/entry?id=PALOMAR-2026-12-05-000024&version=1 |

Blog & proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_bermond-1978-conjecture-cartesian-products/
<!-- LIVE-LINKS-END -->

Theorem numbers as in version 4 of the paper.

# Bermond's (1978) Conjecture on Cartesian Products Holds at Large Rank: formalization in Lean 4

Lean 4 source: https://github.com/david44hello/paper_bermond-1978-conjecture-cartesian-products/tree/v4/lean (checked with `lake comparator` using `nanoda 0.4.32`; Palomar entry `PALOMAR-2026-12-05-000024` at https://palomar-registry.org/entry?id=PALOMAR-2026-12-05-000024&version=1 ). The paper's link (`v4`) is on the [front page of this repository](https://github.com/david44hello/paper_bermond-1978-conjecture-cartesian-products).

## What is proved (28 declarations: 23 unconditional, 5 conditional)

- **Section 1 — Main Theorems and Reduction Claims (`thm_1_1_bermond_large_rank`, `thm_1_2_fixed_slack`, `cor_1_3_bipartite_large_rank`, `thm_1_4_fixed_odd_cycle`, `claim_1_open_frontier`, `claim_1_bipartite_order_bound`, `claim_1_regime_partition`, `claim_1_r2_cycle_split`, `claim_1_r_gt_s_swap`):** uniform asymptotic resolution of Bermond's (1978) conjecture for all ranks `s ≥ s₀` (`thm_1_1_bermond_large_rank`, conditional on `Stong1991Hypothesis`, `KOT2010Thm16Hypothesis`, and `KS2022Hypothesis`, which includes the unverified Section 6.3 steps listed above); fixed-slack resolution `n ≥ (2 + η) s` (`thm_1_2_fixed_slack`, given `Stong1991Hypothesis`); large-rank bipartite hosts (`cor_1_3_bipartite_large_rank`, given `Stong1991Hypothesis`); every fixed odd cycle factor `C_m` down to `n = 2s + 1` (`thm_1_4_fixed_odd_cycle`, given `Stong1991Hypothesis`); and five Section 1 structural reduction claims (unconditional; `claim_1_bipartite_order_bound` is formalized on bipartite Hamilton-decomposable hosts).
- **Section 2 — Base Wiring, Circuit Nullity, and Slab-Lift (`lem_2_1_base_wiring`, `lem_2_2_signed_circuit_nullity`, `thm_2_3_slab_lift`):** base two-cycle wiring witness for `C_m □ C_n` (odd `m ≥ 3`, `n ≥ 5`), exact `𝔽₂` signed circuit-nullity component-count identity `1 + nullity(A(M))`, and the decoupled three-matching slab-lift theorem for `n ≥ 2q + 5` (all unconditional).
- **Section 3 — Unified Full-Rank Signed-Tour Matchings (`thm_3_1_stage1_matching`, `lem_3_2_even_s_lock_seeds`, `lem_3_3_random_greedy`, `claim_3_alternating_inverse_jacobi`, `lem_3_4_part1_strict_chord_floor`, `lem_3_4_part2_common_interval_comparison`, `lem_3_4_part3_visibility_exclusion`):** paired even-`s` lock seeds, random greedy matching with scalar, rectangle, surviving four-site pair floor (allowing both orientations), and `O(√(q log q))` nullity control, alternating inverse Jacobi minor theorem, three-part localization and visibility exclusion, and the unified full-rank Stage-1 matching theorem (all unconditional).
- **Section 4 — Quasirandom Port-Split Max-Flow and Acyclic Absorption (`claim_4_even_s_contraction`, `lem_4_1_port_flow`, `lem_4_2_acyclic_absorber`):** even-`s` pre-lock contraction/uncontraction, quasirandom fair-coin port-split and exact `D*`-regular integral flow with distinct-witness absorbing triples, and the Rödl-nibble plus pure depth-`1` acyclic absorber theorem — with Talagrand's (1995) concentration inequality proved directly in Lean (all unconditional).
- **Section 6 — Near-Complete Regime and Prescribed Linear Forests (`claim_6_harvested_linear_forest`, `lem_6_1_reversible_pair_lift`, `lem_6_2_three_row_exchange`, `thm_6_3_prescribed_linear_forest`, `lem_6_4_regular_typical_orientation`):** harvested linear forest, reversible pair lift, three-row cyclic exchange and auxiliary-host implication for the canonical list partition, regular `(ε, t)`-typical orientation (all unconditional), and the prescribed linear forest rainbow Hamilton decomposition theorem (`thm_6_3_prescribed_linear_forest`, conditional on `KOT2010Thm16Hypothesis` and `KS2022Hypothesis`, which includes the unverified Section 6.3 steps listed above).
- **Section 7 — Discussion Counterexample (`claim_7_twin_clique_obstruction`):** existence of a connected simple `2s`-regular graph on `4s + 2` vertices admitting no Hamilton decomposition for all `s ≥ 2` (unconditional).

The [reading guide](WHAT_TO_READ.md) and [claim map](CLAIM_MAP.tsv) list each formal declaration, its exact scope relative to the paper, its proof modules, and how the library was checked.

## How to verify

Install Git, Python 3, ripgrep (`rg`), and [elan](https://github.com/leanprover/elan) (a full build and audit from empty local artifacts with Mathlib cached measured `3.65 GiB` peak process RSS). From the `lean/` directory, fetch prebuilt Mathlib artifacts once with `lake exe cache get` (if not already present) and run:

```sh
./scripts/check.sh
```

The command builds the project, runs the source-policy scan, and regenerates the axiom audit directly from Lean. Its last line is:

```text
PASS: project builds; source policy passes; all declarations proved from standard axioms alone.
```

Copyright (C) Dave Goel 2026--now. Licensed under the Apache License, Version 2.0 (see [../LICENSE](../LICENSE)).
