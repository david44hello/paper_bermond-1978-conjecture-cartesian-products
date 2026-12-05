# Bermond's (1978) Conjecture on Cartesian Products Holds at Large Rank: formalization in Lean 4

The paper's link (`v2.00`) is on the [front page of this repository](https://github.com/david44hello/paper_bermond-1978-conjecture-cartesian-products), and the formalization is registered on the Palomar Registry ([PALOMAR-2026-12-05-000024](https://palomar-registry.org/entry?id=PALOMAR-2026-12-05-000024&version=1)).

All 28 formal declarations in `Bermond.Paper.Statements` (covering the main conclusions of Theorems 1.1, 1.2, 1.4, and 6.3 and Corollary 1.3 together with formalized supporting results and running-text claims) are proved in Lean 4 with zero custom axioms and zero `sorry`s in `lean/`, depending strictly on Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`). Twenty-three of the twenty-eight formal declarations — including the formal declarations of Sections 2, 3, and 4, Lemmas 6.1, 6.2, and 6.4, the running-text claims, and a self-contained Lean proof of Talagrand's (1995) certifiable Lipschitz concentration inequality on finite product Bernoulli spaces — are proved unconditionally with zero external hypotheses. Five top-level declarations take explicit, named, source-faithful `Prop` hypotheses for cited refereed theorems from the literature (including the Section 6.3 Case K specialization of Keevash–Staden 2022):

- **Section 1 — Main Theorems and Reduction Claims (`thm_1_1_bermond_large_rank`, `thm_1_2_fixed_slack`, `cor_1_3_bipartite_large_rank`, `thm_1_4_fixed_odd_cycle`, `claim_1_open_frontier`, `claim_1_bipartite_order_bound`, `claim_1_regime_partition`, `claim_1_r2_cycle_split`, `claim_1_r_gt_s_swap`):** uniform asymptotic resolution of Bermond's (1978) conjecture for all ranks `s ≥ s₀` (`thm_1_1_bermond_large_rank`, given explicit hypotheses for Stong 1991, Kühn–Osthus–Treglown 2010 Theorem 16, and Keevash–Staden 2022 Case K with the Section 6.3 specialization); fixed-slack resolution `n ≥ (2 + η) s` (`thm_1_2_fixed_slack`, given Stong 1991); large-rank bipartite hosts (`cor_1_3_bipartite_large_rank`, given Stong 1991); every fixed odd cycle factor `C_m` down to `n = 2s + 1` (`thm_1_4_fixed_odd_cycle`, given Stong 1991); and five Section 1 structural reduction claims (unconditional; `claim_1_bipartite_order_bound` is formalized on bipartite Hamilton-decomposable hosts).
- **Section 2 — Base Wiring, Circuit Nullity, and Slab-Lift (`lem_2_1_base_wiring`, `lem_2_2_signed_circuit_nullity`, `thm_2_3_slab_lift`):** base two-cycle wiring witness for `C_m □ C_n` (odd `m ≥ 3`, `n ≥ 5`), exact `𝔽₂` signed circuit-nullity component-count identity `1 + nullity(A(M))`, and the decoupled three-matching slab-lift theorem for `n ≥ 2q + 5` (all unconditional).
- **Section 3 — Unified Full-Rank Signed-Tour Matchings (`thm_3_1_stage1_matching`, `lem_3_2_even_s_lock_seeds`, `lem_3_3_random_greedy`, `claim_3_alternating_inverse_jacobi`, `lem_3_4_part1_strict_chord_floor`, `lem_3_4_part2_common_interval_comparison`, `lem_3_4_part3_visibility_exclusion`):** paired even-`s` lock seeds, random greedy matching with scalar, rectangle, surviving four-site pair floor (allowing both orientations), and `O(√(q log q))` nullity control, alternating inverse Jacobi minor theorem, three-part localization and visibility exclusion, and the unified full-rank Stage-1 matching theorem (all unconditional).
- **Section 4 — Quasirandom Port-Split Max-Flow and Acyclic Absorption (`claim_4_even_s_contraction`, `lem_4_1_port_flow`, `lem_4_2_acyclic_absorber`):** even-`s` pre-lock contraction/uncontraction, quasirandom fair-coin port-split and exact `D*`-regular integral flow with distinct-witness absorbing triples, and the Rödl-nibble plus pure depth-`1` acyclic absorber theorem — with Talagrand's (1995) concentration inequality proved directly in Lean (all unconditional).
- **Section 6 — Near-Complete Regime and Prescribed Linear Forests (`claim_6_harvested_linear_forest`, `lem_6_1_reversible_pair_lift`, `lem_6_2_three_row_exchange`, `thm_6_3_prescribed_linear_forest`, `lem_6_4_regular_typical_orientation`):** harvested linear forest, reversible pair lift, three-row cyclic exchange and auxiliary-host implication for the canonical list partition, regular `(ε, t)`-typical orientation (all unconditional), and the prescribed linear forest rainbow Hamilton decomposition theorem (`thm_6_3_prescribed_linear_forest`, given Kühn–Osthus–Treglown 2010 Theorem 16 and Keevash–Staden 2022 Case K with the Section 6.3 specialization).
- **Section 7 — Discussion Counterexample (`claim_7_twin_clique_obstruction`):** existence of a connected simple `2s`-regular graph on `4s + 2` vertices admitting no Hamilton decomposition for all `s ≥ 2` (unconditional).

The [reading guide](WHAT_TO_READ.md) and [audit notes](AUDIT_NOTES.md) list each formal declaration, its exact scope relative to the paper, its proof modules, and how the library was checked.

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
