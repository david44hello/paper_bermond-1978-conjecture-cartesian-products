# Bermond's (1978) Conjecture on Cartesian Products Holds at Large Rank (Lean 4 Formalization)

Author: Dave Goel

This branch (`palomar/v4.01`) is the pure Apache-2.0 Lean 4 formalization and comparator snapshot for Palomar Registry submission (the full repository including the paper PDFs and LaTeX sources lives on `main` and at the links below; zero Lean source files changed relative to `v2.02`).

## Lean 4 Verification (v4)

Lean 4 source: https://github.com/david44hello/paper_bermond-1978-conjecture-cartesian-products/tree/v4/lean (checked with `lake comparator` using `nanoda 0.4.32`; Palomar entry `PALOMAR-2026-12-05-000024` at https://palomar-registry.org/entry?id=PALOMAR-2026-12-05-000024&version=1 registers 15 selected statements: Theorems 1.1, 1.2, 1.4, and 6.3, Corollary 1.3, Lemmas 6.1, 6.2, and 6.4, and seven structural claims in Sections 1, 6, and 7). 23 of 28 checked statements are proved unconditionally from Lean's standard axioms (no custom axioms), among them the statement on the remaining open-rank range, alongside a self-contained Lean proof of Talagrand's (1995) concentration inequality. Theorems 1.2 and 1.4 and Corollary 1.3 are proved from the theorem of Stong (1991). Theorem 6.3 is proved from Kühn–Osthus–Treglown (2010, Theorem 16) and from the construction of Keevash–Staden (2022) in Case K, in the form in which Section 6.3 uses it, and Theorem 1.1 from these two and the theorem of Stong, all passed as explicit theorem inputs (not formalized in Lean, and not custom Lean axioms). **That Case K input (`KS2022Hypothesis`, used in Theorems 1.1 and 6.3) assumes steps of this paper's own proof argued in Section 6.3 and not verified in Lean:** the reserved eleven-edge segment, the bounds `0.13n` and `0.13h` on the forbidden sets, the probability above `1/3` for a spoke, the discrepancy bounds at each vertex, and the use of Lemma 8.3 of Keevash–Staden (2022) for arcs outside the original host and with path lengths `8|[a,b]|`. The expanded companion lies outside this formalization.

## Papers (Focused v4, Expanded v2.00)

- **Focused paper (v4, 35 pp.):** *Bermond's (1978) conjecture on Cartesian products holds at large rank*
  - Hexagon: https://hexagonmath.org/2612.00350
  - Zenodo (v4): https://doi.org/10.5281/zenodo.25521350
  - Zenodo (all versions): https://doi.org/10.5281/zenodo.24781765
- **Expanded companion (v2.00, 41 pp., outside this formalization):** *Expanded Version of "Bermond's (1978) conjecture on Cartesian products holds at large rank"*
  - Hexagon: https://hexagonmath.org/2612.00351
  - Zenodo (all versions): https://doi.org/10.5281/zenodo.24781724
- **Palomar Registry entry:** https://palomar-registry.org/entry?id=PALOMAR-2026-12-05-000024&version=1

## Contents

- [lean/](lean/) — Lean 4.35.0 formalization (library `Bermond`, built on Mathlib) proving `28` formal declarations (`23/28` unconditionally; `5/28` top-level declarations conditional on explicit `Prop` theorem inputs `Stong1991Hypothesis`, `KOT2010Thm16Hypothesis`, and `KS2022Hypothesis`, where `KS2022Hypothesis` assumes the unverified Section 6.3 steps of this paper's own proof listed above, affecting Theorems 1.1 and 6.3), with no custom axioms, together with the Palomar Registry metadata (`formalization.yaml`), standalone Mathlib-only 15-target challenge (`RegistryChallenge.lean`), solution (`RegistrySolution.lean`), and comparator configuration (`comparator.json`). Start with [lean/README.md](lean/README.md), [lean/WHAT_TO_READ.md](lean/WHAT_TO_READ.md), and [lean/CLAIM_MAP.tsv](lean/CLAIM_MAP.tsv).
- [comparator/](comparator/) — 28-target companion `lake comparator` challenge ([comparator/Bermond/Paper/Challenge.lean](comparator/Bermond/Paper/Challenge.lean)) and configuration ([comparator/comparator.json](comparator/comparator.json)) comparing all 28 formal declarations against `lean/`. See [comparator/README.md](comparator/README.md).

## License

Copyright (C) Dave Goel 2026--now. All files in this snapshot are licensed under the Apache License, Version 2.0; see [LICENSE](LICENSE) and [NOTICE](NOTICE).
