# Bermond's (1978) Conjecture on Cartesian Products Holds at Large Rank (Lean 4 Formalization)

Author: Dave Goel

This branch (`palomar/v2.01`) is the pure Apache-2.0 Lean 4 formalization and comparator snapshot for Palomar Registry submission (the full repository including the paper PDFs and LaTeX sources lives on `main` and at the links below).

## Papers (v1.11)

- **Focused paper (v1.11, 34 pp.):** *Bermond's (1978) conjecture on Cartesian products holds at large rank*
  - Hexagon: https://hexagonmath.org/2612.00350
  - Zenodo (all versions): https://doi.org/10.5281/zenodo.24781765
- **Expanded companion (v1.11, 41 pp.):** *Expanded Version of "Bermond's (1978) conjecture on Cartesian products holds at large rank"*
  - Hexagon: https://hexagonmath.org/2612.00351
  - Zenodo (all versions): https://doi.org/10.5281/zenodo.24781724

## Contents

- [lean/](lean/) — Lean 4.35.0 formalization (library `Bermond`, built on Mathlib) proving `28` formal declarations covering the main conclusions of Theorems 1.1, 1.2, 1.4, and 6.3 and Corollary 1.3 together with formalized supporting results (`23/28` proved unconditionally from Lean's three standard axioms `propext`, `Classical.choice`, and `Quot.sound`, including a self-contained Lean proof of Talagrand's 1995 concentration inequality; `5/28` top-level theorems proved from Lean's three standard axioms given explicit source-faithful `Prop` hypotheses for Stong 1991, Kühn–Osthus–Treglown 2010 Theorem 16, and Keevash–Staden 2022 Case K with the Section 6.3 specialization), with zero `sorry`s in `lean/Bermond/` and `lean/RegistrySolution.lean` and zero custom axioms, together with the Palomar Registry metadata (`formalization.yaml`), standalone Mathlib-only 15-target challenge (`RegistryChallenge.lean`), solution (`RegistrySolution.lean`), and comparator configuration (`comparator.json`). Start with [lean/README.md](lean/README.md), [lean/WHAT_TO_READ.md](lean/WHAT_TO_READ.md), and [lean/AUDIT_NOTES.md](lean/AUDIT_NOTES.md).
- [comparator/](comparator/) — 28-target companion `lake comparator` challenge ([comparator/Bermond/Paper/Challenge.lean](comparator/Bermond/Paper/Challenge.lean)) and configuration ([comparator/comparator.json](comparator/comparator.json)) comparing all 28 formal declarations against `lean/`. See [comparator/README.md](comparator/README.md).

## License

Copyright (C) Dave Goel 2026--now. All files in this snapshot are licensed under the Apache License, Version 2.0; see [LICENSE](LICENSE) and [NOTICE](NOTICE).
