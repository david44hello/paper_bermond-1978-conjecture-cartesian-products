# Bermond's (1978) Conjecture on Cartesian Products Holds at Large Rank

Author: Dave Goel

## Licensing

- Preprints (`paper/`, `tex/`): Copyright (C) Dave Goel 2026--now. All rights reserved.
- Lean 4 formalization and comparator (`lean/`, `comparator/`): Copyright (C) Dave Goel 2026--now. Licensed under the Apache License, Version 2.0 (see [LICENSE](LICENSE) and [NOTICE](NOTICE)).

## Papers (v2.00)

- Focused paper (v2.00, 34 pp.): [Hexagon](https://hexagonmath.org/2612.00350) · [Zenodo](https://doi.org/10.5281/zenodo.24781765)
- Expanded version (v2.00, 41 pp.): [Hexagon](https://hexagonmath.org/2612.00351) · [Zenodo](https://doi.org/10.5281/zenodo.24781724)
- Palomar Registry entry (`PALOMAR-2026-12-05-000024`, version 1): [Palomar](https://palomar-registry.org/entry?id=PALOMAR-2026-12-05-000024&version=1)

## Contents

- `paper/` — frozen PDFs of the focused paper (`Goel_bermonds_1978_conjecture_on_cartesian_products_holds_at_large_rank.pdf`) and expanded version (`Goel_expanded_version_bermonds_1978_conjecture_on_cartesian_products_holds_at_large_rank.pdf`).
- `tex/short/` — public LaTeX source for the focused paper.
- `tex/expanded/` — public LaTeX source for the expanded version.
- `lean/` — Lean 4 formalization of 28 formal declarations covering the main conclusions of Theorems 1.1, 1.2, 1.4, and 6.3 and Corollary 1.3 together with formalized supporting results (`23/28` proved unconditionally from Lean's three standard axioms `propext`, `Classical.choice`, and `Quot.sound`, including a self-contained Lean proof of Talagrand's 1995 concentration inequality; `5/28` top-level theorems proved from Lean's three standard axioms given explicit source-faithful hypotheses for Stong 1991, Kühn–Osthus–Treglown 2010 Theorem 16, and Keevash–Staden 2022 Case K with the Section 6.3 specialization), with zero `sorry`s in `lean/` and zero custom axioms. See [lean/README.md](lean/README.md), [lean/WHAT_TO_READ.md](lean/WHAT_TO_READ.md), and [lean/AUDIT_NOTES.md](lean/AUDIT_NOTES.md).
- `comparator/` — `lake comparator` challenge ([comparator/Bermond/Paper/Challenge.lean](comparator/Bermond/Paper/Challenge.lean)) and configuration ([comparator/comparator.json](comparator/comparator.json)) comparing all 28 formal declarations against `lean/`. See [comparator/README.md](comparator/README.md).
