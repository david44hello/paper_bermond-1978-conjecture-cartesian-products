# Bermond's (1978) Conjecture on Cartesian Products Holds at Large Rank

**Author:** Dave Goel (ORCID: [0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))

## Licensing

- Preprints (`paper/`, `tex/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- Lean 4 formalization and comparator (`lean/`, `comparator/`): Copyright (C) Dave Goel 2026–now. Licensed under the Apache License, Version 2.0 (see [LICENSE](LICENSE) and [NOTICE](NOTICE)).

## Papers (Focused `v3`, Expanded `v2.00`)

- Focused paper (`v3`, 35 pp.; Page-1 Lean verification summary update, mathematics and Lean source unchanged from `v2.00`): [Hexagon](https://hexagonmath.org/2612.00350) · [Zenodo (`v3`)](https://doi.org/10.5281/zenodo.25457247) · [Zenodo (all versions)](https://doi.org/10.5281/zenodo.24781765)
- Expanded version (`v2.00`, 41 pp., outside the Lean formalization): [Hexagon](https://hexagonmath.org/2612.00351) · [Zenodo](https://doi.org/10.5281/zenodo.24781724)
- Palomar Registry entry (`PALOMAR-2026-12-05-000024`, version 1): [Palomar](https://palomar-registry.org/entry?id=PALOMAR-2026-12-05-000024&version=1)

## Lean 4 Verification Scope

These results (focused paper) are verified in Lean 4 given the stated hypotheses described next, checked with `lake comparator` using `nanoda 0.4.32`, and registered on Palomar at https://palomar-registry.org/entry?id=PALOMAR-2026-12-05-000024&version=1 (15 Palomar targets covering all 6 focused claims; 28 full comparator declarations in `lean/` and `comparator/`; the expanded version lies outside the formalization).

## Contents

- `paper/` — frozen PDFs of the focused paper (`Goel_bermonds_1978_conjecture_on_cartesian_products_holds_at_large_rank_v3.pdf`, MD5 `b5d1019ff077c4515f349ddf00f84323`) and expanded version (`Goel_expanded_version_bermonds_1978_conjecture_on_cartesian_products_holds_at_large_rank.pdf`).
- `tex/short/` — public LaTeX source for the focused paper (`v3`, `main.tex` MD5 `5bc72a05e2d7dc99d3e6bd21935dd179`).
- `tex/expanded/` — public LaTeX source for the expanded version (`v2.00`).
- `lean/` — Lean 4 formalization of 28 formal declarations covering the main conclusions of Theorems 1.1, 1.2, 1.4, and 6.3, Corollary 1.3, and the remaining open-rank range together with formalized supporting results (`23/28` proved unconditionally from Lean's three standard axioms `propext`, `Classical.choice`, and `Quot.sound`, including a self-contained Lean proof of Talagrand's 1995 concentration inequality; `5/28` top-level theorems proved from Lean's three standard axioms given explicit source-faithful hypotheses for Stong 1991, Kühn–Osthus–Treglown 2010 Theorem 16, and Keevash–Staden 2022 Case K with the Section 6.3 specialization including the eleven-edge connector), with zero `sorry`s in `lean/` and zero custom axioms. See [lean/README.md](lean/README.md) and [lean/AUDIT_NOTES.md](lean/AUDIT_NOTES.md).
- `comparator/` — `lake comparator` challenge ([comparator/Bermond/Paper/Challenge.lean](comparator/Bermond/Paper/Challenge.lean)) and configuration ([comparator/comparator.json](comparator/comparator.json)) comparing all 28 formal declarations against `lean/`. See [comparator/README.md](comparator/README.md).

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v3`** — [`timestamps/v3/TIMESTAMP_PROOF.md`](timestamps/v3/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v3/SHA256SUMS.txt`](timestamps/v3/SHA256SUMS.txt) (201 files: PDF, source archive, lean/, comparator/) | RFC 3161 (DigiCert): `2026-12-20 17:35:14 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #980959** (`2026-12-20 17:44:32 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
