# Bermond's (1978) Conjecture on Cartesian Products Holds at Large Rank

**Author:** Dave Goel (ORCID: [0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))

## Licensing

- Preprints (`paper/`, `tex/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- Lean 4 formalization and comparator (`lean/`, `comparator/`): Copyright (C) Dave Goel 2026–now. Licensed under the Apache License, Version 2.0 (see [LICENSE](LICENSE) and [NOTICE](NOTICE)).

## Papers (Focused `v4`, Expanded `v2.00`)

- Master record & proofs (MathPreprints): https://mathpreprints.org/QWVAB.EUYZT
- Focused paper (`v4`, 35 pp.; Footnote 2 and Lean guide clarification, mathematics and Lean code unchanged from `v2.00`): [Hexagon](https://hexagonmath.org/2612.00350) · [Zenodo (`v4`)](https://doi.org/10.5281/zenodo.25521350) · [Zenodo (all versions)](https://doi.org/10.5281/zenodo.24781765)
- Expanded version (`v2.00`, 41 pp., outside the Lean formalization): [Hexagon](https://hexagonmath.org/2612.00351) · [Zenodo](https://doi.org/10.5281/zenodo.24781724)
- Palomar Registry entry (`PALOMAR-2026-12-05-000024`, version 1): [Palomar](https://palomar-registry.org/entry?id=PALOMAR-2026-12-05-000024&version=1)

## Abstract

In 1978, Bermond conjectured that the Cartesian product of any two graphs whose edges partition into Hamilton cycles again admits such a partition. Call the number of Hamilton cycles in a factor its rank, and order the ranks so that 1 <= r <= s. We prove Bermond's conjecture uniformly at large rank: there exists an absolute constant s_0 such that whenever s >= s_0, the Cartesian product decomposes into r + s edge-disjoint Hamilton cycles for every admissible vertex count n >= 2s + 1 of the rank-s factor (with no slack beyond simplicity), independently of the smaller factor's rank r and order. Together with Stong's (1991) theorem, this restricts all remaining open cases to a finite range of larger ranks 4 <= s < s_0 (with odd smaller-factor order and r in {1, 2}). We also establish two direct constructions building the product decomposition from the given factor cycles: one covering every fixed linear slack n >= (2 + eta)s once s >= s_1(eta) (including every product with a large-rank bipartite Hamilton-decomposable factor), and another covering each fixed odd cycle factor C_m down to n = 2s + 1 for sufficiently large s. For sufficiently large almost-complete 2s-regular hosts, we further prove a standalone prescribed-forest rainbow Hamilton decomposition theorem placing one edge of any prescribed s-edge linear forest in each Hamilton cycle.

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_bermond-1978-conjecture-cartesian-products/tree/v4/lean (checked with `lake comparator` using `nanoda 0.4.32`; Palomar entry `PALOMAR-2026-12-05-000024` v1 at https://palomar-registry.org/entry?id=PALOMAR-2026-12-05-000024&version=1 registers 15 selected statements, Theorems 1.1, 1.2, 1.4, and 6.3, Corollary 1.3, Lemmas 6.1, 6.2, and 6.4, and seven structural claims in Sections 1, 6, and 7, on tag https://github.com/david44hello/paper_bermond-1978-conjecture-cartesian-products/tree/v2.02/lean ). 23 of 28 checked statements are proved unconditionally, among them the statement on the remaining open-rank range. Theorems 1.2 and 1.4 and Corollary 1.3 are proved from the theorem of Stong (1991). Theorem 6.3 is proved from Kühn–Osthus–Treglown (2010, Theorem 16) and from the construction of Keevash–Staden (2022) in Case K, in the form in which Section 6.3 uses it, and Theorem 1.1 from these two and the theorem of Stong, all passed as theorem inputs (not formalized in Lean, and not custom Lean axioms). That form includes steps argued in Section 6.3 and not verified in Lean: the reserved eleven-edge segment, the bounds 0.13n and 0.13h on the forbidden sets, the probability above 1/3 for a spoke, the discrepancy bounds at each vertex, and the use of Lemma 8.3 of Keevash–Staden (2022) for arcs outside the original host and with path lengths 8|[a,b]|. The expanded companion lies outside this formalization.

## Contents

- `paper/` — frozen PDFs of the focused paper (`Goel_bermonds_1978_conjecture_on_cartesian_products_holds_at_large_rank_v4.pdf`, MD5 `c0cc74ea7ad70c7f8b4b51af93f57462`) and expanded version (`Goel_expanded_version_bermonds_1978_conjecture_on_cartesian_products_holds_at_large_rank.pdf`).
- `tex/short/` — public LaTeX source for the focused paper (`v4`, `main.tex` MD5 `a96a15564276a0c58c7819dab5985fe1`).
- `tex/expanded/` — public LaTeX source for the expanded version (`v2.00`).
- `lean/` — Lean 4 formalization of 28 formal declarations (`23/28` proved unconditionally from Lean's three standard axioms, including a self-contained Lean proof of Talagrand's 1995 concentration inequality; `5/28` top-level theorems proved from explicit hypotheses for Stong 1991, Kühn–Osthus–Treglown 2010 Theorem 16, and Keevash–Staden 2022 Case K in the form used in Section 6.3, including the Section 6.3 steps listed above), with zero `sorry`s in `lean/` and zero custom axioms. See [lean/README.md](lean/README.md).
- `comparator/` — `lake comparator` challenge ([comparator/Bermond/Paper/Challenge.lean](comparator/Bermond/Paper/Challenge.lean)) and configuration ([comparator/comparator.json](comparator/comparator.json)) comparing all 28 formal declarations against `lean/`. See [comparator/README.md](comparator/README.md).

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v3`** — [`timestamps/v3/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_bermond-1978-conjecture-cartesian-products/tree/main/timestamps/v3/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v3/SHA256SUMS.txt`](https://github.com/david44hello/paper_bermond-1978-conjecture-cartesian-products/tree/main/timestamps/v3/SHA256SUMS.txt) (201 files: PDF, source archive, lean/, comparator/) | RFC 3161 (DigiCert): `2026-12-20 17:35:14 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #980959** (`2026-12-20 17:44:32 UTC`)
- **`v4`** — [`timestamps/v4/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_bermond-1978-conjecture-cartesian-products/tree/main/timestamps/v4/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v4/SHA256SUMS.txt`](https://github.com/david44hello/paper_bermond-1978-conjecture-cartesian-products/tree/main/timestamps/v4/SHA256SUMS.txt) (198 files: PDF, TeX source, source archive, supplemental files) | RFC 3161 (DigiCert): `2026-12-22 09:54:47 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981159** (`2026-12-22 10:29:32 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
