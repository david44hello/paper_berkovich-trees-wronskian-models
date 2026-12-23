# Berkovich Trees Rule Out the Extremal Wronskian Models That Survive Every Local Test

**Author:** Dave Goel (ORCID: [0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** v2  
**Permanent record:** https://mathpreprints.org/HKNWD.QSTNZ  
**Preprint (Zenodo, v2):** https://doi.org/10.5281/zenodo.25568238  
**Zenodo (all versions):** https://doi.org/10.5281/zenodo.25295355  
**Hexagon:** https://hexagonmath.org/2612.02920  

## Summary

For spanning curves of degree `d > 0` on the five-term sum hyperplane over `Q-bar` with reduced boundary `B` and `χ := 2g − 2 + |B|`, we classify the full `d/χ = 6` numerical face at ranks three and four, show that every constant-subspace bound holds automatically on strict profiles with `d/χ >= 5`, and combine triangle logarithmic differentials with `p`-adic Berkovich trees (`p = 17, 5, 7`) to rule out extremal Wronskian models that pass every local test and to prove monotonicity and span-independence of `B_n`.

## Repository Contents

- `paper/berkovich_trees_wronskian_models_v2.pdf` — Frozen `v2` manuscript PDF (29 pages).
- `paper/berkovich_trees_wronskian_models_v2.tex` — Public LaTeX source for `v2`.
- `lean/`, `comparator/` — Pure-Mathlib Lean 4 companion and `lake comparator` challenge harness (pinned at tag [`v1.31`](https://github.com/david44hello/paper_berkovich-trees-wronskian-models/tree/v1.31/lean), Apache License 2.0).
- Earlier release: tag [`v1.31`](https://github.com/david44hello/paper_berkovich-trees-wronskian-models/tree/v1.31).

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_berkovich-trees-wronskian-models/tree/v1.31/lean (checked with `lake comparator` using `nanoda` 0.4.32). 47 of 52 checked statements are proved unconditionally (all fourteen order-array parts of Theorem 1, seven Theorem 2 and Lemma 3.1 steps including the bipyramid model of equation 2.9 and characteristic-0 exclusion of the four-mark and cyclic five-mark arrays at normalized placements, six characteristic-17 steps of Theorem 3 and Lemma 4.1, thirteen characteristic-5, directed-graph, divisibility, linear-independence, and cross-product steps of Theorem 4 part 3, Lemma 6.1, Lemma 6.3, and Theorem 5, and seven arithmetic and mod-7 steps of Theorem 6 including the six order cases of Table 2), and 5 (the final numerical bound of Lemma 3.1, the constant-ratio bound of Theorem 2 part 1, the three-active-label contradiction of Theorem 4 part 3, the four-edge graph classification of Lemma 6.1, and the five-edge graph classification of Theorem 5) are proved from unformalized paper-derived bounds and graph conditions of this paper (the lower bound nine on the multiplicity ratio, the upper bounds of Lemma 3.1 and Theorem 2 part 1, the Riemann–Hurwitz edge-degree inequalities, the no-reversed-pair property, and the Lemma 6.3 degree profiles), passed as theorem inputs (not formalized in Lean, and not custom Lean axioms). Theorems 2–7 as statements about curves, logarithmic differentials, Berkovich trees, p-adic reduction, and Kummer covers, the optimal-face description of Section 2.2, Table 2 color counts, and Lemmas 5.1, 6.2, and 7.1 are not formalized as stated.

## How to Verify

From the repository root:

```bash
sha256sum -c lean/FROZEN_STATEMENTS_SHA256SUMS
(cd lean && bash scripts/check.sh)
```

For the sandboxed comparator check, see [`comparator/README.md`](comparator/README.md).

## License

- Manuscript (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- Lean 4 formalization companion, comparator configuration, and repository documentation (`lean/`, `comparator/`, and root documentation): Copyright (C) Dave Goel 2026–now. Licensed under the Apache License, Version 2.0; see [`LICENSE`](LICENSE) and [`LICENSE-APACHE`](LICENSE-APACHE).

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v2`** — [`timestamps/v2/TIMESTAMP_PROOF.md`](timestamps/v2/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v2/SHA256SUMS.txt`](timestamps/v2/SHA256SUMS.txt) (2 files: PDF, source archive) | RFC 3161 (DigiCert): `2026-12-23 14:19:11 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981317** (`2026-12-23 15:06:02 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
