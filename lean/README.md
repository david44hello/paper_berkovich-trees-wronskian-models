# Lean proofs: steps of the proofs of "Berkovich Trees Rule Out the Extremal Wronskian Models That Survive Every Local Test"

The paper's link is on the [front page of this repository](https://github.com/david44hello/paper_berkovich-trees-wronskian-models).

This folder proves in Lean 4, with Lean's mathematical library, Theorem 1 (all three parts, as statements about order arrays) and selected arithmetic, algebraic, graph and finite-field steps of the proofs of Theorems 2–6. In particular: for Theorem 5, the linear independence of the 5-th root polynomials of the two remaining five-edge terminal graphs over every field of characteristic 5, the classification of those graphs from their degree lists, and the three cases of Lemma 6.1; for Theorem 3, the characteristic-17 steps of Lemma 4.1 for `s = 2` through `6` and the nonvanishing of the two reduced Wronskians; for Theorem 2(2), the exclusion of the four-mark arrays and of the cyclic five-mark arrays at the paper's placement of the marks; for Theorem 4(3), the terminal-triple cases; and the six possible cases `(N, p, a, b, c)` of Table 2, excluding the color counts. Every theorem is proved from Lean's standard axioms, with its hypotheses stated in full. Theorems 2–7 themselves, as statements about curves and `p`-adic reduction, are not formalized.

What is proved, and what is outside the formalization: [WHAT_TO_READ.md](WHAT_TO_READ.md).

## How to verify

1. Install Lean's toolchain manager `elan`: <https://lean-lang.org/install/>.
2. In this folder, run

       bash scripts/check.sh

   It fetches the compiled Mathlib library, builds every proof, checks the hashes of the frozen statement files, and compares the axioms that Lean reports for each theorem with [AUDIT.md](AUDIT.md). It ends with these lines:

       Audited 52 distinct declarations across 52 mapped rows (21 unmapped).
       PASS Published AUDIT.md matches the permitted axiom reports.
       PASS Build, source scan and mapped declaration audit.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see [LICENSE](../LICENSE).
