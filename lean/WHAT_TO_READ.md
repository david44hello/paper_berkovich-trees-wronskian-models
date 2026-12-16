# What to read

This folder proves in Lean 4, with Lean's mathematical library (Mathlib), Theorem 1 (all three parts, as statements about order arrays) and selected arithmetic, algebraic, graph and finite-field steps of the proofs of Theorems 2–6 of the paper. Theorems 2–7 themselves, as statements about curves, their logarithmic differentials, and `p`-adic reduction on the Berkovich projective line, are not formalized here.

The paper's claims are listed in [CLAIM_MAP.tsv](CLAIM_MAP.tsv): the Lean theorem for each formalized step, or what is outside the formalization. The definitions are in [BerkWronskian/Defs.lean](BerkWronskian/Defs.lean) and the statements in [BerkWronskian/Paper/Statements.lean](BerkWronskian/Paper/Statements.lean). Each summary below inherits every hypothesis of its Lean theorem; the statements are the exact claims.

## Proved

Theorem 5 (the degree-348 exclusion), over every field of characteristic 5, at distinct points:

- `thm5_graph_meet_C`, `thm5_graph_meet_A` (Section 6.3, Figure 3): for each of the two remaining five-edge terminal graphs, the four 5-th root polynomials `H_A, H_B, H_C, H_D` are linearly independent; in particular they have no linear relation with all four coefficients nonzero.
- `thm5_graph_shapes` (Section 6.3): every set of five distinct loopless directed edges on four letters, with the two degree-8 letters named first and the other degrees `7, 2` or `6, 3` (degree `2 · out + 3 · in`), is one of the graphs of Figure 3.
- `lem6_1_graph_shapes` (Lemma 6.1): a terminal of size 4 with no reversed pair and its maximum degree attained twice is the square, the three tails or a directed 4-cycle.
- Lemma 6.1: `lem6_1_square` and `lem6_1_square_columns` (two sources to two sinks), `lem6_1_three_tails` and `lem6_1_three_tails_columns` (three tails), `lem6_1_four_cycle` (directed 4-cycle). The `_columns` rows start from a linear relation among the four polynomials.
- `lem6_3_sizes` (Lemma 6.3): the cross-product equation `(d_j + 30)(t′ + 24) = (d′_j + 30) · 29` for sizes 5 and 6 or 5 and 7 is impossible when `d_j ≤ 15`; the slope derivation of this equation is not formalized.

Theorem 4(3), terminal triples at `p = 5`: `thm4_3_graph_shapes` (with its maximum degree attained twice, a terminal of size 3 has maximum degree 5 and is a directed 3-cycle, a 2-cycle plus an edge, or a directed path), `thm4_3_triangle`, `thm4_3_two_cycle_edge`, `thm4_3_path`; `thm4_3_three_active` (the printed Riemann–Hurwitz inequalities fail when only three ordinary labels are active); and `thm4_sixty_sP` (Remark 5.2): `s_P = 3` and `15 < 5³` for the row `(0, 0, 4, 10, 15)`.

Theorem 3 (twelve marks), over every field of characteristic 17:

- `lem4_1_small` (Lemma 4.1, `s ≤ 6`): a squarefree `S` of degree 2 to 6 has no expression `S⁵ = ∑ c_i P_i¹⁷ Q_i³` with four terms and `deg Q_i ≤ 3`; `lem4_1_s_four_five` is the case `s ∈ {4, 5}` with `S⁵ = A + z¹⁷ B`, `deg A ≤ 9`, `deg B ≤ 8`.
- `thm3_three_cubes`: the cubes of three pairwise coprime nonzero polynomials, at most one constant, are linearly independent.
- `thm3_two_active`, `thm3_three_active`: the Wronskians of `1, (z − r)³, (z − s)³, ((z − r)(z − s))⁵` (for `r ≠ s`) and of `H, 1, S³, S⁵` (for `deg S ∈ {2, 3}`, `1 ≤ deg H ≤ 5`) are nonzero.
- `thm3_leading_valuation`: `v₁₇(3 · 5 · 17 · 2 · 14 · 12) = 1`.

Theorem 2 (triangle differentials):

- `thm2_2_four_columns` (Theorem 2(2)): in characteristic 0, at the paper's placement of the four marks at `∞, 0, 1, w`, neither rank-3 four-mark array (2.6) has a realization; `thm2_2_four_mark_a2`, `thm2_2_four_mark_a1` are its two final algebraic steps.
- `thm2_2_cyclic_five` (Theorem 2(2)): in characteristic 0, at the paper's placement of the five marks at `∞, 0, 1, x, y`, no cyclic five-mark array with rows `(0, 0, A, B, C)`, `A, B, C ≥ 2` pairwise distinct, has a realization.
- `thm2_turan_five`: a triangle-free graph on 5 vertices has at most 6 edges; `thm2_bipyramid`: the bipyramid array (2.9) and its saturated triangle; `thm2_1_constant_rho`.
- Lemma 3.1: `lem3_1_rho_seven_identity` (`1 − t⁷ + (t − 1)⁷ = −7t(t − 1)(t² − t + 1)²`) and `lem3_1_final_bound` (`5ρ/(ρ − 1) ≤ 45/8` for `ρ ≥ 9`).

Theorem 1 (order arrays; `CoordWronskian` is (2.1) multiplied by `χ`, and `rankQ` is the rank over `ℚ`, equal to the multiplicative rank plus one):

- `thm1_local_iff` (Theorem 1(1), Section 2.1): on strict arrays whose columns all sum to `d`, the inequalities (2.1) are equivalent to the local inequalities (2.2); `greedyWeight` and `localWeight` in [BerkWronskian/Defs.lean](BerkWronskian/Defs.lean) are the greedy adjustment and the summand of (2.2).
- `thm1_rank_le_directions`: the rank is at most the number of row directions.
- `thm1_rank3_four_rows`, `thm1_rank4_five_rows`: strict arrays at `d = 6χ` with 4 rows in rank 3 and 5 rows in rank 4.
- `thm1_types_le_sixty`, `thm1_rank4_sixty_types`, `thm1_rank3_thirty_types`, `thm1_rank3_upper`: at most 60 strict order types; 60 types in rank 4 (the permutations of `(0, 0, 4, 10, 15)`); at most 30 types in rank 3 (for strict rows with equal positive column sums), and 30 are attained.
- `thm1_subspace` (Theorem 1(2)): on a strict array satisfying (2.1) with `d ≥ 5χ`, every constant-subspace inequality `∑_P v_P(U) ≤ (dim U) d + binom(dim U, 2) χ` holds, over any field; `adaptedSum` in [BerkWronskian/Defs.lean](BerkWronskian/Defs.lean) is `v_P(U)` of Section 2.4.
- `thm1_tight_pairs`, `thm1_tight_triples`, `thm1_tight_rank3`, `thm1_sharp_pairs`, `thm1_sharp_triples` (Theorem 1(3)): on a strict array with `d = 6χ` satisfying (2.1), at most 6 pair and at most 8 triple inequalities are tight (at most 7 triples in rank 3); both bounds are attained in rank 4.

Theorem 6 (exceptional residue at least two): `thm6_table` (the six possible cases `(N, p, a, b, c)` of Table 2, excluding the color counts), `thm6_1_twelve`, `thm6_fifteen_power`, `thm6_fifteen_cubic`, `thm6_4_twenty_counts`, `thm6_3_mixed_range`, `thm6_large_orders`.

## Taken as given

Nothing. No row assumes a cited theorem, a computer check or an outside fact; every Lean theorem is proved from Lean's three standard axioms with its hypotheses stated in full.

## Not formalized

Theorems 2–7 as stated (curves, logarithmic differentials and logarithmic Riemann–Hurwitz, specialization to finite extensions of `ℚ_p`, Gauss valuations on `K(z)`, the Berkovich tree and its slope formulas, Kummer covers); the optimal-face description of Section 2.2; Lemmas 5.1, 6.2 and 7.1; the remaining steps of Lemmas 3.1, 4.1 and 6.3 and of Theorems 2(2), 2(3), 3, 4(3) and 6, each named in [CLAIM_MAP.tsv](CLAIM_MAP.tsv).

## Where Lean takes another route

- Positions: the paper places marks at `0` and `1` (or `∞, 0, 1, w`) by a change of coordinate. The rows of Lemma 6.1 and of Section 6.3 are stated at arbitrary distinct points; `thm2_2_four_columns` is stated at the paper's placement.
- Several rows assume less than the print: `lem6_1_square_columns` and `lem6_1_three_tails_columns` need only two coefficients nonzero, `thm5_graph_meet_C` and `thm5_graph_meet_A` prove full linear independence, `thm2_2_four_columns` needs only the first coefficient nonzero, `lem4_1_small` allows arbitrary `P_i`, and `thm3_three_cubes` has no degree bound.
- `lem4_1_s_four_five`: after the Wronskian `A′B − AB′` vanishes, the proof uses that `S` and its derivative are coprime to get `S² ∣ B`, which is impossible by degree, instead of the paper's comparison of `A/B` with a 17-th power.
- `thm3_three_cubes` uses Mathlib's polynomial Fermat–Catalan theorem instead of the paper's Riemann–Hurwitz count.
- `thm2_2_cyclic_five` does not use the paper's argument with a Möbius map of order 5 and the complex embedding: the derivative conditions at the marks give successive chart transitions, and a fixed point would give `(A + C)² = B(A + C) + B²`, which has no solution in positive integers.
- `thm2_2_four_columns` compares values and derivatives at `0` and `1` instead of the paper's cyclic rotation of the marks.
- Labels are numbered `0, …, 4` in Lean; label `4` is the paper's label `5`.

## How the release was checked

The release commit was checked by:

1. the command of [README.md](README.md), from an empty build folder: it builds every proof, checks the hashes of the frozen statement files, scans the sources and compares Lean's `#print axioms` report for every theorem with [AUDIT.md](AUDIT.md);
2. `lake comparator` on [../comparator](../comparator), in standard and `--paranoid` mode, with NanoDa 0.4.32 as its external kernel (the setting is in [../comparator/README.md](../comparator/README.md));
3. an independent re-check of the kernel export of every safe library declaration by lean4lean, con-leche, con-ron, NanoDa 0.4.32 and leanchecker-paranoid. The compiler helpers marked `unsafe` or `partial` are excluded by both the replay and the export; no proof depends on them.
