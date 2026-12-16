# Kernel axiom audit

Lean reported dependencies for 52 distinct declarations in 52 mapped rows of CLAIM_MAP.tsv. Rows without a declaration: 21.

The permitted kernel axioms are `propext`, `Classical.choice` and `Quot.sound`. CLAIM_MAP.tsv describes the scope of each statement.

| Lean declaration | CLAIM_MAP.tsv lines | Kernel axioms |
| --- | --- | --- |
| `BerkWronskian.lem3_1_final_bound` | 19 | `Classical.choice`, `Quot.sound`, `propext` |
| `BerkWronskian.lem3_1_rho_seven_identity` | 18 | `Quot.sound`, `propext` |
| `BerkWronskian.lem4_1_s_four_five` | 32 | `Classical.choice`, `Quot.sound`, `propext` |
| `BerkWronskian.lem4_1_small` | 33 | `Classical.choice`, `Quot.sound`, `propext` |
| `BerkWronskian.lem6_1_four_cycle` | 55 | `Classical.choice`, `Quot.sound`, `propext` |
| `BerkWronskian.lem6_1_graph_shapes` | 54 | `Classical.choice`, `Quot.sound`, `propext` |
| `BerkWronskian.lem6_1_square` | 50 | `Classical.choice`, `Quot.sound`, `propext` |
| `BerkWronskian.lem6_1_square_columns` | 51 | `Classical.choice`, `Quot.sound`, `propext` |
| `BerkWronskian.lem6_1_three_tails` | 52 | `Classical.choice`, `Quot.sound`, `propext` |
| `BerkWronskian.lem6_1_three_tails_columns` | 53 | `Classical.choice`, `Quot.sound`, `propext` |
| `BerkWronskian.lem6_3_sizes` | 58 | `Quot.sound`, `propext` |
| `BerkWronskian.thm1_local_iff` | 2 | `Classical.choice`, `Quot.sound`, `propext` |
| `BerkWronskian.thm1_rank3_four_rows` | 5 | `Classical.choice`, `Quot.sound`, `propext` |
| `BerkWronskian.thm1_rank3_thirty_types` | 10 | `Classical.choice`, `Quot.sound`, `propext` |
| `BerkWronskian.thm1_rank3_upper` | 9 | `Classical.choice`, `Quot.sound`, `propext` |
| `BerkWronskian.thm1_rank4_five_rows` | 6 | `Classical.choice`, `Quot.sound`, `propext` |
| `BerkWronskian.thm1_rank4_sixty_types` | 8 | `Classical.choice`, `Quot.sound`, `propext` |
| `BerkWronskian.thm1_rank_le_directions` | 4 | `Classical.choice`, `Quot.sound`, `propext` |
| `BerkWronskian.thm1_sharp_pairs` | 13 | `Classical.choice`, `Quot.sound`, `propext` |
| `BerkWronskian.thm1_sharp_triples` | 15 | `Classical.choice`, `Quot.sound`, `propext` |
| `BerkWronskian.thm1_subspace` | 11 | `Classical.choice`, `Quot.sound`, `propext` |
| `BerkWronskian.thm1_tight_pairs` | 12 | `Classical.choice`, `Quot.sound`, `propext` |
| `BerkWronskian.thm1_tight_rank3` | 16 | `Classical.choice`, `Quot.sound`, `propext` |
| `BerkWronskian.thm1_tight_triples` | 14 | `Classical.choice`, `Quot.sound`, `propext` |
| `BerkWronskian.thm1_types_le_sixty` | 7 | `Classical.choice`, `Quot.sound`, `propext` |
| `BerkWronskian.thm2_1_constant_rho` | 21 | `Classical.choice`, `Quot.sound`, `propext` |
| `BerkWronskian.thm2_2_cyclic_five` | 27 | `Classical.choice`, `Quot.sound`, `propext` |
| `BerkWronskian.thm2_2_four_columns` | 24 | `Classical.choice`, `Quot.sound`, `propext` |
| `BerkWronskian.thm2_2_four_mark_a1` | 26 | `Classical.choice`, `Quot.sound`, `propext` |
| `BerkWronskian.thm2_2_four_mark_a2` | 25 | `Classical.choice`, `Quot.sound`, `propext` |
| `BerkWronskian.thm2_bipyramid` | 23 | `Classical.choice`, `Quot.sound`, `propext` |
| `BerkWronskian.thm2_turan_five` | 22 | `Classical.choice`, `Quot.sound`, `propext` |
| `BerkWronskian.thm3_leading_valuation` | 31 | `Classical.choice`, `Quot.sound`, `propext` |
| `BerkWronskian.thm3_three_active` | 37 | `Classical.choice`, `Quot.sound`, `propext` |
| `BerkWronskian.thm3_three_cubes` | 36 | `Classical.choice`, `Quot.sound`, `propext` |
| `BerkWronskian.thm3_two_active` | 35 | `Classical.choice`, `Quot.sound`, `propext` |
| `BerkWronskian.thm4_3_graph_shapes` | 45 | `Classical.choice`, `Quot.sound`, `propext` |
| `BerkWronskian.thm4_3_path` | 48 | `Classical.choice`, `Quot.sound`, `propext` |
| `BerkWronskian.thm4_3_three_active` | 44 | `Classical.choice`, `Quot.sound`, `propext` |
| `BerkWronskian.thm4_3_triangle` | 46 | `Classical.choice`, `Quot.sound`, `propext` |
| `BerkWronskian.thm4_3_two_cycle_edge` | 47 | `Classical.choice`, `Quot.sound`, `propext` |
| `BerkWronskian.thm4_sixty_sP` | 41 | `Classical.choice`, `Quot.sound`, `propext` |
| `BerkWronskian.thm5_graph_meet_A` | 62 | `Classical.choice`, `Quot.sound`, `propext` |
| `BerkWronskian.thm5_graph_meet_C` | 61 | `Classical.choice`, `Quot.sound`, `propext` |
| `BerkWronskian.thm5_graph_shapes` | 60 | `Classical.choice`, `Quot.sound`, `propext` |
| `BerkWronskian.thm6_1_twelve` | 66 | `Classical.choice`, `Quot.sound`, `propext` |
| `BerkWronskian.thm6_3_mixed_range` | 73 | `Classical.choice`, `Quot.sound`, `propext` |
| `BerkWronskian.thm6_4_twenty_counts` | 70 | `Classical.choice`, `Quot.sound`, `propext` |
| `BerkWronskian.thm6_fifteen_cubic` | 69 | `Classical.choice`, `Quot.sound`, `propext` |
| `BerkWronskian.thm6_fifteen_power` | 68 | `Quot.sound`, `propext` |
| `BerkWronskian.thm6_large_orders` | 72 | `Quot.sound`, `propext` |
| `BerkWronskian.thm6_table` | 67 | `Classical.choice`, `Quot.sound`, `propext` |
