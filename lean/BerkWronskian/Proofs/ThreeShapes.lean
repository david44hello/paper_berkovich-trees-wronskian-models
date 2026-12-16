-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BerkWronskian.Proofs.TerminalCounts

@[expose] public section

open Finset

namespace BerkWronskian

open Terminal


/-- Each top letter has one incoming and one outgoing edge. In the
remaining two letters the spare head and tail either coincide (triangle)
or are separate (reversed pair or path). -/
private theorem three_shapes {E : Finset (Fin 4 × Fin 4)}
    (hE : E.card = 3) (hn : ∀ i, (i, i) ∉ E)
    (c0 : tails E 0 = 1 ∧ heads E 0 = 1)
    (c1 : tails E 1 = 1 ∧ heads E 1 = 1)
    (d23 : 2 * tails E 3 + 3 * heads E 3 ≤ 2 * tails E 2 + 3 * heads E 2) :
    E = {(0, 1), (1, 2), (2, 0)} ∨
    E = {(0, 2), (2, 1), (1, 0)} ∨
    E = {(0, 1), (1, 0), (3, 2)} ∨
    E = {(3, 0), (0, 1), (1, 2)} ∨
    E = {(3, 1), (1, 0), (0, 2)} := by
  have ht := total_tails E
  have hh := total_heads E
  have lower : (tails E 2 = 1 ∧ heads E 2 = 1 ∧ tails E 3 = 0 ∧ heads E 3 = 0) ∨
      (tails E 2 = 0 ∧ heads E 2 = 1 ∧ tails E 3 = 1 ∧ heads E 3 = 0) := by omega
  clear ht hh d23
  simp only [tails, heads, Fin.sum_univ_four, diag hn] at c0 c1 lower
  rcases lower with triangle | separate
  · by_cases successor : edge E 0 1 = 1
    · left
      symm
      apply eq_of_subset_of_card_le _ (by rw [hE]; decide)
      simp only [insert_subset_iff, singleton_subset_iff, entry]
      omega
    · right; left
      symm
      apply eq_of_subset_of_card_le _ (by rw [hE]; decide)
      simp only [insert_subset_iff, singleton_subset_iff, entry]
      omega
  · right; right
    by_cases lone : edge E 3 2 = 1
    · left
      symm
      apply eq_of_subset_of_card_le _ (by rw [hE]; decide)
      simp only [insert_subset_iff, singleton_subset_iff, entry]
      omega
    · right
      by_cases successor : edge E 3 0 = 1
      · left
        symm
        apply eq_of_subset_of_card_le _ (by rw [hE]; decide)
        simp only [insert_subset_iff, singleton_subset_iff, entry]
        omega
      · right
        symm
        apply eq_of_subset_of_card_le _ (by rw [hE]; decide)
        simp only [insert_subset_iff, singleton_subset_iff, entry]
        omega

theorem thm4_3_graph_shapes_proof (E : Finset (Fin 4 × Fin 4))
    (hE : E.card = 3) (hn : ∀ i, (i, i) ∉ E)
    (deg : Fin 4 → ℕ)
    (hd : ∀ i, deg i = 2 * (E.filter fun e => e.1 = i).card +
      3 * (E.filter fun e => e.2 = i).card)
    (hmax : deg 0 = deg 1 ∧ deg 2 ≤ deg 1 ∧ deg 3 ≤ deg 2) :
    deg 0 = 5 ∧ (E = {(0, 1), (1, 2), (2, 0)} ∨
      E = {(0, 2), (2, 1), (1, 0)} ∨
      E = {(0, 1), (1, 0), (3, 2)} ∨
      E = {(3, 0), (0, 1), (1, 2)} ∨
      E = {(3, 1), (1, 0), (0, 2)}) := by
  obtain ⟨counts, total⟩ := degree_data deg hd
  have ht := total_tails E
  have hh := total_heads E
  have cross : tails E 0 + heads E 1 ≤ 4 ∧ tails E 1 + heads E 0 ≤ 4 := by
    have b01 := bound (E := E) 0 1
    have b10 := bound (E := E) 1 0
    simp only [tails, heads, Fin.sum_univ_four, diag hn] at ht ⊢
    omega
  have d0 := counts 0
  have d1 := counts 1
  have top : deg 0 = 5 := by
    have poss (i j n : ℕ) (eq : n = 2 * i + 3 * j) (lo : 4 ≤ n) (hi : n ≤ 7) :
        (n = 4 ∧ i = 2) ∨ n = 5 ∨ (n = 6 ∧ (i = 3 ∨ j = 2)) ∨ (n = 7 ∧ i = 2) := by
      omega
    have top0 := poss _ _ _ d0 (by omega) (by omega)
    have top1 := poss _ _ _ d1 (by omega) (by omega)
    omega
  refine ⟨top, three_shapes hE hn ?_ ?_ ?_⟩
  · omega
  · omega
  · rw [← counts, ← counts]
    exact hmax.2.2

end BerkWronskian
