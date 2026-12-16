-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BerkWronskian.Proofs.TerminalCounts

@[expose] public section

open Finset

namespace BerkWronskian

open Terminal


/-- At weighted degree six a top letter either sends all three edges
or receives two. If it sends three the remaining edge points to the other
top letter. Ordering the two lower letters determines its source. -/
private theorem six_shapes {E : Finset (Fin 4 × Fin 4)}
    (hE : E.card = 4) (hn : ∀ i, (i, i) ∉ E)
    (hrev : ∀ i j, (i, j) ∈ E → (j, i) ∉ E)
    (d0 : 6 = 2 * tails E 0 + 3 * heads E 0)
    (d1 : 6 = 2 * tails E 1 + 3 * heads E 1)
    (d23 : 2 * tails E 3 + 3 * heads E 3 ≤ 2 * tails E 2 + 3 * heads E 2) :
    E = {(2, 0), (2, 1), (3, 0), (3, 1)} ∨
    E = {(0, 1), (0, 2), (0, 3), (2, 1)} ∨
    E = {(1, 0), (1, 2), (1, 3), (2, 0)} := by
  have possibilities (x y : ℕ) (h : 6 = 2*x + 3*y) : x = 0 ∧ y = 2 ∨ x = 3 ∧ y = 0 := by
    omega
  have top0 := possibilities _ _ d0
  have top1 := possibilities _ _ d1
  have total := total_tails E
  clear d0 d1
  simp only [tails, heads, Fin.sum_univ_four, diag hn] at top0 top1 total d23
  have a01 := antirev hrev 0 1
  have a02 := antirev hrev 0 2
  have a03 := antirev hrev 0 3
  have a12 := antirev hrev 1 2
  have a13 := antirev hrev 1 3

  rcases top0 with in0 | out0
  · rcases top1 with in1 | out1
    · clear d23 total
      left
      symm
      apply eq_of_subset_of_card_le _ (by rw [hE]; decide)
      simp only [insert_subset_iff, singleton_subset_iff, entry]
      omega
    · right; right
      symm
      apply eq_of_subset_of_card_le _ (by rw [hE]; decide)
      simp only [insert_subset_iff, singleton_subset_iff, entry]
      omega
  · have in1 := top1.resolve_right (by clear top1 d23; omega)
    clear top1
    right; left
    symm
    apply eq_of_subset_of_card_le _ (by rw [hE]; decide)
    simp only [insert_subset_iff, singleton_subset_iff, entry]
    omega

/-- If all four degrees are five, every letter sends and receives one
edge. Choose the successor of zero, then its successor. No edge reverses. -/
private theorem five_shapes {E : Finset (Fin 4 × Fin 4)}
    (hE : E.card = 4) (hn : ∀ i, (i, i) ∉ E)
    (hrev : ∀ i j, (i, j) ∈ E → (j, i) ∉ E)
    (h : ∀ i, 5 = 2 * tails E i + 3 * heads E i) :
    E = {(0, 1), (1, 2), (2, 3), (3, 0)} ∨
    E = {(0, 1), (1, 3), (3, 2), (2, 0)} ∨
    E = {(0, 2), (2, 1), (1, 3), (3, 0)} ∨
    E = {(0, 2), (2, 3), (3, 1), (1, 0)} ∨
    E = {(0, 3), (3, 1), (1, 2), (2, 0)} ∨
    E = {(0, 3), (3, 2), (2, 1), (1, 0)} := by
  have one (i : Fin 4) : tails E i = 1 ∧ heads E i = 1 := by
    have := h i
    omega
  have c0 := one 0
  have c1 := one 1
  have c2 := one 2
  have c3 := one 3
  simp only [tails, heads, Fin.sum_univ_four, diag hn] at c0 c1 c2 c3
  have a01 := antirev hrev 0 1
  have a02 := antirev hrev 0 2
  have a03 := antirev hrev 0 3
  have a12 := antirev hrev 1 2
  have a13 := antirev hrev 1 3
  have a23 := antirev hrev 2 3
  have first : edge E 0 1 = 1 ∨ edge E 0 2 = 1 ∨ edge E 0 3 = 1 := by omega
  rcases first with h1 | h2 | h3
  · by_cases h12 : edge E 1 2 = 1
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
    by_cases h21 : edge E 2 1 = 1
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
  · right; right; right; right
    by_cases h31 : edge E 3 1 = 1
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

theorem lem6_1_graph_shapes_proof (E : Finset (Fin 4 × Fin 4))
    (hE : E.card = 4) (hn : ∀ i, (i, i) ∉ E)
    (hrev : ∀ i j, (i, j) ∈ E → (j, i) ∉ E)
    (deg : Fin 4 → ℕ)
    (hd : ∀ i, deg i = 2 * (E.filter fun e => e.1 = i).card +
      3 * (E.filter fun e => e.2 = i).card)
    (hmax : deg 0 = deg 1 ∧ deg 2 ≤ deg 1 ∧ deg 3 ≤ deg 2) :
    ((deg 0 = 6 ∧ (E = {(2, 0), (2, 1), (3, 0), (3, 1)} ∨
      E = {(0, 1), (0, 2), (0, 3), (2, 1)} ∨
      E = {(1, 0), (1, 2), (1, 3), (2, 0)})) ∨
    (deg 0 = 5 ∧ (E = {(0, 1), (1, 2), (2, 3), (3, 0)} ∨
      E = {(0, 1), (1, 3), (3, 2), (2, 0)} ∨
      E = {(0, 2), (2, 1), (1, 3), (3, 0)} ∨
      E = {(0, 2), (2, 3), (3, 1), (1, 0)} ∨
      E = {(0, 3), (3, 1), (1, 2), (2, 0)} ∨
      E = {(0, 3), (3, 2), (2, 1), (1, 0)}))) := by
  obtain ⟨counts, total⟩ := degree_data deg hd
  have incident : tails E 0 + heads E 0 + tails E 1 + heads E 1 ≤ 5 := by
    have bound01 := antirev hrev 0 1
    have ht := total_tails E
    simp only [tails, heads, Fin.sum_univ_four, diag hn] at ht ⊢
    omega
  have d0 := counts 0
  have d1 := counts 1
  have range : deg 0 = 5 ∨ deg 0 = 6 := by
    have upper (x y n : ℕ) (hd' : n = 2*x + 3*y) : 7 ≤ n → 3 ≤ x + y := by omega
    have := upper _ _ _ d0
    have := upper _ _ _ d1
    omega
  rcases range with five | six
  · refine .inr ⟨five, five_shapes hE hn hrev ?_⟩
    intro i
    rw [← counts i]
    have cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
    rcases cases with rfl | rfl | rfl | rfl <;> omega
  · refine .inl ⟨six, six_shapes hE hn hrev ?_ ?_ ?_⟩
    · omega
    · omega
    · rw [← counts, ← counts]
      exact hmax.2.2

end BerkWronskian
