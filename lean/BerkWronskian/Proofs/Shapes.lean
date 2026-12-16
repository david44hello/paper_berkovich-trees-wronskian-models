-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.BigOperators

@[expose] public section

open Finset

namespace BerkWronskian

/-- With labels sorted by decreasing weighted degree the only remaining
choice of labels is the exchange of the two top letters. -/
theorem thm5_graph_shapes_proof (E : Finset (Fin 4 × Fin 4))
    (hE : E.card = 5) (hn : ∀ i, (i, i) ∉ E)
    (deg : Fin 4 → ℕ)
    (hd : ∀ i, deg i = 2 * (E.filter fun e => e.1 = i).card +
      3 * (E.filter fun e => e.2 = i).card)
    (hmax : deg 0 = 8 ∧ deg 1 = 8)
    (hrest : (deg 2 = 7 ∧ deg 3 = 2) ∨ (deg 2 = 6 ∧ deg 3 = 3)) :
    E = {(0, 1), (1, 0), (2, 0), (2, 1), (2, 3)} ∨
    E = {(0, 1), (1, 0), (2, 0), (2, 1), (3, 2)} ∨
    E = {(0, 1), (1, 2), (2, 0), (2, 1), (3, 0)} ∨
    E = {(1, 0), (0, 2), (2, 0), (2, 1), (3, 1)} := by
  let edge (i j : Fin 4) : ℕ := if (i, j) ∈ E then 1 else 0
  have row (i : Fin 4) :
      (E.filter fun e => e.1 = i).card = ∑ j, edge i j := by
    rw [card_eq_sum_ite (subset_univ _), Fintype.sum_prod_type]
    simp only [mem_filter, and_comm]
    simp [edge, ite_and]
  have col (i : Fin 4) :
      (E.filter fun e => e.2 = i).card = ∑ j, edge j i := by
    rw [card_eq_sum_ite (subset_univ _), Fintype.sum_prod_type_right]
    simp only [mem_filter, and_comm]
    simp [edge, ite_and]
  have diagonal (i : Fin 4) : edge i i = 0 := by simp [edge, hn]
  have entry (i j : Fin 4) : (i, j) ∈ E ↔ edge i j = 1 := by simp [edge]
  have bound (i j : Fin 4) : edge i j ≤ 1 := by unfold edge; split <;> decide
  have options : edge 2 0 = 1 ∧ edge 2 1 = 1 ∧
      ((edge 0 1 = 1 ∧ edge 1 0 = 1 ∧ edge 2 3 = 1) ∨
       (edge 0 1 = 1 ∧ edge 1 0 = 1 ∧ edge 3 2 = 1) ∨
       (edge 0 1 = 1 ∧ edge 1 2 = 1 ∧ edge 3 0 = 1) ∨
       (edge 1 0 = 1 ∧ edge 0 2 = 1 ∧ edge 3 1 = 1)) := by
    have d0 := hd 0
    have d1 := hd 1
    have d2 := hd 2
    have d3 := hd 3
    simp only [row, col, Fin.sum_univ_four, diagonal] at d0 d1 d2 d3
    have b01 := bound 0 1
    have b02 := bound 0 2
    have b03 := bound 0 3
    have b10 := bound 1 0
    have b12 := bound 1 2
    have b13 := bound 1 3
    have b20 := bound 2 0
    have b21 := bound 2 1
    have b23 := bound 2 3
    have b30 := bound 3 0
    have b31 := bound 3 1
    have b32 := bound 3 2
    have top (x y : ℕ) (hx : x ≤ 3) (heq : 2 * x + 3 * y = 8) :
        x = 1 ∧ y = 2 := by omega
    have top0 := top _ _ (by omega) (d0.symm.trans hmax.1)
    have top1 := top _ _ (by omega) (d1.symm.trans hmax.2)
    clear d0 d1 hmax
    rcases hrest with ⟨h2, h3⟩ | ⟨h2, h3⟩
    · have noIn : edge 0 3 + edge 1 3 + edge 2 3 = 0 := by omega
      have both : edge 2 0 = 1 ∧ edge 2 1 = 1 := by omega
      refine ⟨both.1, both.2, ?_⟩
      by_cases h : edge 3 2 = 1
      · right; left; omega
      by_cases h' : edge 3 0 = 1
      · right; right; left; omega
      · right; right; right; omega
    · have out : edge 3 0 + edge 3 1 + edge 3 2 = 0 := by omega
      have full : edge 2 0 + edge 2 1 + edge 2 3 = 3 := by omega
      exact ⟨by omega, by omega, .inl ⟨by omega, by omega, by omega⟩⟩
  obtain ⟨e20, e21, opts⟩ := options
  rcases opts with ⟨ea, eb, ec⟩ | ⟨ea, eb, ec⟩ | ⟨ea, eb, ec⟩ | ⟨ea, eb, ec⟩
  · left
    symm
    apply eq_of_subset_of_card_le _ (by rw [hE]; decide)
    simp [insert_subset_iff, entry, ea, eb, ec, e20, e21]
  · right; left
    symm
    apply eq_of_subset_of_card_le _ (by rw [hE]; decide)
    simp [insert_subset_iff, entry, ea, eb, ec, e20, e21]
  · right; right; left
    symm
    apply eq_of_subset_of_card_le _ (by rw [hE]; decide)
    simp [insert_subset_iff, entry, ea, eb, ec, e20, e21]
  · right; right; right
    symm
    apply eq_of_subset_of_card_le _ (by rw [hE]; decide)
    simp [insert_subset_iff, entry, ea, eb, ec, e20, e21]

end BerkWronskian
