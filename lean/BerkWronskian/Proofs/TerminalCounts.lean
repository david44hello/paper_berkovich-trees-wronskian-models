-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.BigOperators

@[expose] public section

open Finset

namespace BerkWronskian.Terminal

/-- The indicator of the oriented edge from i to j. -/
def edge (E : Finset (Fin 4 × Fin 4)) (i j : Fin 4) : ℕ :=
  if (i, j) ∈ E then 1 else 0

variable {E : Finset (Fin 4 × Fin 4)}

theorem entry (i j : Fin 4) : (i, j) ∈ E ↔ edge E i j = 1 := by simp [edge]

theorem bound (i j : Fin 4) : edge E i j ≤ 1 := by unfold edge; split <;> decide

theorem antirev (hrev : ∀ i j, (i, j) ∈ E → (j, i) ∉ E) (i j : Fin 4) :
    edge E i j + edge E j i ≤ 1 := by
  by_cases h : (i, j) ∈ E
  · simp [edge, h, hrev i j h]
  · simpa [edge, h] using (bound (E := E) j i)

def tails (E : Finset (Fin 4 × Fin 4)) (i : Fin 4) : ℕ := ∑ j, edge E i j
def heads (E : Finset (Fin 4 × Fin 4)) (i : Fin 4) : ℕ := ∑ j, edge E j i

theorem diag (hn : ∀ i, (i, i) ∉ E) (i : Fin 4) : edge E i i = 0 := by
  simp [edge, hn]

theorem tails_eq (E : Finset (Fin 4 × Fin 4)) (i : Fin 4) :
    (E.filter fun e => e.1 = i).card = tails E i := by
  rw [card_eq_sum_ite (subset_univ _), Fintype.sum_prod_type]
  simp only [mem_filter, and_comm]
  simp [tails, edge, ite_and]

theorem heads_eq (E : Finset (Fin 4 × Fin 4)) (i : Fin 4) :
    (E.filter fun e => e.2 = i).card = heads E i := by
  rw [card_eq_sum_ite (subset_univ _), Fintype.sum_prod_type_right]
  simp only [mem_filter, and_comm]
  simp [heads, edge, ite_and]

theorem total_tails (E : Finset (Fin 4 × Fin 4)) :
    tails E 0 + tails E 1 + tails E 2 + tails E 3 = E.card := by
  rw [← Fin.sum_univ_four (tails E), card_eq_sum_ite (subset_univ E),
    Fintype.sum_prod_type]
  rfl

theorem total_heads (E : Finset (Fin 4 × Fin 4)) :
    heads E 0 + heads E 1 + heads E 2 + heads E 3 = E.card := by
  rw [← Fin.sum_univ_four (heads E), card_eq_sum_ite (subset_univ E),
    Fintype.sum_prod_type_right]
  rfl

theorem degree_data (deg : Fin 4 → ℕ)
    (hd : ∀ i, deg i = 2 * (E.filter fun e => e.1 = i).card +
      3 * (E.filter fun e => e.2 = i).card) :
    (∀ i, deg i = 2 * tails E i + 3 * heads E i) ∧
      deg 0 + deg 1 + deg 2 + deg 3 = 5 * E.card := by
  simp only [tails_eq, heads_eq] at hd
  refine ⟨hd, ?_⟩
  rw [hd 0, hd 1, hd 2, hd 3]
  have ht := total_tails E
  have hh := total_heads E
  omega

end BerkWronskian.Terminal
