-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BerkWronskian.Proofs.TerminalCounts

@[expose] public section

open Finset

namespace BerkWronskian

open Terminal

/-- Every active letter has at most one incoming and one outgoing
edge. If the maximum is at most three, there can be at most three edges.
Otherwise it is five, and six edges would force equality of all degrees. -/
private theorem impossible_counts (t x y z p q r : ℕ)
    (hpos : 0 < t) (ht : x + y + z = t)
    (hx : x ≤ 2 ∧ 2*x ≤ p ∧ p ≤ 3*x ∧ (x = 2 → p = 5))
    (hy : y ≤ 2 ∧ 2*y ≤ q ∧ q ≤ 3*y ∧ (y = 2 → q = 5))
    (hz : z ≤ 2 ∧ 2*z ≤ r ∧ r ≤ 3*z ∧ (z = 2 → r = 5))
    (hmax : q ≤ p ∧ r ≤ p)
    (hrh : p + 2 ≤ t + 1) (heq : p = q → q = r → p + 2 ≤ t) : False := by
  by_cases high : x = 2
  · have six : t = 6 := by omega
    have eq := heq (by omega) (by omega)
    omega
  · have few : t ≤ 3 := by omega
    have eq := heq (by omega) (by omega)
    omega

theorem thm4_3_three_active_proof (E : Finset (Fin 4 × Fin 4))
    (hne : 0 < E.card) (hn : ∀ i, (i, i) ∉ E)
    (hstar : ∀ i j, (i, j) ∈ E → i = 3 ∨ j = 3)
    (deg : Fin 4 → ℕ)
    (hd : ∀ i, deg i = 2 * (E.filter fun e => e.1 = i).card +
      3 * (E.filter fun e => e.2 = i).card)
    (hmax : deg 1 ≤ deg 0 ∧ deg 2 ≤ deg 0)
    (hrh : deg 0 + 2 ≤ E.card + 1)
    (heq : deg 0 = deg 1 → deg 1 = deg 2 → deg 0 + 2 ≤ E.card) : False := by
  obtain ⟨counts, _⟩ := degree_data deg hd
  have absent (i j : Fin 4) (hi : i ≠ 3) (hj : j ≠ 3) : edge E i j = 0 := by
    have no : (i, j) ∉ E := fun h => (hstar i j h).elim hi hj
    simp [edge, no]
  have arms (i : Fin 4) (hi : i ≠ 3) :
      tails E i = edge E i 3 ∧ heads E i = edge E 3 i := by
    simp only [tails, heads, Fin.sum_univ_four,
      absent i 0 hi (by decide), absent i 1 hi (by decide), absent i 2 hi (by decide),
      absent 0 i (by decide) hi, absent 1 i (by decide) hi, absent 2 i (by decide) hi,
      zero_add, and_self]
  have each (i : Fin 4) (hi : i ≠ 3) :
      tails E i + heads E i ≤ 2 ∧ 2 * (tails E i + heads E i) ≤ deg i ∧
      deg i ≤ 3 * (tails E i + heads E i) ∧ (tails E i + heads E i = 2 → deg i = 5) := by
    have := counts i
    obtain ⟨out, inn⟩ := arms i hi
    have bout := bound (E := E) i 3
    have bin := bound (E := E) 3 i
    omega
  refine impossible_counts E.card _ _ _ (deg 0) (deg 1) (deg 2) hne ?_
    (each 0 (by decide)) (each 1 (by decide)) (each 2 (by decide)) hmax hrh heq
  have ht := total_tails E
  have t3 : tails E 3 = edge E 3 0 + edge E 3 1 + edge E 3 2 := by
    simp only [tails, Fin.sum_univ_four, diag hn, add_zero]
  rw [(arms 0 (by decide)).2, (arms 1 (by decide)).2, (arms 2 (by decide)).2]
  omega

end BerkWronskian
