-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BerkWronskian.Proofs.Arrays
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Data.Fin.Rev
import Mathlib.Tactic.LinearCombination

@[expose] public section

open Finset

namespace BerkWronskian

namespace FiveLabels

/-- Representatives of the signs of the one- and two-label sums of
an ordered dependence with nonnegative middle coordinate. On the walls
of a sign region we may use either adjoining choice. -/
def pattern : Fin 6 → Fin 5 → ℤ :=
  ![![-4, 1, 1, 1, 1], ![-3, -3, 2, 2, 2], ![-5, -3, 2, 2, 4],
    ![-5, -2, 1, 3, 3], ![-5, -1, 2, 2, 2], ![-3, -3, 1, 1, 4]]

def candidates (w : Fin 5 → ℤ) : Finset (Fin 5 × Fin 5 × Fin 5) :=
  flagTriples.filter fun ⟨i, j, k⟩ =>
    ¬ ((0 < w k ∧ 0 < w j + w k ∧ 0 < w i + w j + w k) ∨
       (w k < 0 ∧ w j + w k < 0 ∧ w i + w j + w k < 0))

theorem pattern_sum (n : Fin 6) : ∑ i, pattern n i = 0 := by
  fin_cases n <;> decide

/-- The six finite counts are 24, 30, 29, 28, 27 and 28, respectively. -/
theorem candidate_count (n : Fin 6) : (candidates (pattern n)).card ≤ 30 := by
  fin_cases n <;> decide +kernel

/-- Each strict sign in the model gives a weak inequality for the
corresponding sum of actual coefficients. -/
def respects (x : ℤ) (y : ℚ) : Prop :=
  (0 < x → 0 ≤ y) ∧ (x < 0 → y ≤ 0)


structure Fits (w : Fin 5 → ℤ) (v : Fin 5 → ℚ) : Prop where
  s0 : respects (w 0) (v 0)
  s1 : respects (w 1) (v 1)
  s2 : respects (w 2) (v 2)
  s3 : respects (w 3) (v 3)
  s4 : respects (w 4) (v 4)
  s01 : respects (w 0 + w 1) (v 0 + v 1)
  s02 : respects (w 0 + w 2) (v 0 + v 2)
  s03 : respects (w 0 + w 3) (v 0 + v 3)
  s04 : respects (w 0 + w 4) (v 0 + v 4)
  s12 : respects (w 1 + w 2) (v 1 + v 2)
  s13 : respects (w 1 + w 3) (v 1 + v 3)
  s14 : respects (w 1 + w 4) (v 1 + v 4)
  s23 : respects (w 2 + w 3) (v 2 + v 3)
  s24 : respects (w 2 + w 4) (v 2 + v 4)
  s34 : respects (w 3 + w 4) (v 3 + v 4)

theorem Fits.single {w : Fin 5 → ℤ} {v : Fin 5 → ℚ} (h : Fits w v) (i : Fin 5) :
    respects (w i) (v i) := by
  fin_cases i
  · exact h.s0
  · exact h.s1
  · exact h.s2
  · exact h.s3
  · exact h.s4

theorem Fits.pair {w : Fin 5 → ℤ} {v : Fin 5 → ℚ} (h : Fits w v) (i j : Fin 5)
    (hne : i ≠ j) : respects (w i + w j) (v i + v j) := by
  have ordered (a b : Fin 5) (lt : a < b) : respects (w a + w b) (v a + v b) := by
    fin_cases a <;> fin_cases b <;> try exact (absurd lt (by decide))
    · exact h.s01
    · exact h.s02
    · exact h.s03
    · exact h.s04
    · exact h.s12
    · exact h.s13
    · exact h.s14
    · exact h.s23
    · exact h.s24
    · exact h.s34
  rcases lt_or_gt_of_ne hne with lt | lt
  · exact ordered i j lt
  · rw [add_comm (w i), add_comm (v i)]
    exact ordered j i lt

theorem Fits.triple (n : Fin 6) {v : Fin 5 → ℚ} (h : Fits (pattern n) v)
    (hs : ∑ i, v i = 0) {i j k : Fin 5} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    respects (pattern n i + pattern n j + pattern n k) (v i + v j + v k) := by
  let T : Finset (Fin 5) := {i, j, k}
  have ht : Tᶜ.card = 2 := by
    simp [T, card_compl, hij, hik, hjk]
  obtain ⟨l, m, hlm, he⟩ := card_eq_two.mp ht
  have hw := pattern_sum n
  rw [← T.sum_add_sum_compl, he] at hw hs
  simp [T, hij, hik, hjk, hlm] at hw hs
  obtain ⟨p, q⟩ := h.pair l m hlm
  unfold respects
  constructor <;> intro hsgn
  · have := q (by omega)
    linarith
  · have := p (by omega)
    linarith

set_option maxHeartbeats 1000000 in
/-- The only undecided comparisons after sorting are the signs of
the sums at (0,4), (1,2), (1,3) and (1,4), and the sign at label 1. -/
theorem some_pattern {v : Fin 5 → ℚ} (hm : Monotone v) (h2 : 0 ≤ v 2) (hs : ∑ i, v i = 0) :
    ∃ n, Fits (pattern n) v := by
  have h01 := hm (by decide : (0 : Fin 5) ≤ 1)
  have h12 := hm (by decide : (1 : Fin 5) ≤ 2)
  have h23 := hm (by decide : (2 : Fin 5) ≤ 3)
  have h34 := hm (by decide : (3 : Fin 5) ≤ 4)
  rw [Fin.sum_univ_five] at hs
  by_cases h1 : 0 ≤ v 1
  · refine ⟨0, ?_⟩
    constructor <;> norm_num [respects, pattern] <;> linarith
  by_cases h04 : 0 ≤ v 0 + v 4
  · refine ⟨5, ?_⟩
    constructor <;> norm_num [respects, pattern] <;> linarith
  by_cases h14 : v 1 + v 4 ≤ 0
  · refine ⟨1, ?_⟩
    constructor <;> norm_num [respects, pattern] <;> linarith
  by_cases h13 : v 1 + v 3 ≤ 0
  · refine ⟨2, ?_⟩
    constructor <;> norm_num [respects, pattern] <;> linarith
  by_cases hp : v 1 + v 2 ≤ 0
  · refine ⟨3, ?_⟩
    constructor <;> norm_num [respects, pattern] <;> linarith
  refine ⟨4, ?_⟩
  constructor <;> norm_num [respects, pattern] <;> linarith

end FiveLabels

end BerkWronskian
