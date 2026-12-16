-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Algebra.CharP.Basic
public import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.ReduceModChar

@[expose] public section

namespace BerkWronskian

variable {K : Type*} [Field K] [CharP K 5]

/-- The two roots of the complementary logarithmic derivative at the reversed pair. -/
theorem reversed_pair (w u v h : K)
    (_hw : w ≠ 0) (hu : u ≠ 0) (hv : v ≠ 0) (huv : u ≠ v)
    (hu1 : u ≠ 1) (hv1 : v ≠ 1) (huw : u ≠ w) (hvw : v ≠ w)
    (hh : h = 2 ∨ h = 3)
    (huEq : 1 / (u - 1) + 1 / (u - w) + h / u = 0)
    (hvEq : 1 / (v - 1) + 1 / (v - w) + h / v = 0) :
    h = 2 ∧ u + v = 2 * (1 + w) ∧ u * v = 3 * w := by
  field_simp at huEq hvEq
  rcases hh with rfl | rfl <;> grind

/-- The low letter meets the third letter. The equations come from the two
reversed edges, the low edge and the edge normalized to one. -/
theorem no_five_meet_third (w u v h : K)
    (hw : w ≠ 0) (hu : u ≠ 0) (hv : v ≠ 0) (huv : u ≠ v)
    (hw1 : w ≠ 1) (hu1 : u ≠ 1) (hv1 : v ≠ 1) (huw : u ≠ w) (hvw : v ≠ w)
    (hh : h = 2 ∨ h = 3)
    (huEq : 1 / (u - 1) + 1 / (u - w) + h / u = 0)
    (hvEq : 1 / (v - 1) + 1 / (v - w) + h / v = 0)
    (hzero : -3 + 3 / w + 1 / u - 1 / v = 0)
    (hone : 3 / (1 - w) + 3 / (1 - u) + 2 / (1 - v) - (5 - h) = 0) :
    False := by
  obtain ⟨rfl, hsum, hprod⟩ :=
    reversed_pair w u v h hw hu hv huv hu1 hv1 huw hvw hh huEq hvEq
  field_simp at hzero
  have hdiff : v - u = 1 - w := by grind only
  have hu' : 2 * u = 1 + 3 * w := by grind only
  have hv' : 2 * v = 3 + w := by grind only
  have hroot : w ^ 2 + w + 1 = 0 := by grind only
  field_simp [Ne.symm hw1, Ne.symm hu1, Ne.symm hv1] at hone
  grind only

/-- The low letter meets a top letter. The two roots of the complementary
logarithmic derivative would be equal. -/
theorem no_five_meet_top (t u v : K)
    (ht : t ≠ 0) (hu : u ≠ 0) (hv : v ≠ 0) (htv : t ≠ v)
    (ht1 : t ≠ 1) (hv1 : v ≠ 1) (htu : t ≠ u) (hvu : v ≠ u)
    (htEq : 1 / t + 3 / (t - 1) + 2 / (t - u) = 0)
    (hvEq : 1 / v + 3 / (v - 1) + 2 / (v - u) = 0)
    (hzero : -1 / t - 3 / u + 1 / v + 2 = 0) :
    False := by
  field_simp at htEq hvEq hzero
  have hsum : t + v = 3 - u := by grind only
  have hprod : t * v = u := by grind only
  have hdiff : t - v = 3 - 2 * u := by grind only
  grind only

end BerkWronskian
