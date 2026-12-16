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

/-- In a directed triangle the nonconstant unit cannot have zero logarithmic
derivative at the mark of the opposite edge. -/
theorem no_triangle_three (r s t : K)
    (hrs : r ≠ s) (htr : t ≠ r) (hts : t ≠ s)
    (hd : 2 / (t - r) + 3 / (t - s) = 0) : False := by
  field_simp at hd
  grind

/-- At the separate edge of a two-cycle and a single edge the unit ratio
has exponents 2-3 and 3-2. Its logarithmic derivative never vanishes. -/
theorem no_two_cycle_three (r s t : K)
    (hrs : r ≠ s) (htr : t ≠ r) (hts : t ≠ s)
    (hd : 2 / (t - r) + 3 / (t - s) = 3 / (t - r) + 2 / (t - s)) :
    False := by
  field_simp at hd
  grind

/-- At the middle edge of a directed path the derivative forces a midpoint.
The resulting signed ratio would have to equal two. -/
theorem no_path_three (r s t : K)
    (hsr : s ≠ r) (hst : s ≠ t)
    (hd : 2 / (s - r) = 3 / (s - t))
    (hsign : ((r - t) / (s - t)) ^ 9 = 1 ∨ ((r - t) / (s - t)) ^ 9 = -1) :
    False := by
  field_simp at hd
  have midpoint : 2 * s = r + t := by grind only
  have ratio : (r - t) / (s - t) = 2 := by
    field_simp
    grind only
  rw [ratio] at hsign
  grind

end BerkWronskian
