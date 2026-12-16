-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Algebra.CharP.Basic
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.Ring

@[expose] public section

open Polynomial

namespace BerkWronskian

/-- A concrete test point for the reversed-pair Wronskian. At x = 2s - r
the determinant evaluates to 259200 times (s - r)^10, nonzero in
characteristic seventeen. -/
theorem thm3_two_active_proof {K : Type*} [Field K] [CharP K 17] (r s : K) (hrs : r ≠ s) :
    (Matrix.of (fun i j : Fin 4 =>
      derivative^[i.val] (![1, (X - C r) ^ 3, (X - C s) ^ 3, ((X - C r) * (X - C s)) ^ 5] j))).det
      ≠ 0 := by
  intro h
  let z := s - r
  have hz : z ≠ 0 := sub_ne_zero.mpr hrs.symm
  have hr : (2 * s - r) - r = 2 * z := by unfold z; ring
  have hs : (2 * s - r) - s = z := by unfold z; ring
  rw [Matrix.det_succ_column_zero] at h
  simp [Fin.sum_univ_succ, Matrix.det_fin_three, Matrix.submatrix_apply,
    Function.iterate_succ_apply'] at h
  have value := congrArg (eval (2 * s - r)) h
  simp [derivative_pow, derivative_mul, hr, hs] at value
  have he : 259200 * z ^ 10 = 0 := by
    rw [← value]
    ring
  exact (mul_ne_zero (by grind only : (259200 : K) ≠ 0) (pow_ne_zero _ hz)) he

end BerkWronskian
