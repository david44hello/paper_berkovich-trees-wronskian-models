-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

@[expose] public section

open Polynomial

namespace BerkWronskian

/-- The jets of the five columns at zero and one force incompatible
conditions on w. These two computations avoid changing coordinates again. -/
theorem thm2_2_four_columns_proof {K : Type*} [Field K] [CharZero K] (w : K)
    (hw : w ≠ 0) (hw1 : w ≠ 1) (a : ℕ) (ha : a = 1 ∨ a = 2)
    (b₀ b₁ b₂ b₃ b₄ : K) (h₀ : b₀ ≠ 0)
    (rel : C b₀ * (X - C w) ^ a + C b₁ * X ^ (12 - a) +
      C b₂ * (X ^ a * (X - C 1) ^ (12 - a)) +
      C b₃ * ((X - C 1) ^ a * (X - C w) ^ (12 - a)) +
      C b₄ * (X ^ 3 * (X - C 1) ^ 3 * (X - C w) ^ 3) = 0) : False := by
  have z := congrArg (eval (0 : K)) rel
  have o := congrArg (eval (1 : K)) rel
  have dz := congrArg (eval (0 : K)) (congrArg derivative rel)
  have do' := congrArg (eval (1 : K)) (congrArg derivative rel)
  rcases ha with rfl | rfl
  · have ddz := congrArg (eval (0 : K)) (congrArg derivative (congrArg derivative rel))
    have ddo := congrArg (eval (1 : K)) (congrArg derivative (congrArg derivative rel))
    norm_num [derivative_mul, derivative_pow] at z o dz do' ddz ddo
    have zcond : w ^ 2 + 9 * w - 5 = 0 := by
      apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (by norm_num : (22 : K) ≠ 0) hw) h₀)
      linear_combination -(22*w^2 + 220*w - 110) * z - w^2 * ddz - 22*w^2 * dz
    have ocond : 5 * w ^ 2 + w - 5 = 0 := by
      apply mul_left_cancel₀ (mul_ne_zero (by norm_num : (22 : K) ≠ 0) h₀)
      linear_combination 22 * do' - (1-w) * ddo - (132 + 110 * w) * o
    have he : (340 : K) = 0 := by
      linear_combination (55*w + 36) * zcond - (11*w + 104) * ocond
    norm_num at he
  · norm_num [derivative_mul, derivative_pow] at z o dz do'
    have zcond : 2 * w + 8 = 0 := by
      apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 2 hw) h₀)
      linear_combination w * dz + (2*w + 10) * z
    have ocond : 10 * w - 8 = 0 := by
      apply mul_left_cancel₀ (mul_ne_zero (sub_ne_zero.mpr hw1.symm) h₀)
      linear_combination do' - 10 * o
    have he : (48 : K) = 0 := by linear_combination 5 * zcond - ocond
    norm_num at he

end BerkWronskian
