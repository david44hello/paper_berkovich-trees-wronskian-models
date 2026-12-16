-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Algebra.CharP.Basic
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Data.Nat.Factorial.Cast
import Mathlib.Algebra.Polynomial.Degree.Domain
import Mathlib.Tactic.LinearCombination

@[expose] public section

open Polynomial

namespace BerkWronskian

section
variable {K : Type*} [Field K]

/-- Multiplying the derivative of order k by X^k puts the leading
coefficients of a Wronskian column on a common degree. -/
private noncomputable def scaled (P : K[X]) (k : ℕ) := X ^ k * derivative^[k] P

private theorem scaled_le (P : K[X]) (k : ℕ) : (scaled P k).natDegree ≤ P.natDegree := by
  by_cases h : P.natDegree < k
  · simp [scaled, iterate_derivative_eq_zero h]
  apply natDegree_mul_le.trans
  rw [natDegree_X_pow]
  have := natDegree_iterate_derivative P k
  omega

private theorem scaled_coeff (P : K[X]) (k : ℕ) :
    (scaled P k).coeff P.natDegree = (P.natDegree.descFactorial k : K) * P.leadingCoeff := by
  unfold scaled
  rw [coeff_X_pow_mul']
  split
  · rename_i hk
    rw [coeff_iterate_derivative, Nat.sub_add_cancel hk, nsmul_eq_mul, coeff_natDegree]
  · rename_i hk
    rw [Nat.descFactorial_of_lt (lt_of_not_ge hk), Nat.cast_zero, zero_mul]

private theorem triple_coeff (P Q R : K[X]) (i j k : ℕ) :
    (scaled P i * scaled Q j * scaled R k).coeff (P.natDegree + Q.natDegree + R.natDegree) =
    ((P.natDegree.descFactorial i : K) * P.leadingCoeff) *
      ((Q.natDegree.descFactorial j : K) * Q.leadingCoeff) *
      ((R.natDegree.descFactorial k : K) * R.leadingCoeff) := by
  rw [coeff_mul_add_eq_of_natDegree_le
      (natDegree_mul_le_of_le (scaled_le P i) (scaled_le Q j)) (scaled_le R k),
    coeff_mul_add_eq_of_natDegree_le (scaled_le P i) (scaled_le Q j),
    scaled_coeff, scaled_coeff, scaled_coeff]

private theorem cast_three (n : ℕ) :
    (n.descFactorial 3 : K) = (n - 2 : K) * (n * (n - 1)) := by
  rcases n with _ | _ | n
  · simp [Nat.descFactorial]
  · simp [Nat.descFactorial]
  rw [Nat.descFactorial_succ, Nat.cast_mul, Nat.cast_sub (by omega : 2 ≤ n + 2),
    Nat.cast_two, Nat.cast_descFactorial_two]

private theorem top_nonzero [CharP K 17] (P Q R : K[X])
    (hp : 0 < P.natDegree) (hpq : P.natDegree < Q.natDegree)
    (hqr : Q.natDegree < R.natDegree) (hr : R.natDegree < 17) :
    P.leadingCoeff * Q.leadingCoeff * R.leadingCoeff *
      (P.natDegree : K) * Q.natDegree * R.natDegree *
      (Q.natDegree - P.natDegree : K) * (R.natDegree - P.natDegree : K) *
      (R.natDegree - Q.natDegree : K) ≠ 0 := by
  have nz (m : ℕ) (hm : 0 < m) (hl : m < 17) : (m : K) ≠ 0 :=
    fun he => Nat.not_dvd_of_pos_of_lt hm hl ((CharP.cast_eq_zero_iff K 17 m).mp he)
  have dnz (x y : ℕ) (hxy : y < x) (hx : x < 17) : (x - y : K) ≠ 0 := by
    rw [← Nat.cast_sub hxy.le]
    exact nz _ (by omega) (by omega)
  have lead (f : K[X]) (hf : 0 < f.natDegree) : f.leadingCoeff ≠ 0 :=
    leadingCoeff_ne_zero.mpr (fun he => by simp [he] at hf)
  repeat' apply mul_ne_zero
  all_goals first | apply lead | apply dnz | apply nz
  all_goals omega

/-- Nonvanishing by the leading Vandermonde, with one constant column. -/
private theorem distinct_degrees [CharP K 17] (P Q R : K[X])
    (hp : 0 < P.natDegree) (hpq : P.natDegree < Q.natDegree)
    (hqr : Q.natDegree < R.natDegree) (hr : R.natDegree < 17) :
    (Matrix.of (fun i j : Fin 4 => derivative^[i.val] (![P, 1, Q, R] j))).det ≠ 0 := by
  intro h
  rw [Matrix.det_succ_column _ 1] at h
  simp [Fin.sum_univ_succ, Matrix.det_fin_three, Matrix.submatrix_apply,
    Function.iterate_succ_apply', show (1 : Fin 4).succAbove (2 : Fin 3) = 3 from rfl] at h
  have hz :
      scaled P 1 * scaled Q 2 * scaled R 3 - scaled P 1 * scaled Q 3 * scaled R 2 -
      scaled P 2 * scaled Q 1 * scaled R 3 + scaled P 3 * scaled Q 1 * scaled R 2 +
      scaled P 2 * scaled Q 3 * scaled R 1 - scaled P 3 * scaled Q 2 * scaled R 1 = 0 := by
    simp only [scaled, Function.iterate_succ_apply', Function.iterate_zero_apply]
    linear_combination -(X^6) * h
  have hc := congrArg (fun p : K[X] => p.coeff (P.natDegree + Q.natDegree + R.natDegree)) hz
  simp only [coeff_add, coeff_sub, coeff_zero, triple_coeff, Nat.descFactorial_one,
    Nat.cast_descFactorial_two, cast_three] at hc
  apply top_nonzero P Q R hp hpq hqr hr
  linear_combination hc

end

theorem thm3_three_active_proof {K : Type*} [Field K] [CharP K 17] (S H : K[X])
    (hs : S.natDegree = 2 ∨ S.natDegree = 3)
    (hlo : 1 ≤ H.natDegree) (hhi : H.natDegree ≤ 5) :
    (Matrix.of (fun i j : Fin 4 =>
      derivative^[i.val] (![H, 1, S ^ 3, S ^ 5] j))).det ≠ 0 := by
  apply distinct_degrees H (S ^ 3) (S ^ 5) hlo
  all_goals simp only [natDegree_pow]; omega

end BerkWronskian
