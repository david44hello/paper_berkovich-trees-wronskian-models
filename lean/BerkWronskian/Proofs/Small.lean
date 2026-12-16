-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BerkWronskian.Proofs.Seventeen
import Mathlib.Algebra.Polynomial.Inductions

@[expose] public section

open Polynomial

namespace BerkWronskian

private theorem coeff_shift {K : Type*} [Field K] (p : K[X]) (i n : ℕ) :
    (divX^[n] p).coeff i = p.coeff (i + n) := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', coeff_divX, ih]
    congr 1
    omega

/-- A seventeenth power times a polynomial of degree at most nine has
no terms in the upper seven residue classes of exponents. -/
private theorem gap17 {K : Type*} [Field K] [CharP K 17]
    (P Q : K[X]) (hQ : Q.natDegree ≤ 3) (n : ℕ) (hn : 9 < n % 17) :
    (P ^ 17 * Q ^ 3).coeff n = 0 := by
  have hp : derivative (P ^ 17) = 0 := by
    rw [derivative_pow, Nat.cast_ofNat, show (17 : K) = 0 by grind only, map_zero, zero_mul, zero_mul]
  rw [← expand_contract 17 hp (by decide), coeff_mul]
  apply Finset.sum_eq_zero
  rintro ⟨i, j⟩ hij
  rw [Finset.mem_antidiagonal] at hij
  change i + j = n at hij
  simp only [coeff_expand (by decide : 0 < 17)]
  split
  · rename_i hi
    rw [coeff_eq_zero_of_natDegree_lt (p := Q ^ 3) (by rw [natDegree_pow]; omega), mul_zero]
  · exact zero_mul _

/-- Elimination directly from the four reduced terms, with no restriction
on the degrees of the Frobenius factors. -/
theorem lem4_1_small_proof {K : Type*} [Field K] [CharP K 17] (S : K[X])
    (hS : Squarefree S) (hlo : 2 ≤ S.natDegree) (hhi : S.natDegree ≤ 6)
    (P Q : Fin 4 → K[X]) (c : Fin 4 → K) (hQ : ∀ i, (Q i).natDegree ≤ 3)
    (rel : S ^ 5 = ∑ i, C (c i) * ((P i) ^ 17 * (Q i) ^ 3)) : False := by
  have gap (n : ℕ) (hn : 9 < n % 17) : (S ^ 5).coeff n = 0 := by
    rw [rel, finsetSum_coeff]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [coeff_C_mul, gap17 (P i) (Q i) (hQ i) n hn, mul_zero]
  have lead : (S ^ 5).coeff (5 * S.natDegree) ≠ 0 := by
    rw [← natDegree_pow, ← leadingCoeff]
    exact leadingCoeff_ne_zero.mpr (pow_ne_zero _ hS.ne_zero)
  have residue : 5 * S.natDegree % 17 ≤ 9 := le_of_not_gt (fun h => lead (gap _ h))
  have cases : S.natDegree = 4 ∨ S.natDegree = 5 := by
    by_contra bad
    have : S.natDegree = 2 ∨ S.natDegree = 3 ∨ S.natDegree = 6 := by omega
    rcases this with he | he | he <;> rw [he] at residue <;> contradiction
  let B := divX^[17] (S ^ 5)
  have db : B.natDegree ≤ 8 := by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro n hn
    unfold B
    rw [coeff_shift]
    exact coeff_eq_zero_of_natDegree_lt (by rw [natDegree_pow]; omega)
  let A := S ^ 5 - X ^ 17 * B
  have da : A.natDegree ≤ 9 := by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro n hn
    unfold A B
    rw [coeff_sub, coeff_X_pow_mul']
    split
    · rename_i h
      rw [coeff_shift, Nat.sub_add_cancel h, sub_self]
    · rw [gap n (by omega), sub_zero]
  exact lem4_1_s_four_five_proof S A B hS cases da db (sub_add_cancel _ _).symm

end BerkWronskian
