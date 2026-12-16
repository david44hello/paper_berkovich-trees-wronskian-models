-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.FieldTheory.Separable
import Mathlib.RingTheory.Polynomial.Wronskian
import Mathlib.Tactic.LinearCombination

@[expose] public section

open Polynomial

namespace BerkWronskian

/-- Below the characteristic, each irreducible factor has nonzero
derivative. This works without assuming the field perfect. -/
private theorem small_separable {K : Type*} [Field K] [CharP K 17]
    {S : K[X]} (hs : Squarefree S) (hdeg : S.natDegree < 17) :
    IsCoprime S (derivative S) := by
  apply isCoprime_of_irreducible_dvd (fun h => hs.ne_zero h.1)
  intro p hp hdvd
  have sep : p.Separable := by
    rcases separable_or 17 hp with h | ⟨_, q, hq, he⟩
    · exact h
    · have low := natDegree_le_of_dvd hdvd hs.ne_zero
      rw [← he, natDegree_expand] at low
      have := hq.natDegree_pos
      omega
  obtain ⟨q, rfl⟩ := hdvd
  intro hd
  rw [derivative_mul, dvd_add_left (dvd_mul_right p _)] at hd
  exact hp.not_isUnit (hs p (mul_dvd_mul_left p (sep.dvd_of_dvd_mul_left hd)))

/-- A zero logarithmic Wronskian forces another copy of S in the other
polynomial whenever the multiplicity is nonzero in the field. -/
private theorem peel_factor {K : Type*} [Field K] {S B : K[X]} {n : K}
    (sep : IsCoprime S (derivative S)) (hn : n ≠ 0)
    (he : S * derivative B = C n * derivative S * B) : S ∣ B := by
  apply sep.dvd_of_dvd_mul_left
  refine ⟨C n⁻¹ * derivative B, ?_⟩
  calc
    derivative S * B = C n⁻¹ * (C n * derivative S * B) := by
      rw [← mul_assoc, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hn, map_one, one_mul]
    _ = _ := by rw [← he]; ring

theorem lem4_1_s_four_five_proof {K : Type*} [Field K] [CharP K 17] (S A B : K[X])
    (hS : Squarefree S) (hdeg : S.natDegree = 4 ∨ S.natDegree = 5)
    (hA : A.natDegree ≤ 9) (hB : B.natDegree ≤ 8) (h : S ^ 5 = A + X ^ 17 * B) : False := by
  have hB0 : B ≠ 0 := by
    intro hb
    have he : S ^ 5 = A := by simpa [hb] using h
    have := congrArg natDegree he
    rw [natDegree_pow] at this
    omega
  have dB : 17 + B.natDegree ≤ 5 * S.natDegree := by
    have bound := natDegree_sub_le (S ^ 5) A
    have diff : S ^ 5 - A = X ^ 17 * B := by rw [h, add_sub_cancel_left]
    rw [diff, natDegree_mul (pow_ne_zero _ X_ne_zero) hB0, natDegree_X_pow, natDegree_pow] at bound
    omega
  have deriv := congrArg derivative h
  have char17 : (17 : K) = 0 := by grind only
  simp only [derivative_pow, derivative_X, Nat.cast_ofNat, char17, map_zero,
    zero_mul, derivative_mul, map_add, zero_add] at deriv
  have eq : wronskian A B = S ^ 4 * (S * derivative B - C 5 * derivative S * B) := by
    rw [wronskian]
    linear_combination B * deriv - derivative B * h
  have van : wronskian A B = 0 := by
    by_contra hw
    have upper := natDegree_wronskian_lt_add hw
    have hdiv : S ^ 4 ∣ wronskian A B := ⟨_, eq⟩
    have lower := natDegree_le_of_dvd hdiv hw
    rw [natDegree_pow] at lower
    omega
  have first : S * derivative B = C 5 * derivative S * B := by
    rw [eq] at van
    exact sub_eq_zero.mp ((mul_eq_zero.mp van).resolve_left (pow_ne_zero _ hS.ne_zero))
  have sep := small_separable hS (by omega)
  obtain ⟨Q, hQ⟩ := peel_factor sep (by grind only : (5 : K) ≠ 0) first
  have second : S * derivative Q = C 4 * derivative S * Q := by
    rw [hQ, derivative_mul] at first
    apply mul_left_cancel₀ hS.ne_zero
    rw [map_ofNat] at first ⊢
    linear_combination first
  have twice : S ^ 2 ∣ B := by
    rw [hQ, sq]
    exact mul_dvd_mul_left S (peel_factor sep (by grind only : (4 : K) ≠ 0) second)
  have := natDegree_le_of_dvd twice hB0
  rw [natDegree_pow] at this
  omega

end BerkWronskian
