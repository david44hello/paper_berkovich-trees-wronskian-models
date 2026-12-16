-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Algebra.CharP.Basic
import Mathlib.Algebra.CharP.Lemmas
public import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.ReduceModChar

@[expose] public section

namespace BerkWronskian

variable {K : Type*} [Field K] [CharP K 5]

/-- Two roots of a numerator of degree at most one force both coefficients to vanish. -/
theorem no_reversed_four (x y a b : K)
    (hxy : x ≠ y) (hn : a ≠ 0 ∨ b ≠ 0)
    (hx : a * x + b = 0) (hy : a * y + b = 0) : False := by
  grind

/-- The square with two sources and two sinks has no solution to its four
logarithmic derivative equations. -/
theorem no_square_four (r s t u : K)
    (hrs : r ≠ s) (hrt : r ≠ t) (hru : r ≠ u) (hst : s ≠ t) (hsu : s ≠ u) (htu : t ≠ u)
    (hr : 2 / (r - s) + 2 / (r - u) - 1 / (r - t) = 0)
    (hs : 2 / (s - t) + 2 / (s - r) - 1 / (s - u) = 0)
    (ht : 2 / (t - u) + 2 / (t - s) - 1 / (t - r) = 0)
    (hu : 2 / (u - r) + 2 / (u - t) - 1 / (u - s) = 0) : False := by
  have term (a b : K) (hab : a ≠ b) : a / (a - b) + b / (b - a) = 1 := by
    field_simp [Ne.symm hab]
    ring
  have impossible : (6 : K) = 0 := by
    simp only [div_eq_mul_inv] at hr hs ht hu term
    linear_combination r * hr + s * hs + t * ht + u * hu -
      2 * term r s hrs - 2 * term s t hst - 2 * term t u htu - 2 * term r u hru +
      term r t hrt + term s u hsu
  grind

/-- The configuration with three tails at one vertex has no solution. -/
theorem no_three_tail_four (b g : K)
    (hb : b ≠ 0) (hg : g ≠ 0) (hb1 : b ≠ 1) (hg1 : g ≠ 1) (hbg : b ≠ g)
    (hatG : 1 / (g - b) + 1 / (g - 1) - 1 / g = 0)
    (hatZero : -3 / b - 1 + 3 / g = 0)
    (hatB : 3 / (b - g) + 2 / (b - 1) - 3 / b = 0) : False := by
  field_simp [Ne.symm hbg] at hatG hatZero hatB
  grind only

/-- Three consecutive values of an affine denominator L have arithmetic
mean at the middle point. If their 26th powers agree, L is constant:
the quadratic obtained by multiplying L by its 25th power has zero
leading coefficient in characteristic five. -/
theorem affine_constant_26 (x y z : K)
    (hmid : x + z = y + y) (hxy : x ^ 26 = y ^ 26) (hzy : z ^ 26 = y ^ 26) :
    x = z := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have h25 : x ^ 25 + z ^ 25 = y ^ 25 + y ^ 25 := by
    change x ^ 5 ^ 2 + z ^ 5 ^ 2 = y ^ 5 ^ 2 + y ^ 5 ^ 2
    rw [← add_pow_expChar_pow (p := 5), hmid, add_pow_expChar_pow (p := 5)]
  have van : (x - z) ^ 26 = 0 := by
    rw [pow_succ, show (x - z) ^ 25 = x ^ 25 - z ^ 25 from
      sub_pow_expChar_pow (p := 5) x z 2]
    linear_combination 2 * hxy + 2 * hzy - (x + z) * h25 - (2 * y ^ 25) * hmid
  exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero van)

private theorem cycle_powers (t : K)
    (ht : t ^ 13 = 2) (hs : (3 * t - 1) ^ 13 = 2) : False := by
  have hz : (3 : K) ^ 13 = -2 := by grind only
  have same (x y : K) (eq : x ^ 13 = y ^ 13 ∨ x ^ 13 = -y ^ 13) :
      x ^ 26 = y ^ 26 := by
    rw [show 26 = 13 * 2 from rfl, pow_mul, pow_mul]
    rcases eq with eq | eq <;> rw [eq]
    exact neg_sq _
  have hc : t = 3 := by
    apply affine_constant_26 t (3 * t - 1) 3
    · clear ht hs hz
      grind
    · exact same _ _ (.inl (ht.trans hs.symm))
    · exact same _ _ (.inr (by rw [hz, hs]))
  rw [hc, hz] at ht
  clear hs
  grind

/-- Normalize the first two cyclic positions to zero and one. The derivative
at zero and just two successive signed ratios already give a contradiction. -/
theorem no_cycle_four (t u : K)
    (ht : t ≠ 0) (hu : u ≠ 0) (ht1 : t ≠ 1) (hu1 : u ≠ 1) (htu : t ≠ u)
    (hd : -3 + 1 / t + 2 / u = 0)
    (ha : (1 / t) ^ 4 * ((1 - u) / (t - u)) ^ 9 = 1)
    (hb : ((t - 1) / (u - 1)) ^ 4 * (t / u) ^ 9 = 1) : False := by
  field_simp at hd
  have ratio : (1 - u) / (t - u) = 2 / t := by
    field_simp
    grind only
  have ratio' : (t - 1) / (u - 1) = 1 - 3 * t := by
    field_simp
    grind only
  have ratio'' : t / u = (3 * t - 1) * 3 := by
    field_simp
    grind only
  rw [ratio] at ha
  rw [ratio', ratio''] at hb
  field_simp at ha
  clear ratio ratio' ratio'' hd
  have ht13 : t ^ 13 = 2 := by
    clear hb
    grind only
  have hs13 : (3 * t - 1) ^ 13 = 2 := by
    clear ha ht13
    rw [← neg_sub (3 * t) 1] at hb
    generalize 3 * t - 1 = d at *
    grind only
  exact cycle_powers t ht13 hs13

end BerkWronskian
