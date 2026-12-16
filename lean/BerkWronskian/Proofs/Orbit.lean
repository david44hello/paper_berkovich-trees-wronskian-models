-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Algebra.Field.Basic
public import Mathlib.Algebra.CharZero.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

@[expose] public section

namespace BerkWronskian

/-- No ratio of positive integers is the golden ratio. Replacing (d,b) by
(b,d-b) preserves the equation and decreases the second coordinate. -/
private theorem no_golden (b d : ℕ) (hb : 0 < b) : d^2 ≠ b*d + b^2 := by
  induction b using Nat.strong_induction_on generalizing d with
  | h b ih =>
    intro eq
    have larger : b < d := by
      by_contra! le
      nlinarith [Nat.mul_le_mul_right d le]
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le larger.le
    have smaller : r < b := by
      by_contra! le
      nlinarith [Nat.mul_le_mul_right b le]
    apply ih r smaller b (by omega)
    nlinarith

section
variable {K : Type*} [Field K]

/-- The normalized position pair (x,y) is constrained by the linear
term at its first mark. Moving to the previous chart sends it to
(y/(y-1), y/(y-x)). Eliminating x leaves two equations for adjacent y's. -/
def Step (a b c y z : K) : Prop :=
  (a * z - (b - c)) * (y - 1) = (a - b) * y ∧
  ((b - c) - b * y) * z = (a - b) * y

theorem make_step {a b c x y u v : K}
    (he : (b - c) + (a - b) * x - a * y = 0)
    (he' : (b - c) + (a - b) * u - a * v = 0)
    (hu : (y - 1) * u = y) (hv : (y - x) * v = y) :
    Step a b c y v := by
  constructor
  · linear_combination (1-y) * he' + (a-b) * hu
  · linear_combination v * he + (a-b) * hv

private theorem step_quadratic {a b c y z : K} (h : Step a b c y z) :
    (b*c-a^2)*y^2 + ((a-c)*(b-c) + b*(b-c) + a*(a-b))*y - (b-c)^2 = 0 := by
  linear_combination -((b-c) - b*y) * h.1 + a*(y-1) * h.2

private theorem three_roots (A B C x y z : K) (hc : C ≠ 0)
    (hx : A*x^2 + B*x - C = 0) (hy : A*y^2 + B*y - C = 0)
    (hz : A*z^2 + B*z - C = 0) : x = y ∨ y = z ∨ x = z := by
  by_cases hxy : x = y
  · exact .inl hxy
  by_cases hyz : y = z
  · exact .inr (.inl hyz)
  have p : A * (x + y) + B = 0 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr hxy)
    linear_combination hx - hy
  have q : A * (y + z) + B = 0 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr hyz)
    linear_combination hy - hz
  have hA : A ≠ 0 := by
    intro e
    apply hc
    linear_combination x * p - hx - x*y * e
  right; right
  apply mul_left_cancel₀ hA
  linear_combination p - q

private theorem no_fixed [CharZero K] (a b c : ℕ) (hb : 0 < b)
    (hab : a ≠ b) (hbc : b ≠ c) (y : K)
    (h : Step (a : K) b c y y) : False := by
  have hne : (a : K) - b ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hab)
  have hy : y ≠ 0 := by
    intro hy
    have eq := h.1
    rw [hy] at eq
    have : (b : K) = c := by simpa [sub_eq_zero] using eq
    exact hbc (by exact_mod_cast this)
  have fixed : (b:K) * y = 2*b - (a+c) := by
    apply mul_left_cancel₀ hy
    linear_combination -h.2
  have golden : y^2 - 3*y + 1 = 0 := by
    apply mul_left_cancel₀ hne
    linear_combination h.1 - (y-1) * fixed
  have impossible : ((a:K) + c)^2 = b * ((a:K) + c) + (b:K)^2 := by
    linear_combination (b:K)^2 * golden + ((a:K)+c+b-b*y) * fixed
  exact no_golden b (a+c) hb (by exact_mod_cast impossible)

/-- Three successive steps require a repeated root of a single quadratic.
A two-cycle collapses to a fixed point, which is impossible in characteristic zero. -/
theorem no_three_steps [CharZero K] (a b c : ℕ) (hb : 0 < b) (hc : 0 < c)
    (hab : a ≠ b) (hbc : b ≠ c) (w x y z : K)
    (h1 : Step (a:K) b c w x) (h2 : Step (a:K) b c x y) (h3 : Step (a:K) b c y z) : False := by
  have hn : (b:K) - c ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hbc)
  rcases three_roots _ _ _ w x y (pow_ne_zero 2 hn)
    (step_quadratic h1) (step_quadratic h2) (step_quadratic h3) with e | e | e
  · subst x
    exact no_fixed a b c hb hab hbc w h1
  · subst y
    exact no_fixed a b c hb hab hbc x h2
  · subst y
    have same : w = x := by
      apply mul_left_cancel₀ (by exact_mod_cast hc.ne' : (c:K) ≠ 0)
      linear_combination h1.1 - h2.1
    subst x
    exact no_fixed a b c hb hab hbc w h1

end

end BerkWronskian
