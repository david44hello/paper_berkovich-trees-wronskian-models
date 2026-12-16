-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

@[expose] public section

open Polynomial

namespace BerkWronskian

variable {K : Type*} [Field K]

/-- At a unit the rate is the logarithmic derivative. At a multiple root
both sides vanish, so one can still multiply such identities. -/
def Jet (x : K) (p : K[X]) (rate : K) : Prop :=
  (derivative p).eval x = rate * p.eval x

theorem Jet.mul {x a b : K} {p q : K[X]} (hp : Jet x p a) (hq : Jet x q b) :
    Jet x (p * q) (a + b) := by
  unfold Jet at *
  rw [derivative_mul, eval_add, eval_mul, eval_mul, hp, hq, eval_mul]
  ring

theorem jetPower (x r : K) (n : ℕ) (hn : 2 ≤ n) :
    Jet x ((X - C r) ^ n) ((n : K) / (x - r)) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
  unfold Jet
  rw [derivative_X_sub_C_pow, eval_mul, eval_C, eval_pow, eval_pow, eval_sub, eval_X, eval_C]
  by_cases he : x = r
  · subst x
    simp
  · rw [show n + 2 - 1 = n + 1 from rfl, pow_succ (x - r) (n + 1)]
    rw [← mul_assoc, mul_right_comm ((_ : K) / (x - r)), div_mul_cancel₀ _ (sub_ne_zero.mpr he)]

theorem jetOrigin (x : K) (n : ℕ) (hn : 2 ≤ n) :
    Jet x (X ^ n) ((n : K) / x) := by
  simpa using jetPower x 0 n hn

theorem jet2 (x r : K) : Jet x ((X - C r) ^ 2) (2 / (x - r)) := by
  simpa using jetPower x r 2 le_rfl

theorem jet3 (x r : K) : Jet x ((X - C r) ^ 3) (3 / (x - r)) := by
  simpa using jetPower x r 3 (by decide)

/-- Evaluate a four-term polynomial identity and its derivative at an edge.
The two missing terms have a double zero, so the unit terms have equal rates. -/
theorem rate_eq {x a b c d la lb lc ld : K} {p q r s : K[X]}
    (jp : Jet x p la) (jq : Jet x q lb) (jr : Jet x r lc) (js : Jet x s ld)
    (ha : a ≠ 0) (hp : p.eval x ≠ 0) (hr : r.eval x = 0) (hs : s.eval x = 0)
    (rel : C a * p + C b * q + C c * r + C d * s = 0) : la = lb := by
  have val := congrArg (eval x) rel
  have der := congrArg (eval x) (congrArg derivative rel)
  unfold Jet at *
  simp only [map_add, derivative_C_mul, map_zero, eval_add, eval_mul, eval_C, eval_zero,
    jp, jq, jr, js, hr, hs, mul_zero, add_zero] at der val
  apply mul_left_cancel₀ (mul_ne_zero ha hp)
  linear_combination der - lb * val

end BerkWronskian
