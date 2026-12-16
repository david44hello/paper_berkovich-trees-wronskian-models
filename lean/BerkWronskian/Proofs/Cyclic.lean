-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BerkWronskian.Proofs.Jet
public import BerkWronskian.Proofs.Orbit
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

@[expose] public section

open Polynomial

namespace BerkWronskian

/-- Vanishing of the four finite logarithmic derivatives gives three
successive transitions, one in each consecutive pair of charts. -/
private theorem no_rates {K : Type*} [Field K] [CharZero K] (x y : K)
    (hx : x ≠ 0) (hy : y ≠ 0) (hx1 : x ≠ 1) (hy1 : y ≠ 1) (hxy : x ≠ y)
    (a b c : ℕ) (hb : 0 < b) (hc : 0 < c) (hab : a ≠ b) (hbc : b ≠ c)
    (zero : (c:K) / (0-1) + (b:K) / (0-x) + (a:K) / (0-y) =
      (c:K) / (0-x) + (b:K) / (0-y))
    (one : (c:K) / (1-x) + (b:K) / (1-y) = (a:K) / 1 + (c:K) / (1-y))
    (third : (a:K) / x + (c:K) / (x-y) = (b:K) / x + (a:K) / (x-1))
    (last : (b:K) / y + (a:K) / (y-1) = (c:K) / y + (b:K) / (y-1) + (a:K) / (y-x)) :
    False := by
  let x₁ := y/(y-1)
  let y₁ := y/(y-x)
  let x₂ := y/x
  let y₂ := (y-1)/(x-1)
  let x₃ := (y-1)/(y-x)
  let y₃ := x*(y-1)/(y-x)
  let x₄ := x*(y-1)/(y*(x-1))
  let y₄ := x/(x-1)
  have e₁ : (b:K) - c + (a-b : K)*x₁ - a*y₁ = 0 := by
    unfold x₁ y₁
    field_simp [hxy.symm] at last ⊢
    clear * - last
    grind only
  have e₂ : (b:K) - c + (a-b : K)*x₂ - a*y₂ = 0 := by
    unfold x₂ y₂
    field_simp at third ⊢
    clear * - third
    grind only
  have e₃ : (b:K) - c + (a-b : K)*x₃ - a*y₃ = 0 := by
    unfold x₃ y₃
    field_simp [hx1.symm, hy1.symm, hxy.symm] at one ⊢
    clear * - one
    grind only
  have e₄ : (b:K) - c + (a-b : K)*x₄ - a*y₄ = 0 := by
    unfold x₄ y₄
    simp only [zero_sub, div_neg, div_one] at zero
    field_simp at zero ⊢
    clear * - zero
    grind only
  apply no_three_steps a b c hb hc hab hbc y₁ y₂ y₃ y₄
  · apply make_step e₁ e₂
    all_goals simp only [x₁, y₁, x₂, y₂]
    all_goals field_simp [hxy.symm]
    all_goals ring
  · apply make_step e₂ e₃
    all_goals simp only [x₂, y₂, x₃, y₃]
    all_goals field_simp [hxy.symm]
    all_goals ring
  · apply make_step e₃ e₄
    all_goals simp only [x₃, y₃, x₄, y₄]
    all_goals field_simp [hxy.symm]
    all_goals ring

private theorem five_rates {K : Type*} [Field K] {x a b c d e l₁ l₂ l₃ l₄ l₅ : K}
    {p q r s t : K[X]}
    (jp : Jet x p l₁) (jq : Jet x q l₂) (jr : Jet x r l₃) (js : Jet x s l₄)
    (jt : Jet x t l₅)
    (ha : a ≠ 0) (hp : p.eval x ≠ 0) (hr : r.eval x = 0) (hs : s.eval x = 0)
    (ht : t.eval x = 0)
    (rel : C a * p + C b * q + C c * r + C d * s + C e * t = 0) : l₁ = l₂ := by
  have val := congrArg (eval x) rel
  have der := congrArg (eval x) (congrArg derivative rel)
  unfold Jet at *
  simp only [map_add, derivative_C_mul, map_zero, eval_add, eval_mul, eval_C, eval_zero,
    jp, jq, jr, js, jt, hr, hs, ht, mul_zero, add_zero] at der val
  apply mul_left_cancel₀ (mul_ne_zero ha hp)
  linear_combination der - l₂ * val

/-- Only the inequalities between consecutive positive orders are needed
for the derivative argument. -/
theorem cyclic_five_consecutive {K : Type*} [Field K] [CharZero K] (x y : K)
    (hx : x ≠ 0) (hy : y ≠ 0) (hx1 : x ≠ 1) (hy1 : y ≠ 1) (hxy : x ≠ y)
    (a b c : ℕ) (ha : 2 ≤ a) (hb : 2 ≤ b) (hc : 2 ≤ c)
    (hab : a ≠ b) (hbc : b ≠ c)
    (u₀ u₁ u₂ u₃ u₄ : K) (h₁ : u₁ ≠ 0) (h₂ : u₂ ≠ 0) (h₃ : u₃ ≠ 0) (h₄ : u₄ ≠ 0)
    (rel : C u₀ * (X^c * (X - C 1)^b * (X - C x)^a) +
      C u₁ * ((X - C 1)^c * (X - C x)^b * (X - C y)^a) +
      C u₂ * ((X - C x)^c * (X - C y)^b) +
      C u₃ * (X^a * (X - C y)^c) + C u₄ * (X^b * (X - C 1)^a) = 0) : False := by
  have ha0 : a ≠ 0 := by omega
  have hb0 : b ≠ 0 := by omega
  have hc0 : c ≠ 0 := by omega
  have j₀ (z : K) := ((jetOrigin z c hc).mul (jetPower z 1 b hb)).mul (jetPower z x a ha)
  have j₁ (z : K) := ((jetPower z 1 c hc).mul (jetPower z x b hb)).mul (jetPower z y a ha)
  have j₂ (z : K) := (jetPower z x c hc).mul (jetPower z y b hb)
  have j₃ (z : K) := (jetOrigin z a ha).mul (jetPower z y c hc)
  have j₄ (z : K) := (jetOrigin z b hb).mul (jetPower z 1 a ha)
  apply no_rates x y hx hy hx1 hy1 hxy a b c (by omega) (by omega) hab hbc
  · exact five_rates (b := u₂) (c := u₀) (d := u₃) (e := u₄)
      (j₁ 0) (j₂ 0) (j₀ 0) (j₃ 0) (j₄ 0) h₁ (by simp [hx, hy])
      (by simp [zero_pow hc0]) (by simp [zero_pow ha0]) (by simp [zero_pow hb0])
      (by rw [← rel]; ac_rfl)
  · exact five_rates (b := u₃) (c := u₀) (d := u₁) (e := u₄)
      (j₂ 1) (j₃ 1) (j₀ 1) (j₁ 1) (j₄ 1) h₂ (by simp [sub_eq_zero, hx1.symm, hy1.symm])
      (by simp [zero_pow hb0]) (by simp [zero_pow hc0]) (by simp [zero_pow ha0])
      (by rw [← rel]; ac_rfl)
  · exact five_rates (b := u₄) (c := u₀) (d := u₁) (e := u₂)
      (j₃ x) (j₄ x) (j₀ x) (j₁ x) (j₂ x) h₃ (by simp [sub_eq_zero, hx, hxy])
      (by simp [zero_pow ha0]) (by simp [zero_pow hb0]) (by simp [zero_pow hc0])
      (by rw [← rel]; ac_rfl)
  · exact five_rates (b := u₀) (c := u₁) (d := u₂) (e := u₃)
      (j₄ y) (j₀ y) (j₁ y) (j₂ y) (j₃ y) h₄ (by simp [sub_eq_zero, hy, hy1])
      (by simp [zero_pow ha0]) (by simp [zero_pow hb0]) (by simp [zero_pow hc0])
      (by rw [← rel]; ac_rfl)

/-- The strict cyclic five-mark arrays at infinity, zero, one, x and y. -/
theorem thm2_2_cyclic_five_proof {K : Type*} [Field K] [CharZero K] (x y : K)
    (hx : x ≠ 0) (hy : y ≠ 0) (hx1 : x ≠ 1) (hy1 : y ≠ 1) (hxy : x ≠ y)
    (a b c : ℕ) (ha : 2 ≤ a) (hb : 2 ≤ b) (hc : 2 ≤ c)
    (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c)
    (u₀ u₁ u₂ u₃ u₄ : K) (h₁ : u₁ ≠ 0) (h₂ : u₂ ≠ 0) (h₃ : u₃ ≠ 0) (h₄ : u₄ ≠ 0)
    (rel : C u₀ * (X^c * (X - C 1)^b * (X - C x)^a) +
      C u₁ * ((X - C 1)^c * (X - C x)^b * (X - C y)^a) +
      C u₂ * ((X - C x)^c * (X - C y)^b) +
      C u₃ * (X^a * (X - C y)^c) + C u₄ * (X^b * (X - C 1)^a) = 0) : False := by
  -- Of the three strictness conditions, the two consecutive ones suffice.
  have strict : a ≠ b ∧ b ≠ c ∧ a ≠ c := ⟨hab, hbc, hac⟩
  exact cyclic_five_consecutive x y hx hy hx1 hy1 hxy a b c ha hb hc strict.1 strict.2.1
    u₀ u₁ u₂ u₃ u₄ h₁ h₂ h₃ h₄ rel

end BerkWronskian
