-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BerkWronskian.Proofs.Jet
public import BerkWronskian.Proofs.Four
import Mathlib.Tactic.FieldSimp

@[expose] public section

open Polynomial

namespace BerkWronskian

variable {K : Type*} [Field K] [CharP K 5]


/-- Two sources and two sinks, with the four marks in cyclic order.
The unit rates at the four marks contradict the weighted sum identity. -/
theorem square_columns (r s t u : K)
    (hrs : r ≠ s) (hrt : r ≠ t) (hru : r ≠ u) (hst : s ≠ t) (hsu : s ≠ u) (htu : t ≠ u)
    (a b c d : K) (ha : a ≠ 0) (hb : b ≠ 0)
    (rel : C a * ((X - C r)^2 * (X - C s)^2) +
      C b * ((X - C t)^2 * (X - C u)^2) +
      C c * ((X - C r)^3 * (X - C u)^3) +
      C d * ((X - C s)^3 * (X - C t)^3) = 0) : False := by
  have ja (x : K) := (jet2 x r).mul (jet2 x s)
  have jb (x : K) := (jet2 x t).mul (jet2 x u)
  have jc (x : K) := (jet3 x r).mul (jet3 x u)
  have jd (x : K) := (jet3 x s).mul (jet3 x t)
  apply no_square_four r s t u hrs hrt hru hst hsu htu
  · have eq := rate_eq (b := d) (c := a) (d := c) (jb r) (jd r) (ja r) (jc r)
      hb (by simp [sub_eq_zero, hrt, hru]) (by simp) (by simp) (by rw [← rel]; ac_rfl)
    clear * - eq
    simp only [div_eq_mul_inv] at eq ⊢
    grind only
  · have eq := rate_eq (b := c) (c := a) (d := d) (jb s) (jc s) (ja s) (jd s)
      hb (by simp [sub_eq_zero, hst, hsu]) (by simp) (by simp) (by rw [← rel]; ac_rfl)
    clear * - eq
    simp only [div_eq_mul_inv] at eq ⊢
    grind only
  · have eq := rate_eq (b := c) (c := b) (d := d) (ja t) (jc t) (jb t) (jd t)
      ha (by simp [sub_eq_zero, hrt.symm, hst.symm]) (by simp) (by simp) (by rw [← rel]; ac_rfl)
    clear * - eq
    simp only [div_eq_mul_inv] at eq ⊢
    grind only
  · have eq := rate_eq (b := d) (c := b) (d := c) (ja u) (jd u) (jb u) (jc u)
      ha (by simp [sub_eq_zero, hru.symm, hsu.symm]) (by simp) (by simp) (by rw [← rel]; ac_rfl)
    clear * - eq
    simp only [div_eq_mul_inv] at eq ⊢
    grind only

/-- Three tails at the same vertex, with marks normalized to 0,1,b,g. -/
theorem three_tail_columns (b g : K)
    (hb : b ≠ 0) (hg : g ≠ 0) (hb1 : b ≠ 1) (hg1 : g ≠ 1) (hbg : b ≠ g)
    (a₁ a₂ a₃ a₄ : K) (hc₂ : a₂ ≠ 0) (hc₃ : a₃ ≠ 0)
    (rel : C a₁ * (X^2 * (X - C b)^2 * (X - C g)^2) +
      C a₂ * ((X - C 1)^3 * (X - C b)^3) +
      C a₃ * ((X - C 1)^2 * (X - C g)^3) + C a₄ * X^3 = 0) : False := by
  have ja (x : K) := ((jetOrigin x 2 le_rfl).mul (jet2 x b)).mul (jet2 x g)
  have jb (x : K) := (jet3 x 1).mul (jet3 x b)
  have jc (x : K) := (jet2 x 1).mul (jet3 x g)
  have jd (x : K) := jetOrigin x 3 (by decide)
  apply no_three_tail_four b g hb hg hb1 hg1 hbg
  · have eq := rate_eq (b := a₄) (c := a₁) (d := a₃) (jb g) (jd g) (ja g) (jc g)
      hc₂ (by simp [sub_eq_zero, hg1, hbg.symm]) (by simp) (by simp) (by rw [← rel]; ac_rfl)
    clear * - eq
    simp only [Nat.cast_ofNat, div_eq_mul_inv] at eq ⊢
    grind only
  · have eq := rate_eq (b := a₃) (c := a₁) (d := a₄) (jb 0) (jc 0) (ja 0) (jd 0)
      hc₂ (by simp [hb]) (by simp) (by simp) (by rw [← rel]; ac_rfl)
    clear * - eq
    simp [div_eq_mul_inv] at eq ⊢
    grind only
  · have eq := rate_eq (b := a₄) (c := a₁) (d := a₂) (jc b) (jd b) (ja b) (jb b)
      hc₃ (by simp [sub_eq_zero, hb1, hbg]) (by simp) (by simp) (by rw [← rel]; ac_rfl)
    clear * - eq
    simp only [Nat.cast_ofNat, div_eq_mul_inv] at eq ⊢
    grind only

/-- Directed cycle at 0,1,t,u with the signed constraints for the first
two vertices. The derivative equation is obtained from the four columns. -/
theorem cycle_columns (t u : K)
    (ht : t ≠ 0) (hu : u ≠ 0) (ht1 : t ≠ 1) (hu1 : u ≠ 1) (htu : t ≠ u)
    (hs₁ : (1 / t) ^ 4 * ((1 - u) / (t - u)) ^ 9 = 1)
    (hs₂ : ((t - 1) / (u - 1)) ^ 4 * (t / u) ^ 9 = 1)
    (a b c d : K) (hc : c ≠ 0)
    (rel : C a * (X^2 * (X - C u)^3) + C b * (X^3 * (X - C 1)^2) +
      C c * ((X - C 1)^3 * (X - C t)^2) +
      C d * ((X - C t)^3 * (X - C u)^2) = 0) : False := by
  have eq := rate_eq (b := d) (c := a) (d := b)
    ((jet3 0 1).mul (jet2 0 t)) ((jet3 0 t).mul (jet2 0 u))
    ((jetOrigin 0 2 le_rfl).mul (jet3 0 u)) ((jetOrigin 0 3 (by decide)).mul (jet2 0 1))
    hc (by simp [ht]) (by simp) (by simp) (by rw [← rel]; ac_rfl)
  refine no_cycle_four t u ht hu ht1 hu1 htu ?_ hs₁ hs₂
  clear * - eq
  simp [div_eq_mul_inv] at eq ⊢
  grind only

/-- Reversed edges at x,y would give two zeros of a two-pole logarithmic
derivative whose residue at r is nonzero. -/
theorem reversed_four_rates (r s x y a b : K)
    (hrs : r ≠ s) (hxy : x ≠ y)
    (hxr : x ≠ r) (hxs : x ≠ s) (hyr : y ≠ r) (hys : y ≠ s)
    (ha : a ≠ 0)
    (hx : a / (x - r) + b / (x - s) = 0)
    (hy : a / (y - r) + b / (y - s) = 0) : False := by
  field_simp at hx hy
  apply no_reversed_four x y (a + b) (-(a * s + b * r)) hxy <;> grind only

end BerkWronskian
