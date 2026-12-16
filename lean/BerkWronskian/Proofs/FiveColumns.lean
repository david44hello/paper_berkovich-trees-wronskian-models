-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BerkWronskian.Proofs.Jet
public import BerkWronskian.Proofs.Five
import Mathlib.Tactic.LinearCombination

@[expose] public section

open Polynomial

namespace BerkWronskian

variable {K : Type*} [Field K] [CharP K 5]

omit [CharP K 5] in
private theorem paired_zero {a b p q : K} (val : a * p + b * q = 0)
    (hp : p ≠ 0) (hq : q ≠ 0) : a = 0 ↔ b = 0 := by
  constructor
  · intro ha
    simpa [ha, hq] using val
  · intro hb
    simpa [hb, hp] using val

/-- Five-edge graph with the low edge meeting the third letter. No
nontrivial polynomial relation exists for either orientation at zero. -/
theorem independent_five_third (w u v : K) (h : ℕ)
    (hw : w ≠ 0) (hu : u ≠ 0) (hv : v ≠ 0) (huv : u ≠ v)
    (hw1 : w ≠ 1) (hu1 : u ≠ 1) (hv1 : v ≠ 1) (huw : u ≠ w) (hvw : v ≠ w)
    (hh : h = 2 ∨ h = 3) (a b c d : K)
    (rel : C a * ((X - C 1)^3 * (X - C u)^2 * (X - C v)^3) +
      C b * ((X - C w)^3 * (X - C u)^3 * (X - C v)^2) +
      C c * (X^h * (X - C 1)^2 * (X - C w)^2) + C d * X^(5 - h) = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 := by
  have h2 : 2 ≤ h := by omega
  have hD : 2 ≤ 5 - h := by omega
  have h0 : h ≠ 0 := by omega
  have h0' : 5 - h ≠ 0 := by omega
  have hab : a = 0 ↔ b = 0 := by
    have val := congrArg (eval (0 : K)) rel
    simp [zero_pow h0, zero_pow h0'] at val
    exact paired_zero val (by simp [hu, hv]) (by simp [hw, hu, hv])
  have hbd : b = 0 ↔ d = 0 := by
    have val := congrArg (eval (1 : K)) rel
    simp at val
    exact paired_zero (q := 1) (by simpa using val)
      (by simp [sub_eq_zero, Ne.symm hw1, Ne.symm hu1, Ne.symm hv1]) one_ne_zero
  have hcd : c = 0 ↔ d = 0 := by
    have val := congrArg (eval u) rel
    simp at val
    exact paired_zero val (by simp [hu, sub_eq_zero, hu1, huw]) (by simp [hu])
  by_cases ha : a = 0
  · exact ⟨ha, hab.mp ha, hcd.mpr (hbd.mp (hab.mp ha)), hbd.mp (hab.mp ha)⟩
  have hb := mt hab.mpr ha
  have hc := mt hcd.mp (mt hbd.mpr hb)
  have ja (x : K) := ((jet3 x 1).mul (jet2 x u)).mul (jet3 x v)
  have jb (x : K) := ((jet3 x w).mul (jet3 x u)).mul (jet2 x v)
  have jc (x : K) := ((jetOrigin x h h2).mul (jet2 x 1)).mul (jet2 x w)
  have jd (x : K) := jetOrigin x (5 - h) hD
  have other (x : K) (hx : x = u ∨ x = v) (hx0 : x ≠ 0) (hx1 : x ≠ 1) (hxw : x ≠ w) :
      1 / (x - 1) + 1 / (x - w) + (h : K) / x = 0 := by
    have eq := rate_eq (a := c) (b := d) (c := a) (d := b) (jc x) (jd x) (ja x) (jb x)
      hc (by simp [hx0, sub_eq_zero, hx1, hxw])
      (by rcases hx with rfl | rfl <;> simp) (by rcases hx with rfl | rfl <;> simp)
      (by rw [← rel]; ac_rfl)
    rw [Nat.cast_sub (by omega : h ≤ 5), Nat.cast_ofNat] at eq
    simp only [div_eq_mul_inv] at eq ⊢
    clear * - eq
    grind
  exfalso
  apply no_five_meet_third w u v (h : K) hw hu hv huv hw1 hu1 hv1 huw hvw
    (by rcases hh with rfl | rfl <;> simp)
    (other u (.inl rfl) hu hu1 huw) (other v (.inr rfl) hv hv1 hvw)
  · have eq := rate_eq (ja 0) (jb 0) (jc 0) (jd 0) ha (by simp [hu, hv])
      (by simp [zero_pow h0]) (by simp [zero_pow h0']) rel
    simp [div_eq_mul_inv] at eq ⊢
    clear * - eq
    grind
  · have eq := rate_eq (b := d) (c := a) (d := c) (jb 1) (jd 1) (ja 1) (jc 1)
      hb (by simp [sub_eq_zero, Ne.symm hw1, Ne.symm hu1, Ne.symm hv1])
      (by simp) (by simp) (by rw [← rel]; ac_rfl)
    rw [Nat.cast_sub (by omega : h ≤ 5), Nat.cast_ofNat, div_one] at eq
    exact sub_eq_zero.mpr eq

/-- Five-edge graph with the low edge meeting a top letter. No
nontrivial polynomial relation exists. -/
theorem independent_five_top (t u v : K)
    (ht : t ≠ 0) (hu : u ≠ 0) (hv : v ≠ 0) (htv : t ≠ v)
    (ht1 : t ≠ 1) (hu1 : u ≠ 1) (hv1 : v ≠ 1) (htu : t ≠ u) (hvu : v ≠ u)
    (a b c d : K)
    (rel : C a * (X^3 * (X - C 1)^3 * (X - C u)^2) +
      C b * ((X - C t)^3 * (X - C u)^3 * (X - C v)^2) +
      C c * ((X - C 1)^2 * (X - C t)^2 * (X - C v)^3) + C d * X^2 = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 := by
  have hbc : b = 0 ↔ c = 0 := by
    have val := congrArg (eval (0 : K)) rel
    simp at val
    exact paired_zero val (by simp [ht, hu, hv]) (by simp [ht, hv])
  have hbd : b = 0 ↔ d = 0 := by
    have val := congrArg (eval (1 : K)) rel
    simp at val
    exact paired_zero (q := 1) (by simpa using val)
      (by simp [sub_eq_zero, Ne.symm ht1, Ne.symm hu1, Ne.symm hv1]) one_ne_zero
  have had : a = 0 ↔ d = 0 := by
    have val := congrArg (eval t) rel
    simp at val
    exact paired_zero val (by simp [ht, sub_eq_zero, ht1, htu]) (by simp [ht])
  by_cases hb : b = 0
  · exact ⟨had.mpr (hbd.mp hb), hb, hbc.mp hb, hbd.mp hb⟩
  have ha := mt had.mp (mt hbd.mpr hb)
  have ja (x : K) := ((jetOrigin x 3 (by decide)).mul (jet3 x 1)).mul (jet2 x u)
  have jb (x : K) := ((jet3 x t).mul (jet3 x u)).mul (jet2 x v)
  have jc (x : K) := ((jet2 x 1).mul (jet2 x t)).mul (jet3 x v)
  have jd (x : K) := jetOrigin x 2 le_rfl
  have other (x : K) (hx : x = t ∨ x = v) (hx0 : x ≠ 0) (hx1 : x ≠ 1) (hxu : x ≠ u) :
      1 / x + 3 / (x - 1) + 2 / (x - u) = 0 := by
    have eq := rate_eq (b := d) (c := b) (d := c) (ja x) (jd x) (jb x) (jc x)
      ha (by simp [hx0, sub_eq_zero, hx1, hxu])
      (by rcases hx with rfl | rfl <;> simp) (by rcases hx with rfl | rfl <;> simp)
      (by rw [← rel]; ac_rfl)
    simp only [Nat.cast_ofNat, div_eq_mul_inv] at eq ⊢
    clear * - eq
    grind
  exfalso
  apply no_five_meet_top t u v ht hu hv htv ht1 hv1 htu hvu
    (other t (.inl rfl) ht ht1 htu) (other v (.inr rfl) hv hv1 hvu)
  have eq := rate_eq (b := c) (c := a) (d := d) (jb 0) (jc 0) (ja 0) (jd 0)
    hb (by simp [ht, hu, hv]) (by simp) (by simp) (by rw [← rel]; ac_rfl)
  simp [div_eq_mul_inv] at eq ⊢
  clear * - eq
  grind

end BerkWronskian
