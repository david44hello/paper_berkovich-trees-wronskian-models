-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BerkWronskian.Proofs.Jet
public import BerkWronskian.Proofs.Three
import Mathlib.Tactic.LinearCombination

@[expose] public section

open Polynomial

namespace BerkWronskian

variable {K : Type*} [Field K] [CharP K 5]

omit [CharP K 5] in
private theorem jet_one (x : K) : Jet x 1 0 := by simp [Jet]

/-- A directed triangle at r,s,t with an isolated fourth vertex.
The unit column at t has to drop out of any relation. -/
theorem triangle_columns (r s t : K)
    (hrs : r ≠ s) (htr : t ≠ r) (hts : t ≠ s)
    (a b c d : K) (hb : b ≠ 0)
    (rel : C a * ((X - C r)^2 * (X - C t)^3) +
      C b * ((X - C r)^3 * (X - C s)^2) +
      C c * ((X - C s)^3 * (X - C t)^2) + C d = 0) : False := by
  have eq := rate_eq (b := d) (c := a) (d := c)
    ((jet3 t r).mul (jet2 t s)) (jet_one t)
    ((jet2 t r).mul (jet3 t t)) ((jet3 t s).mul (jet2 t t))
    hb (by simp [sub_eq_zero, htr, hts]) (by simp) (by simp)
    (by rw [mul_one, ← rel]; ac_rfl)
  exact no_triangle_three s r t hrs.symm hts htr (by rwa [add_comm] at eq)

/-- Reversed edges at r and s and a separate edge at t.
The two unit columns have different logarithmic derivatives at t. -/
theorem two_cycle_columns (r s t : K)
    (hrs : r ≠ s) (htr : t ≠ r) (hts : t ≠ s)
    (a b c d : K) (ha : a ≠ 0)
    (rel : C a * ((X - C r)^2 * (X - C s)^3) +
      C b * ((X - C r)^3 * (X - C s)^2) +
      C c * (X - C t)^2 + C d * (X - C t)^3 = 0) : False := by
  exact no_two_cycle_three r s t hrs htr hts
    (rate_eq ((jet2 t r).mul (jet3 t s)) ((jet3 t r).mul (jet2 t s))
      (jet2 t t) (jet3 t t) ha (by simp [sub_eq_zero, htr, hts]) (by simp) (by simp) rel)

/-- For a directed path at r,s,t with its signed constraint, the end
columns cannot both survive in a linear relation. -/
theorem path_columns (r s t : K)
    (hsr : s ≠ r) (hst : s ≠ t)
    (hsign : ((r - t) / (s - t)) ^ 9 = 1 ∨ ((r - t) / (s - t)) ^ 9 = -1)
    (a b c d : K) (ha : a ≠ 0)
    (rel : C a * (X - C r)^2 + C b * ((X - C r)^3 * (X - C s)^2) +
      C c * ((X - C s)^3 * (X - C t)^2) + C d * (X - C t)^3 = 0) : False := by
  have eq := rate_eq (b := d) (c := b) (d := c) (jet2 s r) (jet3 s t)
    ((jet3 s r).mul (jet2 s s)) ((jet3 s s).mul (jet2 s t))
    ha (by simp [sub_eq_zero, hsr]) (by simp) (by simp) (by rw [← rel]; ac_rfl)
  exact no_path_three r s t hsr hst eq hsign

end BerkWronskian
