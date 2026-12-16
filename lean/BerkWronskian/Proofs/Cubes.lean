-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Algebra.CharP.Basic
public import Mathlib.NumberTheory.FLT.Polynomial

@[expose] public section

open Polynomial

namespace BerkWronskian

/-- The two-term case uses coprimality and the presence of a nonconstant
polynomial, which cannot divide a nonzero scalar. -/
private theorem two_cubes {K : Type*} [Field K]
    {p q : K[X]} (hp : p ≠ 0) (hpq : IsCoprime p q) (hd : 0 < p.natDegree)
    {a b : K} (rel : C a * p ^ 3 + C b * q ^ 3 = 0) :
    a = 0 ∧ b = 0 := by
  have hb : b = 0 := by
    by_contra hn
    have hdiv : p ∣ C b * q ^ 3 := by
      rw [eq_neg_of_add_eq_zero_right rel, dvd_neg]
      exact dvd_mul_of_dvd_right (dvd_pow_self _ (by decide : 3 ≠ 0)) _
    have hc : p ∣ C b := hpq.pow_right.dvd_of_dvd_mul_right hdiv
    have low := natDegree_le_of_dvd hc (C_ne_zero.mpr hn)
    rw [natDegree_C] at low
    exact hd.not_ge low
  exact ⟨by simpa [hb, hp] using rel, hb⟩

/-- Three pairwise coprime cubes are independent when at most one base is
constant. For three nonzero coefficients use the polynomial Fermat-Catalan theorem. -/
theorem thm3_three_cubes_proof {K : Type*} [Field K] [CharP K 17]
    (p q r : K[X]) (hp : p ≠ 0) (hq : q ≠ 0) (hr : r ≠ 0)
    (hpq : IsCoprime p q) (hpr : IsCoprime p r) (hqr : IsCoprime q r)
    (hdeg : 0 < p.natDegree) (hdeg' : 0 < q.natDegree)
    (a b c : K) (rel : C a * p ^ 3 + C b * q ^ 3 + C c * r ^ 3 = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 := by
  by_cases ha : a = 0
  · exact ⟨ha, two_cubes hq hqr hdeg' (by simpa [ha] using rel)⟩
  by_cases hb : b = 0
  · obtain ⟨a0, _⟩ := two_cubes hp hpr hdeg (a := a) (b := c) (by simpa [hb] using rel)
    exact (ha a0).elim
  by_cases hc : c = 0
  · obtain ⟨a0, _⟩ := two_cubes hp hpq hdeg (a := a) (b := b) (by simpa [hc] using rel)
    exact (ha a0).elim
  have nz : ((3 : ℕ) : K) ≠ 0 := by simp only [Nat.cast_ofNat]; grind only
  have zero := Polynomial.flt_catalan (p := 3) (q := 3) (r := 3)
    (by decide) (by decide) (by decide) (by decide)
    nz nz nz hp hq hr hpq ha hb hc rel
  exact (hdeg.ne' zero.1).elim

end BerkWronskian
