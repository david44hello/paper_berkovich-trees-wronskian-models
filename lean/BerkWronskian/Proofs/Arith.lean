-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BerkWronskian.Defs
public import Mathlib.Combinatorics.SimpleGraph.Extremal.Turan
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Tactic.Ring

/-!
# Arithmetic rows

Proofs of the arithmetic, algebraic and finite-field rows of `BerkWronskian.Paper.Statements`
(Theorems 2, 3, 4, 6 and Lemmas 3.1, 6.2). Each `foo_proof` has exactly the binders and type of
the statement `foo`.
-/

@[expose] public section

open Finset

namespace BerkWronskian

/-! ## Theorem 2 and Lemma 3.1 -/

/-- Turán's theorem on `5` vertices: a triangle-free graph has at most `⌊25/4⌋ = 6` edges. -/
theorem thm2_turan_five_proof (G : SimpleGraph (Fin 5)) [DecidableRel G.Adj]
    (hG : G.CliqueFree 3) : G.edgeFinset.card ≤ 6 := by
  have h := SimpleGraph.CliqueFree.card_edgeFinset_le (r := 2) hG
  rw [Fintype.card_fin, SimpleGraph.turanNumber_two] at h
  simpa using h

theorem lem3_1_rho_seven_identity_proof {R : Type*} [CommRing R] (t : R) :
    1 - t ^ 7 + (t - 1) ^ 7 = -7 * t * (t - 1) * (t ^ 2 - t + 1) ^ 2 := by
  ring

theorem lem3_1_final_bound_proof (ρ : ℝ) (hρ : 9 ≤ ρ) : 5 * ρ / (ρ - 1) ≤ 45 / 8 := by
  have hpos : 0 < ρ - 1 := by linarith
  rw [div_le_iff₀ hpos]
  linarith

theorem thm2_1_constant_rho_proof (h R χ : ℝ) (hχ : 0 < χ) (hR : R ≤ h)
    (hh : h ≤ 5 * χ / 8) :
    h + h + h + R ≤ 4 * h ∧ 4 * h ≤ 5 * χ / 2 ∧ 5 * χ / 2 < 3 * χ :=
  ⟨by linarith, by linarith, by linarith⟩

theorem thm2_2_four_mark_a2_proof {K : Type*} [Field K] [CharZero K] :
    (4 / 5 : K) / (4 / 5 - 1) = -4 ∧ (-4 : K) ≠ 4 / 5 := by
  constructor <;> norm_num

/-- Clearing the denominator `(w - 1)²` turns the rotated equation into `w² + 9w - 5 = 0`;
subtracting from five times it gives `11 w = 5`, and then the original equation reads
`-425 = 0`. -/
theorem thm2_2_four_mark_a1_proof {K : Type*} [Field K] [CharZero K] (w : K) (hw : w ≠ 1)
    (h1 : 5 * w ^ 2 + w - 5 = 0) (h2 : 5 * (w / (w - 1)) ^ 2 + w / (w - 1) - 5 = 0) :
    False := by
  have hd : w - 1 ≠ 0 := sub_ne_zero.mpr hw
  have key : w / (w - 1) * (w - 1) = w := div_mul_cancel₀ w hd
  have h3 : w ^ 2 + 9 * w - 5 = 0 := by
    linear_combination (w - 1) ^ 2 * h2 - (5 * (w / (w - 1) * (w - 1) + w) + w - 1) * key
  have h4 : 11 * w - 5 = 0 := by linear_combination (5 * h3 - h1) / 4
  have h5 : (425 : K) = 0 := by linear_combination (-121) * h1 + (55 * w + 36) * h4
  norm_num at h5

/-! ## Theorems 3 and 4: valuations -/

theorem thm3_leading_valuation_proof :
    padicValNat 17 (3 * 5 * 17 * (5 - 3) * (17 - 3) * (17 - 5)) = 1 := by
  have : Fact (Nat.Prime 17) := ⟨by norm_num⟩
  rw [show (3 * 5 * 17 * (5 - 3) * (17 - 3) * (17 - 5) : ℕ) = 17 * 5040 by norm_num,
    padicValNat.mul (by norm_num) (by norm_num), padicValNat.self (by norm_num),
    padicValNat.eq_zero_of_not_dvd (by norm_num)]

theorem thm4_sixty_sP_proof :
    padicValNat 5 (4 * 10 * 15 * (10 - 4) * (15 - 4) * (15 - 10)) = 3 ∧ 15 < 5 ^ 3 := by
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  refine ⟨?_, by norm_num⟩
  rw [show (4 * 10 * 15 * (10 - 4) * (15 - 4) * (15 - 10) : ℕ) = 5 ^ 3 * 1584 by norm_num,
    padicValNat.mul (by norm_num) (by norm_num), padicValNat.prime_pow,
    padicValNat.eq_zero_of_not_dvd (by norm_num)]

/-! ## Lemma 6.2 -/

theorem lem6_3_sizes_proof (dj dj' t' : ℕ) (ht' : t' = 6 ∨ t' = 7) (hdj : dj ≤ 15) :
    (dj + 30) * (t' + 24) ≠ (dj' + 30) * 29 := by
  rcases ht' with rfl | rfl <;> interval_cases dj <;> omega

/-! ## Theorem 6 -/

theorem thm6_1_twelve_proof (n : Fin 5 → ℕ) (hsum : ∑ i, n i = 12)
    (hcol : ∀ i, (4 * n i) % 7 = 60 % 7) :
    (univ.filter fun i => n i = 1).card = 4 ∧ 12 < (4 + 1) * 4 := by
  refine ⟨?_, by norm_num⟩
  -- each count is `≡ 1 (mod 7)` and at most `12`, so it is `1` or `8`
  have hn : ∀ i, n i + 7 * (if n i = 1 then 1 else 0) = 8 := fun i => by
    have h1 := hcol i
    have h2 : n i ≤ ∑ j, n j :=
      Finset.single_le_sum (fun j _ => Nat.zero_le (n j)) (Finset.mem_univ i)
    split_ifs <;> omega
  have htot : ∑ i, (n i + 7 * (if n i = 1 then 1 else 0)) = ∑ _i : Fin 5, 8 :=
    Finset.sum_congr rfl fun i _ => hn i
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, hsum] at htot
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at htot
  rw [Finset.card_filter]
  omega

/-- In Table 2 the two multiples `x < y` of `p` satisfy `x ≥ p` and `y ≥ x + p`, and the third
entry is at least `2`, so `3p + 2 ≤ a + b + c < 30`; hence `p ∈ {5, 7}`, and for each `N` the
remaining linear problem is decided by `omega`. -/
theorem thm6_table_proof {N p a b c : ℕ} (hN : N ≤ 15) (hp : p.Prime) (hp5 : 5 ≤ p)
    (hab : 0 < a ∧ a < b ∧ b < c) (hsum : N * (a + b + c) + 60 = 30 * N)
    (hdiv : (p ∣ a ∧ p ∣ b ∧ 2 ≤ c % p) ∨ (p ∣ a ∧ p ∣ c ∧ 2 ≤ b % p) ∨
      (p ∣ b ∧ p ∣ c ∧ 2 ≤ a % p)) :
    (N, p, a, b, c) ∈ ({(5, 5, 3, 5, 10), (10, 5, 5, 9, 10), (10, 5, 4, 5, 15),
      (10, 7, 3, 7, 14), (12, 7, 4, 7, 14), (15, 7, 5, 7, 14)} :
        Finset (ℕ × ℕ × ℕ × ℕ × ℕ)) := by
  obtain ⟨ha0, hab', hbc⟩ := hab
  have hS : a + b + c < 30 := by
    by_contra hc
    have : N * 30 ≤ N * (a + b + c) := Nat.mul_le_mul le_rfl (by omega)
    omega
  have hp9 : p ≤ 9 := by
    rcases hdiv with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · have := Nat.le_of_dvd ha0 h1
      have := Nat.le_of_dvd (by omega) (Nat.dvd_sub h2 h1)
      have := Nat.mod_le c p
      omega
    · have := Nat.le_of_dvd ha0 h1
      have := Nat.le_of_dvd (by omega) (Nat.dvd_sub h2 h1)
      have := Nat.mod_le b p
      omega
    · have := Nat.le_of_dvd (by omega) h1
      have := Nat.le_of_dvd (by omega) (Nat.dvd_sub h2 h1)
      have := Nat.mod_le a p
      omega
  have hp57 : p = 5 ∨ p = 7 := by
    clear hdiv hsum
    interval_cases p <;> first | omega | norm_num at hp
  rcases hp57 with rfl | rfl <;> interval_cases N <;> simp <;> omega

theorem thm6_fifteen_power_proof :
    (2 : ZMod 7) ^ 8 = 4 ∧ (4 : ZMod 7) ≠ 1 ∧ (4 : ZMod 7) ≠ -1 := by
  decide

theorem thm6_fifteen_cubic_proof (w : ZMod 7) (hw0 : w ≠ 0) (hw1 : w ≠ 1) :
    w ^ 3 - 3 * w ^ 2 + 1 ≠ 0 := by
  revert w
  decide

theorem thm6_4_twenty_counts_proof (n : Fin 5 → ℕ) (hsum : ∑ i, n i = 20)
    (hcol : ∀ i, (2 * n i) % 5 = 108 % 5) : ∀ i, n i = 4 := by
  rw [Fin.sum_univ_five] at hsum
  have c0 := hcol 0
  have c1 := hcol 1
  have c2 := hcol 2
  have c3 := hcol 3
  have c4 := hcol 4
  obtain ⟨e0, e1, e2, e3, e4⟩ :
      n 0 = 4 ∧ n 1 = 4 ∧ n 2 = 4 ∧ n 3 = 4 ∧ n 4 = 4 := by omega
  intro i
  fin_cases i
  · exact e0
  · exact e1
  · exact e2
  · exact e3
  · exact e4

theorem thm6_3_mixed_range_proof (N : ℕ) (a : Fin N → ℕ) (ha : ∀ P, 2 ≤ a P ∧ a P ≤ 4)
    (hsum : 30 * N = 60 + ∑ P, (a P + 25)) : 20 ≤ N ∧ N ≤ 60 := by
  have hlo : ∑ _P : Fin N, (27 : ℕ) ≤ ∑ P, (a P + 25) :=
    Finset.sum_le_sum fun P _ => by have := ha P; omega
  have hhi : ∑ P, (a P + 25) ≤ ∑ _P : Fin N, (29 : ℕ) :=
    Finset.sum_le_sum fun P _ => by have := ha P; omega
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hlo hhi
  omega

/-- `y - x` is a positive multiple of `p`, so `x + y + a ≥ 2p + 3p + 2`; with `x + y + a < 30`
this forces `p = 5`, and then `(x, y) = (10, 15)`. -/
theorem thm6_large_orders_proof {N p x y a : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (hx : 2 * p ≤ x)
    (hxy : x < y) (hpx : p ∣ x) (hpy : p ∣ y) (ha : 2 ≤ a)
    (hsum : N * (x + y + a) + 60 = 30 * N) : p = 5 ∧ x = 10 ∧ y = 15 := by
  have hS : x + y + a < 30 := by
    by_contra hc
    have : N * 30 ≤ N * (x + y + a) := Nat.mul_le_mul le_rfl (by omega)
    omega
  have hyx : p ≤ y - x := Nat.le_of_dvd (by omega) (Nat.dvd_sub hpy hpx)
  have hp' : p = 5 := by omega
  subst hp'
  refine ⟨rfl, ?_, ?_⟩ <;> omega

end BerkWronskian
