-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BerkWronskian.Proofs.FiveColumns
public import BerkWronskian.Proofs.Four
public import BerkWronskian.Proofs.ThreeColumns
public import BerkWronskian.Proofs.FourColumns
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

@[expose] public section

open Polynomial

namespace BerkWronskian

section
variable {K : Type*} [Field K]

/-- Affine change of coordinates taking the first two marks to zero and one. -/
private def coord (r s x : K) : K := (x - r) / (s - r)

private theorem coord_start (r s : K) : coord r s r = 0 := by simp [coord]

private theorem coord_end {r s : K} (hrs : r ≠ s) : coord r s s = 1 :=
  div_self (sub_ne_zero.mpr hrs.symm)

private theorem coord_ne {r s x y : K} (hrs : r ≠ s) (hxy : x ≠ y) :
    coord r s x ≠ coord r s y := by
  unfold coord
  intro h
  field_simp [sub_ne_zero.mpr hrs.symm] at h
  exact hxy (sub_left_inj.mp h)

private theorem coord_zero {r s x : K} (hrs : r ≠ s) (hrx : r ≠ x) : coord r s x ≠ 0 := by
  simpa only [coord_start] using coord_ne hrs hrx.symm

private theorem coord_one {r s x : K} (hrs : r ≠ s) (hsx : s ≠ x) : coord r s x ≠ 1 := by
  simpa only [coord_end hrs] using coord_ne hrs hsx.symm

private theorem coord_sub (r s x y : K) :
    coord r s x - coord r s y = (x - y) / (s - r) := by
  simp only [coord, ← sub_div, sub_sub_sub_cancel_right]

private theorem coord_rate (r s a x y : K) :
    a / (coord r s x - coord r s y) = (s - r) * (a / (x - y)) := by
  rw [coord_sub, div_div_eq_mul_div, mul_comm a, mul_div_assoc]

private theorem coord_ratio {r s : K} (hrs : r ≠ s) (x y z : K) :
    (coord r s x - coord r s z) / (coord r s y - coord r s z) = (x - z) / (y - z) := by
  rw [coord_sub, coord_sub, div_div_div_cancel_right₀ (sub_ne_zero.mpr hrs.symm)]

private theorem coord_factor {r s : K} (hrs : r ≠ s) (x : K) :
    C (s - r) * X + C r - C x = C (s - r) * (X - C (coord r s x)) := by
  rw [mul_sub, ← map_mul, coord, mul_div_cancel₀ _ (sub_ne_zero.mpr hrs.symm), map_sub C x r]
  ring

end

theorem lem6_1_three_tails_proof {K : Type*} [Field K] [CharP K 5] (r₀ r₁ β γ : K)
    (hd : [r₀, r₁, β, γ].Nodup)
    (hγ : 3 / (γ - r₁) + 3 / (γ - β) - 3 / (γ - r₀) = 0)
    (h₀ : 3 / (r₀ - r₁) + 3 / (r₀ - β) - 2 / (r₀ - r₁) - 3 / (r₀ - γ) = 0)
    (hβ : 2 / (β - r₁) + 3 / (β - γ) - 3 / (β - r₀) = 0) : False := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, not_false_eq_true, and_true] at hd
  obtain ⟨⟨h01, h0b, h0g⟩, ⟨h1b, h1g⟩, hbg⟩ := hd
  apply no_three_tail_four (coord r₀ r₁ β) (coord r₀ r₁ γ)
    (coord_zero h01 h0b) (coord_zero h01 h0g) (coord_one h01 h1b)
    (coord_one h01 h1g) (coord_ne h01 hbg)
  · have eq : 3 / (coord r₀ r₁ γ - coord r₀ r₁ r₁) +
        3 / (coord r₀ r₁ γ - coord r₀ r₁ β) - 3 / (coord r₀ r₁ γ - coord r₀ r₁ r₀) = 0 := by
      simp only [coord_rate, ← mul_add, ← mul_sub, hγ, mul_zero]
    rw [coord_start, coord_end h01, sub_zero] at eq
    clear * - eq
    simp only [div_eq_mul_inv] at eq ⊢
    grind only
  · have eq : 3 / (coord r₀ r₁ r₀ - coord r₀ r₁ r₁) +
        3 / (coord r₀ r₁ r₀ - coord r₀ r₁ β) - 2 / (coord r₀ r₁ r₀ - coord r₀ r₁ r₁) -
        3 / (coord r₀ r₁ r₀ - coord r₀ r₁ γ) = 0 := by
      simp only [coord_rate, ← mul_add, ← mul_sub, h₀, mul_zero]
    rw [coord_start, coord_end h01] at eq
    clear * - eq
    simp [div_eq_mul_inv] at eq ⊢
    grind only
  · have eq : 2 / (coord r₀ r₁ β - coord r₀ r₁ r₁) +
        3 / (coord r₀ r₁ β - coord r₀ r₁ γ) - 3 / (coord r₀ r₁ β - coord r₀ r₁ r₀) = 0 := by
      simp only [coord_rate, ← mul_add, ← mul_sub, hβ, mul_zero]
    rw [coord_start, coord_end h01, sub_zero] at eq
    rwa [add_comm] at eq

theorem lem6_1_four_cycle_proof {K : Type*} [Field K] [CharP K 5] (r s t u : K)
    (hd : [r, s, t, u].Nodup)
    (hr : 3 / (r - s) - 1 / (r - t) - 2 / (r - u) = 0)
    (hA : ((s - r) / (t - r)) ^ 4 * ((s - u) / (t - u)) ^ 9 = 1)
    (hB : ((t - s) / (u - s)) ^ 4 * ((t - r) / (u - r)) ^ 9 = 1) : False := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, not_false_eq_true, and_true] at hd
  obtain ⟨⟨hrs, hrt, hru⟩, ⟨hst, hsu⟩, htu⟩ := hd
  apply no_cycle_four (coord r s t) (coord r s u) (coord_zero hrs hrt) (coord_zero hrs hru)
    (coord_one hrs hst) (coord_one hrs hsu) (coord_ne hrs htu)
  · have eq : 3 / (coord r s r - coord r s s) - 1 / (coord r s r - coord r s t) -
        2 / (coord r s r - coord r s u) = 0 := by
      simp only [coord_rate, ← mul_sub, hr, mul_zero]
    rw [coord_start, coord_end hrs] at eq
    simpa [div_neg, sub_eq_add_neg] using eq
  · rw [← coord_ratio hrs s t r, ← coord_ratio hrs s t u, coord_start, coord_end hrs,
      sub_zero, sub_zero] at hA
    exact hA
  · rw [← coord_ratio hrs t u s, ← coord_ratio hrs t u r, coord_start, coord_end hrs,
      sub_zero, sub_zero] at hB
    exact hB

theorem thm5_graph_meet_C_proof {K : Type*} [Field K] [CharP K 5] (h : ℕ) (hh : h = 2 ∨ h = 3)
    (r₀ r₁ w u v : K) (hd : [r₀, r₁, w, u, v].Nodup) (a b c d : K)
    (rel : C a * ((X - C r₁) ^ 3 * (X - C u) ^ 2 * (X - C v) ^ 3) +
      C b * ((X - C w) ^ 3 * (X - C u) ^ 3 * (X - C v) ^ 2) +
      C c * ((X - C r₀) ^ h * (X - C r₁) ^ 2 * (X - C w) ^ 2) +
      C d * (X - C r₀) ^ (5 - h) = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, not_false_eq_true, and_true] at hd
  obtain ⟨⟨h01, h0w, h0u, h0v⟩, ⟨h1w, h1u, h1v⟩, ⟨hwu, hwv⟩, huv⟩ := hd
  let δ := r₁ - r₀
  have hδ : δ ≠ 0 := sub_ne_zero.mpr (Ne.symm h01)
  have eq := congrArg (fun p : K[X] => p.comp (C δ * X + C r₀)) rel
  simp only [δ, add_comp, mul_comp, C_comp, pow_comp, zero_comp, sub_comp, X_comp,
    coord_factor h01, coord_start, coord_end h01, map_zero, sub_zero] at eq
  have result := independent_five_third (coord r₀ r₁ w) (coord r₀ r₁ u) (coord r₀ r₁ v) h
    (coord_zero h01 h0w) (coord_zero h01 h0u) (coord_zero h01 h0v)
    (coord_ne h01 huv) (coord_one h01 h1w) (coord_one h01 h1u) (coord_one h01 h1v)
    (coord_ne h01 (Ne.symm hwu)) (coord_ne h01 (Ne.symm hwv)) hh
    (a * (δ^3 * δ^2 * δ^3)) (b * (δ^3 * δ^3 * δ^2))
    (c * (δ^h * δ^2 * δ^2)) (d * δ^(5-h)) (by
      simpa only [δ, map_mul, map_pow, mul_pow, mul_assoc, mul_comm, mul_left_comm] using eq)
  simpa [hδ] using result

theorem thm5_graph_meet_A_proof {K : Type*} [Field K] [CharP K 5]
    (r₀ r₁ t u v : K) (hd : [r₀, r₁, t, u, v].Nodup) (a b c d : K)
    (rel : C a * ((X - C r₀) ^ 3 * (X - C r₁) ^ 3 * (X - C u) ^ 2) +
      C b * ((X - C t) ^ 3 * (X - C u) ^ 3 * (X - C v) ^ 2) +
      C c * ((X - C r₁) ^ 2 * (X - C t) ^ 2 * (X - C v) ^ 3) +
      C d * (X - C r₀) ^ 2 = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, not_false_eq_true, and_true] at hd
  obtain ⟨⟨h01, h0t, h0u, h0v⟩, ⟨h1t, h1u, h1v⟩, ⟨htu, htv⟩, huv⟩ := hd
  let δ := r₁ - r₀
  have hδ : δ ≠ 0 := sub_ne_zero.mpr (Ne.symm h01)
  have eq := congrArg (fun p : K[X] => p.comp (C δ * X + C r₀)) rel
  simp only [δ, add_comp, mul_comp, C_comp, pow_comp, zero_comp, sub_comp, X_comp,
    coord_factor h01, coord_start, coord_end h01, map_zero, sub_zero] at eq
  have result := independent_five_top (coord r₀ r₁ t) (coord r₀ r₁ u) (coord r₀ r₁ v)
    (coord_zero h01 h0t) (coord_zero h01 h0u) (coord_zero h01 h0v)
    (coord_ne h01 htv) (coord_one h01 h1t) (coord_one h01 h1u) (coord_one h01 h1v)
    (coord_ne h01 htu) (coord_ne h01 (Ne.symm huv))
    (a * (δ^3 * δ^3 * δ^2)) (b * (δ^3 * δ^3 * δ^2))
    (c * (δ^2 * δ^2 * δ^3)) (d * δ^2) (by
      simpa only [δ, map_mul, map_pow, mul_pow, mul_assoc, mul_comm, mul_left_comm] using eq)
  simpa [hδ] using result

theorem thm4_3_triangle_proof {K : Type*} [Field K] [CharP K 5] (r s t : K)
    (hrs : r ≠ s) (htr : t ≠ r) (hts : t ≠ s)
    (hd : 2 / (t - r) + 3 / (t - s) = 0) : False := by
  exact no_triangle_three r s t hrs htr hts hd

theorem thm4_3_two_cycle_edge_proof {K : Type*} [Field K] [CharP K 5] (r s t : K)
    (hrs : r ≠ s) (htr : t ≠ r) (hts : t ≠ s)
    (hd : 2 / (t - r) + 3 / (t - s) = 3 / (t - r) + 2 / (t - s)) : False := by
  exact no_two_cycle_three r s t hrs htr hts hd

theorem thm4_3_path_proof {K : Type*} [Field K] [CharP K 5] (r s t : K)
    (hsr : s ≠ r) (hst : s ≠ t)
    (hd : 2 / (s - r) = 3 / (s - t))
    (hsign : ((r - t) / (s - t)) ^ 9 = 1 ∨ ((r - t) / (s - t)) ^ 9 = -1) : False := by
  exact no_path_three r s t hsr hst hd hsign

theorem lem6_1_square_proof {K : Type*} [Field K] [CharP K 5] (r s t u : K)
    (hrs : r ≠ s) (hrt : r ≠ t) (hru : r ≠ u) (hst : s ≠ t) (hsu : s ≠ u) (htu : t ≠ u)
    (hr : 2 / (r - s) + 2 / (r - u) - 1 / (r - t) = 0)
    (hs : 2 / (s - t) + 2 / (s - r) - 1 / (s - u) = 0)
    (ht : 2 / (t - u) + 2 / (t - s) - 1 / (t - r) = 0)
    (hu : 2 / (u - r) + 2 / (u - t) - 1 / (u - s) = 0) : False := by
  exact no_square_four r s t u hrs hrt hru hst hsu htu hr hs ht hu

theorem lem6_1_square_columns_proof {K : Type*} [Field K] [CharP K 5] (r s t u : K)
    (hrs : r ≠ s) (hrt : r ≠ t) (hru : r ≠ u) (hst : s ≠ t) (hsu : s ≠ u) (htu : t ≠ u)
    (a b c d : K) (ha : a ≠ 0) (hb : b ≠ 0)
    (rel : C a * ((X - C r) ^ 2 * (X - C s) ^ 2) +
      C b * ((X - C t) ^ 2 * (X - C u) ^ 2) +
      C c * ((X - C r) ^ 3 * (X - C u) ^ 3) +
      C d * ((X - C s) ^ 3 * (X - C t) ^ 3) = 0) : False := by
  exact square_columns r s t u hrs hrt hru hst hsu htu a b c d ha hb rel

theorem lem6_1_three_tails_columns_proof {K : Type*} [Field K] [CharP K 5] (r₀ r₁ β γ : K)
    (hd : [r₀, r₁, β, γ].Nodup) (a₁ a₂ a₃ a₄ : K) (h₂ : a₂ ≠ 0) (h₃ : a₃ ≠ 0)
    (rel : C a₁ * ((X - C r₀) ^ 2 * (X - C β) ^ 2 * (X - C γ) ^ 2) +
      C a₂ * ((X - C r₁) ^ 3 * (X - C β) ^ 3) +
      C a₃ * ((X - C r₁) ^ 2 * (X - C γ) ^ 3) + C a₄ * (X - C r₀) ^ 3 = 0) : False := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, not_false_eq_true, and_true] at hd
  obtain ⟨⟨h01, h0b, h0g⟩, ⟨h1b, h1g⟩, hbg⟩ := hd
  let δ := r₁ - r₀
  have hδ : δ ≠ 0 := sub_ne_zero.mpr (Ne.symm h01)
  have eq := congrArg (fun p : K[X] => p.comp (C δ * X + C r₀)) rel
  simp only [δ, add_comp, mul_comp, C_comp, pow_comp, zero_comp, sub_comp, X_comp,
    coord_factor h01, coord_start, coord_end h01, map_zero, sub_zero] at eq
  apply three_tail_columns (coord r₀ r₁ β) (coord r₀ r₁ γ)
    (coord_zero h01 h0b) (coord_zero h01 h0g) (coord_one h01 h1b)
    (coord_one h01 h1g) (coord_ne h01 hbg)
    (a₁ * (δ^2 * δ^2 * δ^2)) (a₂ * (δ^3 * δ^3))
    (a₃ * (δ^2 * δ^3)) (a₄ * δ^3) (by simp [hδ, h₂]) (by simp [hδ, h₃])
  simpa only [δ, map_mul, map_pow, mul_pow, mul_assoc, mul_comm, mul_left_comm] using eq

end BerkWronskian
