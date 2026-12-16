-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BerkWronskian.Defs
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormDet
public import Mathlib.Tactic.NormNum

/-!
# Theorem 1: order arrays (Section 2.3)

Proofs of the order-array rows of Theorem 1 and of the bipyramid row of Theorem 2.

* `thm1_rank_le_directions_proof`: the row space lies in the span of the directions.
* `thm1_types_le_sixty_proof`: the order type of a strict row is one of the `60` vectors with
  two zeros and the values `2, 3, 4` on the positive labels.
* The explicit arrays (2.4), (2.5), (2.6), the sixty-row and the thirty-row arrays: all finite
  checks are kernel computations; ranks come from a nonzero minor (lower bound) and from the
  number of columns or the kernel vector `λ = (3, 3, -2, -2, -2)` (upper bound).
-/

@[expose] public section

namespace BerkWronskian

open Finset

/-! ### Rank bounds -/

/-- Rank is at most the number of directions spanning the rows. -/
theorem thm1_rank_le_directions_proof {ι : Type*} [Fintype ι] (M : OrderArray ι)
    (S : Finset (Fin 5 → ℚ))
    (hS : ∀ P, ∃ s ∈ S, ∃ c : ℚ, (fun m => (M P m : ℚ)) = c • s) :
    rankQ M ≤ S.card := by
  unfold rankQ
  rw [Matrix.rank_eq_finrank_span_row]
  refine le_trans (Submodule.finrank_mono ?_) (finrank_span_finset_le_card S)
  rw [Submodule.span_le]
  rintro _ ⟨P, rfl⟩
  obtain ⟨s, hs, c, hc⟩ := hS P
  change (fun m => (M P m : ℚ)) ∈ (Submodule.span ℚ (S : Set (Fin 5 → ℚ)) : Set (Fin 5 → ℚ))
  rw [hc]
  exact Submodule.smul_mem _ c (Submodule.subset_span hs)

/-- A `k × k` minor with nonzero determinant gives rank at least `k`. The minor is first read off
as a natural-number matrix `N` and then written as a rational matrix literal `Q`. -/
theorem le_rankQ_of_minor {ι : Type*} [Fintype ι] {k : ℕ} (M : OrderArray ι) (f : Fin k → ι)
    (g : Fin k → Fin 5) (N : Fin k → Fin k → ℕ) (Q : Matrix (Fin k) (Fin k) ℚ)
    (hN : ∀ i j, M (f i) (g j) = N i j) (hQ : ∀ i j, (N i j : ℚ) = Q i j) (h : Q.det ≠ 0) :
    k ≤ rankQ M := by
  have hsub : (Matrix.of fun P m => (M P m : ℚ)).submatrix f g = Q := by
    ext i j
    simp [hN, hQ]
  have hu := Matrix.rank_of_isUnit _ ((Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 h))
  rw [Fintype.card_fin, ← hsub] at hu
  rw [← hu]
  exact Matrix.rank_submatrix_le _ f g

/-- Rows orthogonal to `λ = (3, 3, -2, -2, -2)` give rank at most `4`. -/
theorem rankQ_le_four_of_lambda {ι : Type*} [Fintype ι] (M : OrderArray ι)
    (h : ∀ P, 3 * M P 0 + 3 * M P 1 = 2 * (M P 2 + M P 3 + M P 4)) : rankQ M ≤ 4 := by
  let B : Matrix (Fin 4) (Fin 5) ℚ :=
    !![1, 0, 0, 0, 3 / 2; 0, 1, 0, 0, 3 / 2; 0, 0, 1, 0, -1; 0, 0, 0, 1, -1]
  have hfac : (Matrix.of fun P m => (M P m : ℚ)) =
      (Matrix.of fun P (j : Fin 4) => (M P (![0, 1, 2, 3] j) : ℚ)) * B := by
    ext P m
    have hP : (3 : ℚ) * M P 0 + 3 * M P 1 = 2 * (M P 2 + M P 3 + M P 4) := by
      exact_mod_cast h P
    fin_cases m <;> simp [B, Matrix.mul_apply, Fin.sum_univ_four]
    linarith
  unfold rankQ
  rw [hfac]
  exact (Matrix.rank_mul_le_left _ _).trans ((Matrix.rank_le_card_width _).trans_eq (Fintype.card_fin 4))

/-! ### At most sixty strict order types -/

/-- The vector with values `2, 3, 4` at the labels `t.1, t.2.1, t.2.2` and `0` elsewhere. -/
def flagVec (t : Fin 5 × Fin 5 × Fin 5) : Fin 5 → ℕ :=
  fun m => if m = t.1 then 2 else if m = t.2.1 then 3 else if m = t.2.2 then 4 else 0

/-- Triples of distinct labels. -/
def flagTriples : Finset (Fin 5 × Fin 5 × Fin 5) :=
  univ.filter fun t => t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2

theorem card_flagTriples : flagTriples.card = 60 := by decide

theorem flagVec_mem (f : Fin 5 → ℕ) (a b c : Fin 5) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ha : f a = 2) (hb : f b = 3) (hc : f c = 4)
    (h0 : ∀ m, m ≠ a → m ≠ b → m ≠ c → f m = 0) : f ∈ flagTriples.image flagVec := by
  refine Finset.mem_image.2 ⟨(a, b, c), by simp [flagTriples, hab, hac, hbc], ?_⟩
  funext m
  dsimp only [flagVec]
  split_ifs with h1 h2 h3
  · rw [h1, ha]
  · rw [h2, hb]
  · rw [h3, hc]
  · rw [h0 m h1 h2 h3]

theorem orderType_eq_zero {row : Fin 5 → ℕ} {m : Fin 5} (h : row m = 0) :
    orderType row m = 0 := by
  simp [orderType, h]

theorem two_le_orderType {row : Fin 5 → ℕ} (hr : IsStrictRow row) {m : Fin 5} (h : row m ≠ 0) :
    2 ≤ orderType row m := by
  unfold orderType
  rw [← hr.1]
  apply Finset.card_le_card
  intro m' hm'
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm' ⊢
  omega

theorem orderType_le_four (row : Fin 5 → ℕ) (m : Fin 5) : orderType row m ≤ 4 := by
  have hsub : (univ.filter fun m' => row m' < row m) ⊆ univ.erase m := by
    intro m' hm'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true]
      at hm' ⊢
    rintro rfl
    exact lt_irrefl _ hm'
  exact (Finset.card_le_card hsub).trans (by simp)

theorem orderType_lt {row : Fin 5 → ℕ} {i j : Fin 5} (h : row i < row j) :
    orderType row i < orderType row j := by
  unfold orderType
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset]
  · exact ⟨i, by simp [h], by simp⟩
  · intro m hm
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm ⊢
    omega

/-- The order type of a strict row has two zeros and the values `2, 3, 4` once each. -/
theorem orderType_mem_flags (row : Fin 5 → ℕ) (hr : IsStrictRow row) :
    orderType row ∈ flagTriples.image flagVec := by
  have hpos : (univ.filter fun m => ¬row m = 0).card = 3 := by
    have := Finset.card_filter_add_card_filter_not (s := univ) (fun m : Fin 5 => row m = 0)
    rw [hr.1, Finset.card_univ, Fintype.card_fin] at this
    omega
  obtain ⟨x, y, z, hxy, hxz, hyz, hxyz⟩ := Finset.card_eq_three.1 hpos
  have hmem : ∀ m, row m ≠ 0 → m = x ∨ m = y ∨ m = z := by
    intro m hm
    have hm' : m ∈ univ.filter fun m => ¬row m = 0 := Finset.mem_filter.2 ⟨mem_univ _, hm⟩
    rw [hxyz] at hm'
    simpa using hm'
  have hnz : ∀ m ∈ ({x, y, z} : Finset (Fin 5)), row m ≠ 0 := by
    intro m hm
    rw [← hxyz] at hm
    simpa using hm
  have hrest : ∀ m, m ≠ x → m ≠ y → m ≠ z → orderType row m = 0 := by
    intro m h1 h2 h3
    apply orderType_eq_zero
    by_contra hm
    rcases hmem m hm with h | h | h <;> contradiction
  have hx0 := hnz x (by simp)
  have hy0 := hnz y (by simp)
  have hz0 := hnz z (by simp)
  have hne : ∀ i j, i ≠ j → row i ≠ 0 → row j ≠ 0 → orderType row i ≠ orderType row j := by
    intro i j hij hi hj
    rcases lt_or_gt_of_ne (hr.2 i j hij hi hj) with h | h
    · exact (orderType_lt h).ne
    · exact (orderType_lt h).ne'
  have e1 := hne x y hxy hx0 hy0
  have e2 := hne x z hxz hx0 hz0
  have e3 := hne y z hyz hy0 hz0
  have l1 := two_le_orderType hr hx0
  have l2 := two_le_orderType hr hy0
  have l3 := two_le_orderType hr hz0
  have u1 := orderType_le_four row x
  have u2 := orderType_le_four row y
  have u3 := orderType_le_four row z
  have key : (orderType row x = 2 ∧ orderType row y = 3 ∧ orderType row z = 4) ∨
      (orderType row x = 2 ∧ orderType row z = 3 ∧ orderType row y = 4) ∨
      (orderType row y = 2 ∧ orderType row x = 3 ∧ orderType row z = 4) ∨
      (orderType row y = 2 ∧ orderType row z = 3 ∧ orderType row x = 4) ∨
      (orderType row z = 2 ∧ orderType row x = 3 ∧ orderType row y = 4) ∨
      (orderType row z = 2 ∧ orderType row y = 3 ∧ orderType row x = 4) := by
    omega
  rcases key with ⟨ha, hb, hc⟩ | ⟨ha, hb, hc⟩ | ⟨ha, hb, hc⟩ | ⟨ha, hb, hc⟩ | ⟨ha, hb, hc⟩ |
      ⟨ha, hb, hc⟩
  · exact flagVec_mem _ x y z hxy hxz hyz ha hb hc fun m h1 h2 h3 => hrest m h1 h2 h3
  · exact flagVec_mem _ x z y hxz hxy hyz.symm ha hb hc fun m h1 h2 h3 => hrest m h1 h3 h2
  · exact flagVec_mem _ y x z hxy.symm hyz hxz ha hb hc fun m h1 h2 h3 => hrest m h2 h1 h3
  · exact flagVec_mem _ y z x hyz hxy.symm hxz.symm ha hb hc fun m h1 h2 h3 => hrest m h3 h1 h2
  · exact flagVec_mem _ z x y hxz.symm hyz.symm hxy ha hb hc fun m h1 h2 h3 => hrest m h2 h3 h1
  · exact flagVec_mem _ z y x hyz.symm hxz.symm hxy.symm ha hb hc fun m h1 h2 h3 =>
      hrest m h3 h2 h1

/-- Theorem 1(1): an array of strict rows has at most `60` order types. -/
theorem thm1_types_le_sixty_proof {ι : Type*} [Fintype ι] [DecidableEq ι] (M : OrderArray ι)
    (hM : ∀ P, IsStrictRow (M P)) : numTypes M ≤ 60 := by
  unfold numTypes
  calc (univ.image fun P => orderType (M P)).card ≤ (flagTriples.image flagVec).card := by
        apply Finset.card_le_card
        intro v hv
        obtain ⟨P, -, rfl⟩ := Finset.mem_image.1 hv
        exact orderType_mem_flags _ (hM P)
    _ ≤ flagTriples.card := Finset.card_image_le
    _ = 60 := card_flagTriples

/-! ### Display (2.4): four rows, rank four -/

/-- Rows `11 e_i + e_{i+1} + 3 e_4` (`a = 1`). -/
def fourArray : OrderArray (Fin 4) :=
  ![![11, 1, 0, 0, 3], ![0, 11, 1, 0, 3], ![0, 0, 11, 1, 3], ![1, 0, 0, 11, 3]]

theorem four_strict : ∀ P, IsStrictRow (fourArray P) := by decide +kernel

theorem four_wronskian : CoordWronskian fourArray 12 2 := by
  unfold CoordWronskian
  decide +kernel

theorem four_det : Matrix.det !![(11 : ℚ), 1, 0, 0; 0, 11, 1, 0; 0, 0, 11, 1; 1, 0, 0, 11] ≠ 0 := by
  eval_det
  norm_num

theorem four_rank : rankQ fourArray = 4 := by
  apply le_antisymm
  · unfold rankQ
    exact (Matrix.rank_le_card_height _).trans (by simp)
  · exact le_rankQ_of_minor fourArray (fun i => i) ![0, 1, 2, 3]
      ![![11, 1, 0, 0], ![0, 11, 1, 0], ![0, 0, 11, 1], ![1, 0, 0, 11]] _ (by decide +kernel)
      (by intro i j; fin_cases i <;> fin_cases j <;> simp) four_det

theorem thm1_rank3_four_rows_proof :
    ∃ M : OrderArray (Fin 4), (∀ P, IsStrictRow (M P)) ∧ CoordWronskian M 12 2 ∧
      rankQ M = 4 :=
  ⟨fourArray, four_strict, four_wronskian, four_rank⟩

/-! ### Display (2.5): five rows, rank five -/

/-- The five cyclic shifts of `(0, 0, 3, 6, 9)`. -/
def fiveArray : OrderArray (Fin 5) :=
  ![![0, 0, 3, 6, 9], ![9, 0, 0, 3, 6], ![6, 9, 0, 0, 3], ![3, 6, 9, 0, 0], ![0, 3, 6, 9, 0]]

theorem fiveArray_cyclic : ∀ P m, fiveArray P m = ![0, 0, 3, 6, 9] (m - P) := by decide +kernel

theorem five_strict : ∀ P, IsStrictRow (fiveArray P) := by decide +kernel

theorem five_wronskian : CoordWronskian fiveArray 18 3 := by
  unfold CoordWronskian
  decide +kernel

theorem five_det : Matrix.det
    !![(0 : ℚ), 0, 3, 6, 9; 9, 0, 0, 3, 6; 6, 9, 0, 0, 3; 3, 6, 9, 0, 0; 0, 3, 6, 9, 0] ≠ 0 := by
  eval_det
  norm_num

theorem five_rank : rankQ fiveArray = 5 := by
  apply le_antisymm
  · unfold rankQ
    exact (Matrix.rank_le_card_width _).trans (by simp)
  · exact le_rankQ_of_minor fiveArray (fun i => i) (fun j => j)
      ![![0, 0, 3, 6, 9], ![9, 0, 0, 3, 6], ![6, 9, 0, 0, 3], ![3, 6, 9, 0, 0], ![0, 3, 6, 9, 0]] _
      (by decide +kernel) (by intro i j; fin_cases i <;> fin_cases j <;> simp) five_det

theorem thm1_rank4_five_rows_proof :
    ∃ M : OrderArray (Fin 5), (∀ P, IsStrictRow (M P)) ∧ CoordWronskian M 18 3 ∧
      rankQ M = 5 :=
  ⟨fiveArray, five_strict, five_wronskian, five_rank⟩

/-! ### Sixty rows: all distinct permutations of `(0, 0, 4, 10, 15)` -/

/-- The sixty distinct permutations of `(0, 0, 4, 10, 15)`, in lexicographic order. -/
def sixtyArray : OrderArray (Fin 60) :=
  ![![0, 0, 4, 10, 15],
    ![0, 0, 4, 15, 10],
    ![0, 0, 10, 4, 15],
    ![0, 0, 10, 15, 4],
    ![0, 0, 15, 4, 10],
    ![0, 0, 15, 10, 4],
    ![0, 4, 0, 10, 15],
    ![0, 4, 0, 15, 10],
    ![0, 4, 10, 0, 15],
    ![0, 4, 10, 15, 0],
    ![0, 4, 15, 0, 10],
    ![0, 4, 15, 10, 0],
    ![0, 10, 0, 4, 15],
    ![0, 10, 0, 15, 4],
    ![0, 10, 4, 0, 15],
    ![0, 10, 4, 15, 0],
    ![0, 10, 15, 0, 4],
    ![0, 10, 15, 4, 0],
    ![0, 15, 0, 4, 10],
    ![0, 15, 0, 10, 4],
    ![0, 15, 4, 0, 10],
    ![0, 15, 4, 10, 0],
    ![0, 15, 10, 0, 4],
    ![0, 15, 10, 4, 0],
    ![4, 0, 0, 10, 15],
    ![4, 0, 0, 15, 10],
    ![4, 0, 10, 0, 15],
    ![4, 0, 10, 15, 0],
    ![4, 0, 15, 0, 10],
    ![4, 0, 15, 10, 0],
    ![4, 10, 0, 0, 15],
    ![4, 10, 0, 15, 0],
    ![4, 10, 15, 0, 0],
    ![4, 15, 0, 0, 10],
    ![4, 15, 0, 10, 0],
    ![4, 15, 10, 0, 0],
    ![10, 0, 0, 4, 15],
    ![10, 0, 0, 15, 4],
    ![10, 0, 4, 0, 15],
    ![10, 0, 4, 15, 0],
    ![10, 0, 15, 0, 4],
    ![10, 0, 15, 4, 0],
    ![10, 4, 0, 0, 15],
    ![10, 4, 0, 15, 0],
    ![10, 4, 15, 0, 0],
    ![10, 15, 0, 0, 4],
    ![10, 15, 0, 4, 0],
    ![10, 15, 4, 0, 0],
    ![15, 0, 0, 4, 10],
    ![15, 0, 0, 10, 4],
    ![15, 0, 4, 0, 10],
    ![15, 0, 4, 10, 0],
    ![15, 0, 10, 0, 4],
    ![15, 0, 10, 4, 0],
    ![15, 4, 0, 0, 10],
    ![15, 4, 0, 10, 0],
    ![15, 4, 10, 0, 0],
    ![15, 10, 0, 0, 4],
    ![15, 10, 0, 4, 0],
    ![15, 10, 4, 0, 0]]

theorem sixty_perm : ∀ P, (List.ofFn (sixtyArray P)).Perm [0, 0, 4, 10, 15] := by decide +kernel

theorem sixty_injective : Function.Injective sixtyArray := by decide +kernel

theorem sixty_strict : ∀ P, IsStrictRow (sixtyArray P) := by decide +kernel

theorem sixty_wronskian : CoordWronskian sixtyArray 348 58 := by
  unfold CoordWronskian
  decide +kernel

theorem sixty_types : numTypes sixtyArray = 60 := by decide +kernel

theorem sixty_det : Matrix.det
    !![(0 : ℚ), 0, 4, 10, 15; 0, 0, 4, 15, 10; 0, 0, 10, 4, 15; 0, 4, 0, 10, 15; 4, 0, 0, 10, 15]
      ≠ 0 := by
  eval_det
  norm_num

theorem sixty_rank : rankQ sixtyArray = 5 := by
  apply le_antisymm
  · unfold rankQ
    exact (Matrix.rank_le_card_width _).trans (by simp)
  · exact le_rankQ_of_minor sixtyArray ![0, 1, 2, 6, 24] (fun j => j)
      ![![0, 0, 4, 10, 15], ![0, 0, 4, 15, 10], ![0, 0, 10, 4, 15], ![0, 4, 0, 10, 15],
        ![4, 0, 0, 10, 15]] _
      (by decide +kernel) (by intro i j; fin_cases i <;> fin_cases j <;> simp) sixty_det

theorem thm1_rank4_sixty_types_proof :
    ∃ M : OrderArray (Fin 60), (∀ P, (List.ofFn (M P)).Perm [0, 0, 4, 10, 15]) ∧
      Function.Injective M ∧ (∀ P, IsStrictRow (M P)) ∧ CoordWronskian M 348 58 ∧
      rankQ M = 5 ∧ numTypes M = 60 :=
  ⟨sixtyArray, sixty_perm, sixty_injective, sixty_strict, sixty_wronskian, sixty_rank,
    sixty_types⟩

/-! ### Thirty rows orthogonal to `λ = (3, 3, -2, -2, -2)` -/

/-- Rows `0–11`: `20` on a positive label and `(29, 1)` on an ordered pair of negative labels;
rows `12–23`: `6` on a positive label and `(4, 5)` on an ordered pair of negative labels;
rows `24–29`: `(1, 3)` on the ordered positive pair and `6` on one negative label. -/
def thirtyArray : OrderArray (Fin 30) :=
  ![![20, 0, 29, 1, 0],
    ![20, 0, 29, 0, 1],
    ![20, 0, 1, 29, 0],
    ![20, 0, 0, 29, 1],
    ![20, 0, 1, 0, 29],
    ![20, 0, 0, 1, 29],
    ![0, 20, 29, 1, 0],
    ![0, 20, 29, 0, 1],
    ![0, 20, 1, 29, 0],
    ![0, 20, 0, 29, 1],
    ![0, 20, 1, 0, 29],
    ![0, 20, 0, 1, 29],
    ![6, 0, 4, 5, 0],
    ![6, 0, 4, 0, 5],
    ![6, 0, 5, 4, 0],
    ![6, 0, 0, 4, 5],
    ![6, 0, 5, 0, 4],
    ![6, 0, 0, 5, 4],
    ![0, 6, 4, 5, 0],
    ![0, 6, 4, 0, 5],
    ![0, 6, 5, 4, 0],
    ![0, 6, 0, 4, 5],
    ![0, 6, 5, 0, 4],
    ![0, 6, 0, 5, 4],
    ![1, 3, 6, 0, 0],
    ![1, 3, 0, 6, 0],
    ![1, 3, 0, 0, 6],
    ![3, 1, 6, 0, 0],
    ![3, 1, 0, 6, 0],
    ![3, 1, 0, 0, 6]]

theorem thirty_strict : ∀ P, IsStrictRow (thirtyArray P) := by decide +kernel

theorem thirty_wronskian : CoordWronskian thirtyArray 168 28 := by
  unfold CoordWronskian
  decide +kernel

theorem thirty_lambda :
    ∀ P, 3 * thirtyArray P 0 + 3 * thirtyArray P 1 =
      2 * (thirtyArray P 2 + thirtyArray P 3 + thirtyArray P 4) := by
  decide +kernel

theorem thirty_types : numTypes thirtyArray = 30 := by decide +kernel

theorem thirty_det : Matrix.det
    !![(20 : ℚ), 0, 29, 1; 20, 0, 29, 0; 20, 0, 1, 29; 0, 20, 29, 1] ≠ 0 := by
  eval_det
  norm_num

theorem thirty_rank : rankQ thirtyArray = 4 := by
  apply le_antisymm (rankQ_le_four_of_lambda _ thirty_lambda)
  exact le_rankQ_of_minor thirtyArray ![0, 1, 2, 6] ![0, 1, 2, 3]
    ![![20, 0, 29, 1], ![20, 0, 29, 0], ![20, 0, 1, 29], ![0, 20, 29, 1]] _
    (by decide +kernel) (by intro i j; fin_cases i <;> fin_cases j <;> simp) thirty_det

theorem thm1_rank3_thirty_types_proof :
    ∃ M : OrderArray (Fin 30), (∀ P, IsStrictRow (M P)) ∧ CoordWronskian M 168 28 ∧
      rankQ M = 4 ∧ (∀ P, 3 * M P 0 + 3 * M P 1 = 2 * (M P 2 + M P 3 + M P 4)) ∧
      numTypes M = 30 :=
  ⟨thirtyArray, thirty_strict, thirty_wronskian, thirty_rank, thirty_lambda, thirty_types⟩

/-! ### Display (2.6): the bipyramid -/

/-- The six sign-class permutations of `(2, 6, 12, 0, 0)`. -/
def bipArray : OrderArray (Fin 6) :=
  ![![2, 6, 12, 0, 0], ![6, 2, 12, 0, 0], ![2, 6, 0, 12, 0], ![6, 2, 0, 12, 0],
    ![2, 6, 0, 0, 12], ![6, 2, 0, 0, 12]]

theorem bip_shape : ∀ P, (bipArray P 0 = 2 ∧ bipArray P 1 = 6 ∨ bipArray P 0 = 6 ∧ bipArray P 1 = 2) ∧
    (List.ofFn fun k : Fin 3 => bipArray P (k.natAdd 2)).Perm [12, 0, 0] := by
  decide +kernel

theorem bip_injective : Function.Injective bipArray := by decide +kernel

theorem bip_strict : ∀ P, IsStrictRow (bipArray P) := by decide +kernel

theorem bip_wronskian : CoordWronskian bipArray 24 4 := by
  unfold CoordWronskian
  decide +kernel

theorem bip_lambda :
    ∀ P, 3 * bipArray P 0 + 3 * bipArray P 1 = 2 * (bipArray P 2 + bipArray P 3 + bipArray P 4) := by
  decide +kernel

theorem bip_overlaps :
    pairOverlap bipArray 0 1 = 12 ∧ tripleOverlap bipArray 0 1 2 = 4 ∧
      tripleOverlap bipArray 0 1 3 = 4 ∧ tripleOverlap bipArray 0 1 4 = 4 := by
  decide +kernel

theorem bip_det : Matrix.det !![(2 : ℚ), 6, 12, 0; 6, 2, 12, 0; 2, 6, 0, 12; 2, 6, 0, 0] ≠ 0 := by
  eval_det
  norm_num

theorem bip_rank : rankQ bipArray = 4 := by
  apply le_antisymm (rankQ_le_four_of_lambda _ bip_lambda)
  exact le_rankQ_of_minor bipArray ![0, 1, 2, 4] ![0, 1, 2, 3]
    ![![2, 6, 12, 0], ![6, 2, 12, 0], ![2, 6, 0, 12], ![2, 6, 0, 0]] _
    (by decide +kernel) (by intro i j; fin_cases i <;> fin_cases j <;> simp) bip_det

theorem thm2_bipyramid_proof :
    ∃ M : OrderArray (Fin 6),
      (∀ P, (M P 0 = 2 ∧ M P 1 = 6 ∨ M P 0 = 6 ∧ M P 1 = 2) ∧
        (List.ofFn fun k : Fin 3 => M P (k.natAdd 2)).Perm [12, 0, 0]) ∧
      Function.Injective M ∧ (∀ P, IsStrictRow (M P)) ∧ CoordWronskian M 24 4 ∧ rankQ M = 4 ∧
      pairOverlap M 0 1 = 12 ∧ tripleOverlap M 0 1 2 = 4 ∧ tripleOverlap M 0 1 3 = 4 ∧
      tripleOverlap M 0 1 4 = 4 :=
  ⟨bipArray, bip_shape, bip_injective, bip_strict, bip_wronskian, bip_rank, bip_overlaps⟩

end BerkWronskian
