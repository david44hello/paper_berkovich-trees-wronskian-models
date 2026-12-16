-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BerkWronskian.Proofs.Arrays
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Data.Fin.Rev
import Mathlib.Tactic.LinearCombination

@[expose] public section

open Finset

namespace BerkWronskian

namespace FiveLabels

variable {ι : Type*} [Fintype ι]

/-- The matrix kernel supplies an affine dependence of the columns. -/
private theorem affine_relation (M : OrderArray ι)
    (d : ℕ) (hd : 0 < d) (hcol : ∀ i, colSum M i = d) (hrank : rankQ M = 4) :
    ∃ v : Fin 5 → ℚ, v ≠ 0 ∧ ∑ i, v i = 0 ∧
      ∀ P, ∑ i, (M P i : ℚ) * v i = 0 := by
  let A : Matrix ι (Fin 5) ℚ := Matrix.of fun P i => (M P i : ℚ)
  have lack : ¬ Function.Injective A.mulVecLin := by
    intro hi
    change Module.finrank ℚ (LinearMap.range A.mulVecLin) = 4 at hrank
    rw [LinearMap.finrank_range_of_inj hi, Module.finrank_pi, Fintype.card_fin] at hrank
    contradiction
  obtain ⟨x, y, hxy, ne⟩ := Function.not_injective_iff.mp lack
  let v := x - y
  have hz : A.mulVecLin v = 0 := by rw [show v = x - y from rfl, map_sub, hxy, sub_self]
  have row (P : ι) : ∑ i, (M P i : ℚ) * v i = 0 := by
    simpa [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, A] using congrFun hz P
  refine ⟨v, sub_ne_zero.mpr ne, ?_, row⟩
  have eq : (d : ℚ) * ∑ i, v i = 0 := by
    calc
      _ = ∑ i, (∑ P, (M P i : ℚ)) * v i := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        have hh : (∑ P, (M P i : ℚ)) = d := by exact_mod_cast hcol i
        rw [hh]
      _ = 0 := by simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]; simp [row]
  exact (mul_eq_zero.mp eq).resolve_left (by exact_mod_cast hd.ne')

/-- Relabel the columns by increasing dependence coefficient. Reversing
the order and negating the relation makes the middle coefficient nonnegative. -/
theorem ordered_relation (M : OrderArray ι)
    (d : ℕ) (hd : 0 < d) (hcol : ∀ i, colSum M i = d) (hrank : rankQ M = 4) :
    ∃ (e : Equiv.Perm (Fin 5)) (v : Fin 5 → ℚ), Monotone v ∧ 0 ≤ v 2 ∧ v ≠ 0 ∧
      ∑ i, v i = 0 ∧ ∀ P, ∑ i, (M P (e i) : ℚ) * v i = 0 := by
  obtain ⟨f, hf, hsum, hrow⟩ := affine_relation M d hd hcol hrank
  let e := Tuple.sort f
  let v := f ∘ e
  have hm : Monotone v := Tuple.monotone_sort f
  have hn : v ≠ 0 := by
    intro h
    apply hf
    ext i
    obtain ⟨j, rfl⟩ := e.surjective i
    exact congrFun h j
  have hs : ∑ i, v i = 0 := (Equiv.sum_comp e f).trans hsum
  have hr (P : ι) : ∑ i, (M P (e i) : ℚ) * v i = 0 :=
    (Equiv.sum_comp e (fun i => (M P i : ℚ) * f i)).trans (hrow P)
  by_cases h : 0 ≤ v 2
  · exact ⟨e, v, hm, h, hn, hs, hr⟩
  refine ⟨Fin.revPerm.trans e, fun i => -v i.rev, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun i j hij => neg_le_neg (hm (Fin.rev_le_rev.mpr hij))
  · exact neg_nonneg.mpr (le_of_not_ge h)
  · intro he
    apply hn
    ext i
    simpa using congrFun he i.rev
  · rw [Finset.sum_neg_distrib]
    change -(∑ i, v (Fin.revPerm i)) = 0
    rw [Equiv.sum_comp, hs, neg_zero]
  · intro P
    simp only [Equiv.trans_apply, mul_neg, Finset.sum_neg_distrib]
    rw [show (∑ i, (M P (e (Fin.revPerm i)) : ℚ) * v i.rev) = 0 from
      (Equiv.sum_comp Fin.revPerm (fun i => (M P (e i) : ℚ) * v i)).trans (hr P), neg_zero]

theorem endpoints {v : Fin 5 → ℚ} (hm : Monotone v) (hne : v ≠ 0) (hs : ∑ i, v i = 0) :
    v 0 < 0 ∧ 0 < v 4 := by
  have ex : ∃ i, v i ≠ 0 := by
    by_contra! h
    exact hne (funext h)
  obtain ⟨i, hi⟩ := ex
  constructor
  · by_contra! h
    have all : ∀ j ∈ univ, 0 ≤ v j := fun j _ => h.trans (hm (by omega : 0 ≤ j))
    exact hi ((sum_eq_zero_iff_of_nonneg all).mp hs i (mem_univ _))
  · by_contra! h
    have all : ∀ j ∈ univ, v j ≤ 0 := fun j _ => (hm (by omega : j ≤ (4 : Fin 5))).trans h
    exact hi ((sum_eq_zero_iff_of_nonpos all).mp hs i (mem_univ _))

/-- A dependence cannot be supported only at the two extreme labels:
the corresponding two columns would be equal, and hence zero. -/
theorem no_zero_triple {M : OrderArray ι} {d : ℕ} (hd : 0 < d)
    (hstrict : ∀ P, IsStrictRow (M P)) (hcol : ∀ i, colSum M i = d)
    {e : Equiv.Perm (Fin 5)} {v : Fin 5 → ℚ} (hm : Monotone v) (hne : v ≠ 0)
    (hs : ∑ i, v i = 0) (hr : ∀ P, ∑ i, (M P (e i) : ℚ) * v i = 0)
    {i j k : Fin 5} (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (hi : v i = 0) (hj : v j = 0) (hk : v k = 0) : False := by
  obtain ⟨h0, h4⟩ := endpoints hm hne hs
  have inner (l : Fin 5) (hl : v l = 0) : l ≠ 0 ∧ l ≠ 4 :=
    ⟨fun e => h0.ne (e ▸ hl), fun e => h4.ne' (e ▸ hl)⟩
  have ii := inner i hi
  have jj := inner j hj
  have kk := inner k hk
  have mid (l : Fin 5) (lo : 0 < l) (up : l < 4) : v l = 0 := by
    have : l = i ∨ l = j ∨ l = k := by omega
    rcases this with rfl | rfl | rfl <;> assumption
  have h1 := mid 1 (by decide) (by decide)
  have h2 := mid 2 (by decide) (by decide)
  have h3 := mid 3 (by decide) (by decide)
  simp only [Fin.sum_univ_five, h1, h2, h3, add_zero] at hs
  have h40 : v 4 = - v 0 := by linarith
  have hc : colSum M (e 0) ≠ 0 := by rw [hcol]; exact hd.ne'
  obtain ⟨P, _, hp⟩ := exists_ne_zero_of_sum_ne_zero hc
  have he := hr P
  simp only [Fin.sum_univ_five, h1, h2, h3, h40, mul_zero, add_zero, mul_neg] at he
  have heq : (M P (e 0) : ℚ) = (M P (e 4) : ℚ) := by
    apply mul_right_cancel₀ h0.ne
    linear_combination he
  have eq : M P (e 0) = M P (e 4) := by exact_mod_cast heq
  exact (hstrict P).2 _ _ (e.injective.ne (by decide : (0 : Fin 5) ≠ 4))
    hp (eq ▸ hp) eq

/-- Restrict a weighted sum to the three labels of a row. -/
theorem on_support {f : Fin 5 → ℚ} {i j k : Fin 5}
    (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (hzero : ∀ l, l ≠ i → l ≠ j → l ≠ k → f l = 0) :
    ∑ l, f l = f i + f j + f k := by
  have sub : ({i, j, k} : Finset (Fin 5)) ⊆ univ := subset_univ _
  rw [← sum_subset sub (by
    intro l _ hl
    simp only [mem_insert, mem_singleton, not_or] at hl
    exact hzero l hl.1 hl.2.1 hl.2.2)]
  simp [ij, ik, jk, add_assoc]

end FiveLabels

end BerkWronskian
