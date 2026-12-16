-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BerkWronskian.Proofs.Arrays
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Theorem 1: at most six tight pairs

Join labels whose pair overlap is `3χ`. Three edges at the same label force equality
in a row-wise inclusion-exclusion bound. This controls the order of each entry in terms
of its degree and forces all triples through two of these edges to be tight.
-/

@[expose] public section

namespace BerkWronskian

open Finset

namespace TightPairs

variable {ι : Type*} [Fintype ι] {M : OrderArray ι} {χ : ℕ} {i j k l : Fin 5}

private def neighbors (M : OrderArray ι) (χ : ℕ) (i : Fin 5) : Finset (Fin 5) :=
  univ.filter fun j => i ≠ j ∧ pairOverlap M i j = 3 * χ

private theorem mem_neighbors :
    j ∈ neighbors M χ i ↔ i ≠ j ∧ pairOverlap M i j = 3 * χ := by
  simp [neighbors]

private theorem symm_overlap (M : OrderArray ι) (i j : Fin 5) :
    pairOverlap M j i = pairOverlap M i j := by
  simp [pairOverlap, min_comm]

private theorem reverse_edge (h : j ∈ neighbors M χ i) : i ∈ neighbors M χ j := by
  rw [mem_neighbors, symm_overlap M i j]
  exact ⟨(mem_neighbors.mp h).1.symm, (mem_neighbors.mp h).2⟩

private theorem no_loop (M : OrderArray ι) (χ : ℕ) (i : Fin 5) : i ∉ neighbors M χ i := by
  simp [mem_neighbors]

/-- Inclusion-exclusion for three intervals truncated at height `x`, with the
threefold intersection dropped. -/
private theorem row_bound (x a b c : ℕ) :
    min x a + min x b + min x c ≤ min x (max (max a b) c) +
      min (min x a) b + min (min x a) c + min (min x b) c := by
  omega

/-- The three pair overlaps sum to `9χ`. The union contributes at most `6χ` and the
three triple overlaps at most `χ` each, so all four bounds are equalities. -/
private theorem tight_star (hc : CoordWronskian M (6 * χ) χ)
    (hj : j ∈ neighbors M χ i) (hk : k ∈ neighbors M χ i) (hl : l ∈ neighbors M χ i)
    (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l) :
    tripleOverlap M i j k = χ ∧ ∀ P, M P i ≤ max (max (M P j) (M P k)) (M P l) := by
  obtain ⟨hij, ej⟩ := mem_neighbors.mp hj
  obtain ⟨hik, ek⟩ := mem_neighbors.mp hk
  obtain ⟨hil, el⟩ := mem_neighbors.mp hl
  let f (P : ι) := min (M P i) (max (max (M P j) (M P k)) (M P l))
  have hs : pairOverlap M i j + pairOverlap M i k + pairOverlap M i l ≤
      (∑ P, f P) + tripleOverlap M i j k + tripleOverlap M i j l + tripleOverlap M i k l := by
    unfold pairOverlap tripleOverlap
    simp only [← sum_add_distrib]
    exact sum_le_sum fun P _ => row_bound (M P i) (M P j) (M P k) (M P l)
  have hle : ∀ P ∈ univ, f P ≤ M P i := fun _ _ => min_le_left _ _
  have hf := sum_le_sum hle
  have hcol : ∑ P, M P i = 6 * χ := hc.1 i
  have hjk' := hc.2.2.2 i j k hij hik hjk
  have hjl' := hc.2.2.2 i j l hij hil hjl
  have hkl' := hc.2.2.2 i k l hik hil hkl
  have heq : ∑ P, f P = ∑ P, M P i := by omega
  exact ⟨by omega, fun P => min_eq_left_iff.mp
    ((sum_eq_sum_iff_of_le hle).mp heq P (mem_univ P))⟩

private theorem card_le_four_of_missing {s : Finset (Fin 5)} (h : i ∉ s) : s.card ≤ 4 := by
  have hlt := s.card_lt_iff_ne_univ.mpr (by rintro rfl; exact h (mem_univ _))
  rw [Fintype.card_fin] at hlt
  omega

/-- Of the four other labels, at most two are both neighbors and strictly lower. -/
private theorem degree_add_orderType (hc : CoordWronskian M (6 * χ) χ) (P : ι) (i : Fin 5) :
    (neighbors M χ i).card + orderType (M P) i ≤ 6 := by
  let lower := univ.filter fun j => M P j < M P i
  have hu : (neighbors M χ i ∪ lower).card ≤ 4 :=
    card_le_four_of_missing (i := i) (by simp [lower, no_loop])
  have hi : (neighbors M χ i ∩ lower).card ≤ 2 := by
    by_contra! h
    obtain ⟨j, k, l, hj, hk, hl, hjk, hjl, hkl⟩ := two_lt_card_iff.mp h
    obtain ⟨ej, lj⟩ := mem_inter.mp hj
    obtain ⟨ek, lk⟩ := mem_inter.mp hk
    obtain ⟨el, ll⟩ := mem_inter.mp hl
    have hb := (tight_star hc ej ek el hjk hjl hkl).2 P
    exact hb.not_gt (max_lt (max_lt (mem_filter.mp lj).2 (mem_filter.mp lk).2)
      (mem_filter.mp ll).2)
  change (neighbors M χ i).card + lower.card ≤ 6
  rw [← card_union_add_card_inter]
  exact Nat.add_le_add hu hi

private theorem distinct_orders {r : Fin 5 → ℕ} (hr : IsStrictRow r)
    (hij : i ≠ j) (hi : 0 < r i) (hj : 0 < r j) : orderType r i ≠ orderType r j := by
  rcases lt_or_gt_of_ne (hr.2 i j hij hi.ne' hj.ne') with h | h
  · exact (orderType_lt h).ne
  · exact (orderType_lt h).ne'

private theorem positive_order_bounds (hs : ∀ P, IsStrictRow (M P))
    (hc : CoordWronskian M (6 * χ) χ) {P : ι} (hi : 0 < M P i) :
    2 ≤ orderType (M P) i ∧ (neighbors M χ i).card + orderType (M P) i ≤ 6 :=
  ⟨two_le_orderType (hs P) hi.ne', degree_add_orderType hc P i⟩

/-- Two vertices of degree four would occur together in some row, both with order two. -/
private theorem at_most_one_four (hχ : 0 < χ) (hs : ∀ P, IsStrictRow (M P))
    (hc : CoordWronskian M (6 * χ) χ) :
    (univ.filter fun i => 3 < (neighbors M χ i).card).card ≤ 1 := by
  apply card_le_one.mpr
  intro i hi j hj
  replace hi := (mem_filter.mp hi).2
  replace hj := (mem_filter.mp hj).2
  by_contra hij
  have he : j ∈ neighbors M χ i := by
    by_contra h
    have htwo := one_lt_card_iff.mpr
      ⟨i, j, mem_compl.mpr (no_loop M χ i), mem_compl.mpr h, hij⟩
    rw [card_compl, Fintype.card_fin] at htwo
    omega
  have hp : 0 < pairOverlap M i j := by rw [(mem_neighbors.mp he).2]; omega
  unfold pairOverlap at hp
  obtain ⟨P, -, hP⟩ := sum_pos_iff.mp hp
  obtain ⟨pi, pj⟩ := lt_min_iff.mp hP
  have bi := positive_order_bounds hs hc pi
  have bj := positive_order_bounds hs hc pj
  have hne := distinct_orders (hs P) hij pi pj
  omega

/-- If the center of a two-edge path has degree at least three, the path lies
in a tight triple. Its three positive entries need three distinct orders. -/
private theorem no_path (hχ : 0 < χ) (hs : ∀ P, IsStrictRow (M P))
    (hc : CoordWronskian M (6 * χ) χ)
    (hi : 2 < (neighbors M χ i).card) (hj : 2 < (neighbors M χ j).card)
    (hk : 2 < (neighbors M χ k).card)
    (ej : j ∈ neighbors M χ i) (ek : k ∈ neighbors M χ i) (hjk : j ≠ k) : False := by
  have hthird : ∃ l ∈ neighbors M χ i, l ≠ j ∧ l ≠ k := by
    by_contra! h
    have hsub : neighbors M χ i ⊆ {j, k} := by
      intro l hl
      simp only [mem_insert, mem_singleton]
      exact or_iff_not_imp_left.mpr (h l hl)
    exact hi.not_ge ((card_le_card hsub).trans card_le_two)
  obtain ⟨l, el, hlj, hlk⟩ := hthird
  have hp : 0 < tripleOverlap M i j k := by
    rw [(tight_star hc ej ek el hjk hlj.symm hlk.symm).1]
    exact hχ
  unfold tripleOverlap at hp
  obtain ⟨P, -, hP⟩ := sum_pos_iff.mp hp
  simp only [lt_min_iff] at hP
  obtain ⟨⟨pi, pj⟩, pk⟩ := hP
  have bi := positive_order_bounds hs hc pi
  have bj := positive_order_bounds hs hc pj
  have bk := positive_order_bounds hs hc pk
  have dij := distinct_orders (hs P) (mem_neighbors.mp ej).1 pi pj
  have dik := distinct_orders (hs P) (mem_neighbors.mp ek).1 pi pk
  have djk := distinct_orders (hs P) hjk pj pk
  omega

/-- A vertex of degree at least three misses at most one other vertex. -/
private theorem either_neighbor (hi : 2 < (neighbors M χ i).card)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    j ∈ neighbors M χ i ∨ k ∈ neighbors M χ i := by
  by_contra! h
  have hthree := two_lt_card_iff.mpr
    ⟨i, j, k, mem_compl.mpr (no_loop M χ i), mem_compl.mpr h.1, mem_compl.mpr h.2,
      hij, hik, hjk⟩
  rw [card_compl, Fintype.card_fin] at hthree
  omega

/-- Among three vertices of degree at least three there must be a two-edge path. -/
private theorem at_most_two_high (hχ : 0 < χ) (hs : ∀ P, IsStrictRow (M P))
    (hc : CoordWronskian M (6 * χ) χ) :
    (univ.filter fun i => 2 < (neighbors M χ i).card).card ≤ 2 := by
  by_contra! h
  obtain ⟨i, j, k, hi, hj, hk, hij, hik, hjk⟩ := two_lt_card_iff.mp h
  replace hi := (mem_filter.mp hi).2
  replace hj := (mem_filter.mp hj).2
  replace hk := (mem_filter.mp hk).2
  rcases either_neighbor hi hij hik hjk with eij | eik
  · rcases either_neighbor hk hik.symm hjk.symm hij with eki | ekj
    · exact no_path hχ hs hc hi hj hk eij (reverse_edge eki) hjk
    · exact no_path hχ hs hc hj hi hk (reverse_edge eij) (reverse_edge ekj) hik
  · rcases either_neighbor hj hij.symm hjk hik with eji | ejk
    · exact no_path hχ hs hc hi hj hk (reverse_edge eji) eik hjk
    · exact no_path hχ hs hc hk hi hj (reverse_edge eik) (reverse_edge ejk) hij

/-- Allow two incidences at each vertex, a third at two vertices, and a fourth at one. -/
private theorem degree_sum_le (hχ : 0 < χ) (hs : ∀ P, IsStrictRow (M P))
    (hc : CoordWronskian M (6 * χ) χ) : ∑ i, (neighbors M χ i).card ≤ 13 := by
  calc
    ∑ i, (neighbors M χ i).card ≤ ∑ i, (2 + (if 2 < (neighbors M χ i).card then 1 else 0) +
        (if 3 < (neighbors M χ i).card then 1 else 0)) := by
      apply sum_le_sum
      intro i _
      have h := card_le_four_of_missing (no_loop M χ i)
      split_ifs <;> omega
    _ ≤ 13 := by
      rw [sum_add_distrib, sum_add_distrib, ← card_filter, ← card_filter]
      have h2 := at_most_two_high hχ hs hc
      have h3 := at_most_one_four hχ hs hc
      simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
      omega

/-- The two possible orientations count every increasing pair twice in the degree sum. -/
private theorem degree_sum (M : OrderArray ι) (χ : ℕ) :
    ∑ i, (neighbors M χ i).card =
      2 * ((univ : Finset (Fin 5 × Fin 5)).filter fun t =>
        t.1 < t.2 ∧ pairOverlap M t.1 t.2 = 3 * χ).card := by
  rw [card_filter, ← univ_product_univ, two_mul]
  conv_rhs =>
    lhs
    rw [sum_product]
  rw [sum_product_right, ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rw [neighbors, card_filter, ← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  dsimp only
  rw [symm_overlap M i j]
  split_ifs <;> omega

end TightPairs

/-- Theorem 1(3): at most six pair inequalities are tight on a strict saturated array. -/
theorem thm1_tight_pairs_proof {ι : Type*} [Fintype ι] (M : OrderArray ι) (χ : ℕ)
    (hχ : 0 < χ) (hstrict : ∀ P, IsStrictRow (M P))
    (hcoord : CoordWronskian M (6 * χ) χ) :
    ((univ : Finset (Fin 5 × Fin 5)).filter fun t =>
      t.1 < t.2 ∧ pairOverlap M t.1 t.2 = 3 * χ).card ≤ 6 := by
  have h := TightPairs.degree_sum_le hχ hstrict hcoord
  rw [TightPairs.degree_sum] at h
  omega

end BerkWronskian
