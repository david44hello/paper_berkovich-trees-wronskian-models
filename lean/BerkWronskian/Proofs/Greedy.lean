-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BerkWronskian.Defs
public import Mathlib.Data.Multiset.Sort
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Algebra.BigOperators.Group.Multiset.Basic

@[expose] public section

open Finset

namespace BerkWronskian



/-- A sorted list without repetitions needs no upward shifts. -/
private theorem unchanged {xs : List ℕ} {lo : ℕ} (ord : xs.Pairwise (· ≤ ·))
    (nodup : xs.Nodup) (le : ∀ x ∈ xs, lo ≤ x) : greedyWeight lo xs = xs.sum := by
  induction xs generalizing lo with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨first, rest⟩ := List.pairwise_cons.mp ord
    obtain ⟨new, tail⟩ := List.nodup_cons.mp nodup
    rw [greedyWeight, max_eq_right (le x (by simp)), List.sum_cons, ih rest tail]
    intro y hy
    exact Nat.succ_le_of_lt (lt_of_le_of_ne (first y hy) (fun h => new (h.symm ▸ hy)))

/-- A subfamily of a strict row has at most two zeros and has no
repeated positive order. Removing one zero leaves distinct entries. -/
private theorem erase_nodup {r : Fin 5 → ℕ} (strict : IsStrictRow r)
    (J : Finset (Fin 5)) : ((J.val.map r).erase 0).Nodup := by
  apply Multiset.nodup_iff_count_le_one.mpr
  intro n
  have count : (J.val.map r).count n = (J.filter fun i => r i = n).card := by
    rw [Multiset.count_map, Finset.card, Finset.filter_val]
    simp only [eq_comm]
  by_cases h : n = 0
  · subst n
    rw [Multiset.count_erase_self, count]
    have le := card_le_card (filter_subset_filter (fun i => r i = 0) (subset_univ J))
    rw [strict.1] at le
    omega
  · rw [Multiset.count_erase_of_ne h, count]
    apply card_le_one.mpr
    intro i hi j hj
    have a := (mem_filter.mp hi).2
    have b := (mem_filter.mp hj).2
    by_contra ne
    exact strict.2 i j ne (a.trans_ne h) (b.trans_ne h) (a.trans b.symm)

private theorem weight_eq {r : Fin 5 → ℕ} (strict : IsStrictRow r)
    (I : Finset (Fin 5)) (hi : Iᶜ.Nonempty) :
    localWeight r I = (∑ i ∈ I, r i) + Iᶜ.inf' hi r := by
  obtain ⟨q, hq, hm⟩ := exists_mem_eq_inf' hi r
  have notin : q ∉ I := mem_compl.mp hq
  let L := (r q ::ₘ I.val.map r).erase 0
  have nodup : L.Nodup := by
    simpa only [L, insert_val_of_notMem notin, Multiset.map_cons] using
      erase_nodup strict (insert q I)
  have nodup' : (L.sort (· ≤ ·)).Nodup := by
    rw [← Multiset.coe_nodup, Multiset.sort_eq]
    exact nodup
  have sm : L.sum = r q + (∑ i ∈ I, r i) := by
    unfold L
    by_cases z : 0 ∈ r q ::ₘ I.val.map r
    · have hz := Multiset.sum_erase z
      rw [zero_add, Multiset.sum_cons] at hz
      exact hz
    · rw [Multiset.erase_of_notMem z, Multiset.sum_cons]
      rfl
  unfold localWeight
  rw [dite_eq_left hi, hm]
  change greedyWeight 0 (L.sort (· ≤ ·)) = _
  rw [unchanged (Multiset.pairwise_sort ..) nodup' (by intros; omega),
    ← Multiset.sum_coe, Multiset.sort_eq, sm, add_comm]

/-- On strict rows the excess over the column sums is exactly the
minimum on the complementary set. -/
private theorem local_excess {ι : Type*} [Fintype ι] (M : OrderArray ι) (d : ℕ)
    (hstrict : ∀ P, IsStrictRow (M P)) (hcol : ∀ i, colSum M i = d)
    (J : Finset (Fin 5)) (hj : J.Nonempty) :
    ∑ P, localWeight (M P) Jᶜ = Jᶜ.card * d + ∑ P, J.inf' hj (M P) := by
  have eq (P : ι) :
      localWeight (M P) Jᶜ = (∑ i ∈ Jᶜ, M P i) + J.inf' hj (M P) := by
    simpa only [compl_compl] using weight_eq (hstrict P) Jᶜ (by simpa)
  simp_rw [eq]
  rw [sum_add_distrib, sum_comm]
  change (∑ i ∈ Jᶜ, colSum M i) + _ = _
  simp [hcol]

private theorem inf_two (r : Fin 5 → ℕ) (i j : Fin 5)
    (h : ({i,j} : Finset (Fin 5)).Nonempty) : ({i,j} : Finset (Fin 5)).inf' h r =
      min (r i) (r j) := by
  rw [inf'_insert (singleton_nonempty j), inf'_singleton]

private theorem inf_three (r : Fin 5 → ℕ) (i j k : Fin 5)
    (h : ({i,j,k} : Finset (Fin 5)).Nonempty) : ({i,j,k} : Finset (Fin 5)).inf' h r =
      min (min (r i) (r j)) (r k) := by
  rw [inf'_insert (insert_nonempty j {k}), inf_two, min_assoc]

theorem thm1_local_iff_proof {ι : Type*} [Fintype ι] (M : OrderArray ι) (d χ : ℕ)
    (hstrict : ∀ P, IsStrictRow (M P)) (hcol : ∀ i, colSum M i = d) :
    CoordWronskian M d χ ↔ ∀ I : Finset (Fin 5), 2 ≤ I.card → I.card ≤ 4 →
      ∑ P, localWeight (M P) I ≤ I.card * d + I.card.choose 2 * χ := by
  have excess := local_excess M d hstrict hcol
  constructor
  · intro hc I hlo hhi
    let J := Iᶜ
    have size : I.card + J.card = 5 := by simp [J]
    have jj : J.Nonempty := card_pos.mp (by omega)
    have row : ∑ P, localWeight (M P) I = I.card * d + ∑ P, J.inf' jj (M P) := by
      simpa only [show Jᶜ = I from compl_compl I] using excess J jj
    rw [row, Nat.add_le_add_iff_left]
    have cases : J.card = 1 ∨ J.card = 2 ∨ J.card = 3 := by omega
    rcases cases with h | h | h
    · rw [show I.card = 4 by omega, show Nat.choose 4 2 = 6 from rfl]
      obtain ⟨i, e⟩ := card_eq_one.mp h
      have same (r : Fin 5 → ℕ) : J.inf' jj r = r i := by simp [e]
      simp_rw [same]
      exact (hcol i).le.trans hc.2.1
    · rw [show I.card = 3 by omega, show Nat.choose 3 2 = 3 from rfl]
      obtain ⟨i,j,ij,e⟩ := card_eq_two.mp h
      have same (r : Fin 5 → ℕ) : J.inf' jj r = min (r i) (r j) := by
        simpa only [e] using inf_two r i j (by simp)
      simp_rw [same]
      exact hc.2.2.1 i j ij
    · rw [show I.card = 2 by omega, show Nat.choose 2 2 = 1 from rfl, one_mul]
      obtain ⟨i,j,k,ij,ik,jk,e⟩ := card_eq_three.mp h
      have same (r : Fin 5 → ℕ) : J.inf' jj r = min (min (r i) (r j)) (r k) := by
        simpa only [e] using inf_three r i j k (by simp)
      simp_rw [same]
      exact hc.2.2.2 i j k ij ik jk
  · intro h
    have bound (J : Finset (Fin 5)) (hj : J.Nonempty) (hi : J.card ≤ 3) :
        ∑ P, J.inf' hj (M P) ≤ (5 - J.card).choose 2 * χ := by
      have hcard : Jᶜ.card = 5 - J.card := by rw [card_compl, Fintype.card_fin]
      have := card_pos.mpr hj
      have test := h Jᶜ (by omega) (by omega)
      rw [excess J hj, Nat.add_le_add_iff_left, hcard] at test
      exact test
    refine ⟨hcol, ?_, ?_, ?_⟩
    · have one := bound {0} (by simp) (by simp)
      simpa only [card_singleton, inf'_singleton, show Nat.choose (5 - 1) 2 = 6 from rfl,
        ← show colSum M 0 = ∑ P, M P 0 from rfl, hcol] using one
    · intro i j ij
      have two := bound {i,j} (by simp) (card_le_two.trans (by decide))
      rw [card_pair ij, show Nat.choose (5 - 2) 2 = 3 from rfl] at two
      simp_rw [inf_two] at two
      exact two
    · intro i j k ij ik jk
      have three := bound {i,j,k} (by simp) card_le_three
      rw [card_insert_of_notMem (by simp [ij, ik]), card_pair jk,
        show Nat.choose (5 - (2 + 1)) 2 = 1 from rfl, one_mul] at three
      simp_rw [inf_three] at three
      exact three

end BerkWronskian
