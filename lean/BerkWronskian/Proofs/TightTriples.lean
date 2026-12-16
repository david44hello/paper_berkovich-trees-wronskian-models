-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BerkWronskian.Defs
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Card

/-!
# Tight triples in strict order arrays

The two largest entries of a strict row give a pair through which at least one
triple is deficient. On five labels this forces at least two deficient triples.
-/

@[expose] public section

namespace BerkWronskian

open Finset

namespace TightTriples

private def thirds (i j : Fin 5) : Finset (Fin 5) := (univ.erase j).erase i

private theorem mem_thirds {i j k : Fin 5} : k ∈ thirds i j ↔ k ≠ i ∧ k ≠ j := by
  simp [thirds]

private theorem card_thirds {i j : Fin 5} (hij : i ≠ j) : (thirds i j).card = 3 := by
  simp [thirds, hij]

/-- On a row supported on i, j, k, only k contributes to the sum through i, j. -/
private theorem row_sum_eq {r : Fin 5 → ℕ} (hr : IsStrictRow r) {i j k : Fin 5}
    (hij : i ≠ j) (hk : k ∈ thirds i j) (h : min (min (r i) (r j)) (r k) ≠ 0) :
    ∑ l ∈ thirds i j, min (min (r i) (r j)) (r l) = min (min (r i) (r j)) (r k) := by
  obtain ⟨hki, hkj⟩ := mem_thirds.mp hk
  have hs : ({i, j, k} : Finset (Fin 5)) = univ.filter (fun l => r l ≠ 0) := by
    apply eq_of_subset_of_card_le
    · have hpos := Nat.pos_of_ne_zero h
      simp only [lt_min_iff] at hpos
      obtain ⟨⟨hi, hj⟩, hk'⟩ := hpos
      simp only [insert_subset_iff, singleton_subset_iff, mem_filter, mem_univ, true_and]
      exact ⟨hi.ne', hj.ne', hk'.ne'⟩
    · have hc := card_filter_add_card_filter_not (s := univ) (fun l => r l = 0)
      rw [hr.1, card_univ, Fintype.card_fin] at hc
      rw [card_triple_eq_three_iff.mpr ⟨hij, hki.symm, hkj.symm⟩]
      have hc' : (univ.filter fun l => ¬r l = 0).card ≤ 3 := by omega
      exact hc'
  apply sum_eq_single_of_mem k hk
  intro l hl hlk
  obtain ⟨hli, hlj⟩ := mem_thirds.mp hl
  have hz : r l = 0 := by
    by_contra hn
    have hm : l ∈ univ.filter (fun l => r l ≠ 0) := mem_filter.mpr ⟨mem_univ _, hn⟩
    rw [← hs] at hm
    simp [hli, hlj, hlk] at hm
  simp [hz]

private theorem row_sum_le {r : Fin 5 → ℕ} (hr : IsStrictRow r) {i j : Fin 5} (hij : i ≠ j) :
    ∑ l ∈ thirds i j, min (min (r i) (r j)) (r l) ≤ min (r i) (r j) := by
  by_cases hz : ∑ l ∈ thirds i j, min (min (r i) (r j)) (r l) = 0
  · exact hz.le.trans (Nat.zero_le _)
  obtain ⟨k, hk, h⟩ := exists_ne_zero_of_sum_ne_zero hz
  rw [row_sum_eq hr hij hk h]
  exact min_le_left _ _

variable {ι : Type*} [Fintype ι] {M : OrderArray ι} {d χ : ℕ}

/-- The two largest entries of a strict row belong to a deficient triple. -/
theorem exists_deficient_of_top_pair (hstrict : ∀ P, IsStrictRow (M P))
    (hcoord : CoordWronskian M d χ) {i j k : Fin 5} (hij : i ≠ j)
    (hki : k ≠ i) (hkj : k ≠ j) (P : ι) (hk : 0 < M P k)
    (hi : M P k < M P i) (hj : M P k < M P j) :
    ∃ l, l ≠ i ∧ l ≠ j ∧ tripleOverlap M i j l < χ := by
  have hsum : ∑ l ∈ thirds i j, tripleOverlap M i j l < ∑ _l ∈ thirds i j, χ := by
    rw [sum_const, card_thirds hij, Nat.nsmul_eq_mul]
    refine lt_of_lt_of_le ?_ (hcoord.2.2.1 i j hij)
    unfold tripleOverlap pairOverlap
    rw [sum_comm]
    refine sum_lt_sum (fun Q _ => row_sum_le (hstrict Q) hij) ⟨P, mem_univ _, ?_⟩
    have hlt := lt_min hi hj
    rw [row_sum_eq (hstrict P) hij (mem_thirds.mpr ⟨hki, hkj⟩) (lt_min (hk.trans hlt) hk).ne']
    exact lt_of_le_of_lt (min_le_right _ _) hlt
  obtain ⟨l, hl, hlt⟩ := exists_lt_of_sum_lt hsum
  exact ⟨l, (mem_thirds.mp hl).1, (mem_thirds.mp hl).2, hlt⟩

/-- If all triples through a pair are tight, every positive third entry is at
least the smaller entry of the pair. -/
theorem min_le_of_tight_through_pair (hstrict : ∀ P, IsStrictRow (M P))
    (hcoord : CoordWronskian M d χ) {i j : Fin 5} (hij : i ≠ j)
    (htight : ∀ l, l ≠ i → l ≠ j → tripleOverlap M i j l = χ)
    (P : ι) {k : Fin 5} (hki : k ≠ i) (hkj : k ≠ j) (hk : 0 < M P k) :
    min (M P i) (M P j) ≤ M P k := by
  by_contra! h
  obtain ⟨hi, hj⟩ := lt_min_iff.mp h
  obtain ⟨l, hli, hlj, hlt⟩ :=
    exists_deficient_of_top_pair hstrict hcoord hij hki hkj P hk hi hj
  exact hlt.ne (htight l hli hlj)

/-- It suffices to check increasing triples to get all triples through one label. -/
private theorem tight_at_label {i : Fin 5}
    (h : ∀ a b c : Fin 5, a < b → b < c → i ∈ ({a, b, c} : Finset (Fin 5)) →
      tripleOverlap M a b c = χ) :
    ∀ j, i ≠ j → ∀ k, k ≠ i → k ≠ j → tripleOverlap M i j k = χ := by
  have aux (j k : Fin 5) (hij : i ≠ j) (hki : k ≠ i) (hjk : j < k) :
      tripleOverlap M i j k = χ := by
    rcases lt_or_gt_of_ne hij with hij | hji
    · exact h i j k hij hjk (by simp)
    rcases lt_or_gt_of_ne hki with hki | hik
    · simpa only [tripleOverlap, min_assoc, min_left_comm, min_comm] using
        h j k i hjk hki (by simp)
    · simpa only [tripleOverlap, min_assoc, min_left_comm, min_comm] using
        h j i k hji hik (by simp)
  intro j hij k hki hkj
  rcases lt_or_gt_of_ne hkj with hkj | hjk
  · simpa only [tripleOverlap, min_assoc, min_left_comm, min_comm] using
      aux k j hki.symm hij.symm hkj
  · exact aux j k hij hki hjk

/-- Two labels cannot both lie only on tight triples. A row witnessing a
triple through them would have no possible smallest positive entry. -/
private theorem no_two_labels (hχ : 0 < χ) (hstrict : ∀ P, IsStrictRow (M P))
    (hcoord : CoordWronskian M d χ) {i j : Fin 5} (hij : i ≠ j)
    (hi : ∀ a, i ≠ a → ∀ b, b ≠ i → b ≠ a → tripleOverlap M i a b = χ)
    (hj : ∀ a, j ≠ a → ∀ b, b ≠ j → b ≠ a → tripleOverlap M j a b = χ) : False := by
  obtain ⟨k, hk⟩ := card_pos.mp (show 0 < (thirds i j).card by rw [card_thirds hij]; decide)
  obtain ⟨hki, hkj⟩ := mem_thirds.mp hk
  have hne : tripleOverlap M i j k ≠ 0 := (hi j hij k hki hkj).trans_ne hχ.ne'
  unfold tripleOverlap at hne
  obtain ⟨P, -, hP⟩ := exists_ne_zero_of_sum_ne_zero hne
  have hpos := Nat.pos_of_ne_zero hP
  simp only [lt_min_iff] at hpos
  obtain ⟨⟨hPi, hPj⟩, hPk⟩ := hpos
  have h₁ := min_le_of_tight_through_pair hstrict hcoord hij (hi j hij) P hki hkj hPk
  have h₂ := min_le_of_tight_through_pair hstrict hcoord hki.symm (hi k hki.symm)
    P hij.symm hkj.symm hPj
  have h₃ := min_le_of_tight_through_pair hstrict hcoord hkj.symm (hj k hkj.symm)
    P hij hki.symm hPi
  have hij' := (hstrict P).2 i j hij hPi.ne' hPj.ne'
  have hki' := (hstrict P).2 k i hki hPk.ne' hPi.ne'
  have hkj' := (hstrict P).2 k j hkj hPk.ne' hPj.ne'
  omega

end TightTriples

open TightTriples

/-- Theorem 1(3). At most eight of the ten triple inequalities are tight. -/
theorem thm1_tight_triples_proof {ι : Type*} [Fintype ι] (M : OrderArray ι) (χ : ℕ)
    (hχ : 0 < χ) (hstrict : ∀ P, IsStrictRow (M P))
    (hcoord : CoordWronskian M (6 * χ) χ) :
    ((univ : Finset (Fin 5 × Fin 5 × Fin 5)).filter fun t =>
      t.1 < t.2.1 ∧ t.2.1 < t.2.2 ∧ tripleOverlap M t.1 t.2.1 t.2.2 = χ).card ≤ 8 := by
  let triples := (univ : Finset (Fin 5 × Fin 5 × Fin 5)).filter fun t =>
    t.1 < t.2.1 ∧ t.2.1 < t.2.2
  let tight := (univ : Finset (Fin 5 × Fin 5 × Fin 5)).filter fun t =>
    t.1 < t.2.1 ∧ t.2.1 < t.2.2 ∧ tripleOverlap M t.1 t.2.1 t.2.2 = χ
  change tight.card ≤ 8
  have hten : triples.card = 10 := by
    unfold triples
    decide +kernel
  have hsub : tight ⊆ triples := by
    intro t ht
    obtain ⟨ht, h₁, h₂, -⟩ := mem_filter.mp ht
    exact mem_filter.mpr ⟨ht, h₁, h₂⟩
  by_contra! h
  have hsmall : (triples \ tight).card ≤ 1 := by
    rw [card_sdiff_of_subset hsub, hten]
    omega
  obtain ⟨⟨a, b, c⟩, hmissing⟩ := card_le_one_iff_subset_singleton.mp hsmall
  -- There are at least two labels outside the only possible exception.
  let s : Finset (Fin 5) := {a, b, c}
  have hout : 1 < (univ \ s).card := by
    refine lt_of_lt_of_le ?_ (le_card_sdiff _ _)
    rw [card_univ, Fintype.card_fin]
    have hs : s.card ≤ 3 := card_le_three
    omega
  have hall (x : Fin 5) (hx : x ∈ univ \ s) :
      ∀ i j k : Fin 5, i < j → j < k → x ∈ ({i, j, k} : Finset (Fin 5)) →
        tripleOverlap M i j k = χ := by
    intro i j k hij hjk hmem
    by_contra hn
    have ht : (i, j, k) ∈ triples \ tight := by simp [triples, tight, hij, hjk, hn]
    have heq := mem_singleton.mp (hmissing ht)
    simp only [Prod.mk.injEq] at heq
    obtain ⟨rfl, rfl, rfl⟩ := heq
    exact (mem_sdiff.mp hx).2 hmem
  obtain ⟨i, hi, j, hj, hij⟩ := one_lt_card.mp hout
  exact no_two_labels hχ hstrict hcoord hij
    (tight_at_label (hall i hi)) (tight_at_label (hall j hj))

end BerkWronskian
