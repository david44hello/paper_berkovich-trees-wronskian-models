-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BerkWronskian.Defs
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

@[expose] public section

open Finset Module

namespace BerkWronskian

namespace Layers
variable {ι : Type*} [Fintype ι] {d χ : ℕ}

def level (r : Fin 5 → ℕ) (t : ℕ) := univ.filter fun i => t < r i

def mass (M : OrderArray ι) (f : Finset (Fin 5) → ℕ) : ℕ :=
  ∑ P, ∑ t ∈ range (∑ i, M P i), f (level (M P) t)

def single (i : Fin 5) (S : Finset (Fin 5)) := if i ∈ S then 1 else 0
def pair (i j : Fin 5) (S : Finset (Fin 5)) := if i ∈ S ∧ j ∈ S then 1 else 0
def triple (i j k : Fin 5) (S : Finset (Fin 5)) :=
  if i ∈ S ∧ j ∈ S ∧ k ∈ S then 1 else 0

theorem mass_add (M : OrderArray ι) (f g : Finset (Fin 5) → ℕ) :
    mass M (fun S => f S + g S) = mass M f + mass M g := by
  simp only [mass, sum_add_distrib]

theorem mass_mono (M : OrderArray ι) {f g : Finset (Fin 5) → ℕ}
    (h : ∀ S, f S ≤ g S) : mass M f ≤ mass M g :=
  sum_le_sum fun _ _ => sum_le_sum fun _ _ => h _

private theorem heights {a b : ℕ} (h : a ≤ b) :
    (∑ t ∈ range b, if t < a then 1 else 0 : ℕ) = a := by
  rw [← card_filter]
  have eq : (range b).filter (fun t => t < a) = range a := by
    ext t
    simp only [mem_filter, mem_range]
    exact and_iff_right_of_imp (fun ht => ht.trans_le h)
  rw [eq, card_range]

private theorem cutoff (r : Fin 5 → ℕ) (i : Fin 5) : r i ≤ ∑ j, r j :=
  single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ i)

theorem mass_single (M : OrderArray ι) (i : Fin 5) : mass M (single i) = colSum M i := by
  unfold mass colSum
  refine sum_congr rfl fun P _ => ?_
  simp only [single, level, mem_filter, mem_univ, true_and]
  exact heights (cutoff (M P) i)

theorem mass_pair (M : OrderArray ι) (i j : Fin 5) :
    mass M (pair i j) = pairOverlap M i j := by
  unfold mass pairOverlap
  refine sum_congr rfl fun P _ => ?_
  simp only [pair, level, mem_filter, mem_univ, true_and, ← lt_min_iff]
  exact heights ((min_le_left _ _).trans (cutoff (M P) i))

theorem mass_triple (M : OrderArray ι) (i j k : Fin 5) :
    mass M (triple i j k) = tripleOverlap M i j k := by
  unfold mass tripleOverlap
  refine sum_congr rfl fun P _ => ?_
  simp only [triple, level, mem_filter, mem_univ, true_and, ← lt_min_iff, ← min_assoc]
  exact heights ((min_le_left _ _).trans ((min_le_left _ _).trans (cutoff (M P) i)))

theorem mass_card (M : OrderArray ι) (hc : CoordWronskian M d χ) :
    mass M Finset.card = 5 * d := by
  have eq : (Finset.card : Finset (Fin 5) → ℕ) =
      (fun S => single 0 S + single 1 S + single 2 S + single 3 S + single 4 S) := by
    ext S
    simpa only [single, Fin.sum_univ_five] using
      (Finset.card_eq_sum_ite (subset_univ S))
  rw [eq]
  simp only [mass_add, mass_single, hc.1]
  omega

/-- The total number of layers supporting a specified set of labels. -/
def contains (T S : Finset (Fin 5)) := if T ⊆ S then 1 else 0

private theorem big_zero (M : OrderArray ι) (hs : ∀ P, IsStrictRow (M P))
    (T : Finset (Fin 5)) (ht : 3 < T.card) : mass M (contains T) = 0 := by
  apply sum_eq_zero
  intro P _
  apply sum_eq_zero
  intro t _
  have bound : (level (M P) t).card ≤ 3 := by
    have hc := card_filter_add_card_filter_not (s := univ) (fun i => M P i = 0)
    rw [(hs P).1, card_univ, Fintype.card_fin] at hc
    have sub : level (M P) t ⊆ univ.filter fun i => ¬M P i = 0 := by
      intro i hi
      have := (mem_filter.mp hi).2
      exact mem_filter.mpr ⟨mem_univ _, by omega⟩
    exact (card_le_card sub).trans (by omega)
  exact ite_eq_right (fun sub => ht.not_ge ((card_le_card sub).trans bound))

theorem contains_le (M : OrderArray ι) (hs : ∀ P, IsStrictRow (M P))
    (hc : CoordWronskian M d χ) (T : Finset (Fin 5)) (ht : T.Nonempty) :
    mass M (contains T) ≤
      if T.card = 1 then d else if T.card = 2 then 3 * χ else if T.card = 3 then χ else 0 := by
  have pos := card_pos.mpr ht
  split_ifs with h1 h2 h3
  · obtain ⟨i, rfl⟩ := card_eq_one.mp h1
    have eq : contains {i} = single i := by ext S; simp [contains, single]
    rw [eq, mass_single, hc.1]
  · obtain ⟨i,j,ij,rfl⟩ := card_eq_two.mp h2
    have eq : contains {i,j} = pair i j := by ext S; simp [contains, pair, insert_subset_iff]
    rw [eq, mass_pair]
    exact hc.2.2.1 i j ij
  · obtain ⟨i,j,k,ij,ik,jk,rfl⟩ := card_eq_three.mp h3
    have eq : contains {i,j,k} = triple i j k := by
      ext S; simp [contains, triple, insert_subset_iff]
    rw [eq, mass_triple]
    exact hc.2.2.2 i j k ij ik jk
  · exact (big_zero M hs T (by omega)).le

end Layers
end BerkWronskian
