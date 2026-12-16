-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BerkWronskian.Defs
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Covering projected ranks in a plane

A spanning family with zero sum either contains three distinct directions
or has two distinct representatives of each of two directions.
-/

@[expose] public section

namespace BerkWronskian

open Finset Module Submodule

section

variable {K W : Type*} [Field K] [AddCommGroup W] [Module K W]

/-- Two different lines contribute one dimension each when present. -/
private theorem line_pair_bound [FiniteDimensional K W]
    {A B : Prop} [Decidable A] [Decidable B] {U V T : Submodule K W}
    (hU : finrank K U = 1) (hV : finrank K V = 1) (hne : U ≠ V)
    (ha : A → U ≤ T) (hb : B → V ≤ T) :
    (if A then 1 else 0) + (if B then 1 else 0) ≤ finrank K T := by
  by_cases hA : A
  · by_cases hB : B
    · have htwo : 2 ≤ finrank K T := by
        by_contra! h
        have he : finrank K T = 1 := by
          have := Submodule.finrank_mono (ha hA)
          omega
        exact hne ((Submodule.eq_of_le_of_finrank_eq (ha hA) (hU.trans he.symm)).trans
          (Submodule.eq_of_le_of_finrank_eq (hb hB) (hV.trans he.symm)).symm)
      simpa [hA, hB] using htwo
    · simpa [hA, hB, hU] using Submodule.finrank_mono (ha hA)
  · by_cases hB : B
    · simpa [hA, hB, hV] using Submodule.finrank_mono (hb hB)
    · simp [hA, hB]

/-- If only two lines occur, the zero sum rules out a lone representative. -/
private theorem second_on_line [FiniteDimensional K W]
    {q : Fin 5 → W} (hsum : ∑ i, q i = 0) {U V : Submodule K W}
    (hU : finrank K U = 1) (hcover : ∀ a, q a ∈ U ∨ q a ∈ V)
    {i : Fin 5} (hi : q i ∉ V) :
    ∃ j, i ≠ j ∧ span K {q j} = U := by
  have hmore : ∃ j, i ≠ j ∧ q j ∉ V := by
    by_contra! h
    have hrest : ∑ j ∈ univ.erase i, q j ∈ V :=
      V.sum_mem fun j hj => h j (mem_erase.mp hj).1.symm
    apply hi
    rw [eq_neg_of_add_eq_zero_left ((univ.add_sum_erase q (mem_univ i)).trans hsum)]
    exact V.neg_mem hrest
  obtain ⟨j, hij, hj⟩ := hmore
  have hj0 : q j ≠ 0 := fun e => hj (e.symm ▸ V.zero_mem)
  refine ⟨j, hij, Submodule.eq_of_le_of_finrank_eq ?_ ?_⟩
  · exact (span_singleton_le_iff_mem ..).mpr ((hcover j).resolve_right hj)
  · exact (finrank_span_singleton hj0).trans hU.symm

end

private theorem three_directions {A B C : Prop} [Decidable A] [Decidable B] [Decidable C]
    {r : ℕ}
    (hab : (if A then 1 else 0) + (if B then 1 else 0) ≤ r)
    (hac : (if A then 1 else 0) + (if C then 1 else 0) ≤ r)
    (hbc : (if B then 1 else 0) + (if C then 1 else 0) ≤ r) :
    (if A then 1 else 0) + (if B then 1 else 0) + (if C then 1 else 0) ≤
      r + (if A ∧ B ∧ C then 1 else 0) := by
  grind

private theorem two_directions {A B C D : Prop}
    [Decidable A] [Decidable B] [Decidable C] [Decidable D] {r : ℕ}
    (h : (if A ∨ B then 1 else 0) + (if C ∨ D then 1 else 0) ≤ r) :
    (if A then 1 else 0) + (if B then 1 else 0) +
      (if C then 1 else 0) + (if D then 1 else 0) ≤
      r + (if A ∧ B then 1 else 0) + (if C ∧ D then 1 else 0) := by
  grind

theorem plane_cover {K W : Type*} [Field K] [AddCommGroup W] [Module K W]
    [FiniteDimensional K W] (q : Fin 5 → W) (hdim : Module.finrank K W = 2)
    (hspan : Submodule.span K (Set.range q) = ⊤) (hsum : ∑ i, q i = 0) :
    (∃ i j k : Fin 5, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧
      ∀ S : Finset (Fin 5),
      (if i ∈ S then 1 else 0) + (if j ∈ S then 1 else 0) + (if k ∈ S then 1 else 0) ≤
        Module.finrank K ↥(Submodule.span K (q '' (S : Set (Fin 5)))) +
        (if i ∈ S ∧ j ∈ S ∧ k ∈ S then 1 else 0)) ∨
    (∃ i j k l : Fin 5, i ≠ j ∧ k ≠ l ∧
      ∀ S : Finset (Fin 5),
      (if i ∈ S then 1 else 0) + (if j ∈ S then 1 else 0) +
      (if k ∈ S then 1 else 0) + (if l ∈ S then 1 else 0) ≤
        Module.finrank K ↥(Submodule.span K (q '' (S : Set (Fin 5)))) +
        (if i ∈ S ∧ j ∈ S then 1 else 0) + (if k ∈ S ∧ l ∈ S then 1 else 0)) := by
  have outside (U : Submodule K W) (hU : finrank K U < 2) : ∃ a, q a ∉ U := by
    by_contra! h
    have hle : (⊤ : Submodule K W) ≤ U := by
      rw [← hspan, Submodule.span_le]
      rintro _ ⟨a, rfl⟩
      exact h a
    have := Submodule.finrank_mono hle
    rw [finrank_top, hdim] at this
    exact hU.not_ge this
  let L (a : Fin 5) := span K {q a}
  have self (a : Fin 5) : q a ∈ L a := mem_span_singleton_self _
  have present (S : Finset (Fin 5)) (a : Fin 5) (ha : a ∈ S) :
      L a ≤ span K (q '' (S : Set (Fin 5))) :=
    (span_singleton_le_iff_mem ..).mpr (subset_span ⟨a, ha, rfl⟩)
  obtain ⟨i, hi⟩ := outside ⊥ (by simp)
  have hi0 : q i ≠ 0 := by simpa using hi
  have hLi : finrank K (L i) = 1 := finrank_span_singleton hi0
  obtain ⟨j, hj⟩ := outside (L i) (by rw [hLi]; decide)
  have hj0 : q j ≠ 0 := fun e => hj (e.symm ▸ (L i).zero_mem)
  have hLj : finrank K (L j) = 1 := finrank_span_singleton hj0
  have hij : L i ≠ L j := fun e => hj (e.symm ▸ self j)
  by_cases third : ∃ k, q k ∉ L i ∧ q k ∉ L j
  · obtain ⟨k, hki, hkj⟩ := third
    have hk0 : q k ≠ 0 := fun e => hki (e.symm ▸ (L i).zero_mem)
    have hLk : finrank K (L k) = 1 := finrank_span_singleton hk0
    have hik : L i ≠ L k := fun e => hki (e.symm ▸ self k)
    have hjk : L j ≠ L k := fun e => hkj (e.symm ▸ self k)
    left
    refine ⟨i, j, k, ne_of_apply_ne L hij, ne_of_apply_ne L hik, ne_of_apply_ne L hjk, ?_⟩
    intro S
    exact three_directions
      (line_pair_bound hLi hLj hij (present S i) (present S j))
      (line_pair_bound hLi hLk hik (present S i) (present S k))
      (line_pair_bound hLj hLk hjk (present S j) (present S k))
  · have hcover (a : Fin 5) : q a ∈ L i ∨ q a ∈ L j := by
      by_contra! h
      exact third ⟨a, h⟩
    have hi' : q i ∉ L j := fun h =>
      hij (Submodule.eq_of_le_of_finrank_eq ((span_singleton_le_iff_mem ..).mpr h)
        (hLi.trans hLj.symm))
    obtain ⟨k, hik, hk⟩ := second_on_line hsum hLi hcover hi'
    obtain ⟨l, hjl, hl⟩ := second_on_line hsum hLj (fun a => (hcover a).symm) hj
    right
    refine ⟨i, k, j, l, hik, hjl, ?_⟩
    intro S
    apply two_directions
    refine line_pair_bound hLi hLj hij ?_ ?_
    · exact Or.rec (present S i) (fun h => hk ▸ present S k h)
    · exact Or.rec (present S j) (fun h => hl ▸ present S l h)

end BerkWronskian
