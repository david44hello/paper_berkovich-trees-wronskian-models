-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BerkWronskian.Defs
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

@[expose] public section

namespace BerkWronskian

open Finset

/-- The sum relation spans the kernel of the coefficient map. -/
private theorem lineCut_kernel {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (e : Fin 5 → V) (hdim : Module.finrank K V = 4)
    (hspan : Submodule.span K (Set.range e) = ⊤) (hsum : ∑ i, e i = 0) :
    LinearMap.ker (Fintype.linearCombination K e) = Submodule.span K {(1 : Fin 5 → K)} := by
  apply eq_span_singleton_of_mem_of_finrank_eq_one
  · have h := (Fintype.linearCombination K e).finrank_range_add_finrank_ker
    rw [Fintype.range_linearCombination, hspan, finrank_top, hdim, Module.finrank_pi,
      Fintype.card_fin] at h
    exact Nat.add_left_cancel (n := 4) h
  · simp [LinearMap.mem_ker, Fintype.linearCombination_apply, hsum]
  · exact one_ne_zero

/-- A line determines a cut of the five labels. Every set whose span meets the line
nontrivially contains one side of this cut. -/
theorem line_cut {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (e : Fin 5 → V) (hdim : Module.finrank K V = 4)
    (hspan : Submodule.span K (Set.range e) = ⊤) (hsum : ∑ i, e i = 0)
    (U : Submodule K V) (hU : Module.finrank K U = 1) :
    ∃ T : Finset (Fin 5), T.Nonempty ∧ Tᶜ.Nonempty ∧
      ∀ S : Finset (Fin 5),
        0 < Module.finrank K ↥(U ⊓ Submodule.span K (e '' (S : Set (Fin 5))) : Submodule K V) →
          T ⊆ S ∨ Tᶜ ⊆ S := by
  classical
  obtain ⟨u, hu, hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (Submodule.one_le_finrank_iff.mp hU.ge)
  obtain ⟨c, hc⟩ := (span_range_eq_top_iff_surjective_fintypeLinearCombination K e).mp hspan u
  -- A constant coefficient vector would represent zero.
  have hne : ∃ j, c j ≠ c 0 := by
    by_contra! h
    apply hu0
    rw [← hc, Fintype.linearCombination_apply]
    simp_rw [h]
    rw [← Finset.smul_sum, hsum, smul_zero]
  obtain ⟨j, hj⟩ := hne
  let T := univ.filter fun i => c i = c 0
  refine ⟨T, ⟨0, by simp [T]⟩, ⟨j, by simp [T, hj]⟩, ?_⟩
  intro S hS
  -- The intersection has the full dimension of U, so u has a representation on S.
  have hle : U ≤ Submodule.span K (e '' (S : Set (Fin 5))) :=
    inf_eq_left.mp (Submodule.eq_of_le_of_finrank_le inf_le_left (hU.le.trans hS))
  obtain ⟨d, hd⟩ := (Submodule.mem_span_image_finset_iff_exists_fun' K).mp (hle hu)
  let b : Fin 5 → K := fun i => if i ∈ S then d i else 0
  have hb : Fintype.linearCombination K e b = u := by
    simpa only [Fintype.linearCombination_apply, b, ite_smul, zero_smul, sum_ite_mem_eq] using hd
  -- The difference of the two representations is constant, hence c is constant off S.
  have hker : c - b ∈ LinearMap.ker (Fintype.linearCombination K e) := by
    rw [LinearMap.mem_ker, map_sub, hc, hb, sub_self]
  rw [lineCut_kernel e hdim hspan hsum, Submodule.mem_span_singleton] at hker
  obtain ⟨a, ha⟩ := hker
  have hoff (i : Fin 5) (hi : i ∉ S) : c i = a := by
    simpa [b, hi] using (congrFun ha i).symm
  by_cases hT : T ⊆ S
  · exact Or.inl hT
  obtain ⟨i, hi, hiS⟩ := Finset.not_subset.mp hT
  right
  intro k hk
  by_contra hkS
  apply (mem_compl.mp hk)
  exact mem_filter.mpr ⟨mem_univ _, (hoff k hkS).trans
    ((hoff i hiS).symm.trans (mem_filter.mp hi).2)⟩

end BerkWronskian
