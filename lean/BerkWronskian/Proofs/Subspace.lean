-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BerkWronskian.Proofs.Project
public import BerkWronskian.Proofs.PlaneCover

@[expose] public section

open Finset Module

namespace BerkWronskian
namespace Layers

variable {ι K W : Type*} [Fintype ι] [Field K] [AddCommGroup W] [Module K W]
    [FiniteDimensional K W] {d χ : ℕ}

/-- A spanning family with sum zero in a nonzero quotient has at least
two nonzero vectors. Their union of levels contributes at least 2d - 3χ. -/
theorem quotient_line (M : OrderArray ι) (hc : CoordWronskian M d χ)
    (q : Fin 5 → W) (hpos : 0 < finrank K W)
    (hspan : Submodule.span K (Set.range q) = ⊤) (hsum : ∑ i, q i = 0) :
    2 * d ≤ mass M (projected K q) + 3 * χ := by
  have nonempty : ∃ i, q i ≠ 0 := by
    by_contra! h
    have hz : Submodule.span K (Set.range q) = ⊥ := by
      apply bot_unique
      rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      exact (Submodule.mem_bot ..).mpr (h i)
    have dims := congrArg (fun S : Submodule K W => finrank K S) (hz.symm.trans hspan)
    simp only [finrank_bot, finrank_top] at dims
    exact hpos.ne dims
  obtain ⟨i, hi⟩ := nonempty
  have more : ∃ j, i ≠ j ∧ q j ≠ 0 := by
    by_contra! h
    rw [sum_eq_single_of_mem i (mem_univ _)
      (fun j _ hji => h j hji.symm)] at hsum
    exact hi hsum
  obtain ⟨j, hij, hj⟩ := more
  have present (S : Finset (Fin 5)) (k : Fin 5) (hk : q k ≠ 0) (mem : k ∈ S) :
      1 ≤ projected K q S := by
    unfold projected
    apply Submodule.one_le_finrank_iff.mpr
    intro bot
    have term : q k ∈ Submodule.span K (q '' (S : Set (Fin 5))) :=
      Submodule.subset_span ⟨k, mem, rfl⟩
    rw [bot] at term
    exact hk ((Submodule.mem_bot ..).mp term)
  have loss : mass M (fun S => single i S + single j S) ≤
      mass M (fun S => projected K q S + pair i j S) := by
    apply mass_mono
    intro S
    have h₁ := present S i hi
    have h₂ := present S j hj
    unfold single pair
    split_ifs <;> grind
  simp only [mass_add, mass_single, mass_pair, hc.1] at loss
  have := hc.2.2.1 i j hij
  omega

/-- In a plane either three distinct directions contribute the three
column sums less a triple overlap, or two pairs contribute four column
sums less their pair overlaps. -/
theorem quotient_plane (M : OrderArray ι) (hc : CoordWronskian M d χ) (hlarge : 5 * χ ≤ d)
    (q : Fin 5 → W) (hdim : finrank K W = 2)
    (hspan : Submodule.span K (Set.range q) = ⊤) (hsum : ∑ i, q i = 0) :
    3 * d ≤ mass M (projected K q) + χ := by
  rcases plane_cover q hdim hspan hsum with ⟨i,j,k,ij,ik,jk,le⟩ | ⟨i,j,k,l,ij,kl,le⟩
  · have loss : mass M (fun S => single i S + single j S + single k S) ≤
        mass M (fun S => projected K q S + triple i j k S) := mass_mono M le
    simp only [mass_add, mass_single, mass_triple, hc.1] at loss
    have := hc.2.2.2 i j k ij ik jk
    omega
  · have loss : mass M (fun S => single i S + single j S + single k S + single l S) ≤
        mass M (fun S => projected K q S + pair i j S + pair k l S) := mass_mono M le
    simp only [mass_add, mass_single, mass_pair, hc.1] at loss
    have h1 := hc.2.2.1 i j ij
    have h2 := hc.2.2.1 k l kl
    omega

end Layers

open Layers

theorem thm1_subspace_proof {ι K V : Type*} [Fintype ι] [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (M : OrderArray ι) (d χ : ℕ)
    (hstrict : ∀ P, IsStrictRow (M P)) (hcoord : CoordWronskian M d χ) (hlarge : 5 * χ ≤ d)
    (e : Fin 5 → V) (hdim : Module.finrank K V = 4)
    (hspan : Submodule.span K (Set.range e) = ⊤) (hsum : ∑ i, e i = 0)
    (U : Submodule K V) :
    ∑ P, adaptedSum e U (M P) ≤ Module.finrank K U * d + (Module.finrank K U).choose 2 * χ := by
  rw [adapted_eq]
  have proj := projection_bound M hcoord e U
  have dims := U.finrank_quotient_add_finrank
  rw [hdim] at dims
  have span := quotient_span e hspan U
  have sum := quotient_sum e hsum U
  have cases : finrank K U = 0 ∨ finrank K U = 1 ∨ finrank K U = 2 ∨
      finrank K U = 3 ∨ finrank K U = 4 := by omega
  rcases cases with hu | hu | hu | hu | hu <;> rw [hu]
  · have zero : mass M (intersection e U) = 0 := by
      apply sum_eq_zero
      intro P _
      apply sum_eq_zero
      intro t _
      exact Nat.eq_zero_of_le_zero ((inter_le e U _).trans hu.le)
    rw [zero]
    exact Nat.zero_le _
  · simpa using line_bound M hstrict hcoord hlarge e hdim hspan hsum U hu
  · have low := quotient_plane M hcoord hlarge (U.mkQ ∘ e) (by omega) span sum
    rw [show Nat.choose 2 2 = 1 from rfl]
    omega
  · have low := quotient_line M hcoord (U.mkQ ∘ e) (by omega) span sum
    rw [show Nat.choose 3 2 = 3 from rfl]
    omega
  · rw [show Nat.choose 4 2 = 6 from rfl]
    have := hcoord.2.1
    omega

end BerkWronskian
