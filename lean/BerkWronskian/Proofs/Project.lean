-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BerkWronskian.Proofs.Layers
public import BerkWronskian.Proofs.LineCut

@[expose] public section

open Finset Module

namespace BerkWronskian.Layers

variable {ι K V : Type*} [Fintype ι] [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] {d χ : ℕ}

noncomputable def intersection (e : Fin 5 → V) (U : Submodule K V)
    (S : Finset (Fin 5)) : ℕ :=
  finrank K ↥(U ⊓ Submodule.span K (e '' (S : Set (Fin 5))) : Submodule K V)

noncomputable def projected (K : Type*) [Field K] {W : Type*} [AddCommGroup W] [Module K W]
    (q : Fin 5 → W) (S : Finset (Fin 5)) : ℕ :=
  finrank K ↥(Submodule.span K (q '' (S : Set (Fin 5))))

theorem adapted_eq (M : OrderArray ι) (e : Fin 5 → V) (U : Submodule K V) :
    ∑ P, adaptedSum e U (M P) = mass M (intersection e U) := by
  have lev (r : Fin 5 → ℕ) (t : ℕ) :
      (level r t : Set (Fin 5)) = {i | t < r i} := by ext i; simp [level]
  unfold adaptedSum mass intersection
  refine sum_congr rfl fun P _ => sum_congr rfl fun t _ => ?_
  rw [← lev (M P) t]

theorem inter_le (e : Fin 5 → V) (U : Submodule K V) (S : Finset (Fin 5)) :
    intersection e U S ≤ finrank K U := Submodule.finrank_mono inf_le_left

/-- Rank-nullity on the span of the surviving labels at a level. -/
theorem layer_bound (e : Fin 5 → V) (U : Submodule K V) (S : Finset (Fin 5)) :
    intersection e U S + projected K (U.mkQ ∘ e) S ≤ S.card := by
  classical
  let L := Submodule.span K (e '' (S : Set (Fin 5)))
  have eq := (U.mkQ.domRestrict L).finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict, LinearMap.ker_domRestrict, Submodule.ker_mkQ,
    ← Submodule.finrank_map_subtype_eq L, Submodule.map_comap_subtype, inf_comm L U] at eq
  have top : finrank K L ≤ S.card := by
    have h := finrank_span_finset_le_card (R := K) (S.image e)
    rw [coe_image] at h
    exact h.trans card_image_le
  have mapL : L.map U.mkQ = Submodule.span K ((U.mkQ ∘ e) '' (S : Set (Fin 5))) := by
    unfold L
    rw [Submodule.map_span, Set.image_image]
    rfl
  rw [mapL, add_comm] at eq
  exact eq.le.trans top

theorem projection_bound (M : OrderArray ι) (hc : CoordWronskian M d χ)
    (e : Fin 5 → V) (U : Submodule K V) :
    mass M (intersection e U) + mass M (projected K (U.mkQ ∘ e)) ≤ 5 * d := by
  rw [← mass_add, ← mass_card M hc]
  exact mass_mono M (layer_bound e U)

omit [FiniteDimensional K V] in
theorem quotient_span (e : Fin 5 → V) (hspan : Submodule.span K (Set.range e) = ⊤)
    (U : Submodule K V) :
    Submodule.span K (Set.range (U.mkQ ∘ e)) = ⊤ := by
  rw [Set.range_comp, ← Submodule.map_span, hspan, Submodule.map_top]
  exact LinearMap.range_eq_top.mpr U.mkQ_surjective

omit [FiniteDimensional K V] in
theorem quotient_sum (e : Fin 5 → V) (hsum : ∑ i, e i = 0) (U : Submodule K V) :
    ∑ i, (U.mkQ ∘ e) i = 0 := by
  simp only [Function.comp_apply, ← map_sum, hsum, map_zero]

/-- For a line it is enough to count layers containing either side
of a single cut of the five labels. -/
theorem line_bound (M : OrderArray ι) (hs : ∀ P, IsStrictRow (M P))
    (hc : CoordWronskian M d χ) (hlarge : 5 * χ ≤ d)
    (e : Fin 5 → V) (hdim : finrank K V = 4)
    (hspan : Submodule.span K (Set.range e) = ⊤) (hsum : ∑ i, e i = 0)
    (U : Submodule K V) (hU : finrank K U = 1) :
    mass M (intersection e U) ≤ d := by
  obtain ⟨T,ht,ht',cut⟩ := line_cut e hdim hspan hsum U hU
  have ineq : mass M (intersection e U) ≤ mass M (contains T) + mass M (contains Tᶜ) := by
    rw [← mass_add]
    apply mass_mono
    intro S
    have le := inter_le e U S
    by_cases pos : 0 < intersection e U S
    · rcases cut S pos with sub | sub
      · simp only [contains, ite_eq_left sub]
        omega
      · simp only [contains, ite_eq_left sub]
        omega
    · omega
  have a := contains_le M hs hc T ht
  have b := contains_le M hs hc Tᶜ ht'
  have size : T.card + Tᶜ.card = 5 := by simp
  have h₁ := card_pos.mpr ht
  have h₂ := card_pos.mpr ht'
  split_ifs at a b <;> omega

end BerkWronskian.Layers
