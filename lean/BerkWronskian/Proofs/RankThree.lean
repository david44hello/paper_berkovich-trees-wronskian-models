-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BerkWronskian.Proofs.KernelFive
public import BerkWronskian.Proofs.FlagPatterns
import Mathlib.Tactic.LinearCombination

@[expose] public section

open Finset

namespace BerkWronskian
namespace FiveLabels

theorem count_relabel (e : Equiv.Perm (Fin 5)) (p : Fin 5 → Prop) [DecidablePred p] :
    (univ.filter (fun i => p (e i))).card = (univ.filter p).card := by
  rw [← card_map e.toEmbedding, map_filter]
  simp

theorem strict_relabel (e : Equiv.Perm (Fin 5)) {r : Fin 5 → ℕ} (hr : IsStrictRow r) :
    IsStrictRow (r ∘ e) := by
  refine ⟨(count_relabel e (fun i => r i = 0)).trans hr.1, ?_⟩
  exact fun i j h => hr.2 _ _ (e.injective.ne h)

theorem type_relabel (e : Equiv.Perm (Fin 5)) (r : Fin 5 → ℕ) (i : Fin 5) :
    orderType (r ∘ e) i = orderType r (e i) :=
  count_relabel e (fun j => r j < r (e i))

private theorem type_reflects_lt {r : Fin 5 → ℕ} {i j : Fin 5}
    (h : orderType r i < orderType r j) : r i < r j := by
  by_contra! h'
  apply h.not_ge
  exact card_le_card (fun a ha => mem_filter.mpr ⟨mem_univ a, (mem_filter.mp ha).2.trans_le h'⟩)

/-- The three positive layer widths are x, y-x and z-y. If the three
corresponding coefficient sums all have the same weak sign, orthogonality
forces the coefficient at each of the three labels to vanish. -/
private theorem one_side {x y z a b c : ℚ} (hx : 0 < x) (hy : x < y) (hz : y < z)
    (eq : x * a + y * b + z * c = 0)
    (hc : 0 ≤ c) (hbc : 0 ≤ b + c) (habc : 0 ≤ a + b + c) :
    a = 0 ∧ b = 0 ∧ c = 0 := by
  have he : x * (a+b+c) + (y-x) * (b+c) + (z-y) * c = 0 := by
    linear_combination eq
  have hp := mul_nonneg hx.le habc
  have hq := mul_nonneg (sub_nonneg.mpr hy.le) hbc
  have hr := mul_nonneg (sub_nonneg.mpr hz.le) hc
  have habc' : a+b+c = 0 :=
    (mul_eq_zero.mp (by linarith only [he, hp, hq, hr] : x*(a+b+c) = 0)).resolve_left hx.ne'
  have hbc' : b+c = 0 :=
    (mul_eq_zero.mp (by linarith only [he, hp, hq, hr] : (y-x)*(b+c) = 0)).resolve_left
      (sub_ne_zero.mpr hy.ne')
  have hc' : c = 0 :=
    (mul_eq_zero.mp (by linarith only [he, hp, hq, hr] : (z-y)*c = 0)).resolve_left
      (sub_ne_zero.mpr hz.ne')
  exact ⟨by linarith, by linarith, hc'⟩

private theorem candidate_mem {r : Fin 5 → ℕ} {v : Fin 5 → ℚ} {n : Fin 6}
    (hs : ∑ i, v i = 0) (hf : Fits (pattern n) v)
    (ho : ∑ i, (r i : ℚ) * v i = 0)
    (hn : ∀ {i j k : Fin 5}, i ≠ j → i ≠ k → j ≠ k → v i = 0 → v j = 0 → v k = 0 → False)
    {i j k : Fin 5} (ht : (i, j, k) ∈ flagTriples) (he : flagVec (i, j, k) = orderType r)
    (hstrict : IsStrictRow r) : (i, j, k) ∈ candidates (pattern n) := by
  refine mem_filter.mpr ⟨ht, ?_⟩
  simp only [flagTriples, mem_filter, mem_univ, true_and] at ht
  obtain ⟨hij, hik, hjk⟩ := ht
  have hi : orderType r i = 2 := by rw [← he]; simp [flagVec]
  have hj : orderType r j = 3 := by rw [← he]; simp [flagVec, hij.symm]
  have hk : orderType r k = 4 := by rw [← he]; simp [flagVec, hik.symm, hjk.symm]
  have hx : 0 < r i := by
    by_contra! hz
    have := orderType_eq_zero (Nat.eq_zero_of_le_zero hz)
    omega
  have hy : r i < r j := type_reflects_lt (by omega)
  have hz : r j < r k := type_reflects_lt (by omega)
  have flat (l : Fin 5) (li : l ≠ i) (lj : l ≠ j) (lk : l ≠ k) : (r l : ℚ) * v l = 0 := by
    have h0 : orderType r l = 0 := by rw [← he]; simp [flagVec, li, lj, lk]
    have ez : r l = 0 := by
      by_contra h
      have := two_le_orderType hstrict h
      omega
    rw [ez, Nat.cast_zero, zero_mul]
  rw [on_support hij hik hjk flat] at ho
  obtain ⟨sp, sn⟩ := hf.single k
  obtain ⟨pp, pn⟩ := hf.pair j k hjk
  obtain ⟨tp, tn⟩ := Fits.triple n hf hs hij hik hjk
  have x : 0 < (r i : ℚ) := by exact_mod_cast hx
  have y : (r i : ℚ) < r j := by exact_mod_cast hy
  have z : (r j : ℚ) < r k := by exact_mod_cast hz
  rintro (⟨s, p, t⟩ | ⟨s, p, t⟩)
  · obtain ⟨a,b,c⟩ := one_side x y z ho (sp s) (pp p) (tp t)
    exact hn hij hik hjk a b c
  · have he' : (r i : ℚ)*(-v i) + r j*(-v j) + r k*(-v k) = 0 := by linear_combination -ho
    obtain ⟨a,b,c⟩ := one_side x y z he' (neg_nonneg.mpr (sn s))
      (by linarith only [pn p]) (by linarith only [tn t])
    exact hn hij hik hjk (neg_eq_zero.mp a) (neg_eq_zero.mp b) (neg_eq_zero.mp c)

end FiveLabels

open FiveLabels

theorem thm1_rank3_upper_proof {ι : Type*} [Fintype ι] [DecidableEq ι] (M : OrderArray ι)
    (d : ℕ) (hd : 0 < d) (hstrict : ∀ P, IsStrictRow (M P))
    (hcol : ∀ i, colSum M i = d) (hrank : rankQ M = 4) :
    numTypes M ≤ 30 := by
  obtain ⟨e, v, hm, h2, hv, hs, hr⟩ := ordered_relation M d hd hcol hrank
  obtain ⟨n, hf⟩ := some_pattern hm h2 hs
  let decode := fun t => flagVec t ∘ e.symm
  unfold numTypes
  refine le_trans (card_le_card ?_) (le_trans (card_image_le (f := decode)) (candidate_count n))
  intro f h
  obtain ⟨P, _, rfl⟩ := mem_image.mp h
  have hP := strict_relabel e (hstrict P)
  obtain ⟨⟨i,j,k⟩, ht, he⟩ := mem_image.mp (orderType_mem_flags _ hP)
  refine mem_image.mpr ⟨(i,j,k), candidate_mem hs hf (hr P)
    (fun {_ _ _} => no_zero_triple hd hstrict hcol hm hv hs hr) ht he hP, ?_⟩
  ext l
  simp [decode, he, type_relabel]

end BerkWronskian
