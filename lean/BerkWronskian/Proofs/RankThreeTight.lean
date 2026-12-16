-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BerkWronskian.Proofs.RankThree
public import BerkWronskian.Proofs.TightTriples
import Mathlib.Tactic.LinearCombination

@[expose] public section

open Finset

namespace BerkWronskian
namespace FiveLabels

variable {ι : Type*} [Fintype ι] {M : OrderArray ι} {χ : ℕ}

private abbrev Triple := (Fin 5) × (Fin 5) × (Fin 5)
private def support (t : Triple) : Finset (Fin 5) := {t.1, t.2.1, t.2.2}

private def ordered : Finset Triple :=
  univ.filter fun t => t.1 < t.2.1 ∧ t.2.1 < t.2.2

private def tight (M : OrderArray ι) (χ : ℕ) : Finset Triple :=
  univ.filter fun t => t.1 < t.2.1 ∧ t.2.1 < t.2.2 ∧
    tripleOverlap M t.1 t.2.1 t.2.2 = χ

private def missed (M : OrderArray ι) (χ : ℕ) := (ordered \ tight M χ).image support

private theorem mem_missed {i j k : (Fin 5)} (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (h : tripleOverlap M i j k ≠ χ) : {i, j, k} ∈ missed M χ := by
  have lift (x y z : (Fin 5)) (hxy : x < y) (hyz : y < z) (hn : tripleOverlap M x y z ≠ χ)
      (he : ({x,y,z} : Finset (Fin 5)) = {i,j,k}) : {i,j,k} ∈ missed M χ := by
    exact mem_image.mpr ⟨(x,y,z), by simp [ordered, tight, hxy, hyz, hn], he⟩
  have cases : (i < j ∧ j < k) ∨ (i < k ∧ k < j) ∨ (j < i ∧ i < k) ∨
      (j < k ∧ k < i) ∨ (k < i ∧ i < j) ∨ (k < j ∧ j < i) := by omega
  rcases cases with ⟨a,b⟩ | ⟨a,b⟩ | ⟨a,b⟩ | ⟨a,b⟩ | ⟨a,b⟩ | ⟨a,b⟩
  all_goals
    apply lift _ _ _ a b
    · simpa only [tripleOverlap, min_assoc, min_left_comm, min_comm] using h
    · ext; simp only [mem_insert, mem_singleton]
      all_goals tauto

private theorem at_most_two (h : 7 < (tight M χ).card) : (missed M χ).card ≤ 2 := by
  have sub : tight M χ ⊆ ordered := by
    intro t ht
    obtain ⟨hm,hi,hj,_⟩ := mem_filter.mp ht
    exact mem_filter.mpr ⟨hm,hi,hj⟩
  have ten : ordered.card = 10 := by decide +kernel
  unfold missed
  apply card_image_le.trans
  rw [card_sdiff_of_subset sub, ten]
  omega

/-- A nonzero overlap supplies a single row supported on the indicated
three labels, hence a three-term equality in the affine dependence. -/
private theorem witness (hstrict : ∀ P, IsStrictRow (M P))
    {e : Equiv.Perm (Fin 5)} {v : (Fin 5) → ℚ}
    (hr : ∀ P, ∑ i, (M P (e i) : ℚ) * v i = 0)
    {i j k : (Fin 5)} (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (hn : tripleOverlap M (e i) (e j) (e k) ≠ 0) :
    ∃ P, 0 < M P (e i) ∧ 0 < M P (e j) ∧ 0 < M P (e k) ∧
      (M P (e i) : ℚ) * v i + M P (e j) * v j + M P (e k) * v k = 0 := by
  unfold tripleOverlap at hn
  obtain ⟨P, _, hp⟩ := exists_ne_zero_of_sum_ne_zero hn
  have pos := Nat.pos_of_ne_zero hp
  simp only [lt_min_iff] at pos
  obtain ⟨⟨pi,pj⟩,pk⟩ := pos
  refine ⟨P,pi,pj,pk,?_⟩
  have all : ({i,j,k} : Finset (Fin 5)) = univ.filter (fun m => M P (e m) ≠ 0) := by
    apply eq_of_subset_of_card_le
    · simp [insert_subset_iff, pi.ne',pj.ne',pk.ne']
    · have hc := card_filter_add_card_filter_not (s := univ) (fun m => M P (e m) = 0)
      have hz : (univ.filter fun m => M P (e m) = 0).card = 2 :=
        (strict_relabel e (hstrict P)).1
      rw [hz, card_univ, Fintype.card_fin] at hc
      rw [card_insert_of_notMem (by simp [ij,ik]), card_pair jk]
      exact le_of_eq (Nat.add_left_cancel (show 2 + _ = 2 + 3 from hc))
  have zero (l : (Fin 5)) (li : l ≠ i) (lj : l ≠ j) (lk : l ≠ k) : (M P (e l) : ℚ)*v l = 0 := by
    have hl : l ∉ ({i,j,k} : Finset (Fin 5)) := by simp [li,lj,lk]
    rw [all] at hl
    simp at hl
    simp [hl]
  exact (on_support ij ik jk zero).symm.trans (hr P)

/-- A triple of nonnegative coefficients cannot occur. The strictly
positive entry may be in any of the three positions. -/
private theorem one_sign (hstrict : ∀ P, IsStrictRow (M P)) (hχ : 0 < χ)
    {e : Equiv.Perm (Fin 5)} {v : (Fin 5) → ℚ}
    (hr : ∀ P, ∑ i, (M P (e i) : ℚ) * v i = 0)
    {i j k : (Fin 5)} (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (pi : 0 ≤ v i) (pj : 0 ≤ v j) (pk : 0 < v k) :
    {e i, e j, e k} ∈ missed M χ := by
  apply mem_missed (e.injective.ne ij) (e.injective.ne ik) (e.injective.ne jk)
  intro ht
  obtain ⟨P,_,_,hx,eq⟩ := witness hstrict hr ij ik jk (ht.trans_ne hχ.ne')
  have hp := mul_pos (by exact_mod_cast hx : (0 : ℚ) < M P (e k)) pk
  have hi := mul_nonneg (Nat.cast_nonneg (α := ℚ) (M P (e i))) pi
  have hj := mul_nonneg (Nat.cast_nonneg (α := ℚ) (M P (e j))) pj
  linarith only [eq,hp,hi,hj]

/-- Each of the last three letters lies in a deficient triple meeting
one of the first two letters. Otherwise both pairs from it to those
letters would always be tight. -/
private theorem cover (hstrict : ∀ P, IsStrictRow (M P)) (hχ : 0 < χ)
    (hc : CoordWronskian M (6 * χ) χ) {e : Equiv.Perm (Fin 5)} {v : Fin 5 → ℚ}
    (hm : Monotone v) (h2 : 0 ≤ v 2) (h0 : v 0 < 0) (hs : ∑ i, v i = 0)
    (hr : ∀ P, ∑ i, (M P (e i) : ℚ) * v i = 0) (k : Fin 5) (hk : 2 ≤ k) :
    ∃ S ∈ missed M χ, S.card = 3 ∧ e k ∈ S ∧ (e 0 ∈ S ∨ e 1 ∈ S) := by
  have k0 : k ≠ 0 := by omega
  have k1 : k ≠ 1 := by omega
  have i01 : (0 : Fin 5) ≠ 1 := by decide
  have e01 := e.injective.ne i01
  have ek0 := e.injective.ne k0
  have ek1 := e.injective.ne k1
  by_cases h1 : 0 < v 1
  · let l : Fin 5 := if k = 2 then 3 else 2
    have hl : 2 ≤ l := by unfold l; split <;> decide
    have kl : k ≠ l := by unfold l; split <;> omega
    have l1 : l ≠ 1 := by omega
    have h := one_sign hstrict hχ hr kl k1 l1 (h2.trans (hm hk)) (h2.trans (hm hl)) h1
    refine ⟨_, h, ?_, by simp, by simp⟩
    simp [kl, k1, l1]
  by_cases ht : tripleOverlap M (e 0) (e 1) (e k) = χ
  · obtain ⟨P, p0,p1,pk,eq⟩ := witness hstrict hr i01 k0.symm k1.symm (ht.trans_ne hχ.ne')
    have not_min : ¬ (M P (e k) < M P (e 0) ∧ M P (e k) < M P (e 1)) := by
      rintro ⟨a,b⟩
      have hkval : v k ≤ -(v 0 + v 1) := by
        have h3 := hm (by decide : (2 : Fin 5) ≤ 3)
        have h4 := hm (by decide : (3 : Fin 5) ≤ 4)
        rw [Fin.sum_univ_five] at hs
        have : k = 2 ∨ k = 3 ∨ k = 4 := by omega
        rcases this with rfl | rfl | rfl <;> linarith
      have ha := mul_lt_mul_of_neg_right
        (by exact_mod_cast a : (M P (e k) : ℚ) < M P (e 0)) h0
      have hb := mul_le_mul_of_nonpos_right
        (by exact_mod_cast b.le : (M P (e k) : ℚ) ≤ M P (e 1)) (le_of_not_gt h1)
      have hv := mul_le_mul_of_nonneg_left hkval (Nat.cast_nonneg (α := ℚ) (M P (e k)))
      linarith only [eq, ha, hb, hv]
    have diff := (hstrict P).2
    have d01 := diff _ _ e01 p0.ne' p1.ne'
    have dk0 := diff _ _ ek0 pk.ne' p0.ne'
    have dk1 := diff _ _ ek1 pk.ne' p1.ne'
    have top : M P (e 0) < M P (e k) ∧ M P (e 0) < M P (e 1) ∨
        M P (e 1) < M P (e k) ∧ M P (e 1) < M P (e 0) := by omega
    rcases top with ⟨a,b⟩ | ⟨a,b⟩
    · obtain ⟨l, hlk, hl1, hlt⟩ := TightTriples.exists_deficient_of_top_pair hstrict hc
        ek1 ek0.symm e01 P p0 a b
      exact ⟨_, mem_missed ek1 hlk.symm hl1.symm hlt.ne,
        by simp [ek1, hlk.symm, hl1.symm], by simp, by simp⟩
    · obtain ⟨l, hlk, hl0, hlt⟩ := TightTriples.exists_deficient_of_top_pair hstrict hc
        ek0 ek1.symm e01.symm P p1 a b
      exact ⟨_, mem_missed ek0 hlk.symm hl0.symm hlt.ne,
        by simp [ek0, hlk.symm, hl0.symm], by simp, by simp⟩
  · exact ⟨_, mem_missed e01 ek0.symm ek1.symm ht,
      by simp [k0.symm,k1.symm], by simp, by simp⟩

end FiveLabels

open FiveLabels

/-- The nonnegative triple is deficient, and at least two more deficient
triples are needed to cover its three letters. -/
theorem thm1_tight_rank3_proof {ι : Type*} [Fintype ι] (M : OrderArray ι) (χ : ℕ)
    (hχ : 0 < χ) (hstrict : ∀ P, IsStrictRow (M P))
    (hcoord : CoordWronskian M (6 * χ) χ) (hrank : rankQ M = 4) :
    ((univ : Finset (Fin 5 × Fin 5 × Fin 5)).filter fun t =>
      t.1 < t.2.1 ∧ t.2.1 < t.2.2 ∧ tripleOverlap M t.1 t.2.1 t.2.2 = χ).card ≤ 7 := by
  obtain ⟨e,v,hm,h2,hne,hs,hr⟩ :=
    ordered_relation M (6 * χ) (by omega) hcoord.1 hrank
  obtain ⟨h0,h4⟩ := endpoints hm hne hs
  let T : Finset (Fin 5) := {e 2, e 3, e 4}
  have ht : T ∈ missed M χ := one_sign hstrict hχ hr
    (by decide : (2 : Fin 5) ≠ 3) (by decide) (by decide)
    h2 (h2.trans (hm (by decide))) h4
  change (tight M χ).card ≤ 7
  by_contra! h
  have small : ((missed M χ).erase T).card ≤ 1 := by
    rw [card_erase_of_mem ht]
    have := at_most_two h
    omega
  have other (k : Fin 5) (hk : 2 ≤ k) :
      ∃ S ∈ (missed M χ).erase T, S.card = 3 ∧ e k ∈ S := by
    obtain ⟨S, hS, size, mem, hit⟩ := cover hstrict hχ hcoord hm h2 h0 hs hr k hk
    have ne : S ≠ T := by
      intro eq
      rw [eq] at hit
      simp [T] at hit
    exact ⟨S, mem_erase.mpr ⟨ne, hS⟩, size, mem⟩
  obtain ⟨A, ha, size, a⟩ := other 2 le_rfl
  obtain ⟨B, hb, _, b⟩ := other 3 (by decide)
  obtain ⟨C, hc, _, c⟩ := other 4 (by decide)
  rw [card_le_one.mp small _ hb _ ha] at b
  rw [card_le_one.mp small _ hc _ ha] at c
  have sub : T ⊆ A := by simp [T, insert_subset_iff, a, b, c]
  have eq : T = A := eq_of_subset_of_card_le sub (by simp [size,T])
  exact (mem_erase.mp ha).1 eq.symm

end BerkWronskian
