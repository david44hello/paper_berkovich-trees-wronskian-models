-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BerkWronskian.Defs
public import BerkWronskian.Proofs.Greedy
public import BerkWronskian.Proofs.Subspace
public import BerkWronskian.Proofs.TightTriples
public import BerkWronskian.Proofs.TightPairs
public import BerkWronskian.Proofs.Sharp
public import BerkWronskian.Proofs.RankThreeTight
public import BerkWronskian.Proofs.RankThree
public import BerkWronskian.Proofs.ThreeShapes
public import BerkWronskian.Proofs.FourShapes
public import BerkWronskian.Proofs.Active
public import BerkWronskian.Proofs.Arrays
public import BerkWronskian.Proofs.Cyclic
public import BerkWronskian.Proofs.Shapes
public import BerkWronskian.Proofs.FourMarks
public import BerkWronskian.Proofs.Leading
public import BerkWronskian.Proofs.Arith
public import BerkWronskian.Proofs.Small
public import BerkWronskian.Proofs.Cubes
public import BerkWronskian.Proofs.Seventeen
public import BerkWronskian.Proofs.Reversed
public import BerkWronskian.Proofs.Affine
public import Mathlib.Algebra.CharP.Basic
public import Mathlib.Algebra.Squarefree.Basic
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.NumberTheory.Padics.PadicVal.Basic

/-!
# Statements

One theorem per formalized step of the paper *Berkovich Trees Rule Out the Extremal Wronskian
Models That Survive Every Local Test* (Dave Goel). Each docstring names the place in the paper
by section, label, and the result it serves.

The global statements of Theorems 2–7 concern curves, their logarithmic differentials, and
`p`-adic reduction on the Berkovich projective line; they are not formalized here. The rows below
are the numerical order-array claims of Theorem 1, and the explicit arithmetic, algebraic and
finite-field steps of the proofs of Theorems 2–6.
-/

@[expose] public section

open Finset Polynomial

namespace BerkWronskian

/-! ## Theorem 1 (Section 2, `thm:num-opt`): order arrays -/

/-- Theorem 1(1) and Section 2.1: on strict arrays whose columns all sum to `d`, the coordinate
Wronskian inequalities (2.1) are equivalent to the local inequalities (2.2)
`∑_P ∑_i u_i(P, I) ≤ j d + binom(j, 2) χ` for every set `I` of `j ∈ {2, 3, 4}` labels. -/
theorem thm1_local_iff {ι : Type*} [Fintype ι] (M : OrderArray ι) (d χ : ℕ)
    (hstrict : ∀ P, IsStrictRow (M P)) (hcol : ∀ i, colSum M i = d) :
    CoordWronskian M d χ ↔ ∀ I : Finset (Fin 5), 2 ≤ I.card → I.card ≤ 4 →
      ∑ P, localWeight (M P) I ≤ I.card * d + I.card.choose 2 * χ :=
  thm1_local_iff_proof M d χ hstrict hcol

/-- Theorem 1(1), minimum row counts (Section 2.3): an array has at least as many distinct row
directions as its rank. If every row is a rational multiple of a vector in `S`, then the rank of
the array is at most `|S|`. -/
theorem thm1_rank_le_directions {ι : Type*} [Fintype ι] (M : OrderArray ι)
    (S : Finset (Fin 5 → ℚ))
    (hS : ∀ P, ∃ s ∈ S, ∃ c : ℚ, (fun m => (M P m : ℚ)) = c • s) :
    rankQ M ≤ S.card :=
  thm1_rank_le_directions_proof M S hS

/-- Theorem 1(1), rank three with four rows (Section 2.3, display (2.6) `eq:a10-four`): at
genus `0` with `b = 4` marks (`χ = 2`) there is a strict array of degree `d = 12 = 6χ`
satisfying (2.1), of rank `4` over `ℚ` (multiplicative rank `3`), with four rows. -/
theorem thm1_rank3_four_rows :
    ∃ M : OrderArray (Fin 4), (∀ P, IsStrictRow (M P)) ∧ CoordWronskian M 12 2 ∧ rankQ M = 4 :=
  thm1_rank3_four_rows_proof

/-- Theorem 1(1), rank four with five rows (Section 2.3, display (2.7) `eq:a10-five`): at
genus `0` with `b = 5` marks (`χ = 3`) there is a strict array of degree `d = 18 = 6χ`
satisfying (2.1), of rank `5` over `ℚ` (multiplicative rank `4`), with five rows. -/
theorem thm1_rank4_five_rows :
    ∃ M : OrderArray (Fin 5), (∀ P, IsStrictRow (M P)) ∧ CoordWronskian M 18 3 ∧ rankQ M = 5 :=
  thm1_rank4_five_rows_proof

/-- Theorem 1(1), upper bound `60` on strict order types (Section 2.3): there are
`binom(5,3) · 3 · 2 = 60` strict flags, so an array of strict rows has at most `60` distinct
order types. -/
theorem thm1_types_le_sixty {ι : Type*} [Fintype ι] [DecidableEq ι] (M : OrderArray ι)
    (hM : ∀ P, IsStrictRow (M P)) : numTypes M ≤ 60 :=
  thm1_types_le_sixty_proof M hM

/-- Theorem 1(1), all `60` strict types in rank four (Section 2.3): at genus `0` with `b = 60`
marks (`χ = 58`) there is a strict array of degree `d = 348 = 6χ` satisfying (2.1), of rank `5`
over `ℚ` (multiplicative rank `4`), whose rows are the sixty distinct permutations of
`(0, 0, 4, 10, 15)` and which has `60` distinct order types. -/
theorem thm1_rank4_sixty_types :
    ∃ M : OrderArray (Fin 60), (∀ P, (List.ofFn (M P)).Perm [0, 0, 4, 10, 15]) ∧
      Function.Injective M ∧ (∀ P, IsStrictRow (M P)) ∧ CoordWronskian M 348 58 ∧
      rankQ M = 5 ∧ numTypes M = 60 :=
  thm1_rank4_sixty_types_proof

/-- Theorem 1(1), `30` strict types in rank three (Section 2.3): at genus `0` with `b = 30`
marks (`χ = 28`) there is a strict array of degree `d = 168 = 6χ` satisfying (2.1), of rank `4`
over `ℚ` (multiplicative rank `3`), every row orthogonal to `λ = (3, 3, -2, -2, -2)`, with `30`
distinct order types. -/
theorem thm1_rank3_thirty_types :
    ∃ M : OrderArray (Fin 30), (∀ P, IsStrictRow (M P)) ∧ CoordWronskian M 168 28 ∧
      rankQ M = 4 ∧ (∀ P, 3 * M P 0 + 3 * M P 1 = 2 * (M P 2 + M P 3 + M P 4)) ∧
      numTypes M = 30 :=
  thm1_rank3_thirty_types_proof

/-- Theorem 1(1), sharp upper bound `30` on strict order types in rank three (Section 2.3): an array
of strict rows whose columns all have the same positive sum `d` and whose rank over `ℚ` is `4`
(multiplicative rank `3`) has at most `30` distinct order types. -/
theorem thm1_rank3_upper {ι : Type*} [Fintype ι] [DecidableEq ι] (M : OrderArray ι)
    (d : ℕ) (hd : 0 < d) (hstrict : ∀ P, IsStrictRow (M P))
    (hcol : ∀ i, colSum M i = d) (hrank : rankQ M = 4) :
    numTypes M ≤ 30 :=
  thm1_rank3_upper_proof M d hd hstrict hcol hrank

/-- Theorem 1(2) (Section 2.4): on a strict array satisfying (2.1) with `d/χ ≥ 5`, every
constant-subspace Wronskian inequality `∑_P v_P(U) ≤ (dim U) d + binom(dim U, 2) χ` holds, for
every subspace `U` of the `4`-dimensional space spanned by five vectors summing to zero. -/
theorem thm1_subspace {ι K V : Type*} [Fintype ι] [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (M : OrderArray ι) (d χ : ℕ)
    (hstrict : ∀ P, IsStrictRow (M P)) (hcoord : CoordWronskian M d χ) (hlarge : 5 * χ ≤ d)
    (e : Fin 5 → V) (hdim : Module.finrank K V = 4)
    (hspan : Submodule.span K (Set.range e) = ⊤) (hsum : ∑ i, e i = 0)
    (U : Submodule K V) :
    ∑ P, adaptedSum e U (M P) ≤ Module.finrank K U * d + (Module.finrank K U).choose 2 * χ :=
  thm1_subspace_proof M d χ hstrict hcoord hlarge e hdim hspan hsum U

/-- Theorem 1(3) (Section 2.4): on a strict array with `d = 6χ` satisfying (2.1), at most `6` of the
`10` pair inequalities are tight (`pairOverlap = 3χ`). -/
theorem thm1_tight_pairs {ι : Type*} [Fintype ι] (M : OrderArray ι) (χ : ℕ)
    (hχ : 0 < χ) (hstrict : ∀ P, IsStrictRow (M P))
    (hcoord : CoordWronskian M (6 * χ) χ) :
    ((univ : Finset (Fin 5 × Fin 5)).filter fun t =>
      t.1 < t.2 ∧ pairOverlap M t.1 t.2 = 3 * χ).card ≤ 6 :=
  thm1_tight_pairs_proof M χ hχ hstrict hcoord

/-- Theorem 1(3) (Section 2.4): on a strict array with `d = 6χ` satisfying (2.1), at most `8` of the
`10` triple inequalities are tight (`tripleOverlap = χ`). -/
theorem thm1_tight_triples {ι : Type*} [Fintype ι] (M : OrderArray ι) (χ : ℕ)
    (hχ : 0 < χ) (hstrict : ∀ P, IsStrictRow (M P))
    (hcoord : CoordWronskian M (6 * χ) χ) :
    ((univ : Finset (Fin 5 × Fin 5 × Fin 5)).filter fun t =>
      t.1 < t.2.1 ∧ t.2.1 < t.2.2 ∧ tripleOverlap M t.1 t.2.1 t.2.2 = χ).card ≤ 8 :=
  thm1_tight_triples_proof M χ hχ hstrict hcoord

/-- Theorem 1(3), rank three (Section 2.4): on a strict array with `d = 6χ` satisfying (2.1) and of
rank `4` over `ℚ` (multiplicative rank `3`), at most `7` triple inequalities are tight. -/
theorem thm1_tight_rank3 {ι : Type*} [Fintype ι] (M : OrderArray ι) (χ : ℕ)
    (hχ : 0 < χ) (hstrict : ∀ P, IsStrictRow (M P))
    (hcoord : CoordWronskian M (6 * χ) χ) (hrank : rankQ M = 4) :
    ((univ : Finset (Fin 5 × Fin 5 × Fin 5)).filter fun t =>
      t.1 < t.2.1 ∧ t.2.1 < t.2.2 ∧ tripleOverlap M t.1 t.2.1 t.2.2 = χ).card ≤ 7 :=
  thm1_tight_rank3_proof M χ hχ hstrict hcoord hrank

/-- Theorem 1(3), sharpness of `6` tight pairs in rank four (Section 2.4): for some genus `g ≥ 0` and
`n` marks with `χ = 2g - 2 + n > 0` there is a strict array with `d = 6χ` satisfying (2.1), of
rank `5` over `ℚ`, with exactly `6` tight pair inequalities. -/
theorem thm1_sharp_pairs :
    ∃ n g χ : ℕ, 0 < χ ∧ 2 * g + n = χ + 2 ∧ ∃ M : OrderArray (Fin n),
      (∀ P, IsStrictRow (M P)) ∧ CoordWronskian M (6 * χ) χ ∧ rankQ M = 5 ∧
      ((univ : Finset (Fin 5 × Fin 5)).filter fun t =>
      t.1 < t.2 ∧ pairOverlap M t.1 t.2 = 3 * χ).card = 6 :=
  thm1_sharp_pairs_proof

/-- Theorem 1(3), sharpness of `8` tight triples in rank four (Section 2.4): for some genus `g ≥ 0`
and `n` marks with `χ = 2g - 2 + n > 0` there is a strict array with `d = 6χ` satisfying (2.1), of
rank `5` over `ℚ`, with exactly `8` tight triple inequalities. -/
theorem thm1_sharp_triples :
    ∃ n g χ : ℕ, 0 < χ ∧ 2 * g + n = χ + 2 ∧ ∃ M : OrderArray (Fin n),
      (∀ P, IsStrictRow (M P)) ∧ CoordWronskian M (6 * χ) χ ∧ rankQ M = 5 ∧
      ((univ : Finset (Fin 5 × Fin 5 × Fin 5)).filter fun t =>
      t.1 < t.2.1 ∧ t.2.1 < t.2.2 ∧ tripleOverlap M t.1 t.2.1 t.2.2 = χ).card = 8 :=
  thm1_sharp_triples_proof

/-! ## Theorem 2 (Section 3, `thm:triangle`) -/

/-- Proof of Theorem 2(1) (Section 3.1): a triangle-free graph on the five labels has at most
`6` edges (Turán's theorem on `5` vertices), so at `d = 6χ` at most `6` triple bounds are tight
simultaneously. -/
theorem thm2_turan_five (G : SimpleGraph (Fin 5)) [DecidableRel G.Adj] (hG : G.CliqueFree 3) :
    G.edgeFinset.card ≤ 6 :=
  thm2_turan_five_proof G hG

/-- Proof of Theorem 2(1) (Section 3.1, the bipyramid display (2.9) `eq:a10-bipyramid`): the six
sign-class permutations of `(2, 6, 12, 0, 0)` for `λ = (3, 3, -2, -2, -2)` give, at genus `0`
with `b = 6` (`χ = 4`), a strict array of degree `24` satisfying (2.1), of rank `4` over `ℚ`, in
which the last three labels form a saturated triangle: the three pairs among the labels
`2, 3, 4` (the paper's `3, 4, 5`) each have complementary triple overlap `χ = 4`. -/
theorem thm2_bipyramid :
    ∃ M : OrderArray (Fin 6),
      (∀ P, (M P 0 = 2 ∧ M P 1 = 6 ∨ M P 0 = 6 ∧ M P 1 = 2) ∧
        (List.ofFn fun k : Fin 3 => M P (k.natAdd 2)).Perm [12, 0, 0]) ∧
      Function.Injective M ∧ (∀ P, IsStrictRow (M P)) ∧ CoordWronskian M 24 4 ∧ rankQ M = 4 ∧
      pairOverlap M 0 1 = 12 ∧ tripleOverlap M 0 1 2 = 4 ∧ tripleOverlap M 0 1 3 = 4 ∧
      tripleOverlap M 0 1 4 = 4 :=
  thm2_bipyramid_proof

/-- Lemma 3.1 (`lem:const-p`), the case `ρ = 7`: the identity
`1 - t^7 + (t - 1)^7 = -7 t (t - 1)(t^2 - t + 1)^2`. -/
theorem lem3_1_rho_seven_identity {R : Type*} [CommRing R] (t : R) :
    1 - t ^ 7 + (t - 1) ^ 7 = -7 * t * (t - 1) * (t ^ 2 - t + 1) ^ 2 :=
  lem3_1_rho_seven_identity_proof t

/-- Lemma 3.1 (`lem:const-p`), last step: for `ρ ≥ 9`, `5ρ/(ρ - 1) ≤ 45/8`. -/
theorem lem3_1_final_bound (ρ : ℝ) (hρ : 9 ≤ ρ) : 5 * ρ / (ρ - 1) ≤ 45 / 8 :=
  lem3_1_final_bound_proof ρ hρ

/-- Proof of Theorem 2(1), constant `ρ` (Section 3.1): if `n_U = n_V = n_W = h`, `R ≤ h` and
`h ≤ 5χ/8` with `χ > 0`, then `n_U + n_V + n_W + R ≤ 4h ≤ 5χ/2 < 3χ`. -/
theorem thm2_1_constant_rho (h R χ : ℝ) (hχ : 0 < χ) (hR : R ≤ h) (hh : h ≤ 5 * χ / 8) :
    h + h + h + R ≤ 4 * h ∧ 4 * h ≤ 5 * χ / 2 ∧ 5 * χ / 2 < 3 * χ :=
  thm2_1_constant_rho_proof h R χ hχ hR hh

/-- Theorem 2(2), the two rank-`3` four-mark arrays (2.6) `eq:a10-four` on `ℙ¹` (Section 3.2), at
the paper's placement of the marks `P₀, P₁, P₂, P₃` at `∞, 0, 1, w`: the five columns of the row
`(12 - a) e_i + a e_{i+1} + 3 e_5` (degree `12`) are, up to scalars, `(z - w)^a`, `z^(12 - a)`,
`z^a (z - 1)^(12 - a)`, `(z - 1)^a (z - w)^(12 - a)` and `z³(z - 1)³(z - w)³`. For `a ∈ {1, 2}` and
`w ∉ {0, 1}` in characteristic `0`, no linear relation among them has its first coefficient
nonzero; in particular none has all five coefficients nonzero, so neither array is realized. -/
theorem thm2_2_four_columns {K : Type*} [Field K] [CharZero K] (w : K)
    (hw : w ≠ 0) (hw1 : w ≠ 1) (a : ℕ) (ha : a = 1 ∨ a = 2)
    (b₀ b₁ b₂ b₃ b₄ : K) (h₀ : b₀ ≠ 0)
    (rel : C b₀ * (X - C w) ^ a + C b₁ * X ^ (12 - a) +
      C b₂ * (X ^ a * (X - C 1) ^ (12 - a)) +
      C b₃ * ((X - C 1) ^ a * (X - C w) ^ (12 - a)) +
      C b₄ * (X ^ 3 * (X - C 1) ^ 3 * (X - C w) ^ 3) = 0) : False :=
  thm2_2_four_columns_proof w hw hw1 a ha b₀ b₁ b₂ b₃ b₄ h₀ rel

/-- Theorem 2(2), cyclic five-mark arrays on `ℙ¹` (Section 3.2): rows `(0, 0, A, B, C)` at `P_i` in
the columns `i, …, i + 4` (indices modulo `5`, the two unit labels adjacent), with
`A, B, C ≥ 2` pairwise distinct, at the paper's placement of `P₀, …, P₄` at `∞, 0, 1, x, y`.
The five columns are then, up to scalars, `z^C (z - 1)^B (z - x)^A`,
`(z - 1)^C (z - x)^B (z - y)^A`, `(z - x)^C (z - y)^B`, `z^A (z - y)^C` and `z^B (z - 1)^A`. In
characteristic `0`, no linear relation among them has its last four coefficients nonzero; in
particular none has all five coefficients nonzero, so no such array is realized. -/
theorem thm2_2_cyclic_five {K : Type*} [Field K] [CharZero K] (x y : K)
    (hx : x ≠ 0) (hy : y ≠ 0) (hx1 : x ≠ 1) (hy1 : y ≠ 1) (hxy : x ≠ y)
    (a b c : ℕ) (ha : 2 ≤ a) (hb : 2 ≤ b) (hc : 2 ≤ c)
    (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c)
    (u₀ u₁ u₂ u₃ u₄ : K) (h₁ : u₁ ≠ 0) (h₂ : u₂ ≠ 0) (h₃ : u₃ ≠ 0) (h₄ : u₄ ≠ 0)
    (rel : C u₀ * (X ^ c * (X - C 1) ^ b * (X - C x) ^ a) +
      C u₁ * ((X - C 1) ^ c * (X - C x) ^ b * (X - C y) ^ a) +
      C u₂ * ((X - C x) ^ c * (X - C y) ^ b) +
      C u₃ * (X ^ a * (X - C y) ^ c) + C u₄ * (X ^ b * (X - C 1) ^ a) = 0) : False :=
  thm2_2_cyclic_five_proof x y hx hy hx1 hy1 hxy a b c ha hb hc hab hbc hac u₀ u₁ u₂ u₃ u₄ h₁ h₂ h₃ h₄ rel

/-- Proof of Theorem 2(2), four-mark array with `a = 2` (Section 3.2): the leading terms force
`w = 4/5`, and the cyclic rotation replaces `w` by `w/(w - 1) = -4 ≠ 4/5`. -/
theorem thm2_2_four_mark_a2 {K : Type*} [Field K] [CharZero K] :
    (4 / 5 : K) / (4 / 5 - 1) = -4 ∧ (-4 : K) ≠ 4 / 5 :=
  thm2_2_four_mark_a2_proof

/-- Proof of Theorem 2(2), four-mark array with `a = 1` (Section 3.2): `5w² + w - 5 = 0` and its
rotation by `w ↦ w/(w - 1)` (equivalently `w² + 9w - 5 = 0`) have no common solution in
characteristic zero. -/
theorem thm2_2_four_mark_a1 {K : Type*} [Field K] [CharZero K] (w : K) (hw : w ≠ 1)
    (h1 : 5 * w ^ 2 + w - 5 = 0) (h2 : 5 * (w / (w - 1)) ^ 2 + w / (w - 1) - 5 = 0) : False :=
  thm2_2_four_mark_a1_proof w hw h1 h2

/-! ## Theorem 3 (Section 4, `thm:twelve`) -/

/-- Proof of Theorem 3 (Section 4.1): at a mark where `F_i` is a unit, the leading coefficient of
`D_i` is `± 3 · 5 · 17 · (5 - 3)(17 - 3)(17 - 5)`, of `17`-adic valuation `1`. -/
theorem thm3_leading_valuation :
    padicValNat 17 (3 * 5 * 17 * (5 - 3) * (17 - 3) * (17 - 5)) = 1 :=
  thm3_leading_valuation_proof

/-- Lemma 4.1 (`lem:twelve-no5`), the case `s ∈ {4, 5}`: over a field of characteristic `17`, a
squarefree polynomial `S` of degree `4` or `5` has no decomposition `S^5 = A + z^17 B` with
`deg A ≤ 9` and `deg B ≤ 8`. -/
theorem lem4_1_s_four_five {K : Type*} [Field K] [CharP K 17] (S A B : K[X])
    (hS : Squarefree S) (hdeg : S.natDegree = 4 ∨ S.natDegree = 5)
    (hA : A.natDegree ≤ 9) (hB : B.natDegree ≤ 8) (h : S ^ 5 = A + X ^ 17 * B) : False :=
  lem4_1_s_four_five_proof S A B hS hdeg hA hB h

/-- Lemma 4.1 (`lem:twelve-no5`), the case `s ≤ 6` from the reduced relation (4.1) `eq:a13-red`:
over a field of characteristic `17`, a squarefree polynomial `S` of degree `s ∈ [2, 6]` has no
expression `S^5 = ∑_i c_i P_i^17 Q_i^3` with `deg Q_i ≤ 3` (here the `P_i` are arbitrary). -/
theorem lem4_1_small {K : Type*} [Field K] [CharP K 17] (S : K[X])
    (hS : Squarefree S) (hlo : 2 ≤ S.natDegree) (hhi : S.natDegree ≤ 6)
    (P Q : Fin 4 → K[X]) (c : Fin 4 → K) (hQ : ∀ i, (Q i).natDegree ≤ 3)
    (rel : S ^ 5 = ∑ i, C (c i) * ((P i) ^ 17 * (Q i) ^ 3)) : False :=
  lem4_1_small_proof S hS hlo hhi P Q c hQ rel

/-- Proof of Theorem 3 (Section 4.2): over a field of characteristic `17`, the cubes of three
pairwise coprime nonzero polynomials, at most one of them constant, are linearly independent. -/
theorem thm3_three_cubes {K : Type*} [Field K] [CharP K 17]
    (p q r : K[X]) (hp : p ≠ 0) (hq : q ≠ 0) (hr : r ≠ 0)
    (hpq : IsCoprime p q) (hpr : IsCoprime p r) (hqr : IsCoprime q r)
    (hdeg : 0 < p.natDegree) (hdeg' : 0 < q.natDegree)
    (a b c : K) (rel : C a * p ^ 3 + C b * q ^ 3 + C c * r ^ 3 = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 :=
  thm3_three_cubes_proof p q r hp hq hr hpq hpr hqr hdeg hdeg' a b c rel

/-- Proof of Theorem 3, three active labels (Section 4.2): over a field of characteristic `17`,
for `deg S ∈ {2, 3}` and `1 ≤ deg H ≤ 5`, the Wronskian of `H, 1, S³, S⁵` is nonzero. -/
theorem thm3_three_active {K : Type*} [Field K] [CharP K 17] (S H : K[X])
    (hs : S.natDegree = 2 ∨ S.natDegree = 3)
    (hlo : 1 ≤ H.natDegree) (hhi : H.natDegree ≤ 5) :
    (Matrix.of (fun i j : Fin 4 =>
      derivative^[i.val] (![H, 1, S ^ 3, S ^ 5] j))).det ≠ 0 :=
  thm3_three_active_proof S H hs hlo hhi

/-- Proof of Theorem 3, two active labels (Section 4.2): over a field of characteristic `17`, for
`r ≠ s` the Wronskian of `1, (z - r)³, (z - s)³, ((z - r)(z - s))⁵` is nonzero. -/
theorem thm3_two_active {K : Type*} [Field K] [CharP K 17] (r s : K) (hrs : r ≠ s) :
    (Matrix.of (fun i j : Fin 4 =>
      derivative^[i.val] (![1, (X - C r) ^ 3, (X - C s) ^ 3, ((X - C r) * (X - C s)) ^ 5] j))).det
      ≠ 0 :=
  thm3_two_active_proof r s hrs

/-! ## Theorem 4 (Section 5, `thm:berkovich`) -/

/-- Remark 5.2 (quick examples) for the `60`-mark array `(0, 0, 4, 10, 15)` at `p = 5`:
`s_P = v_5(4 · 10 · 15 · (10 - 4)(15 - 4)(15 - 10)) = 3` and `15 < 5^3`. -/
theorem thm4_sixty_sP :
    padicValNat 5 (4 * 10 * 15 * (10 - 4) * (15 - 4) * (15 - 10)) = 3 ∧ 15 < 5 ^ 3 :=
  thm4_sixty_sP_proof

/-- Proof of Theorem 4(3), all four ordinary labels are active (Section 5.3): if exactly three labels
`0, 1, 2` are active and every edge meets the inactive label `3`, and `0` has the maximum degree
`M` among them, then the printed inequalities `M + 2 ≤ t + 1` (and `M + 2 ≤ t` when all three
degrees equal `M`), with `t` the number of edges, cannot hold. -/
theorem thm4_3_three_active (E : Finset (Fin 4 × Fin 4))
    (hne : 0 < E.card) (hn : ∀ i, (i, i) ∉ E)
    (hstar : ∀ i j, (i, j) ∈ E → i = 3 ∨ j = 3)
    (deg : Fin 4 → ℕ)
    (hd : ∀ i, deg i = 2 * (E.filter fun e => e.1 = i).card +
      3 * (E.filter fun e => e.2 = i).card)
    (hmax : deg 1 ≤ deg 0 ∧ deg 2 ≤ deg 0)
    (hrh : deg 0 + 2 ≤ E.card + 1)
    (heq : deg 0 = deg 1 → deg 1 = deg 2 → deg 0 + 2 ≤ E.card) : False :=
  thm4_3_three_active_proof E hne hn hstar deg hd hmax hrh heq

/-- Proof of Theorem 4(3), terminal triples (Section 5.3): for `3` distinct loopless directed edges
between four letters, with degrees `2 · out + 3 · in` named by descending degree and the maximum
attained twice, the maximum is `5` and the graph is a directed `3`-cycle plus an isolated letter,
a `2`-cycle plus a separate edge, or a directed path. -/
theorem thm4_3_graph_shapes (E : Finset (Fin 4 × Fin 4))
    (hE : E.card = 3) (hn : ∀ i, (i, i) ∉ E)
    (deg : Fin 4 → ℕ)
    (hd : ∀ i, deg i = 2 * (E.filter fun e => e.1 = i).card +
      3 * (E.filter fun e => e.2 = i).card)
    (hmax : deg 0 = deg 1 ∧ deg 2 ≤ deg 1 ∧ deg 3 ≤ deg 2) :
    deg 0 = 5 ∧ (E = {(0, 1), (1, 2), (2, 0)} ∨
      E = {(0, 2), (2, 1), (1, 0)} ∨
      E = {(0, 1), (1, 0), (3, 2)} ∨
      E = {(3, 0), (0, 1), (1, 2)} ∨
      E = {(3, 1), (1, 0), (0, 2)}) :=
  thm4_3_graph_shapes_proof E hE hn deg hd hmax

/-- Proof of Theorem 4(3), terminal triples, directed `3`-cycle (Section 5.3): at the third mark
`t` the logarithmic derivative `2/(z - r) + 3/(z - s)` of the nonconstant unit does not vanish
in characteristic `5`. -/
theorem thm4_3_triangle {K : Type*} [Field K] [CharP K 5] (r s t : K)
    (hrs : r ≠ s) (htr : t ≠ r) (hts : t ≠ s)
    (hd : 2 / (t - r) + 3 / (t - s) = 0) : False :=
  thm4_3_triangle_proof r s t hrs htr hts hd

/-- Proof of Theorem 4(3), terminal triples, a `2`-cycle plus a separate edge (Section 5.3): at
the separate edge the unit ratio `(z - r)^2 (z - s)^3 / ((z - r)^3 (z - s)^2)` has nonvanishing
logarithmic derivative. -/
theorem thm4_3_two_cycle_edge {K : Type*} [Field K] [CharP K 5] (r s t : K)
    (hrs : r ≠ s) (htr : t ≠ r) (hts : t ≠ s)
    (hd : 2 / (t - r) + 3 / (t - s) = 3 / (t - r) + 2 / (t - s)) : False :=
  thm4_3_two_cycle_edge_proof r s t hrs htr hts hd

/-- Proof of Theorem 4(3), terminal triples, directed path `A → B → C → D` at `r, s, t₀`
(Section 5.3): the vanishing derivative at `s` of `(z - r)^2/(z - t₀)^3` forces
`s = (r + t₀)/2`; then congruence (5.2) `eq:a15-sign` for label `D` at `r` and `s` would need
`((r - t₀)/(s - t₀))^9 = 2^9 = ±1` in characteristic `5`. -/
theorem thm4_3_path {K : Type*} [Field K] [CharP K 5] (r s t : K)
    (hsr : s ≠ r) (hst : s ≠ t)
    (hd : 2 / (s - r) = 3 / (s - t))
    (hsign : ((r - t) / (s - t)) ^ 9 = 1 ∨ ((r - t) / (s - t)) ^ 9 = -1) : False :=
  thm4_3_path_proof r s t hsr hst hd hsign

/-! ## Theorem 5 (Section 6, `thm:deg348`) -/

/-- Lemma 6.1 (`lem:no-t4`), only three graphs arise (Section 6.1): a terminal of size `t = 4` is a
set of `4` distinct loopless directed edges between four letters with no reversed pair; letter `j`
has degree `2 · out(j) + 3 · in(j)`. If the letters are named by descending degree with the
maximum attained twice (`deg 0 = deg 1`), then either the maximum is `6` and the graph is the
square (two sources to two sinks) or the three tails (with either top letter as the tail vertex),
or the maximum is `5` and the graph is a directed `4`-cycle. -/
theorem lem6_1_graph_shapes (E : Finset (Fin 4 × Fin 4))
    (hE : E.card = 4) (hn : ∀ i, (i, i) ∉ E)
    (hrev : ∀ i j, (i, j) ∈ E → (j, i) ∉ E)
    (deg : Fin 4 → ℕ)
    (hd : ∀ i, deg i = 2 * (E.filter fun e => e.1 = i).card +
      3 * (E.filter fun e => e.2 = i).card)
    (hmax : deg 0 = deg 1 ∧ deg 2 ≤ deg 1 ∧ deg 3 ≤ deg 2) :
    ((deg 0 = 6 ∧ (E = {(2, 0), (2, 1), (3, 0), (3, 1)} ∨
      E = {(0, 1), (0, 2), (0, 3), (2, 1)} ∨
      E = {(1, 0), (1, 2), (1, 3), (2, 0)})) ∨
    (deg 0 = 5 ∧ (E = {(0, 1), (1, 2), (2, 3), (3, 0)} ∨
      E = {(0, 1), (1, 3), (3, 2), (2, 0)} ∨
      E = {(0, 2), (2, 1), (1, 3), (3, 0)} ∨
      E = {(0, 2), (2, 3), (3, 1), (1, 0)} ∨
      E = {(0, 3), (3, 1), (1, 2), (2, 0)} ∨
      E = {(0, 3), (3, 2), (2, 1), (1, 0)}))) :=
  lem6_1_graph_shapes_proof E hE hn hrev deg hd hmax

/-- Lemma 6.1 (`lem:no-t4`), two sources to two sinks: with the four edge points cyclically
`r, s, t, u`, equation (6.1) `eq:a16-dlog` at each vertex reads
`2/(x - y) + 2/(x - w) - 1/(x - v) = 0` (neighbors `y, w`, opposite vertex `v`); these four
equations have no common solution in characteristic `5`. -/
theorem lem6_1_square {K : Type*} [Field K] [CharP K 5] (r s t u : K)
    (hrs : r ≠ s) (hrt : r ≠ t) (hru : r ≠ u) (hst : s ≠ t) (hsu : s ≠ u) (htu : t ≠ u)
    (hr : 2 / (r - s) + 2 / (r - u) - 1 / (r - t) = 0)
    (hs : 2 / (s - t) + 2 / (s - r) - 1 / (s - u) = 0)
    (ht : 2 / (t - u) + 2 / (t - s) - 1 / (t - r) = 0)
    (hu : 2 / (u - r) + 2 / (u - t) - 1 / (u - s) = 0) : False :=
  lem6_1_square_proof r s t u hrs hrt hru hst hsu htu hr hs ht hu

/-- Lemma 6.1 (`lem:no-t4`), three tails: edges `A → D, C → B, A → B, A → C` at distinct points
`r₀, r₁, β, γ`, with `H_A = (z - r₀)²(z - β)²(z - γ)²`, `H_B = (z - r₁)³(z - β)³`,
`H_C = (z - r₁)²(z - γ)³`, `H_D = (z - r₀)³`. Equation (6.1) `eq:a16-dlog` at `γ` (for
`H_B/H_D`), at `r₀` (for `H_B/H_C`) and at `β` (for `H_C/H_D`) has no solution in
characteristic `5`. (The paper places `r₀, r₁` at `0, 1`.) -/
theorem lem6_1_three_tails {K : Type*} [Field K] [CharP K 5] (r₀ r₁ β γ : K)
    (hd : [r₀, r₁, β, γ].Nodup)
    (hγ : 3 / (γ - r₁) + 3 / (γ - β) - 3 / (γ - r₀) = 0)
    (h₀ : 3 / (r₀ - r₁) + 3 / (r₀ - β) - 2 / (r₀ - r₁) - 3 / (r₀ - γ) = 0)
    (hβ : 2 / (β - r₁) + 3 / (β - γ) - 3 / (β - r₀) = 0) : False :=
  lem6_1_three_tails_proof r₀ r₁ β γ hd hγ h₀ hβ

/-- Lemma 6.1 (`lem:no-t4`), two sources to two sinks, as a relation among the `5`-th root
polynomials: sources with tails at `{r, s}` and `{t, u}`, sinks with heads at `{r, u}` and
`{s, t}` (the cyclic order `r, u, t, s` of the paper's square). Over a field of characteristic
`5`, no linear relation among `(z - r)²(z - s)²`, `(z - t)²(z - u)²`, `(z - r)³(z - u)³`,
`(z - s)³(z - t)³` has its first two coefficients nonzero; in particular none has all four
coefficients nonzero. -/
theorem lem6_1_square_columns {K : Type*} [Field K] [CharP K 5] (r s t u : K)
    (hrs : r ≠ s) (hrt : r ≠ t) (hru : r ≠ u) (hst : s ≠ t) (hsu : s ≠ u) (htu : t ≠ u)
    (a b c d : K) (ha : a ≠ 0) (hb : b ≠ 0)
    (rel : C a * ((X - C r) ^ 2 * (X - C s) ^ 2) +
      C b * ((X - C t) ^ 2 * (X - C u) ^ 2) +
      C c * ((X - C r) ^ 3 * (X - C u) ^ 3) +
      C d * ((X - C s) ^ 3 * (X - C t) ^ 3) = 0) : False :=
  lem6_1_square_columns_proof r s t u hrs hrt hru hst hsu htu a b c d ha hb rel

/-- Lemma 6.1 (`lem:no-t4`), three tails, as a relation among the `5`-th root polynomials: with
the edges at distinct points `r₀, r₁, β, γ` as in `lem6_1_three_tails`, no linear relation among
`H_A = (z - r₀)²(z - β)²(z - γ)²`, `H_B = (z - r₁)³(z - β)³`, `H_C = (z - r₁)²(z - γ)³`,
`H_D = (z - r₀)³` over a field of characteristic `5` has the coefficients of `H_B` and `H_C`
nonzero; in particular none has all four coefficients nonzero. -/
theorem lem6_1_three_tails_columns {K : Type*} [Field K] [CharP K 5] (r₀ r₁ β γ : K)
    (hd : [r₀, r₁, β, γ].Nodup) (a₁ a₂ a₃ a₄ : K) (h₂ : a₂ ≠ 0) (h₃ : a₃ ≠ 0)
    (rel : C a₁ * ((X - C r₀) ^ 2 * (X - C β) ^ 2 * (X - C γ) ^ 2) +
      C a₂ * ((X - C r₁) ^ 3 * (X - C β) ^ 3) +
      C a₃ * ((X - C r₁) ^ 2 * (X - C γ) ^ 3) + C a₄ * (X - C r₀) ^ 3 = 0) : False :=
  lem6_1_three_tails_columns_proof r₀ r₁ β γ hd a₁ a₂ a₃ a₄ h₂ h₃ rel

/-- Lemma 6.1 (`lem:no-t4`), directed `4`-cycle `A → B → C → D → A` at distinct points
`r, s, t, u`: equation (6.1) `eq:a16-dlog` at `r` for `H_C/H_D`, together with congruence (6.2)
`eq:a16-sign` (signed ratio `+1`) for `A` at `s, t` and for `B` at `t, u`, has no solution in
characteristic `5`. -/
theorem lem6_1_four_cycle {K : Type*} [Field K] [CharP K 5] (r s t u : K)
    (hd : [r, s, t, u].Nodup)
    (hr : 3 / (r - s) - 1 / (r - t) - 2 / (r - u) = 0)
    (hA : ((s - r) / (t - r)) ^ 4 * ((s - u) / (t - u)) ^ 9 = 1)
    (hB : ((t - s) / (u - s)) ^ 4 * ((t - r) / (u - r)) ^ 9 = 1) : False :=
  lem6_1_four_cycle_proof r s t u hd hr hA hB

/-- Proof of Theorem 5 (Section 6.3): a terminal of size `t = 5` is a set of `5` distinct
directed edges (tail, head) between distinct letters among four; letter `j` has degree
`d_j = 2 · out(j) + 3 · in(j)`. If the letters are ordered so that the degrees are
`8, 8, 7, 2` or `8, 8, 6, 3` (Lemma 6.3), the graph is Figure 3(a) (with either orientation of the
`D`-edge) or Figure 3(b) (with either order of the two top letters `A, B`). -/
theorem thm5_graph_shapes (E : Finset (Fin 4 × Fin 4))
    (hE : E.card = 5) (hn : ∀ i, (i, i) ∉ E)
    (deg : Fin 4 → ℕ)
    (hd : ∀ i, deg i = 2 * (E.filter fun e => e.1 = i).card +
      3 * (E.filter fun e => e.2 = i).card)
    (hmax : deg 0 = 8 ∧ deg 1 = 8)
    (hrest : (deg 2 = 7 ∧ deg 3 = 2) ∨ (deg 2 = 6 ∧ deg 3 = 3)) :
    E = {(0, 1), (1, 0), (2, 0), (2, 1), (2, 3)} ∨
    E = {(0, 1), (1, 0), (2, 0), (2, 1), (3, 2)} ∨
    E = {(0, 1), (1, 2), (2, 0), (2, 1), (3, 0)} ∨
    E = {(1, 0), (0, 2), (2, 0), (2, 1), (3, 1)} :=
  thm5_graph_shapes_proof E hE hn deg hd hmax hrest

/-- Proof of Theorem 5 (Section 6.3, Figure 3(a)): the low letter `D` meets `C`. Edges: the
`D`-edge at `r₀` (`C → D` when `h = 2`, `D → C` when `h = 3`), `C → A` at `r₁`, `C → B` at `w`,
`A → B` at `u`, `B → A` at `v`. The four `5`-th root polynomials
`H_A = (z - r₁)³(z - u)²(z - v)³`, `H_B = (z - w)³(z - u)³(z - v)²`,
`H_C = (z - r₀)^h (z - r₁)²(z - w)²`, `H_D = (z - r₀)^(5 - h)` are linearly independent over a
field of characteristic `5`; in particular they have no linear relation with all four
coefficients nonzero. (The paper places `r₀, r₁` at `0, 1`.) -/
theorem thm5_graph_meet_C {K : Type*} [Field K] [CharP K 5] (h : ℕ) (hh : h = 2 ∨ h = 3)
    (r₀ r₁ w u v : K) (hd : [r₀, r₁, w, u, v].Nodup) (a b c d : K)
    (rel : C a * ((X - C r₁) ^ 3 * (X - C u) ^ 2 * (X - C v) ^ 3) +
      C b * ((X - C w) ^ 3 * (X - C u) ^ 3 * (X - C v) ^ 2) +
      C c * ((X - C r₀) ^ h * (X - C r₁) ^ 2 * (X - C w) ^ 2) +
      C d * (X - C r₀) ^ (5 - h) = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 :=
  thm5_graph_meet_C_proof h hh r₀ r₁ w u v hd a b c d rel

/-- Proof of Theorem 5 (Section 6.3, Figure 3(b)): the low letter `D` meets `A`. Edges:
`D → A` at `r₀`, `C → A` at `r₁`, `C → B` at `t`, `A → B` at `u`, `B → C` at `v`. The four
`5`-th root polynomials `H_A = (z - r₀)³(z - r₁)³(z - u)²`, `H_B = (z - t)³(z - u)³(z - v)²`,
`H_C = (z - r₁)²(z - t)²(z - v)³`, `H_D = (z - r₀)²` are linearly independent over a field of
characteristic `5`. (The paper places `r₀, r₁` at `0, 1`.) -/
theorem thm5_graph_meet_A {K : Type*} [Field K] [CharP K 5]
    (r₀ r₁ t u v : K) (hd : [r₀, r₁, t, u, v].Nodup) (a b c d : K)
    (rel : C a * ((X - C r₀) ^ 3 * (X - C r₁) ^ 3 * (X - C u) ^ 2) +
      C b * ((X - C t) ^ 3 * (X - C u) ^ 3 * (X - C v) ^ 2) +
      C c * ((X - C r₁) ^ 2 * (X - C t) ^ 2 * (X - C v) ^ 3) +
      C d * (X - C r₀) ^ 2 = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 :=
  thm5_graph_meet_A_proof r₀ r₁ t u v hd a b c d rel

/-- Lemma 6.3 (`lem:last-branch`), sizes of two children of one color: for `t = 5` and
`t' ∈ {6, 7}`, the equality `(d_j + 30)/29 = (d'_j + 30)/(t' + 24)` has no solution with
`d_j ≤ 15`, since `29` is coprime to `30` and `31` and does not divide `d_j + 30 ∈ [30, 45]`. -/
theorem lem6_3_sizes (dj dj' t' : ℕ) (ht' : t' = 6 ∨ t' = 7) (hdj : dj ≤ 15) :
    (dj + 30) * (t' + 24) ≠ (dj' + 30) * 29 :=
  lem6_3_sizes_proof dj dj' t' ht' hdj

/-! ## Theorem 6 (Section 7, `thm:res-two`) -/

/-- Proof of Theorem 6(1) for the `12`-mark array `(0, 0, 4, 7, 14)` at `p = 7` (Section 7.1):
each column sums to `60 ≡ 4 (mod 7)` and only the color entry `4` is prime to `7`, so the color
counts `n_i` (summing to `12`) satisfy `4 n_i ≡ 4 (mod 7)`; hence exactly four colors occur once,
and `N ≥ (r + 1)|C₁| = 5 · 4 = 20 > 12`. -/
theorem thm6_1_twelve (n : Fin 5 → ℕ) (hsum : ∑ i, n i = 12)
    (hcol : ∀ i, (4 * n i) % 7 = 60 % 7) :
    (univ.filter fun i => n i = 1).card = 4 ∧ 12 < (4 + 1) * 4 :=
  thm6_1_twelve_proof n hsum hcol

/-- Theorem 6(2), Table 2 `tab:uniform-15` (Section 7.2): a uniform distinct-permutation profile
on `N ≤ 15` marks with sorted row `(0, 0, a, b, c)` has `N (a + b + c) = 5 · 6 (N - 2)` (the five
columns sum to `5d`); if a prime `p ≥ 5` divides exactly two of `a, b, c` and the third has
residue in `[2, p - 1]` modulo `p`, then the case is one of the six rows of Table 2. -/
theorem thm6_table {N p a b c : ℕ} (hN : N ≤ 15) (hp : p.Prime) (hp5 : 5 ≤ p)
    (hab : 0 < a ∧ a < b ∧ b < c) (hsum : N * (a + b + c) + 60 = 30 * N)
    (hdiv : (p ∣ a ∧ p ∣ b ∧ 2 ≤ c % p) ∨ (p ∣ a ∧ p ∣ c ∧ 2 ≤ b % p) ∨
      (p ∣ b ∧ p ∣ c ∧ 2 ≤ a % p)) :
    (N, p, a, b, c) ∈ ({(5, 5, 3, 5, 10), (10, 5, 5, 9, 10), (10, 5, 4, 5, 15),
      (10, 7, 3, 7, 14), (12, 7, 4, 7, 14), (15, 7, 5, 7, 14)} : Finset (ℕ × ℕ × ℕ × ℕ × ℕ)) :=
  thm6_table_proof hN hp hp5 hab hsum hdiv

/-- Proof of Theorem 6(2) at `N = 15` (Section 7.2): a single-tail midpoint and a single head are
incompatible, since `2^8 = 4 ≠ ±1` in `𝔽₇`. -/
theorem thm6_fifteen_power : (2 : ZMod 7) ^ 8 = 4 ∧ (4 : ZMod 7) ≠ 1 ∧ (4 : ZMod 7) ≠ -1 :=
  thm6_fifteen_power_proof

/-- Proof of Theorem 6(2) at `N = 15`, the directed triangle (Section 7.2): `w³ - 3w² + 1` has no
root `w ∈ 𝔽₇ \ {0, 1}` (values `4, 1, 3, 2, 4` at `w = 2, …, 6`). -/
theorem thm6_fifteen_cubic (w : ZMod 7) (hw0 : w ≠ 0) (hw1 : w ≠ 1) :
    w ^ 3 - 3 * w ^ 2 + 1 ≠ 0 :=
  thm6_fifteen_cubic_proof w hw0 hw1

/-- Proof of Theorem 6(4), the `20`-mark array `(0, 0, 2, 5, 20)` at `p = 5` (Section 7.2): each
column sums to `108 ≡ 3 (mod 5)` and only the color entry `2` is prime to `5`, so the color counts
(summing to `20`) satisfy `2 n_i ≡ 3 (mod 5)`; hence every color occurs exactly `4` times. -/
theorem thm6_4_twenty_counts (n : Fin 5 → ℕ) (hsum : ∑ i, n i = 20)
    (hcol : ∀ i, (2 * n i) % 5 = 108 % 5) : ∀ i, n i = 4 :=
  thm6_4_twenty_counts_proof n hsum hcol

/-- Theorem 6(3), mixed rows `(0, 0, a_i, 10, 15)` with `a_i ∈ {2, 3, 4}` (Section 7.2): summing
all entries, `5 · 6(N - 2) = ∑_P (a_P + 25)`, so `20 ≤ N ≤ 60`. -/
theorem thm6_3_mixed_range (N : ℕ) (a : Fin N → ℕ) (ha : ∀ P, 2 ≤ a P ∧ a P ≤ 4)
    (hsum : 30 * N = 60 + ∑ P, (a P + 25)) : 20 ≤ N ∧ N ≤ 60 :=
  thm6_3_mixed_range_proof N a ha hsum

/-- Proof of Theorem 6(2)–(3), large orders (Section 7.2): if both divisible orders `x < y` are
at least `2p` and the exceptional order `a ≥ 2`, then `N (x + y + a) = 5 · 6(N - 2)` forces
`p = 5` and `(x, y) = (10, 15)`. -/
theorem thm6_large_orders {N p x y a : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (hx : 2 * p ≤ x)
    (hxy : x < y) (hpx : p ∣ x) (hpy : p ∣ y) (ha : 2 ≤ a)
    (hsum : N * (x + y + a) + 60 = 30 * N) : p = 5 ∧ x = 10 ∧ y = 15 :=
  thm6_large_orders_proof hp hp5 hx hxy hpx hpy ha hsum

end BerkWronskian
