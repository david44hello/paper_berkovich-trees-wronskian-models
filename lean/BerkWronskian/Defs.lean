-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Multiset.Sort
public import Mathlib.Data.Rat.Defs
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Span.Defs

/-!
# Definitions

Order arrays of five-term circuits (Section 2.1 of the paper, display (2.1) `eq:a10-basic`).

An order array has one row per mark `P` (an element of a finite type `ι`) and five columns,
the labels `0, …, 4` (the paper's labels `1, …, 5`; label `4` here is the paper's label `5`).
The entry `M P m` is the vanishing order of the section with label `m` at the mark `P`.
All quantities are kept unnormalized: the paper's normalized bounds `h_J ≤ …` of (2.1) are
multiplied by `χ`.
-/

@[expose] public section

namespace BerkWronskian

open Finset

/-- An order array: rows are marks (a finite type `ι`), columns are the five labels. -/
abbrev OrderArray (ι : Type*) := ι → Fin 5 → ℕ

variable {ι : Type*} [Fintype ι]

/-- The sum of column `m` (the degree `d` when the array comes from a circuit). -/
def colSum (M : OrderArray ι) (m : Fin 5) : ℕ := ∑ P, M P m

/-- The unnormalized pair overlap `χ · h_{ij}`: the sum over marks of `min(M P i, M P j)`. -/
def pairOverlap (M : OrderArray ι) (i j : Fin 5) : ℕ := ∑ P, min (M P i) (M P j)

/-- The unnormalized triple overlap `χ · h_{ijk}`: the sum over marks of the least of the three
entries. -/
def tripleOverlap (M : OrderArray ι) (i j k : Fin 5) : ℕ :=
  ∑ P, min (min (M P i) (M P j)) (M P k)

/-- The coordinate Wronskian inequalities (2.1) `eq:a10-basic`, multiplied by `χ`: every column
sums to `d`, `d ≤ 6χ`, every pair overlap is at most `3χ`, and every triple overlap is at most
`χ`. -/
def CoordWronskian (M : OrderArray ι) (d χ : ℕ) : Prop :=
  (∀ m, colSum M m = d) ∧ d ≤ 6 * χ ∧
    (∀ i j, i ≠ j → pairOverlap M i j ≤ 3 * χ) ∧
    (∀ i j k, i ≠ j → i ≠ k → j ≠ k → tripleOverlap M i j k ≤ χ)

/-- A strict row (Section 1, before Section 1.1): exactly two zero entries and three distinct
positive entries. -/
def IsStrictRow (row : Fin 5 → ℕ) : Prop :=
  (univ.filter fun m => row m = 0).card = 2 ∧
    ∀ i j, i ≠ j → row i ≠ 0 → row j ≠ 0 → row i ≠ row j

instance (row : Fin 5 → ℕ) : Decidable (IsStrictRow row) := by
  unfold IsStrictRow; infer_instance

/-- The order type of a row: the number of entries strictly below each entry. On strict rows it
records the strict flag of Section 2.2 (the two zero labels, then the three positive labels in
increasing order), and two strict rows have the same order type exactly when their entries are
in the same relative order. -/
def orderType (row : Fin 5 → ℕ) : Fin 5 → ℕ :=
  fun m => (univ.filter fun m' => row m' < row m).card

/-- The number of distinct order types among the rows of an array. -/
def numTypes [DecidableEq ι] (M : OrderArray ι) : ℕ := (univ.image fun P => orderType (M P)).card

/-- The rank over `ℚ` of an order array. The paper's multiplicative rank is `rankQ M - 1`
(Section 1, before Section 1.1). -/
noncomputable def rankQ (M : OrderArray ι) : ℕ := Matrix.rank (Matrix.of fun P m => (M P m : ℚ))

/-- The adapted-order sum `v_P(U)` of a constant subspace `U` at a mark with order row `r`
(Section 2.4): `V` is the space spanned by the five vectors `e_0, …, e_4` (with `∑ e_m = 0`); at
each level `t` the sections still vanishing beyond order `t` span `V_S` with `S = {m : t < r m}`,
and `v_P(U)` is the sum over levels of `dim(U ∩ V_S)`. The sum stops at the sum of the entries of
`r`, which bounds the largest order. -/
noncomputable def adaptedSum {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (e : Fin 5 → V) (U : Submodule K V) (r : Fin 5 → ℕ) : ℕ :=
  ∑ t ∈ Finset.range (∑ i, r i),
    Module.finrank K ↥(U ⊓ Submodule.span K (e '' {i | t < r i}) : Submodule K V)

/-- The greedy upward adjustment of display (2.2) `eq:a10-local`: for a sorted list
`w₁ ≤ … ≤ w_j`, the sum of `u₁ = w₁` and `u_i = max(w_i, u_{i-1} + 1)`. The first argument is the
current lower bound (`0` at the start). -/
def greedyWeight : ℕ → List ℕ → ℕ
  | _, [] => 0
  | lo, x :: xs => max lo x + greedyWeight (max lo x + 1) xs

/-- The left-hand summand `∑_i u_i(P, I)` of display (2.2) `eq:a10-local` at a mark with order row
`r`: read the entries of `r` on `I`; if every zero of the row lies in `I`, replace one zero by
the least entry outside `I` (inserting that least entry and erasing one zero does this, and
leaves the list unchanged when the least entry outside `I` is itself `0`); sort and apply the
greedy adjustment. -/
def localWeight (r : Fin 5 → ℕ) (I : Finset (Fin 5)) : ℕ :=
  let m := if h : Iᶜ.Nonempty then Iᶜ.inf' h r else 0
  greedyWeight 0 (((m ::ₘ I.val.map r).erase 0).sort (· ≤ ·))

end BerkWronskian
