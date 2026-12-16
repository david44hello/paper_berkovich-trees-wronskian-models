-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BerkWronskian.Proofs.Arrays

/-!
# Sharpness of the simultaneous tightness bounds in Theorem 1(3)

The two arrays realize the flag weights of Section 2.4 with integral entries.
In each case a five-row minor certifies rank five over the rationals.
-/

@[expose] public section

namespace BerkWronskian

open Finset

private theorem rankQ_eq_five_of_minor {n : ℕ} (M : OrderArray (Fin n)) (f : Fin 5 → Fin n)
    (Q : Matrix (Fin 5) (Fin 5) ℚ) (hQ : ∀ i j, (M (f i) j : ℚ) = Q i j)
    (h : Q.det ≠ 0) : rankQ M = 5 := by
  apply le_antisymm
  · unfold rankQ
    exact (Matrix.rank_le_card_width _).trans (by simp)
  · exact le_rankQ_of_minor M f id (fun i => M (f i)) Q (fun _ _ => rfl) hQ h

/-- At χ = 24, use both orientations of each edge on labels 0 through 3, with label 4
always smallest among the positive entries. Each flag has A = 12 and C = 4.
The four cycle edges have B = 3 per orientation and the two diagonals have B = 24. -/
private def sharpPairArray : OrderArray (Fin 12) :=
  ![![19, 15, 0, 0, 12],
    ![15, 19, 0, 0, 12],
    ![0, 19, 15, 0, 12],
    ![0, 15, 19, 0, 12],
    ![0, 0, 19, 15, 12],
    ![0, 0, 15, 19, 12],
    ![15, 0, 0, 19, 12],
    ![19, 0, 0, 15, 12],
    ![40, 0, 36, 0, 12],
    ![36, 0, 40, 0, 12],
    ![0, 40, 0, 36, 12],
    ![0, 36, 0, 40, 12]]

private theorem sharpPairArray_rank : rankQ sharpPairArray = 5 := by
  apply rankQ_eq_five_of_minor sharpPairArray ![0, 1, 2, 4, 8]
    !![19, 15, 0, 0, 12; 15, 19, 0, 0, 12; 0, 19, 15, 0, 12;
       0, 0, 19, 15, 12; 40, 0, 36, 0, 12]
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [sharpPairArray]
  · eval_det
    norm_num

theorem thm1_sharp_pairs_proof :
    ∃ n g χ : ℕ, 0 < χ ∧ 2 * g + n = χ + 2 ∧ ∃ M : OrderArray (Fin n),
      (∀ P, IsStrictRow (M P)) ∧ CoordWronskian M (6 * χ) χ ∧ rankQ M = 5 ∧
      ((univ : Finset (Fin 5 × Fin 5)).filter fun t =>
      t.1 < t.2 ∧ pairOverlap M t.1 t.2 = 3 * χ).card = 6 := by
  refine ⟨12, 7, 24, by decide, by decide, sharpPairArray, ?_, ?_, sharpPairArray_rank, ?_⟩
  · decide +kernel
  · unfold CoordWronskian
    decide +kernel
  · decide +kernel

/-- At χ = 20, use each triple except 012 and 034 once, with A = 20.
The first four flags use the four pairs through 0 with B = 2 and C = 8 at 0.
The remaining flags use 12 and 34 in both orientations with B = 1 and C = 16. -/
private def sharpTripleArray : OrderArray (Fin 8) :=
  ![![30, 22, 0, 20, 0],
    ![30, 20, 0, 0, 22],
    ![30, 0, 20, 22, 0],
    ![30, 0, 22, 0, 20],
    ![0, 37, 21, 20, 0],
    ![0, 21, 37, 0, 20],
    ![0, 20, 0, 37, 21],
    ![0, 0, 20, 21, 37]]

private theorem sharpTripleArray_rank : rankQ sharpTripleArray = 5 := by
  apply rankQ_eq_five_of_minor sharpTripleArray ![0, 1, 2, 3, 4]
    !![30, 22, 0, 20, 0; 30, 20, 0, 0, 22; 30, 0, 20, 22, 0;
       30, 0, 22, 0, 20; 0, 37, 21, 20, 0]
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [sharpTripleArray]
  · eval_det
    norm_num

theorem thm1_sharp_triples_proof :
    ∃ n g χ : ℕ, 0 < χ ∧ 2 * g + n = χ + 2 ∧ ∃ M : OrderArray (Fin n),
      (∀ P, IsStrictRow (M P)) ∧ CoordWronskian M (6 * χ) χ ∧ rankQ M = 5 ∧
      ((univ : Finset (Fin 5 × Fin 5 × Fin 5)).filter fun t =>
      t.1 < t.2.1 ∧ t.2.1 < t.2.2 ∧ tripleOverlap M t.1 t.2.1 t.2.2 = χ).card = 8 := by
  refine ⟨8, 7, 20, by decide, by decide, sharpTripleArray, ?_, ?_, sharpTripleArray_rank, ?_⟩
  · decide +kernel
  · unfold CoordWronskian
    decide +kernel
  · decide +kernel

end BerkWronskian
