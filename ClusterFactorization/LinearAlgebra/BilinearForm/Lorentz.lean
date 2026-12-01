/-
Copyright (c) 2026 The ClusterFactorization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ClusterFactorization contributors
-/

module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset

import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.Ring.Defs
import ClusterFactorization.Algebra.BigOperators.Ring.SumSquares

/-! # Pairing inequalities for the Lorentz form -/

public section

namespace ClusterFactorization.Lattice

variable {R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]

/-- A vector orthogonal to a nonzero isotropic vector in a form of signature
`(1, n)` has square at most zero. At equality, the two vectors are proportional. -/
theorem isotropic_orthogonal {I : Type*} [Fintype I] (a b : R) (x y : I → R)
    (ha : a ≠ 0) (iso : ∑ i, x i ^ 2 = a ^ 2) (orthogonal : ∑ i, x i * y i = a * b) :
    (b ^ 2 ≤ ∑ i, y i ^ 2) ∧
      ((∑ i, y i ^ 2) = b ^ 2 → ∀ i, a * y i = b * x i) := by
  have identity : ∑ i, (a * y i - b * x i) ^ 2 =
      a ^ 2 * ((∑ i, y i ^ 2) - b ^ 2) := by
    rw [Finset.sum_sq_mul_sub_mul Finset.univ, iso,
      show (∑ i, y i * x i) = a * b by simpa [mul_comm] using orthogonal]
    ring
  have hnonneg := Finset.sum_nonneg (s := Finset.univ)
    (fun i _ => sq_nonneg (a * y i - b * x i))
  rw [identity] at hnonneg
  refine ⟨sub_nonneg.mp (nonneg_of_mul_nonneg_right hnonneg (sq_pos_of_ne_zero ha)), ?_⟩
  intro h i
  rw [h, sub_self, mul_zero] at identity
  exact sub_eq_zero.mp ((Finset.sum_sq_eq_zero_iff _ _).mp identity i (Finset.mem_univ i))

/-- A positive Lorentz pairing between two nonnegative-square vectors forces their
time coordinates to have the same nonzero sign. -/
theorem time_mul_pos_of_lorentzPair_pos {I : Type*} [Fintype I] (a b : R) (x y : I → R)
    (square_x : ∑ i, x i ^ 2 ≤ a ^ 2) (square_y : ∑ i, y i ^ 2 ≤ b ^ 2)
    (pairing : 0 < a * b - ∑ i, x i * y i) : 0 < a * b := by
  by_contra! product
  have bound : (∑ i, x i * y i) ^ 2 ≤ (a * b) ^ 2 := by
    rw [mul_pow]
    exact (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ x y).trans
      (mul_le_mul square_x square_y (Finset.sum_nonneg fun i _ => sq_nonneg (y i)) (sq_nonneg a))
  have abs_bound := sq_le_sq.mp bound
  rw [abs_of_nonpos product] at abs_bound
  have lower : a * b ≤ ∑ i, x i * y i := by
    simpa only [neg_neg] using (abs_le.mp abs_bound).1
  exact (not_lt_of_ge lower) (sub_pos.mp pairing)

/-- A positive pairing with a future nonnegative-square vector places any
nonnegative-square vector on the future side. -/
theorem time_pos_of_lorentzPair_pos {I : Type*} [Fintype I] (a b : R) (x y : I → R)
    (ha : 0 < a) (square_x : ∑ i, x i ^ 2 ≤ a ^ 2) (square_y : ∑ i, y i ^ 2 ≤ b ^ 2)
    (pairing : 0 < a * b - ∑ i, x i * y i) : 0 < b :=
  pos_of_mul_pos_right (time_mul_pos_of_lorentzPair_pos a b x y square_x square_y pairing) ha.le

/-- A positive-square vector pairs positively with every nonzero nonnegative-square
vector whose time coordinate has the same sign. -/
theorem lorentzPair_pos_of_time_mul_pos {I : Type*} [Fintype I] (a b : R) (x y : I → R)
    (product : 0 < a * b) (square_x : ∑ i, x i ^ 2 ≤ a ^ 2)
    (square_y : ∑ i, y i ^ 2 < b ^ 2) : 0 < a * b - ∑ i, x i * y i := by
  have a_ne : a ≠ 0 := fun eq => product.ne' (by rw [eq, zero_mul])
  have bound : (∑ i, x i * y i) ^ 2 < (a * b) ^ 2 := by
    rw [mul_pow]
    exact (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ x y).trans_lt
      ((mul_le_mul_of_nonneg_right square_x (Finset.sum_nonneg fun i _ => sq_nonneg (y i))).trans_lt
        (mul_lt_mul_of_pos_left square_y (sq_pos_of_ne_zero a_ne)))
  have abs_bound := sq_lt_sq.mp bound
  rw [abs_of_pos product] at abs_bound
  exact sub_pos.mpr (abs_lt.mp abs_bound).2

end ClusterFactorization.Lattice
