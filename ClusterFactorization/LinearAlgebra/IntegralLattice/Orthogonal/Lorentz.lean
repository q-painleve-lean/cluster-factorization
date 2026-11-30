/-
Copyright (c) 2026 The ClusterFactorization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ClusterFactorization contributors
-/

module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Data.Int.SumSquares

/-! # Integral identities for the plane lattice with a negative diagonal summand -/

public section

namespace ClusterFactorization.Lattice

private theorem sum_sq_scaled_sub {I : Type*} [Fintype I] (a b : ℤ) (x y : I → ℤ) :
    ∑ i, (a * x i - b * y i) ^ 2 =
      a ^ 2 * (∑ i, x i ^ 2) - 2 * a * b * (∑ i, x i * y i) + b ^ 2 * ∑ i, y i ^ 2 := by
  simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- A vector orthogonal to a nonzero isotropic vector in a form of signature
`(1, n)` has square at most zero. At equality, the two vectors are proportional. -/
theorem isotropic_orthogonal {I : Type*} [Fintype I] (a b : ℤ) (x y : I → ℤ)
    (ha : a ≠ 0) (iso : ∑ i, x i ^ 2 = a ^ 2) (orthogonal : ∑ i, x i * y i = a * b) :
    (b ^ 2 ≤ ∑ i, y i ^ 2) ∧
      ((∑ i, y i ^ 2) = b ^ 2 → ∀ i, a * y i = b * x i) := by
  have identity : ∑ i, (a * y i - b * x i) ^ 2 =
      a ^ 2 * ((∑ i, y i ^ 2) - b ^ 2) := by
    rw [sum_sq_scaled_sub, iso, show (∑ i, y i * x i) = a * b by simpa [mul_comm] using orthogonal]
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
theorem time_mul_pos_of_lorentzPair_pos {I : Type*} [Fintype I] (a b : ℤ) (x y : I → ℤ)
    (square_x : ∑ i, x i ^ 2 ≤ a ^ 2) (square_y : ∑ i, y i ^ 2 ≤ b ^ 2)
    (pairing : 0 < a * b - ∑ i, x i * y i) : 0 < a * b := by
  by_contra! product
  have bound : (∑ i, x i * y i) ^ 2 ≤ (a * b) ^ 2 := by
    rw [mul_pow]
    exact (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ x y).trans
      (mul_le_mul square_x square_y (Finset.sum_nonneg fun i _ => sq_nonneg (y i)) (sq_nonneg a))
  have abs_bound := sq_le_sq.mp bound
  rw [abs_of_nonpos product] at abs_bound
  have lower := (abs_le.mp abs_bound).1
  omega

/-- A positive pairing with a future nonnegative-square vector places any
nonnegative-square vector on the future side. -/
theorem time_pos_of_lorentzPair_pos {I : Type*} [Fintype I] (a b : ℤ) (x y : I → ℤ)
    (ha : 0 < a) (square_x : ∑ i, x i ^ 2 ≤ a ^ 2) (square_y : ∑ i, y i ^ 2 ≤ b ^ 2)
    (pairing : 0 < a * b - ∑ i, x i * y i) : 0 < b :=
  pos_of_mul_pos_right (time_mul_pos_of_lorentzPair_pos a b x y square_x square_y pairing) ha.le

/-- A positive-square vector pairs positively with every nonzero nonnegative-square
vector whose time coordinate has the same sign. -/
theorem lorentzPair_pos_of_time_mul_pos {I : Type*} [Fintype I] (a b : ℤ) (x y : I → ℤ)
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

/-- Coefficients of square sum at most one and sum one have a single nonzero entry. -/
theorem exists_single_of_sum_one {I : Type*} [Fintype I] [DecidableEq I] (x : I → ℤ)
    (hs : ∑ i, x i = 1) (hq : ∑ i, x i ^ 2 ≤ 1) :
    ∃ i, x i = 1 ∧ ∀ j, j ≠ i → x j = 0 := by
  obtain ⟨i, _, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero (show ∑ i, x i ≠ 0 by rw [hs]; decide)
  have one : 1 ≤ x i ^ 2 := by have := sq_pos_of_ne_zero hi; omega
  have below := Finset.single_le_sum (f := fun j => x j ^ 2) (fun j _ => sq_nonneg (x j)) (Finset.mem_univ i)
  obtain ⟨i, basis | basis⟩ := TauCeti.sum_sq_eq_one_iff.mp (le_antisymm hq (one.trans below))
  · refine ⟨i, ?_, fun j hj => ?_⟩
    · rw [basis, Pi.single_eq_same]
    · rw [basis, Pi.single_eq_of_ne hj]
  · simp [basis, Pi.single_apply] at hs

end ClusterFactorization.Lattice
