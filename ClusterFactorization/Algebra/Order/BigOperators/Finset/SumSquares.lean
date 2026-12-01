/-
Copyright (c) 2026 The ClusterFactorization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ClusterFactorization contributors
-/

module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset

import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Bounds for finite sums of integer squares -/

public section

namespace Finset

/-- Bound a weighted square sum by multiplying pointwise upper bounds by nonnegative entries. -/
theorem mul_sum_sq_le_mul_sum {I : Type*} [Fintype I] (m : I → ℤ) (c b : ℤ)
    (nonneg : ∀ i, 0 ≤ m i) (h : ∀ i, c * m i ≤ b) :
    c * (∑ i, m i ^ 2) ≤ b * (∑ i, m i) := by
  rw [Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  have bound := mul_le_mul_of_nonneg_right (h i) (nonneg i)
  simpa only [pow_two, mul_assoc] using bound

/-- An upper bound for the product of a multiplicity and its excess over a threshold. -/
theorem mul_sub_le_of_le_of_le_two_mul (b m : ℤ) (hhigh : b < 2 * m) (hfiber : m ≤ b) :
    m * (2 * m - b) ≤ 2 * b * m - b ^ 2 := by
  have h := mul_nonneg (sub_nonneg.mpr hfiber) (sub_nonneg.mpr hhigh.le)
  nlinarith

/-- Bound a square sum with upper and lower threshold terms on two disjoint index sets. -/
theorem two_mul_sum_sq_le_of_partition_bounds {I : Type*} [Fintype I] [DecidableEq I]
    (J A : Finset I) (m : I → ℤ) (b : ℤ) (apart : Disjoint J A)
    (nonneg : ∀ i, 0 ≤ m i) (low : ∀ i ∉ A, 2 * m i ≤ b)
    (high : ∀ i ∈ A, b < 2 * m i ∧ m i ≤ b) :
    2 * (∑ i, m i ^ 2) ≤ b * (∑ i, m i) + 2 * b * (∑ i ∈ A, m i) -
      (A.card : ℤ) * b ^ 2 - ∑ i ∈ J, m i * (b - 2 * m i) := by
  have each (i : I) (_ : i ∈ (Finset.univ : Finset I)) :
      2 * m i ^ 2 ≤ b * m i + (if i ∈ A then 2 * b * m i - b ^ 2 else 0) -
        (if i ∈ J then m i * (b - 2 * m i) else 0) := by
    by_cases hi : i ∈ A
    · have hj : i ∉ J := fun h => Finset.disjoint_left.mp apart h hi
      rw [ite_eq_left hi, ite_eq_right hj, sub_zero]
      have h := Finset.mul_sub_le_of_le_of_le_two_mul b (m i) (high i hi).1 (high i hi).2
      nlinarith only [h]
    · rw [ite_eq_right hi, add_zero]
      by_cases hj : i ∈ J
      · rw [ite_eq_left hj]
        ring_nf
        exact le_rfl
      · rw [ite_eq_right hj, sub_zero]
        have h := mul_le_mul_of_nonneg_right (low i hi) (nonneg i)
        nlinarith only [h]
  have total := Finset.sum_le_sum each
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_filter,
    Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul] at total
  simpa only [add_sub_assoc] using total

end Finset
