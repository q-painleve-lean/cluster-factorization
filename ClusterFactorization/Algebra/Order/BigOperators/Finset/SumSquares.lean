/-
Copyright (c) 2026 The ClusterFactorization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ClusterFactorization contributors
-/

module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import ClusterFactorization.Algebra.Order.Ring.Threshold

import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Tactic.Ring
import TauCeti.Data.Int.SumSquares

/-! # Bounds for finite sums of squares -/

public section

namespace Finset

/-- Bound a weighted square sum by multiplying pointwise upper bounds by nonnegative entries. -/
theorem mul_sum_sq_le_mul_sum {I R : Type*} [Semiring R] [PartialOrder R] [IsOrderedRing R]
    (s : Finset I) (m : I → R) (c b : R)
    (nonneg : ∀ i ∈ s, 0 ≤ m i) (h : ∀ i ∈ s, c * m i ≤ b) :
    c * (∑ i ∈ s, m i ^ 2) ≤ b * (∑ i ∈ s, m i) := by
  rw [Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  have bound := mul_le_mul_of_nonneg_right (h i hi) (nonneg i hi)
  simpa only [pow_two, mul_assoc] using bound

/-- Bound a square sum with upper and lower threshold terms on two disjoint index sets. -/
theorem two_mul_sum_sq_le_of_partition_bounds {I R : Type*}
    [CommRing R] [PartialOrder R] [IsOrderedRing R] (s J A : Finset I) (m : I → R) (b : R)
    (subJ : J ⊆ s) (subA : A ⊆ s) (apart : Disjoint J A)
    (nonneg : ∀ i ∈ s, 0 ≤ m i) (low : ∀ i ∈ s, i ∉ A → 2 * m i ≤ b)
    (high : ∀ i ∈ A, b ≤ 2 * m i ∧ m i ≤ b) :
    2 * (∑ i ∈ s, m i ^ 2) ≤ b * (∑ i ∈ s, m i) + 2 * b * (∑ i ∈ A, m i) -
      (A.card : R) * b ^ 2 - ∑ i ∈ J, m i * (b - 2 * m i) := by
  classical
  have each (i : I) (seen : i ∈ s) :
      2 * m i ^ 2 ≤ b * m i + (if i ∈ A then 2 * b * m i - b ^ 2 else 0) -
        (if i ∈ J then m i * (b - 2 * m i) else 0) := by
    by_cases hi : i ∈ A
    · have hj : i ∉ J := fun h => Finset.disjoint_left.mp apart h hi
      rw [ite_eq_left hi, ite_eq_right hj, sub_zero]
      have h := ClusterFactorization.mul_sub_le_of_le_of_le_two_mul b (m i) (high i hi).1 (high i hi).2
      calc
        2 * m i ^ 2 = b * m i + m i * (2 * m i - b) := by ring
        _ ≤ _ := add_le_add_right h _
    · rw [ite_eq_right hi, add_zero]
      by_cases hj : i ∈ J
      · rw [ite_eq_left hj]
        ring_nf
        exact le_rfl
      · rw [ite_eq_right hj, sub_zero]
        calc
          2 * m i ^ 2 = (2 * m i) * m i := by ring
          _ ≤ b * m i := mul_le_mul_of_nonneg_right (low i seen hi) (nonneg i seen)
  have total := Finset.sum_le_sum each
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_filter,
    Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr subJ, Finset.inter_eq_right.mpr subA,
    Finset.sum_const, nsmul_eq_mul] at total
  simpa only [add_sub_assoc] using total

/-- On a finite set, coefficients of square sum at most one and sum one have a single nonzero entry. -/
theorem exists_single_of_sum_eq_one_of_sum_sq_le_one {I : Type*} (s : Finset I) (x : I → ℤ)
    (hs : ∑ i ∈ s, x i = 1) (hq : ∑ i ∈ s, x i ^ 2 ≤ 1) :
    ∃ i ∈ s, x i = 1 ∧ ∀ j ∈ s, j ≠ i → x j = 0 := by
  classical
  obtain ⟨i, mem, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero (show ∑ i ∈ s, x i ≠ 0 by rw [hs]; decide)
  have one : 1 ≤ x i ^ 2 := by have := sq_pos_of_ne_zero hi; omega
  have below := Finset.single_le_sum (f := fun j => x j ^ 2) (fun j _ => sq_nonneg (x j)) mem
  have square : ∑ j : s, x j ^ 2 = 1 := (Finset.sum_coe_sort s (fun j => x j ^ 2)).trans
    (le_antisymm hq (one.trans below))
  have total : ∑ j : s, x j = 1 := (Finset.sum_coe_sort s x).trans hs
  obtain ⟨j, basis | basis⟩ := TauCeti.sum_sq_eq_one_iff.mp square
  · refine ⟨j, j.property, ?_, fun k hk ne => ?_⟩
    · have value := congrFun basis j
      simpa only [Pi.single_eq_same] using value
    · have value := congrFun basis (⟨k, hk⟩ : s)
      have different : (⟨k, hk⟩ : s) ≠ j := fun eq => ne (congrArg (fun t : s => (t : I)) eq)
      simpa only [Pi.single_eq_of_ne different] using value
  · simp [basis, Pi.single_apply] at total

theorem exists_single_of_sum_eq_one_of_sum_sq_le_one_univ {I : Type*} [Fintype I] (x : I → ℤ)
    (hs : ∑ i, x i = 1) (hq : ∑ i, x i ^ 2 ≤ 1) :
    ∃ i, x i = 1 ∧ ∀ j, j ≠ i → x j = 0 := by
  simpa only [Finset.mem_univ, true_and, true_implies] using
    exists_single_of_sum_eq_one_of_sum_sq_le_one Finset.univ x hs hq

/-- Sum the product bounds over a finite set with a cut separating selected values. -/
theorem mul_sum_sub_cut_excess_le_sum_mul {I R : Type*} [CommRing R] [PartialOrder R] [IsOrderedRing R]
    (J U : Finset I) (m : I → R) (b t : R)
    (subset : U ⊆ J) (nonneg : ∀ i ∈ J, 0 ≤ m i)
    (low : ∀ i ∈ U, m i ≤ b)
    (selected : ∀ i ∈ U, t ≤ m i) (unselected : ∀ i ∈ J, i ∉ U → m i ≤ t) :
    (b - 2 * t) * (∑ i ∈ J, m i) -
      2 * b * ((∑ i ∈ U, m i) - U.card * t) ≤ ∑ i ∈ J, m i * (b - 2 * m i) := by
  classical
  let discount (i : I) := if i ∈ U then 2 * b * (m i - t) else 0
  have hpoint : ∀ i ∈ J, (b - 2 * t) * m i - discount i ≤ m i * (b - 2 * m i) := by
    intro i hi
    by_cases h : i ∈ U
    · simpa [discount, h] using
        ClusterFactorization.mul_cut_sub_excess_le_mul_sub b t (m i) (selected i h) (low i h)
    · simpa [discount, h] using
        ClusterFactorization.mul_cut_le_mul_sub_of_le_cut b t (m i) (nonneg i hi) (unselected i hi h)
  have hfilter : J.filter (fun i => i ∈ U) = U := by
    ext i
    exact (Finset.mem_filter.trans ⟨And.right, fun h => ⟨subset h, h⟩⟩)
  have hdiscount : ∑ i ∈ J, discount i = 2 * b * ((∑ i ∈ U, m i) - U.card * t) := by
    unfold discount
    rw [← Finset.sum_filter, hfilter, ← Finset.mul_sum, Finset.sum_sub_distrib,
      Finset.sum_const, nsmul_eq_mul]
  have h := Finset.sum_le_sum hpoint
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hdiscount] at h
  exact h

end Finset
