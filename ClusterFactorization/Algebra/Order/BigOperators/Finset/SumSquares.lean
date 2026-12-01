/-
Copyright (c) 2026 The ClusterFactorization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ClusterFactorization contributors
-/

module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.Ring.Defs

import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Data.Int.SumSquares

/-! # Bounds for finite sums of squares -/

public section

namespace Finset

/-- Bound a weighted square sum by multiplying pointwise upper bounds by nonnegative entries. -/
theorem mul_sum_sq_le_mul_sum {I R : Type*} [Fintype I] [CommSemiring R] [PartialOrder R] [IsOrderedRing R]
    (m : I → R) (c b : R)
    (nonneg : ∀ i, 0 ≤ m i) (h : ∀ i, c * m i ≤ b) :
    c * (∑ i, m i ^ 2) ≤ b * (∑ i, m i) := by
  rw [Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  have bound := mul_le_mul_of_nonneg_right (h i) (nonneg i)
  simpa only [pow_two, mul_assoc] using bound

/-- An upper bound for the product of a multiplicity and its excess over a threshold. -/
theorem mul_sub_le_of_le_of_le_two_mul {R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
    (b m : R) (hhigh : b ≤ 2 * m) (hfiber : m ≤ b) :
    m * (2 * m - b) ≤ 2 * b * m - b ^ 2 := by
  have h := mul_nonneg (sub_nonneg.mpr hfiber) (sub_nonneg.mpr hhigh)
  nlinarith

/-- Bound a square sum with upper and lower threshold terms on two disjoint index sets. -/
theorem two_mul_sum_sq_le_of_partition_bounds {I R : Type*} [Fintype I] [DecidableEq I]
    [CommRing R] [LinearOrder R] [IsStrictOrderedRing R] (J A : Finset I) (m : I → R) (b : R) (apart : Disjoint J A)
    (nonneg : ∀ i, 0 ≤ m i) (low : ∀ i ∉ A, 2 * m i ≤ b)
    (high : ∀ i ∈ A, b ≤ 2 * m i ∧ m i ≤ b) :
    2 * (∑ i, m i ^ 2) ≤ b * (∑ i, m i) + 2 * b * (∑ i ∈ A, m i) -
      (A.card : R) * b ^ 2 - ∑ i ∈ J, m i * (b - 2 * m i) := by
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

/-- Coefficients of square sum at most one and sum one have a single nonzero entry. -/
theorem exists_single_of_sum_eq_one_of_sum_sq_le_one {I : Type*} [Fintype I] (x : I → ℤ)
    (hs : ∑ i, x i = 1) (hq : ∑ i, x i ^ 2 ≤ 1) :
    ∃ i, x i = 1 ∧ ∀ j, j ≠ i → x j = 0 := by
  classical
  obtain ⟨i, _, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero (show ∑ i, x i ≠ 0 by rw [hs]; decide)
  have one : 1 ≤ x i ^ 2 := by have := sq_pos_of_ne_zero hi; omega
  have below := Finset.single_le_sum (f := fun j => x j ^ 2) (fun j _ => sq_nonneg (x j)) (Finset.mem_univ i)
  obtain ⟨i, basis | basis⟩ := TauCeti.sum_sq_eq_one_iff.mp (le_antisymm hq (one.trans below))
  · refine ⟨i, ?_, fun j hj => ?_⟩
    · rw [basis, Pi.single_eq_same]
    · rw [basis, Pi.single_eq_of_ne hj]
  · simp [basis, Pi.single_apply] at hs

/-- Below the cut, the uncorrected product is a lower bound. -/
theorem mul_cut_le_mul_self_of_le_cut {R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
    (b t m : R) (hm : 0 ≤ m) (hcut : m ≤ t) :
    (b - 2 * t) * m ≤ m * (b - 2 * m) := by
  have h := mul_nonneg hm (sub_nonneg.mpr hcut)
  nlinarith

/-- Above the cut, subtract the excess correction before comparing the two products. -/
theorem mul_cut_sub_excess_le_mul_self {R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
    (b t m : R) (hm : 0 ≤ m) (hcut : t ≤ m) (hlow : 2 * m ≤ b) :
    (b - 2 * t) * m - 2 * b * (m - t) ≤ m * (b - 2 * m) := by
  have hm_le_b : m ≤ b := (le_add_of_nonneg_right hm).trans (by simpa only [two_mul] using hlow)
  have h := mul_nonneg (sub_nonneg.mpr hcut) (sub_nonneg.mpr hm_le_b)
  nlinarith

/-- Sum the product bounds over a finite set with a cut separating selected values. -/
theorem mul_sum_sub_cut_excess_le_sum_mul {I R : Type*} [DecidableEq I] [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
    (J U : Finset I) (m : I → R) (b t : R)
    (subset : U ⊆ J) (nonneg : ∀ i ∈ J, 0 ≤ m i)
    (low : ∀ i ∈ J, 2 * m i ≤ b)
    (selected : ∀ i ∈ U, t ≤ m i) (unselected : ∀ i ∈ J, i ∉ U → m i ≤ t) :
    (b - 2 * t) * (∑ i ∈ J, m i) -
      2 * b * ((∑ i ∈ U, m i) - U.card * t) ≤ ∑ i ∈ J, m i * (b - 2 * m i) := by
  let discount (i : I) := if i ∈ U then 2 * b * (m i - t) else 0
  have hpoint : ∀ i ∈ J, (b - 2 * t) * m i - discount i ≤ m i * (b - 2 * m i) := by
    intro i hi
    by_cases h : i ∈ U
    · simpa [discount, h] using mul_cut_sub_excess_le_mul_self b t (m i) (nonneg i hi) (selected i h) (low i hi)
    · simpa [discount, h] using mul_cut_le_mul_self_of_le_cut b t (m i) (nonneg i hi) (unselected i hi h)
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
