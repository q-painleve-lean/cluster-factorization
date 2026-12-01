/-
Copyright (c) 2026 The ClusterFactorization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ClusterFactorization contributors
-/

module

public import Mathlib.Algebra.Order.Ring.Basic

import Mathlib.Tactic.Ring

/-! # Scalar product bounds at a threshold -/

public section

namespace ClusterFactorization

/-- An upper bound for the product of a multiplicity and its excess over a threshold. -/
theorem mul_sub_le_of_le_of_le_two_mul {R : Type*} [CommRing R] [PartialOrder R] [IsOrderedRing R]
    (b m : R) (hhigh : b ≤ 2 * m) (hfiber : m ≤ b) :
    m * (2 * m - b) ≤ 2 * b * m - b ^ 2 := by
  apply sub_nonneg.mp
  calc
    0 ≤ (b - m) * (2 * m - b) := mul_nonneg (sub_nonneg.mpr hfiber) (sub_nonneg.mpr hhigh)
    _ = _ := by ring

/-- Below the cut, the uncorrected product is a lower bound. -/
theorem mul_cut_le_mul_self_of_le_cut {R : Type*} [CommRing R] [PartialOrder R] [IsOrderedRing R]
    (b t m : R) (hm : 0 ≤ m) (hcut : m ≤ t) :
    (b - 2 * t) * m ≤ m * (b - 2 * m) := by
  apply sub_nonneg.mp
  calc
    0 ≤ 2 * m * (t - m) := mul_nonneg (mul_nonneg zero_le_two hm) (sub_nonneg.mpr hcut)
    _ = _ := by ring

/-- Above the cut, subtract the excess correction before comparing the two products. -/
theorem mul_cut_sub_excess_le_mul_self {R : Type*} [CommRing R] [PartialOrder R] [IsOrderedRing R]
    (b t m : R) (hcut : t ≤ m) (hm : m ≤ b) :
    (b - 2 * t) * m - 2 * b * (m - t) ≤ m * (b - 2 * m) := by
  apply sub_nonneg.mp
  calc
    0 ≤ 2 * (m - t) * (b - m) :=
      mul_nonneg (mul_nonneg zero_le_two (sub_nonneg.mpr hcut)) (sub_nonneg.mpr hm)
    _ = _ := by ring

end ClusterFactorization
