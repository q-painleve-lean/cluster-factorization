/-
Copyright (c) 2026 The ClusterFactorization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ClusterFactorization contributors
-/

module

public import Mathlib.Algebra.Order.Ring.Int

/-! # Order inequalities for integers -/

public section

namespace Int

/-- Two consecutive integers have a nonnegative product. -/
theorem mul_add_one_nonneg (m : ℤ) : 0 ≤ m * (m + 1) := by
  by_cases h : 0 ≤ m
  · exact mul_nonneg h (by omega)
  · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)

end Int
