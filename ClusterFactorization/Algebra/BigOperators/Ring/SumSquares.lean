/-
Copyright (c) 2026 The ClusterFactorization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ClusterFactorization contributors
-/

module

public import Mathlib.Algebra.BigOperators.Ring.Finset

import Mathlib.Tactic.Ring

/-! # Finite sums of squares in a commutative ring -/

public section

namespace Finset

/-- Expand the square sum of a difference of scaled coordinate vectors. -/
theorem sum_sq_mul_sub_mul {I R : Type*} [CommRing R] (s : Finset I) (a b : R) (x y : I → R) :
    ∑ i ∈ s, (a * x i - b * y i) ^ 2 =
      a ^ 2 * (∑ i ∈ s, x i ^ 2) - 2 * a * b * (∑ i ∈ s, x i * y i) + b ^ 2 * ∑ i ∈ s, y i ^ 2 := by
  simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

end Finset
