/-
Copyright (c) 2026 The ClusterFactorization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ClusterFactorization contributors
-/

module

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.BigOperators.Fin

/-! # Triangular sums over natural numbers -/

public section

namespace Nat

/-- Twice the sum of the decreasing terms from `d + 1` to `1`. -/
theorem two_mul_sum_sub_range (d : ℕ) :
    2 * (∑ p : Fin (d + 1), ((d + 1) - p.val)) = (d + 1) * (d + 2) := by
  rw [Fin.sum_univ_eq_sum_range]
  have sum_eq :
      (∑ p ∈ Finset.range (d + 1), (d + 1 - p)) = ∑ n ∈ Finset.range (d + 2), n := by
    calc
      _ = ∑ p ∈ Finset.range (d + 2), (d + 1 - p) := by
        rw [Finset.sum_range_succ (fun p => d + 1 - p) (d + 1), Nat.sub_self, add_zero]
      _ = _ := Finset.sum_range_reflect (fun n => n) (d + 2)
  rw [sum_eq, Nat.mul_comm 2, Finset.sum_range_id_mul_two]
  exact Nat.mul_comm _ _

end Nat
