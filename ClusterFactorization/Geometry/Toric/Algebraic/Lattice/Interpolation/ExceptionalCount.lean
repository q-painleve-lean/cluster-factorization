/-
Copyright (c) 2026 The ClusterFactorization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ClusterFactorization contributors
-/

module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! # Numerical exceptional classes satisfy the interpolation count -/

public section

namespace ClusterFactorization.Descent

private theorem integer_triangular_nonneg (m : ℤ) : 0 ≤ m * (m + 1) := by
  by_cases h : 0 ≤ m
  · exact mul_nonneg h (by omega)
  · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)

/-- Numerical exceptional classes satisfy the doubled interpolation count. -/
theorem exceptional_count {I : Type*} [Fintype I] (m : I → ℤ) (d : ℤ)
    (hsq : ∑ i, m i ^ 2 = d ^ 2 + 1) (hsum : ∑ i, m i = 3 * d - 1) :
    (d + 1) * (d + 2) = 2 + ∑ i, m i * (m i + 1) := by
  simp only [mul_add, mul_one, ← pow_two, Finset.sum_add_distrib, hsq, hsum]
  ring

/-- One of the complementary degrees `d` and `-3-d` is nonnegative. -/
theorem exception_degree_sign {I : Type*} [Fintype I] (m : I → ℤ) (d : ℤ)
    (hsq : ∑ i, m i ^ 2 = d ^ 2 + 1) (hsum : ∑ i, m i = 3 * d - 1) :
    0 ≤ d ∨ 0 ≤ -3 - d := by
  have hcount := exceptional_count m d hsq hsum
  have hnonneg : 0 ≤ ∑ i, m i * (m i + 1) :=
    Finset.sum_nonneg fun i _ => integer_triangular_nonneg (m i)
  by_contra! h
  have hd : d = -1 ∨ d = -2 := by omega
  rcases hd with rfl | rfl <;> norm_num at hcount <;> omega

/-- Bounds on the scalar conditions at individual centers leave strictly fewer
conditions than the degree allows, including when some multiplicities are negative. -/
theorem jet_budget_of_count {I : Type*} [Fintype I] (m losses : I → ℤ) (d : ℤ)
    (count : (d + 1) * (d + 2) = 2 + ∑ i, m i * (m i + 1))
    (bounds : ∀ i, 2 * losses i ≤ max (m i) 0 * (max (m i) 0 + 1)) :
    2 * (∑ i, losses i) < (d + 1) * (d + 2) := by
  have hpoint (i : I) : 2 * losses i ≤ m i * (m i + 1) := by
    by_cases h : 0 ≤ m i
    · simpa only [max_eq_left h] using bounds i
    · have hb : 2 * losses i ≤ 0 := by
        simpa only [max_eq_right (show m i ≤ 0 by omega), zero_mul] using bounds i
      exact hb.trans (integer_triangular_nonneg (m i))
  have h := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hpoint i)
  rw [← Finset.mul_sum] at h
  omega

theorem exceptional_jet_budget {I : Type*} [Fintype I] (m losses : I → ℤ) (d : ℤ)
    (hsq : ∑ i, m i ^ 2 = d ^ 2 + 1) (hsum : ∑ i, m i = 3 * d - 1)
    (bounds : ∀ i, 2 * losses i ≤ max (m i) 0 * (max (m i) 0 + 1)) :
    2 * (∑ i, losses i) < (d + 1) * (d + 2) :=
  jet_budget_of_count m losses d (exceptional_count m d hsq hsum) bounds

theorem jet_cost_lt_of_count {I : Type*} [Fintype I] (m : I → ℤ) (d : ℕ)
    (count : ((d : ℤ) + 1) * ((d : ℤ) + 2) = 2 + ∑ i, m i * (m i + 1)) :
    (∑ i, (m i).toNat * ((m i).toNat + 1)) < (d + 1) * (d + 2) := by
  have point (i : I) : (↑((m i).toNat * ((m i).toNat + 1)) : ℤ) ≤ m i * (m i + 1) := by
    push_cast
    by_cases hi : 0 ≤ m i
    · rw [Int.toNat_of_nonneg hi]
    · simp [Int.toNat_of_nonpos (show m i ≤ 0 by omega), integer_triangular_nonneg]
  have sum := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => point i)
  rw [← Nat.cast_sum] at sum
  have h : (↑(∑ i, (m i).toNat * ((m i).toNat + 1)) : ℤ) <
      ((d : ℤ) + 1) * ((d : ℤ) + 2) := by omega
  exact_mod_cast h

end ClusterFactorization.Descent
