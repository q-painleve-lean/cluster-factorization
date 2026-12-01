/-
Copyright (c) 2026 The ClusterFactorization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ClusterFactorization contributors
-/

module

public import Mathlib.Algebra.Order.Group.PosPart

/-! # Positive parts of opposite elements -/

public section

namespace Order

/-- A cancelling pair whose positive parts also sum to zero consists of two zeroes. -/
theorem eq_zero_and_eq_zero_of_add_eq_zero_of_posPart_add_eq_zero
    {A : Type*} [AddCommGroup A] [LinearOrder A] [AddLeftMono A]
    {a b : A} (sum : a + b = 0) (positive : a⁺ + b⁺ = 0) : a = 0 ∧ b = 0 := by
  have opposite : b = -a := by
    calc
      b = -a + (a + b) := by simp [← add_assoc]
      _ = -a := by rw [sum, add_zero]
  rw [opposite, posPart_neg, posPart_add_negPart, abs_eq_zero] at positive
  exact ⟨positive, by rw [opposite, positive, neg_zero]⟩

end Order
