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
    {A : Type*} [AddCommGroup A] [Lattice A] [AddLeftMono A]
    {a b : A} (sum : a + b = 0) (positive : a⁺ + b⁺ = 0) : a = 0 ∧ b = 0 := by
  have opposite : b = -a := by
    calc
      b = -a + (a + b) := by simp [← add_assoc]
      _ = -a := by rw [sum, add_zero]
  have first : a⁺ = 0 := le_antisymm (by
    calc
      a⁺ ≤ a⁺ + b⁺ := le_add_of_nonneg_right (posPart_nonneg b)
      _ = 0 := positive) (posPart_nonneg a)
  have second : b⁺ = 0 := by simpa [first] using positive
  have ha : a = 0 := by
    rw [opposite, posPart_neg] at second
    rw [← posPart_sub_negPart a, first, second, sub_zero]
  exact ⟨ha, by simp [opposite, ha]⟩

end Order
