/-
Copyright (c) 2026 The ClusterFactorization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ClusterFactorization contributors
-/

module

public import Mathlib.Algebra.Group.Basic

/-! # Additive changes of coefficients -/

public section

namespace ClusterFactorization

/-- Put the right summand into the second scaled generator. -/
theorem sub_nsmul_add_nsmul_add {M : Type*} [AddCommMonoid M]
    (a b : ℕ) (h : b ≤ a) (u v : M) :
    (a - b) • u + b • (u + v) = a • u + b • v := by
  rw [nsmul_add, ← add_assoc, ← add_nsmul, Nat.sub_add_cancel h]

/-- Put the left summand into the first scaled generator. -/
theorem nsmul_add_sub_nsmul_add {M : Type*} [AddCommMonoid M]
    (a b : ℕ) (h : a ≤ b) (u v : M) :
    a • (u + v) + (b - a) • v = a • u + b • v := by
  rw [nsmul_add, add_assoc, ← add_nsmul, Nat.add_sub_of_le h]

end ClusterFactorization
