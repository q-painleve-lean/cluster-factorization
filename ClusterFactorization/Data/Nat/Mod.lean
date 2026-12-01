/-
Copyright (c) 2026 The ClusterFactorization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ClusterFactorization contributors
-/

module

public import Mathlib.Data.Nat.Basic

/-! # Addition of bounded residues -/

public section

namespace Nat

/-- The sum of two residues below the modulus needs at most one subtraction. -/
theorem add_mod_eq_if_lt_of_lt {n a b : ℕ} (ha : a < n) (hb : b < n) :
    (a + b) % n = if a + b < n then a + b else a + b - n := by
  rw [Nat.add_mod_eq_ite, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]
  by_cases h : a + b < n
  · rw [ite_eq_right (Nat.not_le.mpr h), ite_eq_left h]
  · rw [ite_eq_left (Nat.le_of_not_gt h), ite_eq_right h]

end Nat
