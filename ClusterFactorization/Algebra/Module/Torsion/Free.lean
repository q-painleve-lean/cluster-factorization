/-
Copyright (c) 2026 The ClusterFactorization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ClusterFactorization contributors
-/

module

public import Mathlib.Algebra.Module.Torsion.Free

/-! # Torsion-free integer modules -/

public section

namespace Module

/-- A nonzero vector in a torsion-free integer module differs from its negative. -/
theorem ne_neg_self_of_ne_zero {M : Type*} [AddCommGroup M] [IsTorsionFree ℤ M] {x : M}
    (hx : x ≠ 0) : x ≠ -x := by
  intro eq
  apply smul_ne_zero_iff_right (by decide : (2 : ℤ) ≠ 0) |>.mpr hx
  exact (two_zsmul x).trans (eq_neg_iff_add_eq_zero.mp eq)

end Module
