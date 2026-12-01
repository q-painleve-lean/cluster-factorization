/-
Copyright (c) 2026 The ClusterFactorization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ClusterFactorization contributors
-/

module

public import Mathlib.Algebra.Group.Pi.Basic
public import Mathlib.Algebra.GroupWithZero.Basic

/-! # Pointwise functions supported at one index -/

public section

namespace Pi

/-- Two evaluations of the same single-entry function can both be nonzero
only when the evaluated indices agree. -/
theorem single_one_apply_mul {R ι : Type*} [MulZeroOneClass R] [DecidableEq ι] (a i j : ι) :
    (Pi.single a 1 : ι → R) i * (Pi.single a 1 : ι → R) j =
      if j = i then (Pi.single a 1 : ι → R) i else 0 := by
  by_cases same : i = a
  · subst i
    simp [Pi.single_apply]
  · simp [Pi.single_apply, same]

end Pi
