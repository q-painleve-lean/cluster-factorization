/-
Copyright (c) 2026 The ClusterFactorization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ClusterFactorization contributors
-/

module

public import ClusterFactorization.LinearAlgebra.IntegralLattice.Plane.Shear

/-! # Mutation of a family of integer charges -/

public section

namespace ClusterFactorization

/-- Transport the charges by the shear, sending the charge at the chosen label to its negative. -/
def mutateCharges {I : Type*} [DecidableEq I] (charges : I → ℤ × ℤ) (k : I) :
    I → ℤ × ℤ :=
  fun i => if i = k then -charges k else shearRay (charges k) (charges i)

theorem mutateCharges_apply {I : Type*} [DecidableEq I] (charges : I → ℤ × ℤ) (k i : I) :
    mutateCharges charges k i = if i = k then -charges k else shearRay (charges k) (charges i) := by
  rfl

end ClusterFactorization
