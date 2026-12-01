/-
Copyright (c) 2026 The ClusterFactorization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ClusterFactorization contributors
-/

module

public import Mathlib.LinearAlgebra.Pi
public import Mathlib.Algebra.Module.Prod

/-! # The homomorphism from label coefficients to integral charges -/

public section

namespace ClusterFactorization

/-- The homomorphism from integral label coefficients to the lattice of rays. -/
def chargeMap {I : Type*} [Fintype I] [DecidableEq I] (charges : I → ℤ × ℤ) :
    (I → ℤ) →ₗ[ℤ] ℤ × ℤ :=
  (LinearEquiv.piRing ℤ (ℤ × ℤ) I ℤ).symm charges

theorem chargeMap_apply {I : Type*} [Fintype I] [DecidableEq I] (charges : I → ℤ × ℤ) (x : I → ℤ) :
    chargeMap charges x = ∑ i, x i • charges i :=
  LinearEquiv.piRing_symm_apply ℤ charges x

@[simp] theorem chargeMap_single {I : Type*} [Fintype I] [DecidableEq I] (charges : I → ℤ × ℤ)
    (i : I) (a : ℤ) : chargeMap charges (Pi.single i a) = a • charges i := by
  simp [chargeMap_apply, Pi.single_apply]

end ClusterFactorization
