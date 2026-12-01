/-
Copyright (c) 2026 The ClusterFactorization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ClusterFactorization contributors
-/

module

public import ClusterFactorization.Algebra.Polynomial.RootMultiplicity
public import ClusterFactorization.LinearAlgebra.IntegralLattice.Plane.Determinant

/-! # Bounding label orders on a one-variable boundary restriction -/

public section

namespace ClusterFactorization.Descent

/-- On the leading face for a ray, the two neighboring inequalities put the tangent
exponent in an interval whose length is the toric intersection with that ray. -/
theorem boundary_exponent_interval (prev u next h : ℤ × ℤ) (aPrev a aNext : ℤ)
    (left : rayDet prev u = 1) (right : rayDet u next = 1)
    (leading : a + rayDet h u = 0)
    (lower : 0 ≤ aPrev + rayDet h prev) (upper : 0 ≤ aNext + rayDet h next) :
    rayDet prev next * a - aNext ≤ rayDet prev h ∧ rayDet prev h ≤ aPrev := by
  have hwall := congrArg (rayDet h) (rayNeighbors_eq_smul prev u next left right)
  have hscale : rayDet h (rayDet prev next • u) = rayDet prev next * rayDet h u := by
    generalize rayDet prev next = b
    simp only [rayDet, Matrix.det_fin_two_of, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ring
  rw [rayDet_add_right, hscale, rayDet_flip h prev, show rayDet h u = -a by omega, mul_neg] at hwall
  rw [rayDet_flip h prev] at lower
  omega

end ClusterFactorization.Descent
