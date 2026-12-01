/-
Copyright (c) 2026 The ClusterFactorization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ClusterFactorization contributors
-/

module

public import ClusterFactorization.Geometry.Toric.Algebraic.Lattice.Interpolation.Boundary
public import ClusterFactorization.Algebra.MvPolynomial.Fin.Two.Interpolation

/-!
# Ordinary polynomial charts for finite toric interpolation

The outer exponent is normal to the boundary. The inner exponent uses the
opposite tangent character, translated by the coefficient of the preceding ray.
This clears tangent denominators on all admitted monomials at once.
-/

public section

namespace ClusterFactorization.Descent

/-- A local chart based on adjacent determinant-one rays distinguishes its monomials. -/
theorem chart_exponents_injective {I : Type*}
    (h : I → ℤ × ℤ) (injective : Function.Injective h)
    (prev u : ℤ × ℤ) (det : rayDet prev u = 1) (aPrev a : ℤ)
    (admitted : ∀ i, 0 ≤ a + rayDet (h i) u ∧ 0 ≤ aPrev + rayDet (h i) prev) :
    Function.Injective (fun i =>
      ((a + rayDet (h i) u).toNat, (aPrev - rayDet prev (h i)).toNat)) := by
  intro i j cross
  have hnormal := congrArg Prod.fst cross
  have htangent := congrArg Prod.snd cross
  have h₁ (i : I) : 0 ≤ aPrev - rayDet prev (h i) := by
    have hh := (admitted i).2
    rw [rayDet_flip (h i) prev] at hh
    omega
  have hn : rayDet (h i) u = rayDet (h j) u := by
    change (a + rayDet (h i) u).toNat = (a + rayDet (h j) u).toNat at hnormal
    have := (admitted i).1
    have := (admitted j).1
    omega
  have ht : rayDet prev (h i) = rayDet prev (h j) := by
    change (aPrev - rayDet prev (h i)).toNat = (aPrev - rayDet prev (h j)).toNat at htangent
    have := h₁ i
    have := h₁ j
    omega
  apply injective
  apply (Fan.rayBasisCoordinates prev u det).injective
  simpa only [Fan.rayBasisCoordinates_apply] using Prod.ext hn ht

/-- A boundary normal exponent is the distance to the corresponding wall of the
monomial support inequalities. -/
@[expose] def normalExponent (a : ℤ) (u h : ℤ × ℤ) : ℕ := (a + rayDet h u).toNat

/-- The reversed tangent exponent is nonnegative by the preceding wall inequality. -/
@[expose] def tangentExponent (aPrev : ℤ) (prev h : ℤ × ℤ) : ℕ :=
  normalExponent aPrev prev h

end ClusterFactorization.Descent
