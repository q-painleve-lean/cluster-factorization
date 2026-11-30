/-
Copyright (c) 2026 The ClusterFactorization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ClusterFactorization contributors
-/

module

public import ClusterFactorization.Algebra.MvPolynomial.Laurent.Valuation.Boundary
public import ClusterFactorization.Geometry.Toric.Algebraic.Fan.Frame

import Mathlib.Algebra.MonoidAlgebra.MapDomain
import Mathlib.LinearAlgebra.Finsupp.Defs
import Mathlib.LinearAlgebra.Pi

/-! # Laurent coordinates at a primitive ray -/

public section

noncomputable section

namespace ClusterFactorization.LaurentChart

open TauCeti
open scoped WithZero

/-- Identify the exponents of the two Laurent variables with the oriented integer lattice. -/
def exponentPair : (Option Unit →₀ ℤ) ≃ₗ[ℤ] ℤ × ℤ :=
  Finsupp.linearEquivFunOnFinite ℤ ℤ (Option Unit) ≪≫ₗ
    LinearEquiv.piOptionEquivProd ℤ ≪≫ₗ
    (LinearEquiv.refl ℤ ℤ).prodCongr (LinearEquiv.funUnique Unit ℤ ℤ)

@[simp] theorem exponentPair_apply (m : Option Unit →₀ ℤ) :
    exponentPair m = (m none, m (some ())) := (rfl)

variable (K : Type*) [Field K]


private def rayExponents (h u : ℤ × ℤ) (d : rayDet h u = 1) :
    (Option Unit →₀ ℤ) ≃+ (Option Unit →₀ ℤ) :=
  (exponentPair ≪≫ₗ Fan.rayBasisCoordinates h u d ≪≫ₗ exponentPair.symm).toAddEquiv

/-- Rewrite Laurent polynomials in the exponent basis of the ray. -/
def rayLaurentChart (h u : ℤ × ℤ) (d : rayDet h u = 1) :
    LaurentRing K (Option Unit) ≃+* LaurentRing K (Option Unit) :=
  AddMonoidAlgebra.mapDomainRingEquiv K (rayExponents h u d)

/-- An oriented ray basis acts on Laurent functions by changing the exponent coordinates. -/
def rayChart (h u : ℤ × ℤ) (d : rayDet h u = 1) :
    FractionRing (LaurentRing K (Option Unit)) ≃+* FractionRing (LaurentRing K (Option Unit)) :=
  IsFractionRing.ringEquivOfRingEquiv (rayLaurentChart K h u d)

private theorem rayChart_algebraMap (h u : ℤ × ℤ) (d : rayDet h u = 1) (f : LaurentRing K (Option Unit)) :
    rayChart K h u d (algebraMap (LaurentRing K (Option Unit)) _ f) =
      algebraMap (LaurentRing K (Option Unit)) _ (rayLaurentChart K h u d f) :=
  IsFractionRing.ringEquivOfRingEquiv_algebraMap _ _

variable {K}

/-- Rebase the monomial by reading its exponent in the oriented ray basis. -/
theorem rayChart_single (h u : ℤ × ℤ) (d : rayDet h u = 1) (m : Option Unit →₀ ℤ) (c : K) :
    rayChart K h u d (algebraMap (LaurentRing K (Option Unit)) _ (AddMonoidAlgebra.single m c)) =
      algebraMap (LaurentRing K (Option Unit)) _
        (AddMonoidAlgebra.single (exponentPair.symm (Fan.rayBasisCoordinates h u d (exponentPair m))) c) := by
  rw [rayChart_algebraMap, rayLaurentChart, AddMonoidAlgebra.mapDomainRingEquiv_single]
  rfl

/-- The boundary valuation for the second ray of an oriented ray basis. -/
def boundaryRayValuation (h u : ℤ × ℤ) (d : rayDet h u = 1) :
    Valuation (FractionRing (LaurentRing K (Option Unit))) ℤᵐ⁰ :=
  Valuation.comap (rayChart K h u d).toRingHom boundaryValuation

/-- The valuation of the center (t=t₀) on the second ray of an oriented basis. -/
def centerRayValuation (h u : ℤ × ℤ) (d : rayDet h u = 1) (t₀ : K) :
    Valuation (FractionRing (LaurentRing K (Option Unit))) ℤᵐ⁰ :=
  Valuation.comap (rayChart K h u d).toRingHom (centerValuation t₀)

private theorem rayExponent_none (h u : ℤ × ℤ) (d : rayDet h u = 1) (m : Option Unit →₀ ℤ) :
    exponentPair.symm (Fan.rayBasisCoordinates h u d (exponentPair m)) none = rayDet (exponentPair m) u := by
  have eq := congrArg Prod.fst (exponentPair.apply_symm_apply (Fan.rayBasisCoordinates h u d (exponentPair m)))
  simpa only [exponentPair_apply, Fan.rayBasisCoordinates_apply] using eq

/-- The order of a Laurent monomial at the boundary ray is its determinant with that ray. -/
theorem boundaryRayValuation_single (h u : ℤ × ℤ) (d : rayDet h u = 1)
    (m : Option Unit →₀ ℤ) (c : K) (hc : c ≠ 0) :
    boundaryRayValuation (K := K) h u d
      (algebraMap (LaurentRing K (Option Unit)) _ (AddMonoidAlgebra.single m c)) =
      WithZero.exp (-rayDet (exponentPair m) u) := by
  change boundaryValuation (rayChart K h u d (algebraMap _ _ (AddMonoidAlgebra.single m c))) = _
  rw [rayChart_single, boundaryValuation_single _ _ hc, rayExponent_none]

/-- Laurent monomials have the same order at a nonzero interior center as at the boundary ray. -/
theorem centerRayValuation_single (h u : ℤ × ℤ) (d : rayDet h u = 1) (t₀ : K) (ht : t₀ ≠ 0)
    (m : Option Unit →₀ ℤ) (c : K) (hc : c ≠ 0) :
    centerRayValuation h u d t₀
      (algebraMap (LaurentRing K (Option Unit)) _ (AddMonoidAlgebra.single m c)) =
      WithZero.exp (-rayDet (exponentPair m) u) := by
  change centerValuation t₀ (rayChart K h u d (algebraMap _ _ (AddMonoidAlgebra.single m c))) = _
  rw [rayChart_single, centerValuation_single _ ht _ _ hc, rayExponent_none]

private theorem rayLaurentChart_support (h u : ℤ × ℤ) (d : rayDet h u = 1) (f : LaurentRing K (Option Unit)) :
    (rayLaurentChart K h u d f).coeff.support = f.coeff.support.map (rayExponents h u d).toEmbedding := by
  rw [rayLaurentChart, AddMonoidAlgebra.coeff_mapDomainRingEquiv, Finsupp.equivMapDomain_eq_mapDomain]
  exact Finsupp.support_mapDomain_embedding (rayExponents h u d).toEmbedding f.coeff

/-- On a nonzero Laurent polynomial the boundary order is the smallest determinant
of a supported exponent with the ray. -/
theorem boundaryRayValuation_laurent (h u : ℤ × ℤ) (d : rayDet h u = 1)
    (f : LaurentRing K (Option Unit)) (hf : f ≠ 0) :
    boundaryRayValuation (K := K) h u d (algebraMap (LaurentRing K (Option Unit)) _ f) =
      WithZero.exp (-((f.coeff.support.image (fun m => rayDet (exponentPair m) u)).min'
        ((Finsupp.support_nonempty_iff.mpr (fun eq => hf (AddMonoidAlgebra.coeff_eq_zero.mp eq))).image _))) := by
  let F := rayLaurentChart K h u d
  have nonzero : F f ≠ 0 := by simpa only [map_zero] using F.injective.ne hf
  change boundaryValuation (rayChart K h u d (algebraMap (LaurentRing K (Option Unit)) _ f)) = _
  rw [rayChart_algebraMap, boundaryValuation_laurent _ nonzero]
  have images :
      ((F f).coeff.support.image (fun m => m none)) =
        f.coeff.support.image (fun m => rayDet (exponentPair m) u) := by
    change (rayLaurentChart K h u d f).coeff.support.image (fun m => m none) = _
    rw [rayLaurentChart_support h u d f]
    ext z
    simp only [Finset.mem_image, Finset.mem_map]
    constructor
    · rintro ⟨_, ⟨m, hm, rfl⟩, hz⟩
      exact ⟨m, hm, (rayExponent_none h u d m).symm.trans hz⟩
    · rintro ⟨m, hm, hz⟩
      exact ⟨_, ⟨m, hm, rfl⟩, (rayExponent_none h u d m).trans hz⟩
  have nonempty := (Finsupp.support_nonempty_iff.mpr
    (fun eq => nonzero (AddMonoidAlgebra.coeff_eq_zero.mp eq))).image (fun m => m none)
  rw [leastNormalExponent_eq_min' _ _ nonempty]
  simp only [images]

/-- The boundary valuation on the function field is independent of the companion ray. -/
theorem boundaryRayValuation_eq (h h' u : ℤ × ℤ) (d : rayDet h u = 1) (d' : rayDet h' u = 1) :
    boundaryRayValuation (K := K) h u d = boundaryRayValuation h' u d' := by
  ext x
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (LaurentRing K (Option Unit)) x
  have hb' : b ≠ 0 := nonZeroDivisors.ne_zero hb
  rw [map_div₀, map_div₀, boundaryRayValuation_laurent _ _ _ _ hb',
    boundaryRayValuation_laurent _ _ _ _ hb']
  by_cases ha : a = 0
  · simp [ha]
  · rw [boundaryRayValuation_laurent _ _ _ _ ha, boundaryRayValuation_laurent _ _ _ _ ha]

/-- At a nonzero center on a ray, every Laurent polynomial has at least its boundary order. -/
theorem centerRayValuation_le_boundaryRayValuation (h u : ℤ × ℤ) (d : rayDet h u = 1)
    (t₀ : K) (ht : t₀ ≠ 0) (f : LaurentRing K (Option Unit)) :
    centerRayValuation h u d t₀ (algebraMap (LaurentRing K (Option Unit)) _ f) ≤
      boundaryRayValuation (K := K) h u d (algebraMap (LaurentRing K (Option Unit)) _ f) := by
  change centerValuation t₀ (rayChart K h u d _) ≤ boundaryValuation (rayChart K h u d _)
  rw [rayChart_algebraMap]
  exact centerValuation_le_boundaryValuation t₀ ht _

local notation "LaurentFunctionField" => FractionRing (LaurentRing K (Option Unit))
local notation "normalVariable" => algebraMap (LaurentRing K (Option Unit)) LaurentFunctionField (LaurentRing.X none)
local notation "tangentVariable" => algebraMap (LaurentRing K (Option Unit)) LaurentFunctionField (LaurentRing.X (some ()))

/-- The character monomial of an integer vector in the oriented character lattice. -/
@[expose] def torusMonomial (K : Type*) [Field K] (m : ℤ × ℤ) :
    FractionRing (LaurentRing K (Option Unit)) :=
  algebraMap (LaurentRing K (Option Unit)) _ (AddMonoidAlgebra.single (exponentPair.symm m) 1)

theorem torusMonomial_eq_single (m : ℤ × ℤ) :
    torusMonomial K m = algebraMap (LaurentRing K (Option Unit)) _
      (AddMonoidAlgebra.single (exponentPair.symm m) 1) := rfl

/-- Addition of exponents multiplies character monomials. -/
theorem torusMonomial_add (m n : ℤ × ℤ) :
    torusMonomial K (m + n) = torusMonomial K m * torusMonomial K n := by
  rw [torusMonomial, map_add, torusMonomial, torusMonomial, ← map_mul, AddMonoidAlgebra.single_mul_single, mul_one]

/-- Scalar multiples of lattice exponents give powers of the corresponding monomials. -/
theorem torusMonomial_zsmul (a : ℤ) (m : ℤ × ℤ) :
    torusMonomial K (a • m) = torusMonomial K m ^ a := by
  let monomials : Multiplicative (ℤ × ℤ) →* LaurentFunctionField :=
    { toFun := fun h => torusMonomial K h.toAdd
      map_one' := by
        change torusMonomial K 0 = 1
        simp [torusMonomial, AddMonoidAlgebra.one_def]
      map_mul' := fun m n => torusMonomial_add m.toAdd n.toAdd }
  exact map_zpow monomials (Multiplicative.ofAdd m) a

private theorem rayChart_normal
    (h u : ℤ × ℤ) (d : rayDet h u = 1) :
    rayChart K h u d (algebraMap (LaurentRing K (Option Unit)) _
      (AddMonoidAlgebra.single (exponentPair.symm h) 1)) = normalVariable := by
  rw [rayChart_single, LaurentRing.X_def, LinearEquiv.apply_symm_apply]
  congr 2
  apply exponentPair.injective
  simp [exponentPair_apply, Fan.rayBasisCoordinates_apply, d]

private theorem rayChart_tangent
    (h u : ℤ × ℤ) (d : rayDet h u = 1) :
    rayChart K h u d (algebraMap (LaurentRing K (Option Unit)) _
      (AddMonoidAlgebra.single (exponentPair.symm u) 1)) = tangentVariable := by
  rw [rayChart_single, LaurentRing.X_def, LinearEquiv.apply_symm_apply]
  congr 2
  apply exponentPair.injective
  simp [exponentPair_apply, Fan.rayBasisCoordinates_apply, d]

private theorem rayChart_const
    (h u : ℤ × ℤ) (d : rayDet h u = 1) (c : K) :
    rayChart K h u d (algebraMap K LaurentFunctionField c) = algebraMap K LaurentFunctionField c := by
  rw [IsScalarTower.algebraMap_apply K (LaurentRing K (Option Unit)) LaurentFunctionField]
  change rayChart K h u d (algebraMap (LaurentRing K (Option Unit)) _
    (AddMonoidAlgebra.single 0 c)) = algebraMap (LaurentRing K (Option Unit)) _ (AddMonoidAlgebra.single 0 c)
  rw [rayChart_single, map_zero, map_zero, map_zero]

/-- In the chart the character of the ray is the tangent variable. -/
theorem rayLaurentChart_tangent (h u : ℤ × ℤ) (d : rayDet h u = 1) :
    rayLaurentChart K h u d (AddMonoidAlgebra.single (exponentPair.symm u) 1) =
      LaurentRing.X (some ()) := by
  apply IsFractionRing.injective (LaurentRing K (Option Unit)) LaurentFunctionField
  rw [← rayChart_algebraMap, rayChart_tangent]

/-- Changing the oriented exponent basis fixes coefficients in the Laurent ring. -/
theorem rayLaurentChart_const (h u : ℤ × ℤ) (d : rayDet h u = 1) (c : K) :
    rayLaurentChart K h u d (algebraMap K (LaurentRing K (Option Unit)) c) =
      algebraMap K (LaurentRing K (Option Unit)) c := by
  apply IsFractionRing.injective (LaurentRing K (Option Unit)) LaurentFunctionField
  rw [← rayChart_algebraMap, ← IsScalarTower.algebraMap_apply, rayChart_const,
    IsScalarTower.algebraMap_apply K (LaurentRing K (Option Unit)) LaurentFunctionField]

/-- Changing the oriented exponent basis fixes the base field. -/
def rayChartAlgEquiv (h u : ℤ × ℤ) (d : rayDet h u = 1) :
    LaurentFunctionField ≃ₐ[K] LaurentFunctionField :=
  AlgEquiv.ofRingEquiv (f := rayChart K h u d) (rayChart_const h u d)

theorem rayChartAlgEquiv_apply (h u : ℤ × ℤ) (d : rayDet h u = 1) (f : LaurentFunctionField) :
    rayChartAlgEquiv h u d f = rayChart K h u d f := (rfl)

private theorem centerRayValuation_le
    (h h' u : ℤ × ℤ) (d : rayDet h u = 1) (d' : rayDet h' u = 1)
    (t₀ : K) (ht : t₀ ≠ 0) (f : LaurentRing K (Option Unit)) :
    centerRayValuation h' u d' t₀ (algebraMap (LaurentRing K (Option Unit)) _ f) ≤
      centerRayValuation h u d t₀ (algebraMap (LaurentRing K (Option Unit)) _ f) := by
  let v := (centerRayValuation h' u d' t₀).comap (rayChart K h u d).symm.toRingHom
  have hR : v normalVariable = WithZero.exp (-1 : ℤ) := by
    change centerRayValuation h' u d' t₀ ((rayChart K h u d).symm normalVariable) = _
    rw [← rayChart_normal h u d, RingEquiv.symm_apply_apply, centerRayValuation_single _ _ _ _ ht _ _ one_ne_zero,
      LinearEquiv.apply_symm_apply, d]
  have hT : v (tangentVariable - algebraMap K _ t₀) = WithZero.exp (-1 : ℤ) := by
    change centerRayValuation h' u d' t₀ ((rayChart K h u d).symm (tangentVariable - algebraMap K _ t₀)) = _
    rw [map_sub, ← rayChart_tangent h u d, RingEquiv.symm_apply_apply,
      ← rayChart_const h u d t₀, RingEquiv.symm_apply_apply]
    change centerValuation t₀ (rayChart K h' u d' (_ - _)) = _
    rw [map_sub, rayChart_tangent, rayChart_const, centerValuation_tangent_sub]
  have hc (c : K) (hc : c ≠ 0) : v (algebraMap K _ c) = 1 := by
    change centerValuation t₀ (rayChart K h' u d' ((rayChart K h u d).symm (algebraMap K _ c))) = 1
    rw [← rayChart_const h u d c, RingEquiv.symm_apply_apply, rayChart_const, centerValuation_const _ _ ht hc]
  have hcompare := valuation_le_centerValuation v t₀ ht hR hT hc (rayLaurentChart K h u d f)
  rw [← rayChart_algebraMap] at hcompare
  change centerRayValuation h' u d' t₀ ((rayChart K h u d).symm
      (rayChart K h u d (algebraMap (LaurentRing K (Option Unit)) _ f))) ≤
    centerRayValuation h u d t₀ (algebraMap (LaurentRing K (Option Unit)) _ f) at hcompare
  rwa [RingEquiv.symm_apply_apply] at hcompare

/-- The interior-center valuation is independent of the oriented companion ray. -/
theorem centerRayValuation_eq (h h' u : ℤ × ℤ) (d : rayDet h u = 1) (d' : rayDet h' u = 1)
    (t₀ : K) (ht : t₀ ≠ 0) :
    centerRayValuation h u d t₀ = centerRayValuation h' u d' t₀ := by
  ext x
  obtain ⟨a, b, _, rfl⟩ := IsFractionRing.div_surjective (LaurentRing K (Option Unit)) x
  have same (f : LaurentRing K (Option Unit)) :
      centerRayValuation h u d t₀ (algebraMap (LaurentRing K (Option Unit)) _ f) =
        centerRayValuation h' u d' t₀ (algebraMap (LaurentRing K (Option Unit)) _ f) :=
    le_antisymm (centerRayValuation_le h' h u d' d t₀ ht f) (centerRayValuation_le h h' u d d' t₀ ht f)
  rw [map_div₀, map_div₀, same a, same b]

end ClusterFactorization.LaurentChart
