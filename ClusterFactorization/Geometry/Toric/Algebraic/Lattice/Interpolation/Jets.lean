/-
Copyright (c) 2026 The ClusterFactorization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ClusterFactorization contributors
-/

module

public import ClusterFactorization.Geometry.Toric.Algebraic.Lattice.Interpolation.Boundary
public import ClusterFactorization.Algebra.MvPolynomial.Fin.Two.Interpolation
public import Mathlib.Algebra.MvPolynomial.Equiv

import ClusterFactorization.Geometry.Toric.Algebraic.Fan.Frame

/-!
# Ordinary polynomial charts for finite toric interpolation

The outer exponent is normal to the boundary. The inner exponent uses the
opposite tangent character, translated by the coefficient of the preceding ray.
This clears tangent denominators on all admitted monomials at once.
-/

public section

namespace ClusterFactorization.Descent

open Polynomial

variable {K : Type*} [Field K]

/-- Write a finite coefficient vector in normal and tangent coordinates. -/
noncomputable def chartPolynomial {I : Type*} [Fintype I] (normal tangent : I → ℕ) :
    (I → K) →ₗ[K] Polynomial (Polynomial K) := by
  classical
  exact (LinearEquiv.piRing K _ I K).symm fun i => monomial (normal i) (X ^ tangent i)

/-- The normal slice and its coefficients are obtained by collecting exponents. -/
theorem chartPolynomial_coeff {I : Type*} [Fintype I] (normal tangent : I → ℕ)
    (c : I → K) (n t : ℕ) :
    ((chartPolynomial normal tangent c).coeff n).coeff t =
      ∑ i, if normal i = n ∧ tangent i = t then c i else 0 := by
  simp only [chartPolynomial, LinearEquiv.piRing_symm_apply]
  change Polynomial.lcoeff K t
    (Polynomial.lcoeff (Polynomial K) n (∑ i, c i • monomial (normal i) (X ^ tangent i))) = _
  rw [map_sum, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Polynomial.lcoeff_apply, AddMonoidAlgebra.coeff_smul_apply, Polynomial.coeff_monomial_apply]
  by_cases hn : normal i = n
  · simp [hn, Polynomial.coeff_X_pow, eq_comm (a := t)]
  · simp [hn]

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

/-- There is no cancellation between distinct local exponent pairs. -/
theorem chartPolynomial_coeff_at {I : Type*} [Fintype I]
    (normal tangent : I → ℕ) (injective : Function.Injective (fun i => (normal i, tangent i)))
    (c : I → K) (i : I) :
    ((chartPolynomial normal tangent c).coeff (normal i)).coeff (tangent i) = c i := by
  classical
  rw [chartPolynomial_coeff]
  have unique (j : I) : (normal j = normal i ∧ tangent j = tangent i) ↔ j = i :=
    ⟨fun h => injective (Prod.ext h.1 h.2), fun h => h ▸ ⟨rfl, rfl⟩⟩
  simp [unique]

/-- Every nonzero term in the slice comes from a nonzero original coefficient. -/
theorem chartPolynomial_support {I : Type*} [Fintype I] (normal tangent : I → ℕ)
    (c : I → K) (n t : ℕ) (in_support : t ∈ ((chartPolynomial normal tangent c).coeff n).support) :
    ∃ i, normal i = n ∧ tangent i = t ∧ c i ≠ 0 := by
  have hn := Polynomial.mem_support_iff.mp in_support
  rw [chartPolynomial_coeff] at hn
  by_contra! h
  apply hn
  apply Finset.sum_eq_zero
  intro i _
  split_ifs with hi
  · exact h i hi.1 hi.2
  · rfl

/-- Truncate the local expansion at the specified tangent point to total degree
strictly less than `order`. -/
noncomputable def chartJets {I : Type*} [Fintype I] (normal tangent : I → ℕ)
    (point : K) (order : ℕ) : (I → K) →ₗ[K] (JetIndex order → K) :=
  LinearMap.pi fun ij =>
    (Polynomial.lcoeff K ij.2.val).comp ((Polynomial.taylor point).comp
      (((Polynomial.lcoeff (Polynomial K) ij.1.val).restrictScalars K).comp
        (chartPolynomial normal tangent)))

/-- The chart polynomial expressed in the normal variable and the displacement
from the specified tangent point. -/
noncomputable def chartExpansion {I : Type*} [Fintype I] (normal tangent : I → ℕ)
    (point : K) (c : I → K) : MvPolynomial (Option Unit) K :=
  (MvPolynomial.optionEquivLeft K Unit).symm
    (Polynomial.mapAlgHom ((MvPolynomial.uniqueAlgEquiv K Unit).symm.toAlgHom.comp
      (Polynomial.taylorAlgHom point)) (chartPolynomial normal tangent c))

/-- The chart jet coefficients are the low total degree coefficients of the translated expansion. -/
theorem chartExpansion_coeff {I : Type*} [Fintype I] (normal tangent : I → ℕ)
    (point : K) (c : I → K) (m : Option Unit →₀ ℕ) :
    (chartExpansion normal tangent point c).coeff m =
      (Polynomial.taylor point ((chartPolynomial normal tangent c).coeff (m none))).coeff (m (some ())) := by
  rw [← MvPolynomial.optionEquivLeft_coeff_some_coeff_none K Unit]
  unfold chartExpansion
  rw [AlgEquiv.apply_symm_apply, Polynomial.coeff_mapAlgHom_apply]
  simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, MvPolynomial.coeff_uniqueAlgEquiv_symm,
    Finsupp.some_apply]
  rfl

/-- A nonzero normal slice contributes a term of total degree equal to the
normal exponent plus the root multiplicity of the slice. -/
theorem chartExpansion_support_of_slice {I : Type*} [Fintype I] (normal tangent : I → ℕ)
    (point : K) (c : I → K) (n : ℕ) (nonzero : (chartPolynomial normal tangent c).coeff n ≠ 0) :
    ∃ m ∈ (chartExpansion normal tangent point c).support,
      m none + m (some ()) = n + ((chartPolynomial normal tangent c).coeff n).rootMultiplicity point := by
  let P := (chartPolynomial normal tangent c).coeff n
  let t := P.rootMultiplicity point
  let m := (Finsupp.single () t).optionElim n
  refine ⟨m, MvPolynomial.mem_support_iff.mpr ?_, by simp [m, t, P]⟩
  rw [chartExpansion_coeff]
  simp only [m, Finsupp.optionElim_apply_none, Finsupp.optionElim_apply_some, Finsupp.single_eq_same]
  change (Polynomial.taylor point P).coeff t ≠ 0
  rw [show t = (Polynomial.taylor point P).natTrailingDegree by
    dsimp only [t]
    rw [Polynomial.rootMultiplicity_eq_natTrailingDegree, ← Polynomial.taylor_apply]]
  exact Polynomial.mem_support_iff.mp (Polynomial.natTrailingDegree_mem_support_of_ne_zero
    ((Polynomial.taylor_eq_zero point _).not.mpr nonzero))

/-- Vanishing jets eliminate all supported terms of total degree below the specified order. -/
theorem chartExpansion_totalDegree_ge {I : Type*} [Fintype I] (normal tangent : I → ℕ)
    (point : K) (order : ℕ) (c : I → K) (vanishing : chartJets normal tangent point order c = 0) :
    ∀ m ∈ (chartExpansion normal tangent point c).support, order ≤ m none + m (some ()) := by
  intro m mem
  by_contra! small
  let j : JetIndex order :=
    ⟨⟨m none, by omega⟩, ⟨m (some ()), by
      change m (some ()) < order - m none
      omega⟩⟩
  have h := congrFun vanishing j
  have zero : (chartExpansion normal tangent point c).coeff m = 0 := by
    rw [chartExpansion_coeff]
    simpa [chartJets, j] using h
  exact (MvPolynomial.mem_support_iff.mp mem) zero

/-- Vanishing jets bound the requested order by the slice index plus the root
multiplicity of its nonzero coefficient polynomial. -/
theorem order_le_slice_add_rootMultiplicity_of_chartJets_eq_zero
    {I : Type*} [Fintype I] (normal tangent : I → ℕ) (point : K) (order : ℕ)
    (c : I → K) (n : ℕ) (nonzero : (chartPolynomial normal tangent c).coeff n ≠ 0)
    (vanishing : chartJets normal tangent point order c = 0) :
    order ≤ n + ((chartPolynomial normal tangent c).coeff n).rootMultiplicity point := by
  obtain ⟨index, in_support, degree⟩ :=
    chartExpansion_support_of_slice normal tangent point c n nonzero
  rw [← degree]
  exact chartExpansion_totalDegree_ge normal tangent point order c vanishing index in_support

/-- A boundary normal exponent is the distance to the corresponding wall of the
monomial support inequalities. -/
@[expose] def normalExponent (a : ℤ) (u h : ℤ × ℤ) : ℕ := (a + rayDet h u).toNat

/-- The reversed tangent exponent is nonnegative by the preceding wall inequality. -/
@[expose] def tangentExponent (aPrev : ℤ) (prev h : ℤ × ℤ) : ℕ :=
  normalExponent aPrev prev h

end ClusterFactorization.Descent
