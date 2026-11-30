/-
Copyright (c) 2026 The ClusterFactorization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ClusterFactorization contributors
-/

module

public import ClusterFactorization.Geometry.Toric.Algebraic.Lattice.Interpolation.Boundary
public import ClusterFactorization.Algebra.MvPolynomial.Fin.Two.Interpolation

import Mathlib.Tactic.LinearCombination

/-!
# Ordinary polynomial charts for finite toric interpolation

The outer exponent is normal to the boundary. The inner exponent uses the
opposite tangent character, translated by the coefficient of the preceding ray.
This clears tangent denominators on all admitted monomials at once.
-/

public section

namespace ClusterFactorization.Descent

open Polynomial

/-- Write a finite coefficient vector in normal and tangent coordinates. -/
noncomputable def chartPolynomial {I : Type*} [Fintype I] (normal tangent : I → ℕ) :
    (I → ℚ) →ₗ[ℚ] Polynomial (Polynomial ℚ) := by
  classical
  exact (LinearEquiv.piRing ℚ _ I ℚ).symm fun i => monomial (normal i) (X ^ tangent i)

/-- The normal slice and its coefficients are obtained by collecting exponents. -/
theorem chartPolynomial_coeff {I : Type*} [Fintype I] (normal tangent : I → ℕ)
    (c : I → ℚ) (n t : ℕ) :
    ((chartPolynomial normal tangent c).coeff n).coeff t =
      ∑ i, if normal i = n ∧ tangent i = t then c i else 0 := by
  simp only [chartPolynomial, LinearEquiv.piRing_symm_apply]
  change Polynomial.lcoeff ℚ t
    (Polynomial.lcoeff (Polynomial ℚ) n (∑ i, c i • monomial (normal i) (X ^ tangent i))) = _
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
  simp only [rayDet, Matrix.det_fin_two_of] at det hn ht
  apply Prod.ext
  · linear_combination prev.1 * hn + u.1 * ht - ((h i).1 - (h j).1) * det
  · linear_combination prev.2 * hn + u.2 * ht - ((h i).2 - (h j).2) * det

/-- There is no cancellation between distinct local exponent pairs. -/
theorem chartPolynomial_coeff_at {I : Type*} [Fintype I]
    (normal tangent : I → ℕ) (injective : Function.Injective (fun i => (normal i, tangent i)))
    (c : I → ℚ) (i : I) :
    ((chartPolynomial normal tangent c).coeff (normal i)).coeff (tangent i) = c i := by
  classical
  rw [chartPolynomial_coeff]
  have unique (j : I) : (normal j = normal i ∧ tangent j = tangent i) ↔ j = i :=
    ⟨fun h => injective (Prod.ext h.1 h.2), fun h => h ▸ ⟨rfl, rfl⟩⟩
  simp [unique]

/-- Every nonzero term in the slice comes from a nonzero original coefficient. -/
theorem chartPolynomial_support {I : Type*} [Fintype I] (normal tangent : I → ℕ)
    (c : I → ℚ) (n t : ℕ) (in_support : t ∈ ((chartPolynomial normal tangent c).coeff n).support) :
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
    (point : ℚ) (order : ℕ) : (I → ℚ) →ₗ[ℚ] (JetIndex order → ℚ) :=
  LinearMap.pi fun ij =>
    (Polynomial.lcoeff ℚ ij.2.val).comp ((Polynomial.taylor point).comp
      (((Polynomial.lcoeff (Polynomial ℚ) ij.1.val).restrictScalars ℚ).comp
        (chartPolynomial normal tangent)))

/-- An actual local jet constraint bounds the multiplicity at the tangent point after
removing `b` common normal powers. -/
theorem chartJets_boundary_order {I : Type*} [Fintype I]
    (normal tangent : I → ℕ) (point : ℚ) (order b : ℕ) (c : I → ℚ)
    (vanishing : chartJets normal tangent point order c = 0)
    (slice_nonzero : (chartPolynomial normal tangent c).coeff b ≠ 0) :
    order - b ≤ ((chartPolynomial normal tangent c).coeff b).rootMultiplicity point := by
  rw [Polynomial.rootMultiplicity_eq_natTrailingDegree, ← Polynomial.taylor_apply]
  apply Polynomial.le_natTrailingDegree
    ((Polynomial.taylor_eq_zero point _).not.mpr slice_nonzero)
  intro j hj
  let normalIndex : Fin order := ⟨b, by omega⟩
  let ij : JetIndex order := ⟨normalIndex, ⟨j, hj⟩⟩
  have h := congrFun vanishing ij
  simpa [chartJets, ij, normalIndex] using h

/-- A boundary normal exponent is the distance to the corresponding wall of the
monomial support inequalities. -/
@[expose] def normalExponent (a : ℤ) (u h : ℤ × ℤ) : ℕ := (a + rayDet h u).toNat

/-- The reversed tangent exponent is nonnegative by the preceding wall inequality. -/
def tangentExponent (aPrev : ℤ) (prev h : ℤ × ℤ) : ℕ :=
  normalExponent aPrev prev h

/-- Compute the total adjusted vanishing at distinct labels on a ray. The minimum
normal exponents of the supported terms supply the three boundary factors. -/
theorem chart_label_orders_le_wall {I J : Type*} [Fintype I] [Fintype J]
    (prev u next : ℤ × ℤ) (left : rayDet prev u = 1) (right : rayDet u next = 1)
    (aPrev a aNext : ℤ) (h : I → ℤ × ℤ) (injective : Function.Injective h)
    (admitted : ∀ i, 0 ≤ a + rayDet (h i) u ∧ 0 ≤ aPrev + rayDet (h i) prev)
    (c : I → ℚ) (bPrev b bNext : ℕ)
    (attains : ∃ i, c i ≠ 0 ∧ normalExponent a u (h i) = b)
    (prev_bound : ∀ i, c i ≠ 0 → (bPrev : ℤ) ≤ aPrev + rayDet (h i) prev)
    (next_bound : ∀ i, c i ≠ 0 → (bNext : ℤ) ≤ aNext + rayDet (h i) next)
    (point : J → ℚ) (distinct : Function.Injective point) (nonzero : ∀ j, point j ≠ 0)
    (order : J → ℕ)
    (vanishing : ∀ j, chartJets (fun i => normalExponent a u (h i))
      (fun i => tangentExponent aPrev prev (h i)) (point j) (order j) c = 0) :
    (↑(∑ j, (order j - b)) : ℤ) ≤
      (aPrev - bPrev) + (aNext - bNext) - rayDet prev next * (a - b) := by
  let normal (i : I) := normalExponent a u (h i)
  let tangent (i : I) := tangentExponent aPrev prev (h i)
  have hinj : Function.Injective (fun i => (normal i, tangent i)) := by
    simpa only [normal, tangent, normalExponent, tangentExponent, rayDet_flip (h _) prev,
      sub_eq_add_neg] using chart_exponents_injective h injective prev u left aPrev a admitted
  let p : ℚ[X] := (chartPolynomial normal tangent c).coeff b
  have hp : p ≠ 0 := by
    obtain ⟨i, hci, hbi⟩ := attains
    have hc := chartPolynomial_coeff_at normal tangent hinj c i
    change normal i = b at hbi
    rw [hbi] at hc
    intro hz
    exact hci (by simpa [p, hz] using hc.symm)
  let top := aPrev - rayDet prev next * (a - b) + (aNext - bNext)
  have supportBounds (t : ℕ) (ht : t ∈ p.support) : bPrev ≤ t ∧ (t : ℤ) ≤ top := by
    obtain ⟨i, hni, hti, hci⟩ := chartPolynomial_support normal tangent c b t ht
    have hnormal : (b : ℤ) = a + rayDet (h i) u := by
      rw [← hni]
      exact Int.toNat_of_nonneg (admitted i).1
    have htangent : (t : ℤ) = aPrev + rayDet (h i) prev := by
      rw [← hti]
      exact Int.toNat_of_nonneg (admitted i).2
    have hbprev := prev_bound i hci
    have hbnext := next_bound i hci
    have hint := boundary_exponent_interval prev u next (h i) (aPrev - bPrev)
      (a - b) (aNext - bNext) left right (by omega) (by omega) (by omega)
    constructor
    · omega
    · rw [rayDet_flip (h i) prev] at htangent
      dsimp [top]
      omega
  have hmin := (supportBounds _ (Polynomial.natTrailingDegree_mem_support_of_ne_zero hp)).1
  have hmax := (supportBounds _ (Polynomial.natDegree_mem_support_of_ne_zero hp)).2
  have hsum : (∑ j, (order j - b)) ≤ ∑ j, p.rootMultiplicity (point j) :=
    Finset.sum_le_sum (fun j (_ : j ∈ Finset.univ) =>
      chartJets_boundary_order normal tangent (point j) (order j) b c (vanishing j) hp)
  have hdegree := p.natTrailingDegree_le_natDegree
  have hwidth := sum_boundary_rootMultiplicity_le p point distinct nonzero
  dsimp [top] at hmax
  omega

end ClusterFactorization.Descent
