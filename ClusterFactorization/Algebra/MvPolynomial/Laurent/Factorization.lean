/-
Copyright (c) 2026 The ClusterFactorization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ClusterFactorization contributors
-/

module

public import ClusterFactorization.RingTheory.UniqueFactorizationDomain.PrimeDivisor
public import TauCeti.Algebra.MvPolynomial.Laurent.Polynomial

import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.GroupTheory.MonoidLocalization.UniqueFactorization
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.RingTheory.Polynomial.UniqueFactorization

/-! # The Laurent prime part of the challenge's formal divisors -/

public section

namespace ClusterFactorization

/-- The Tau Ceti Laurent ring over a field is factorial since it localizes the
factorial multivariate polynomial ring at its variables. -/
theorem laurentRing_uniqueFactorizationMonoid (F : Type*) [Field F] (J : Type*) :
    UniqueFactorizationMonoid (TauCeti.LaurentRing F J) :=
  UniqueFactorizationMonoid.of_isLocalization
    (Submonoid.closure (Set.range (MvPolynomial.X : J → MvPolynomial J F))) _

/-- In the Laurent ring, having zero Laurent prime divisor means being a single nonzero monomial. -/
theorem laurentPrimeDivisor_eq_one {F : Type*} [Field F] {J : Type*}
    (x : (FractionRing (TauCeti.LaurentRing F J))ˣ) :
    letI := laurentRing_uniqueFactorizationMonoid F J
    fractionPrimeDivisor (R := TauCeti.LaurentRing F J) x = 1 ↔
      ∃ (c : Fˣ) (h : J →₀ ℤ),
        algebraMap (TauCeti.LaurentRing F J) (FractionRing (TauCeti.LaurentRing F J))
          (AddMonoidAlgebra.single h (c : F)) = x.val := by
  let _ := laurentRing_uniqueFactorizationMonoid F J
  rw [fractionPrimeDivisor_eq_one]
  constructor
  · rintro ⟨a, ha⟩
    let parts := AddMonoidAlgebra.unitsEquiv a
    exact ⟨parts.1, parts.2.toAdd, by rw [← AddMonoidAlgebra.val_eq_single_unitsEquiv a]; exact ha⟩
  · rintro ⟨c, h, hh⟩
    refine ⟨AddMonoidAlgebra.unitsSingle (c, Multiplicative.ofAdd (toAddUnits h)), ?_⟩
    rw [AddMonoidAlgebra.coe_unitsSingle]
    exact hh

open TauCeti

variable {K : Type*} [Field K]


/-- A Laurent coordinate minus a nonzero scalar generates a prime ideal. -/
theorem prime_laurent_X_sub_const (i : Option Unit) (a : K) (ha : a ≠ 0) :
    Prime (LaurentRing.X i - algebraMap K (LaurentRing K (Option Unit)) a) := by
  let p : MvPolynomial (Option Unit) K := MvPolynomial.X i - MvPolynomial.C a
  let shift := MvPolynomial.renameEquiv K (Equiv.swap i none)
  let toPolynomial := shift.trans (MvPolynomial.optionEquivLeft K Unit)
  have image : toPolynomial p = Polynomial.X - Polynomial.C (algebraMap K (MvPolynomial Unit K) a) := by
    simp [toPolynomial, p, shift, MvPolynomial.renameEquiv_apply, MvPolynomial.optionEquivLeft_X_none]
  have hp : Prime p := (MulEquiv.prime_iff toPolynomial.toRingEquiv).mp (by
    change Prime (toPolynomial p)
    rw [image]
    exact Polynomial.prime_X_sub_C _)
  let evaluate := MvPolynomial.aeval (R := K) (fun j : Option Unit => if j = i then a else 1)
  have zero : evaluate p = 0 := by simp [evaluate, p]
  let M := Submonoid.closure (Set.range (MvPolynomial.X : Option Unit → MvPolynomial (Option Unit) K))
  let P := Ideal.span ({p} : Set (MvPolynomial (Option Unit) K))
  have avoid : Disjoint (M : Set (MvPolynomial (Option Unit) K)) (P : Set (MvPolynomial (Option Unit) K)) := by
    have h : M ≤ (nonZeroDivisors K).comap evaluate.toRingHom := by
      apply Submonoid.closure_le.mpr
      rintro _ ⟨j, rfl⟩
      change evaluate (MvPolynomial.X j) ∈ nonZeroDivisors K
      rw [mem_nonZeroDivisors_iff_ne_zero]
      by_cases eq : j = i <;> simp [evaluate, eq, ha]
    apply Set.disjoint_left.mpr
    intro f fM fP
    have nz := mem_nonZeroDivisors_iff_ne_zero.mp (h fM)
    obtain ⟨u, rfl⟩ := Ideal.mem_span_singleton.mp fP
    apply nz
    change evaluate (p * u) = 0
    rw [map_mul, zero, zero_mul]
  have hpRing : (Ideal.map (algebraMap (MvPolynomial (Option Unit) K) (LaurentRing K (Option Unit))) P).IsPrime :=
    IsLocalization.isPrime_of_isPrime_disjoint M (LaurentRing K (Option Unit)) _
      (Ideal.isPrime_span_singleton_of_prime hp) avoid
  rw [show P = Ideal.span ({p} : Set _) from rfl, Ideal.map_span, Set.image_singleton] at hpRing
  have hpNonzero : algebraMap (MvPolynomial (Option Unit) K) (LaurentRing K (Option Unit)) p ≠ 0 := by
    rw [LaurentRing.algebraMap_eq_toLaurent]
    exact fun eq => hp.ne_zero (MvPolynomial.toLaurent_injective (eq.trans (map_zero _).symm))
  have localized := (Ideal.span_singleton_prime hpNonzero).mp hpRing
  simpa [p, LaurentRing.algebraMap_eq_toLaurent, MvPolynomial.toLaurent_X] using localized

end ClusterFactorization
