/-
Copyright (c) 2026 The ClusterFactorization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ClusterFactorization contributors
-/

module

public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.RingTheory.UniqueFactorizationDomain.Finsupp

import Mathlib.Data.Finsupp.SMulWithZero
import Mathlib.RingTheory.Localization.NumDen

/-! # Prime divisors of nonzero fractions of a factorial ring -/

public section

noncomputable section

namespace ClusterFactorization

open scoped Classical nonZeroDivisors

section Factorization

variable {R : Type*} [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R]
variable {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]

private def integralFactors (x : R) : {p : Associates R // Prime p} →₀ ℤ :=
  Finsupp.subtypeDomainAddMonoidHom (p := Prime) <|
    Finsupp.mapRange.addMonoidHom (Nat.castAddMonoidHom ℤ) (factorization (Associates.mk x))

omit [IsDomain R] in
private theorem integralFactors_mul {x y : R} (hx : x ≠ 0) (hy : y ≠ 0) :
    integralFactors (x * y) = integralFactors x + integralFactors y := by
  simp only [integralFactors, ← Associates.mk_mul_mk, factorization_mul (Associates.mk_ne_zero.mpr hx)
    (Associates.mk_ne_zero.mpr hy), map_add]

private def fractionFactors (x : Kˣ) : {p : Associates R // Prime p} →₀ ℤ :=
  integralFactors (IsFractionRing.num R (x : K)) - integralFactors (IsFractionRing.den R (x : K) : R)

private theorem fractionFactors_mk' (x : Kˣ) (a : R) (b : R⁰)
    (h : IsLocalization.mk' K a b = (x : K)) :
    fractionFactors (R := R) x = integralFactors a - integralFactors (b : R) := by
  let n := IsFractionRing.num R (x : K)
  let d := IsFractionRing.den R (x : K)
  have hn : n ≠ 0 := fun hz => x.ne_zero (IsFractionRing.eq_zero_of_num_eq_zero hz)
  have ha : a ≠ 0 := IsLocalization.ne_zero_of_mk'_ne_zero (h ▸ x.ne_zero)
  have cross : n * (b : R) = a * (d : R) :=
    IsFractionRing.injective R K (IsLocalization.mk'_eq_iff_eq'.mp
      ((IsFractionRing.mk'_num_den R (x : K)).trans h.symm))
  have sum := congrArg integralFactors cross
  rw [integralFactors_mul hn (nonZeroDivisors.ne_zero b.prop),
    integralFactors_mul ha (nonZeroDivisors.ne_zero d.prop)] at sum
  change integralFactors n - integralFactors (d : R) = integralFactors a - integralFactors (b : R)
  exact sub_eq_sub_iff_add_eq_add.mpr sum

/-- All prime exponents of a nonzero fraction together. The result is finitely
supported on association classes and is additive under multiplication of fractions. -/
def fractionPrimeDivisor : Kˣ →* Multiplicative ({p : Associates R // Prime p} →₀ ℤ) where
  toFun x := Multiplicative.ofAdd (fractionFactors (R := R) x)
  map_one' := by
    change fractionFactors (R := R) (1 : Kˣ) = 0
    rw [fractionFactors_mk' (1 : Kˣ) 1 1 (by simp), Submonoid.coe_one, sub_self]
  map_mul' x y := by
    change fractionFactors (R := R) (x * y) = fractionFactors (R := R) x + fractionFactors (R := R) y
    let a := IsFractionRing.num R (x : K)
    let b := IsFractionRing.den R (x : K)
    let c := IsFractionRing.num R (y : K)
    let d := IsFractionRing.den R (y : K)
    have hx : IsLocalization.mk' K a b = (x : K) := IsFractionRing.mk'_num_den R _
    have hy : IsLocalization.mk' K c d = (y : K) := IsFractionRing.mk'_num_den R _
    have hxy : IsLocalization.mk' K (a * c) (b * d) = (↑(x * y) : K) := by
      rw [IsLocalization.mk'_mul, hx, hy, Units.val_mul]
    have ha : a ≠ 0 := IsLocalization.ne_zero_of_mk'_ne_zero (hx ▸ x.ne_zero)
    have hc : c ≠ 0 := IsLocalization.ne_zero_of_mk'_ne_zero (hy ▸ y.ne_zero)
    rw [fractionFactors_mk' (x * y) _ _ hxy, fractionFactors_mk' x _ _ hx, fractionFactors_mk' y _ _ hy,
      Submonoid.coe_mul, integralFactors_mul ha hc,
      integralFactors_mul (nonZeroDivisors.ne_zero b.prop) (nonZeroDivisors.ne_zero d.prop)]
    abel

/-- Reading the prime exponents from any nonzero representative fraction gives
the same finitely supported divisor. -/
theorem fractionPrimeDivisor_mk'_apply (x : Kˣ) (a : R) (b : R⁰)
    (h : IsLocalization.mk' K a b = (x : K)) (p : {p : Associates R // Prime p}) :
    (fractionPrimeDivisor x).toAdd p =
      (factorization (Associates.mk a) p.val : ℤ) -
        (factorization (Associates.mk (b : R)) p.val : ℤ) := by
  change fractionFactors (R := R) x p = _
  rw [fractionFactors_mk' x a b h]
  rfl

/-- A fraction has no prime divisor exactly when it comes from a unit of the original ring. -/
theorem fractionPrimeDivisor_eq_one (x : Kˣ) :
    fractionPrimeDivisor (R := R) x = 1 ↔ ∃ u : Rˣ, algebraMap R K ↑u = (x : K) := by
  let a := IsFractionRing.num R (x : K)
  let b := IsFractionRing.den R (x : K)
  have hx : IsLocalization.mk' K a b = (x : K) := IsFractionRing.mk'_num_den R _
  constructor
  · intro zero
    have factors :
        factorization (Associates.mk a) = factorization (Associates.mk (b : R)) := by
      ext p
      by_cases hp : Prime p
      · have eq := fractionPrimeDivisor_mk'_apply x a b hx ⟨p, hp⟩
        rw [zero] at eq
        change 0 = _ at eq
        exact_mod_cast sub_eq_zero.mp eq.symm
      · have absent (n : R) : p ∉ UniqueFactorizationMonoid.normalizedFactors (Associates.mk n) :=
          fun mem => hp (UniqueFactorizationMonoid.prime_of_normalized_factor p mem)
        simp only [factorization_eq_count, Multiset.count_eq_zero_of_notMem (absent a),
          Multiset.count_eq_zero_of_notMem (absent (b : R))]
    have ha : a ≠ 0 := IsLocalization.ne_zero_of_mk'_ne_zero (hx ▸ x.ne_zero)
    have hb : (b : R) ≠ 0 := nonZeroDivisors.ne_zero b.prop
    have eq := associated_iff_eq.mp (associated_of_factorization_eq _ _
      (Associates.mk_ne_zero.mpr ha) (Associates.mk_ne_zero.mpr hb) factors)
    obtain ⟨u, hu⟩ := Associates.mk_eq_mk_iff_associated.mp eq.symm
    refine ⟨u, ?_⟩
    rw [← hx, ← hu, IsLocalization.mk'_mul_cancel_left]
  · rintro ⟨u, hu⟩
    apply Multiplicative.toAdd.injective
    ext p
    rw [fractionPrimeDivisor_mk'_apply x (u : R) 1 (by simpa only [IsLocalization.mk'_one] using hu)]
    have assoc : Associates.mk (u : R) = 1 := Associates.mk_eq_one.mpr u.isUnit
    rw [assoc, Submonoid.coe_one, Associates.mk_one]
    simp

open UniqueFactorizationMonoid

/-- Every prime class is the sole divisor of an element of the ring, with multiplicity one. -/
theorem exists_integral_fractionPrimeDivisor_single (p : {a : Associates R // Prime a}) :
    ∃ (a : R) (x : Kˣ), (x : K) = algebraMap R K a ∧
      fractionPrimeDivisor x = Multiplicative.ofAdd (Finsupp.single p (1 : ℤ)) := by
  obtain ⟨a, repr⟩ := Associates.exists_rep p.val
  have ha : a ≠ 0 := Associates.mk_ne_zero.mp (repr ▸ p.prop.ne_zero)
  let x : Kˣ := Units.mk0 (algebraMap R K a) (fun eq => ha ((IsFractionRing.injective R K) (eq.trans (map_zero _).symm)))
  refine ⟨a, x, rfl, ?_⟩
  apply Multiplicative.toAdd.injective
  ext q
  rw [fractionPrimeDivisor_mk'_apply x a 1 (by rw [IsLocalization.mk'_one]; rfl)]
  rw [Submonoid.coe_one, Associates.mk_one, factorization_one, Finsupp.zero_apply, Nat.cast_zero, sub_zero,
    repr, factorization_eq_count, normalizedFactors_irreducible p.prop.irreducible]
  by_cases eq : q = p
  · subst q
    simp
  · have distinct : q.val ≠ p.val := fun h => eq (Subtype.ext h)
    simp [eq, distinct]

/-- Every prime class is the sole divisor of a fraction, with multiplicity one. -/
theorem exists_fractionPrimeDivisor_single (p : {a : Associates R // Prime a}) :
    ∃ x : Kˣ, fractionPrimeDivisor x = Multiplicative.ofAdd (Finsupp.single p (1 : ℤ)) := by
  obtain ⟨_, x, _, hx⟩ := exists_integral_fractionPrimeDivisor_single (K := K) p
  exact ⟨x, hx⟩

/-- The exponents of all prime divisors of nonzero fractions fill the finite-support
integer group on the prime classes. -/
theorem fractionPrimeDivisor_surjective :
    Function.Surjective (fractionPrimeDivisor (R := R) (K := K)) := by
  intro v
  let vals := fractionPrimeDivisor (R := R) (K := K)
  suffices ∀ s : {a : Associates R // Prime a} →₀ ℤ,
      ∃ x : Kˣ, vals x = Multiplicative.ofAdd s from this v.toAdd
  intro s
  induction s using Finsupp.induction_linear with
  | zero => exact ⟨1, map_one _⟩
  | add a b ha hb =>
    obtain ⟨x, hx⟩ := ha
    obtain ⟨y, hy⟩ := hb
    exact ⟨x * y, by rw [map_mul, hx, hy]; rfl⟩
  | single p n =>
    obtain ⟨x, hx⟩ := exists_fractionPrimeDivisor_single (K := K) p
    change vals x = _ at hx
    refine ⟨x ^ n, ?_⟩
    rw [map_zpow, hx]
    apply Multiplicative.toAdd.injective
    change n • Finsupp.single p (1 : ℤ) = Finsupp.single p n
    simp [Finsupp.smul_single]

end Factorization

end ClusterFactorization
