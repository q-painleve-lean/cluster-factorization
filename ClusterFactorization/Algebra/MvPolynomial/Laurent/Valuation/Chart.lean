/-
Copyright (c) 2026 The ClusterFactorization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ClusterFactorization contributors
-/

module

public import TauCeti.Algebra.MvPolynomial.Laurent.Polynomial
public import Mathlib.FieldTheory.RatFunc.AsPolynomial

import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Data.Fintype.BigOperators
import Mathlib.FieldTheory.RatFunc.IntermediateField
import Mathlib.RingTheory.AlgebraicIndependent.Transcendental

/-! # Coordinates for Laurent function fields in two variables -/

public section

noncomputable section

namespace ClusterFactorization.LaurentChart

open TauCeti
open scoped WithZero

variable (K : Type*) [Field K]

private def iteratedCoordinates : Option Unit → RatFunc (RatFunc K)
  | none => RatFunc.X
  | some _ => algebraMap (RatFunc K) (RatFunc (RatFunc K)) RatFunc.X

private theorem iteratedCoordinates_independent :
    AlgebraicIndependent K (iteratedCoordinates K) := by
  let coeff := MvPolynomial.aeval (R := K) (fun _ : Unit => (RatFunc.X : RatFunc K))
  have coeff_independent : AlgebraicIndependent K (fun _ : Unit => (RatFunc.X : RatFunc K)) :=
    algebraicIndependent_unique_type_iff.mpr (RatFunc.transcendental_X (K := K))
  have coeff_injective : Function.Injective coeff :=
    algebraicIndependent_iff_injective_aeval.mp coeff_independent
  let toRatFunc := (Polynomial.aeval (R := RatFunc K)
    (RatFunc.X : RatFunc (RatFunc K))).restrictScalars K
  have fraction_injective : Function.Injective toRatFunc :=
    (transcendental_iff_injective.mp (RatFunc.transcendental_X (K := RatFunc K)))
  let fromOption := (MvPolynomial.optionEquivLeft K Unit).toAlgHom
  let mapCoeff := Polynomial.mapAlgHom coeff
  have eval_eq :
      MvPolynomial.aeval (R := K) (iteratedCoordinates K) = toRatFunc.comp (mapCoeff.comp fromOption) := by
    apply MvPolynomial.algHom_ext
    intro i
    cases i <;>
      simp [iteratedCoordinates, toRatFunc, mapCoeff, coeff, fromOption,
        MvPolynomial.optionEquivLeft_X_none, MvPolynomial.optionEquivLeft_X_some]
  rw [algebraicIndependent_iff_injective_aeval, eval_eq]
  exact fraction_injective.comp ((Polynomial.map_injective coeff.toRingHom coeff_injective).comp
    (MvPolynomial.optionEquivLeft K Unit).injective)

private def centerCoordinates (t₀ : K) : Option Unit → RatFunc (RatFunc K)
  | none => iteratedCoordinates K none
  | some _ => algebraMap K (RatFunc (RatFunc K)) t₀ +
      iteratedCoordinates K none * iteratedCoordinates K (some ())

private theorem centerCoordinates_independent (t₀ : K) :
    AlgebraicIndependent K (centerCoordinates K t₀) := by
  let r := iteratedCoordinates K none
  let t := iteratedCoordinates K (some ())
  let f : Unit → RatFunc (RatFunc K) := fun _ => r
  have swapped : AlgebraicIndependent K (fun o : Option Unit => o.elim t f) := by
    let swap := Equiv.swap (none : Option Unit) (some ())
    have ind := (iteratedCoordinates_independent K).comp swap swap.injective
    convert ind using 1
    funext j
    rcases j with _ | ⟨⟩ <;> simp [f, r, t, swap]
  obtain ⟨indR, hT⟩ := AlgebraicIndependent.option_iff.mp swapped
  let B := Algebra.adjoin K (Set.range f)
  let a : B := ⟨r, Algebra.subset_adjoin ⟨(), rfl⟩⟩
  let c : B := algebraMap K B t₀
  have ha : a ≠ 0 := fun eq => RatFunc.X_ne_zero (congrArg Subtype.val eq)
  let p : Polynomial B := Polynomial.C a * Polynomial.X + Polynomial.C c
  have degree : p.natDegree = 1 := Polynomial.natDegree_linear ha
  have coeff : p.leadingCoeff = a := by
    rw [Polynomial.leadingCoeff, degree]
    simp [p]
  have transverse := hT.aeval p (by rw [degree]; decide)
    (mem_nonZeroDivisors_iff_ne_zero.mpr (by rw [coeff]; exact ha))
  have affine : Transcendental B (algebraMap K (RatFunc (RatFunc K)) t₀ + r * t) := by
    have e : Polynomial.aeval (R := B) t p = algebraMap K (RatFunc (RatFunc K)) t₀ + r * t := by
      simp [p, a, c, add_comm]
    exact e ▸ transverse
  let swap := Equiv.swap (none : Option Unit) (some ())
  have ind := (AlgebraicIndependent.option_iff_transcendental indR _).mpr affine
  have transport := ind.comp swap swap.injective
  convert transport using 1
  funext j
  rcases j with _ | ⟨⟩ <;> simp [centerCoordinates, f, r, t, swap]

variable {K}

private def evaluate {L : Type*} [Field L] [Algebra K L]
    {x : Option Unit → L} (independent : AlgebraicIndependent K x) :
    FractionRing (LaurentRing K (Option Unit)) →ₐ[K] L :=
  let u : Option Unit → Lˣ := fun i => Units.mk0 (x i) (independent.transcendental i).ne_zero
  IsFractionRing.liftAlgHom ((LaurentRing.aeval_injective_iff_algebraicIndependent u).mpr independent)

/-- Evaluate the two Laurent variables at the normal variable (r) and a
transcendental coefficient (t) in the iterated rational function field. -/
def boundaryEmbedding :
    FractionRing (LaurentRing K (Option Unit)) →ₐ[K] RatFunc (RatFunc K) :=
  evaluate (iteratedCoordinates_independent K)

/-- Evaluate the two Laurent variables at (r) and (t₀ + rt). -/
def centerEmbedding (t₀ : K) :
    FractionRing (LaurentRing K (Option Unit)) →ₐ[K] RatFunc (RatFunc K) :=
  evaluate (centerCoordinates_independent K t₀)

private theorem evaluate_X {L : Type*} [Field L] [Algebra K L] {x : Option Unit → L}
    (independent : AlgebraicIndependent K x) (i : Option Unit) :
    evaluate independent (algebraMap (LaurentRing K (Option Unit)) _ (LaurentRing.X i)) = x i := by
  simp [evaluate]

/-- Values of the two Laurent variables in the boundary chart. -/
theorem boundaryEmbedding_X (i : Option Unit) :
    boundaryEmbedding (K := K) (algebraMap (LaurentRing K (Option Unit))
      (FractionRing (LaurentRing K (Option Unit))) (LaurentRing.X i)) =
        i.elim RatFunc.X (fun _ => algebraMap (RatFunc K) (RatFunc (RatFunc K)) RatFunc.X) := by
  rw [boundaryEmbedding, evaluate_X]
  cases i <;> rfl

/-- Values of the two Laurent variables in the chart centered at (t₀). -/
theorem centerEmbedding_X (t₀ : K) (i : Option Unit) :
    centerEmbedding t₀ (algebraMap (LaurentRing K (Option Unit)) _
      (LaurentRing.X i)) =
        i.elim RatFunc.X (fun _ => algebraMap K (RatFunc (RatFunc K)) t₀ +
          RatFunc.X * algebraMap (RatFunc K) (RatFunc (RatFunc K)) RatFunc.X) := by
  rw [centerEmbedding, evaluate_X]
  cases i <;> rfl

private theorem evaluate_single {L : Type*} [Field L] [Algebra K L] {x : Option Unit → L}
    (independent : AlgebraicIndependent K x) (m : Option Unit →₀ ℤ) (c : K) :
    evaluate independent (algebraMap (LaurentRing K (Option Unit)) _ (AddMonoidAlgebra.single m c)) =
      algebraMap K L c * (x none ^ m none * x (some ()) ^ m (some ())) := by
  rw [evaluate, IsFractionRing.coe_liftAlgHom, IsFractionRing.lift_algebraMap]
  change LaurentRing.aeval (R := K) (fun i => Units.mk0 (x i) (independent.transcendental i).ne_zero)
    (AddMonoidAlgebra.single m c) = _
  rw [LaurentRing.aeval_single, Algebra.smul_def]
  congr 1
  rw [Finsupp.prod_fintype _ _ (fun _ => zpow_zero _), Fintype.prod_option]
  simp

/-- The normal variable and the tangent variable generate the iterated rational function field. -/
theorem boundaryEmbedding_surjective : Function.Surjective (boundaryEmbedding (K := K)) := by
  let image := (boundaryEmbedding (K := K)).fieldRange
  let coeff := IsScalarTower.toAlgHom K (RatFunc K) (RatFunc (RatFunc K))
  have coeffX : coeff RatFunc.X ∈ image := by
    exact AlgHom.mem_fieldRange.mpr ⟨algebraMap (LaurentRing K (Option Unit)) (FractionRing (LaurentRing K (Option Unit)))
      (LaurentRing.X (some ())),
      boundaryEmbedding_X (K := K) (some ())⟩
  have allCoeffs : ∀ z, coeff z ∈ image := by
    let preimage := image.comap coeff
    have inPreimage : (RatFunc.X : RatFunc K) ∈ preimage := coeffX
    have topPreimage : preimage = ⊤ := by
      rw [eq_top_iff, ← RatFunc.adjoin_X]
      exact IntermediateField.adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr inPreimage)
    intro z
    change z ∈ preimage
    rw [topPreimage]
    exact IntermediateField.mem_top
  let outer : IntermediateField (RatFunc K) (RatFunc (RatFunc K)) :=
    image.toSubfield.toIntermediateField allCoeffs
  have outerX : (RatFunc.X : RatFunc (RatFunc K)) ∈ outer := by
    change (RatFunc.X : RatFunc (RatFunc K)) ∈ image
    exact AlgHom.mem_fieldRange.mpr ⟨algebraMap (LaurentRing K (Option Unit)) (FractionRing (LaurentRing K (Option Unit)))
      (LaurentRing.X none),
      boundaryEmbedding_X (K := K) none⟩
  have topOuter : outer = ⊤ := by
    rw [eq_top_iff, ← RatFunc.adjoin_X]
    exact IntermediateField.adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr outerX)
  intro z
  apply AlgHom.mem_fieldRange.mp
  change z ∈ outer
  rw [topOuter]
  exact IntermediateField.mem_top

/-- Identify the Laurent function field with the iterated rational function field. -/
def boundaryChartEquiv :
    FractionRing (LaurentRing K (Option Unit)) ≃ₐ[K] RatFunc (RatFunc K) :=
  AlgEquiv.ofBijective boundaryEmbedding ⟨boundaryEmbedding.injective, boundaryEmbedding_surjective⟩

/-- In the iterated chart, a Laurent monomial is the product of the corresponding variable powers. -/
theorem boundaryChartEquiv_single (m : Option Unit →₀ ℤ) (c : K) :
    boundaryChartEquiv (algebraMap (LaurentRing K (Option Unit)) _ (AddMonoidAlgebra.single m c)) =
      algebraMap K (RatFunc (RatFunc K)) c *
        (RatFunc.X ^ m none * (algebraMap (RatFunc K) (RatFunc (RatFunc K)) RatFunc.X) ^ m (some ())) :=
  evaluate_single (iteratedCoordinates_independent K) m c

/-- The boundary order is the (r)-adic valuation with the tangent variable in the coefficient field. -/
def boundaryValuation :
    Valuation (FractionRing (LaurentRing K (Option Unit))) ℤᵐ⁰ :=
  (Polynomial.idealX (RatFunc K)).valuation (RatFunc (RatFunc K)) |>.comap boundaryEmbedding.toRingHom

/-- The interior-center order is the (r)-adic valuation after substituting (t=t₀+rs). -/
def centerValuation (t₀ : K) :
    Valuation (FractionRing (LaurentRing K (Option Unit))) ℤᵐ⁰ :=
  (Polynomial.idealX (RatFunc K)).valuation (RatFunc (RatFunc K)) |>.comap (centerEmbedding t₀).toRingHom

theorem boundaryValuation_apply (f : FractionRing (LaurentRing K (Option Unit))) :
    boundaryValuation f =
      (Polynomial.idealX (RatFunc K)).valuation (RatFunc (RatFunc K)) (boundaryEmbedding f) := (rfl)

theorem centerValuation_apply (t₀ : K) (f : FractionRing (LaurentRing K (Option Unit))) :
    centerValuation t₀ f =
      (Polynomial.idealX (RatFunc K)).valuation (RatFunc (RatFunc K)) (centerEmbedding t₀ f) := (rfl)

private abbrev outerValuation (K : Type*) [Field K] :
    Valuation (RatFunc (RatFunc K)) ℤᵐ⁰ :=
  (Polynomial.idealX (RatFunc K)).valuation (RatFunc (RatFunc K))

private theorem outerValuation_constant (z : RatFunc K) (hz : z ≠ 0) :
    outerValuation K (algebraMap (RatFunc K) (RatFunc (RatFunc K)) z) = 1 :=
  Valuation.IsTrivialOn.eq_one (v := outerValuation K) z hz

private theorem outerValuation_baseConstant (c : K) (hc : c ≠ 0) :
    outerValuation K (algebraMap K (RatFunc (RatFunc K)) c) = 1 := by
  rw [IsScalarTower.algebraMap_apply K (RatFunc K)]
  exact outerValuation_constant _ ((map_ne_zero (algebraMap K (RatFunc K))).mpr hc)

private theorem iteratedCoordinates_val (i : Option Unit) :
    outerValuation K (iteratedCoordinates K i) =
      if i = none then WithZero.exp (-1 : ℤ) else 1 := by
  cases i with
  | none => simp [iteratedCoordinates, Polynomial.valuation_X_eq_neg_one]
  | some => simpa [iteratedCoordinates] using (outerValuation_constant (K := K) RatFunc.X RatFunc.X_ne_zero)

private theorem centerCoordinates_val (t₀ : K) (h : t₀ ≠ 0) (i : Option Unit) :
    outerValuation K (centerCoordinates K t₀ i) =
      if i = none then WithZero.exp (-1 : ℤ) else 1 := by
  cases i with
  | none => exact iteratedCoordinates_val none
  | some u =>
    simp only [centerCoordinates, reduceCtorEq, ite_false]
    rw [Valuation.map_add_eq_of_lt_left, outerValuation_baseConstant _ h]
    rw [map_mul, iteratedCoordinates_val, iteratedCoordinates_val, ite_eq_left rfl,
      ite_eq_right (by simp), mul_one, outerValuation_baseConstant _ h]
    rw [← WithZero.exp_zero, WithZero.exp_lt_exp]
    decide

private theorem valuation_single_of_coordinates (x : Option Unit → RatFunc (RatFunc K))
    (independent : AlgebraicIndependent K x) (hr : outerValuation K (x none) = WithZero.exp (-1 : ℤ))
    (ht : outerValuation K (x (some ())) = 1)
    (m : Option Unit →₀ ℤ) (c : K) (hc : c ≠ 0) :
    outerValuation K (evaluate independent (algebraMap (LaurentRing K (Option Unit)) _
      (AddMonoidAlgebra.single m c))) = WithZero.exp (-m none) := by
  rw [evaluate_single, map_mul, map_mul, map_zpow₀, map_zpow₀, hr, ht, outerValuation_baseConstant c hc]
  simp

/-- The boundary valuation of a nonzero Laurent monomial reads its normal exponent. -/
theorem boundaryValuation_single (m : Option Unit →₀ ℤ) (c : K) (hc : c ≠ 0) :
    boundaryValuation (K := K) (algebraMap (LaurentRing K (Option Unit)) _ (AddMonoidAlgebra.single m c)) =
      WithZero.exp (-m none) := by
  change outerValuation K (evaluate (iteratedCoordinates_independent K) _) = _
  exact valuation_single_of_coordinates (iteratedCoordinates K) (iteratedCoordinates_independent K)
      (by simpa using iteratedCoordinates_val (K := K) none)
      (by simpa using iteratedCoordinates_val (K := K) (some ())) m c hc

/-- At a nonzero center the Laurent monomial has the same normal exponent as on the boundary. -/
theorem centerValuation_single (t₀ : K) (ht : t₀ ≠ 0) (m : Option Unit →₀ ℤ) (c : K) (hc : c ≠ 0) :
    centerValuation t₀ (algebraMap (LaurentRing K (Option Unit)) _ (AddMonoidAlgebra.single m c)) =
      WithZero.exp (-m none) := by
  change outerValuation K (evaluate (centerCoordinates_independent K t₀) _) = _
  exact valuation_single_of_coordinates (centerCoordinates K t₀) (centerCoordinates_independent K t₀)
      (by simpa using centerCoordinates_val t₀ ht none)
      (by simpa using centerCoordinates_val t₀ ht (some ())) m c hc

/-- The tangent displacement from the interior center has valuation order one. -/
theorem centerValuation_tangent_sub (t₀ : K) :
    centerValuation t₀
      (algebraMap (LaurentRing K (Option Unit)) _ (LaurentRing.X (some ())) - algebraMap K _ t₀) =
      WithZero.exp (-1 : ℤ) := by
  rw [centerValuation_apply]
  change outerValuation K (centerEmbedding t₀ (_ - _)) = _
  rw [map_sub, AlgHom.commutes]
  rw [centerEmbedding_X, Option.elim_some, add_sub_cancel_left, map_mul,
    Polynomial.valuation_X_eq_neg_one, outerValuation_constant _ RatFunc.X_ne_zero, mul_one]

end ClusterFactorization.LaurentChart
