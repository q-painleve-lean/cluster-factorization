/-
Copyright (c) 2026 The ClusterFactorization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ClusterFactorization contributors
-/

module

public import ClusterFactorization.Algebra.Cluster.ExchangeMatrix.Charges.Basic
public import ClusterFactorization.Geometry.Toric.Algebraic.Fan.Mutation
public import TauCeti.Algebra.Cluster.YSeed.Basic
public import ClusterFactorization.Algebra.Cluster.Factorization.Action.Evaluation

import TauCeti.FieldTheory.RatFunc.Mobius

/-! # Mutation pullback on the Laurent function field -/

public section

noncomputable section

namespace ClusterFactorization.LaurentChart

open TauCeti

variable {K : Type*} [Field K]

local notation "Laurent" => LaurentRing K (Option Unit)
local notation "FunctionField" => FractionRing Laurent
local notation "IteratedField" => RatFunc (RatFunc K)

/-- The binomial that occurs in mutation in direction (v) with parameter (c). -/
@[expose] def mutationBinomial (v : ℤ × ℤ) (c : Kˣ) : FunctionField :=
  1 + torusCoefficient v c

private def mutationChart (h v : ℤ × ℤ) (det : rayDet h v = 1) :
    FunctionField ≃ₐ[K] IteratedField :=
  (rayChartAlgEquiv h v det).trans boundaryChartEquiv

private theorem mutationChart_monomial (h v : ℤ × ℤ) (det : rayDet h v = 1) (m : ℤ × ℤ) :
    mutationChart h v det (torusMonomial K m) =
      (RatFunc.X : IteratedField) ^ rayDet m v *
        (algebraMap (RatFunc K) IteratedField RatFunc.X) ^ rayDet h m := by
  rw [mutationChart, AlgEquiv.trans_apply, rayChartAlgEquiv_apply]
  rw [torusMonomial_eq_single, rayChart_single, LinearEquiv.apply_symm_apply,
    boundaryChartEquiv_single, map_one, one_mul]
  have coords := exponentPair.apply_symm_apply (Fan.rayBasisCoordinates h v det m)
  have normal := congrArg Prod.fst coords
  have tangent := congrArg Prod.snd coords
  simp only [exponentPair_apply, Fan.rayBasisCoordinates_apply] at normal tangent
  rw [Fan.rayBasisCoordinates_apply, normal, tangent]

private def tangentBinomial (c : Kˣ) : RatFunc K :=
  1 + RatFunc.C (c : K) * RatFunc.X

private theorem tangentBinomial_ne_zero (c : Kˣ) : tangentBinomial c ≠ 0 := by
  have det : (1 : K) * 1 - 0 * ↑c ≠ 0 := by simp
  simpa [tangentBinomial, add_comm] using RatFunc.mobiusOf_den_ne_zero det

private theorem mutationChart_binomial (h v : ℤ × ℤ) (det : rayDet h v = 1) (c : Kˣ) :
    mutationChart h v det (mutationBinomial v c) = algebraMap (RatFunc K) IteratedField (tangentBinomial c) := by
  rw [mutationBinomial, torusCoefficient, map_add, map_one, map_mul, AlgEquiv.commutes, mutationChart_monomial,
    rayDet_self, det, zpow_zero, zpow_one, one_mul]
  simp only [tangentBinomial, map_add, map_one, map_mul, ← RatFunc.algebraMap_eq_C,
    IsScalarTower.algebraMap_apply K (RatFunc K) IteratedField]

private def rescaleNormal (c : Kˣ) : IteratedField ≃ₐ[RatFunc K] IteratedField :=
  RatFunc.mobiusAutOf (a := (tangentBinomial c)⁻¹) (b := 0) (c := 0) (d := 1)
    (by simpa using inv_ne_zero (tangentBinomial_ne_zero c))

private theorem rescaleNormal_X (c : Kˣ) :
    rescaleNormal c (RatFunc.X : IteratedField) =
      RatFunc.X * (algebraMap (RatFunc K) IteratedField (tangentBinomial c))⁻¹ := by
  simp [rescaleNormal, RatFunc.mobiusOf_def, RatFunc.algebraMap_eq_C, mul_comm]

/-- Mutation fixes the coefficient field and acts on the Laurent function field by
rescaling the normal Laurent variable in an oriented basis of the mutation ray. -/
def mutationPullback (h v : ℤ × ℤ) (det : rayDet h v = 1) (c : Kˣ) :
    FunctionField ≃ₐ[K] FunctionField :=
  let chart := mutationChart h v det
  chart.trans (((rescaleNormal c).restrictScalars K).trans chart.symm)

/-- On a character monomial the mutation exponent is the negative determinant with the ray. -/
theorem mutationPullback_monomial (h v : ℤ × ℤ) (det : rayDet h v = 1) (c : Kˣ) (m : ℤ × ℤ) :
    mutationPullback h v det c (torusMonomial K m) =
      torusMonomial K m * mutationBinomial v c ^ (-rayDet m v) := by
  apply (mutationChart h v det).injective
  rw [map_mul, map_zpow₀, mutationChart_binomial, mutationPullback,
    AlgEquiv.trans_apply, AlgEquiv.trans_apply, AlgEquiv.apply_symm_apply, mutationChart_monomial]
  change rescaleNormal c ((RatFunc.X : IteratedField) ^ rayDet m v *
    (algebraMap (RatFunc K) IteratedField RatFunc.X) ^ rayDet h m) = _
  rw [map_mul, map_zpow₀, map_zpow₀, AlgEquiv.commutes, rescaleNormal_X, mul_zpow, inv_zpow, zpow_neg]
  ac_rfl

/-- The binomial in a mutation chart is nonzero. -/
theorem mutationBinomial_ne_zero (h v : ℤ × ℤ) (d : rayDet h v = 1) (c : Kˣ) :
    mutationBinomial v c ≠ 0 := by
  intro zero
  have image := congrArg (mutationChart h v d) zero
  rw [mutationChart_binomial, map_zero] at image
  exact tangentBinomial_ne_zero c ((algebraMap (RatFunc K) IteratedField).injective
    (image.trans (map_zero _).symm))

/-- The mutation pullback fixes its binomial because it fixes the tangent character. -/
theorem mutationPullback_binomial (h v : ℤ × ℤ) (d : rayDet h v = 1) (c : Kˣ) :
    mutationPullback h v d c (mutationBinomial v c) = mutationBinomial v c := by
  rw [mutationBinomial, torusCoefficient, map_add, map_one, map_mul, AlgEquiv.commutes,
    mutationPullback_monomial, rayDet_self, neg_zero, zpow_zero, mul_one]

/-- The inverse mutation on monomials has the opposite exponent of the same binomial. -/
theorem mutationPullback_symm_monomial
    (h v : ℤ × ℤ) (d : rayDet h v = 1) (c : Kˣ) (m : ℤ × ℤ) :
    (mutationPullback h v d c).symm (torusMonomial K m) =
      torusMonomial K m * mutationBinomial v c ^ rayDet m v := by
  apply (mutationPullback h v d c).injective
  rw [AlgEquiv.apply_symm_apply, map_mul, map_zpow₀, mutationPullback_binomial, mutationPullback_monomial,
    mul_assoc, ← zpow_add₀ (mutationBinomial_ne_zero h v d c), neg_add_cancel, zpow_zero, mul_one]

/-- The rational pullback is independent of the companion used to construct the chart. -/
theorem mutationPullback_eq_companion
    (h h' v : ℤ × ℤ) (d : rayDet h v = 1) (d' : rayDet h' v = 1) (c : Kˣ) :
    mutationPullback h v d c = mutationPullback h' v d' c := by
  apply AlgEquiv.coe_toAlgHom_injective
  apply IsLocalization.algHom_ext (nonZeroDivisors Laurent)
  apply LaurentRing.algHom_ext
  intro i
  let m := exponentPair (Finsupp.single i (1 : ℤ))
  have monomial : torusMonomial K m = algebraMap Laurent FunctionField (LaurentRing.X i) := by
    simp only [torusMonomial_eq_single, m, LinearEquiv.symm_apply_apply, LaurentRing.X_def]
  change mutationPullback h v d c (algebraMap Laurent FunctionField (LaurentRing.X i)) =
    mutationPullback h' v d' c (algebraMap Laurent FunctionField (LaurentRing.X i))
  rw [← monomial, mutationPullback_monomial, mutationPullback_monomial]

/-- The coefficient in the chosen direction is inverted by the pullback. -/
theorem mutationPullback_coefficient_self
    (h v : ℤ × ℤ) (d : rayDet h v = 1) (c : Kˣ) :
    mutationPullback h v d c (torusCoefficient (-v) c⁻¹) = (torusCoefficient v c)⁻¹ := by
  rw [torusCoefficient, map_mul, AlgEquiv.commutes, mutationPullback_monomial]
  have zero : rayDet (-v) v = 0 := by
    rw [← neg_one_zsmul v, rayDet_smul_left, rayDet_self, mul_zero]
  have inverse : torusMonomial K (-v) = (torusMonomial K v)⁻¹ := by
    simpa using (torusMonomial_zsmul (K := K) (-1) v)
  rw [zero, neg_zero, zpow_zero, mul_one, inverse, Units.val_inv_eq_inv_val, map_inv₀,
    torusCoefficient, mul_inv_rev]
  exact mul_comm _ _

/-- Transport of an unchosen coefficient agrees with the normalized exchange formula. -/
theorem mutationPullback_coefficient_shear
    (h v : ℤ × ℤ) (d : rayDet h v = 1) (c c' : Kˣ) (u : ℤ × ℤ) :
    mutationPullback h v d c (torusCoefficient (shearRay v u) (c' * c ^ (rayDet u v)⁺)) =
      torusCoefficient u c' * torusCoefficient v c ^ (rayDet u v)⁺ * mutationBinomial v c ^ (-rayDet u v) := by
  rw [torusCoefficient, map_mul, AlgEquiv.commutes, mutationPullback_monomial, det_through_shear,
    shearRay, torusMonomial_add, torusMonomial_zsmul, torusCoefficient, torusCoefficient, mul_zpow]
  simp [Units.val_mul, Units.val_zpow_eq_zpow_val, map_mul, map_zpow₀, mul_assoc, mul_left_comm, mul_comm]

variable {I : Type*} [DecidableEq I]

/-- Update the scalar parameters in the torus presentation of a seed mutation. -/
def mutateTorusParameters (charge : I → ℤ × ℤ) (c : I → Kˣ) (k : I) : I → Kˣ :=
  fun i => if i = k then (c k)⁻¹ else c i * c k ^ (rayDet (charge i) (charge k))⁺

/-- The scalar update preserves algebraic independence. For fixed exponents the
substitution on the Laurent parameter ring is an involution. -/
theorem mutateTorusParameters_algebraicIndependent
    (charge : I → ℤ × ℤ) (c : I → Kˣ) (k : I)
    (independent : AlgebraicIndependent ℤ (fun i => (c i : K))) :
    AlgebraicIndependent ℤ (fun i => (mutateTorusParameters charge c k i : K)) := by
  let exponent (i : I) := (rayDet (charge i) (charge k))⁺
  let variableUnit (i : I) : (LaurentRing ℤ I)ˣ := LaurentRing.unitX i
  let substitute (i : I) := if i = k then (variableUnit k)⁻¹ else variableUnit i * variableUnit k ^ exponent i
  let changeParameters := LaurentRing.aeval (R := ℤ) substitute
  let mapVariable := Units.map changeParameters.toMonoidHom
  have variableMap (i : I) : mapVariable (variableUnit i) = substitute i := by
    apply Units.ext
    change changeParameters (variableUnit i : LaurentRing ℤ I) = (substitute i : LaurentRing ℤ I)
    rw [show (variableUnit i : LaurentRing ℤ I) = LaurentRing.X i from LaurentRing.val_unitX i]
    exact LaurentRing.aeval_X _ _
  have involution : changeParameters.comp changeParameters = AlgHom.id ℤ (LaurentRing ℤ I) := by
    apply LaurentRing.algHom_ext
    intro i
    have twice : mapVariable (substitute i) = variableUnit i := by
      by_cases same : i = k
      · subst i
        rw [show substitute k = (variableUnit k)⁻¹ from by simp [substitute], map_inv, variableMap]
        simp [substitute]
      · rw [show substitute i = variableUnit i * variableUnit k ^ exponent i from ite_eq_right same,
          map_mul, map_zpow, variableMap, variableMap]
        simp [substitute, same, mul_assoc]
    change changeParameters (changeParameters (LaurentRing.X i)) = LaurentRing.X i
    rw [show changeParameters (LaurentRing.X i) = (substitute i : LaurentRing ℤ I) from LaurentRing.aeval_X _ _]
    exact (congrArg Units.val twice).trans (LaurentRing.val_unitX i)
  have hinj : Function.Injective changeParameters := by
    refine Function.LeftInverse.injective (g := changeParameters) ?_
    intro z
    exact DFunLike.congr_fun involution z
  let evaluate := LaurentRing.aeval (R := ℤ) c
  have atVariable (i : I) : Units.map evaluate.toMonoidHom (variableUnit i) = c i := by
    apply Units.ext
    change evaluate (variableUnit i : LaurentRing ℤ I) = (c i : K)
    rw [show (variableUnit i : LaurentRing ℤ I) = LaurentRing.X i from LaurentRing.val_unitX i]
    exact LaurentRing.aeval_X _ _
  have evaluateUpdated : LaurentRing.aeval (R := ℤ) (mutateTorusParameters charge c k) =
      evaluate.comp changeParameters := by
    apply LaurentRing.algHom_ext
    intro i
    change LaurentRing.aeval (R := ℤ) (mutateTorusParameters charge c k) (LaurentRing.X i) =
      evaluate (changeParameters (LaurentRing.X i))
    rw [LaurentRing.aeval_X,
      show changeParameters (LaurentRing.X i) = (substitute i : LaurentRing ℤ I) from LaurentRing.aeval_X _ _]
    change (mutateTorusParameters charge c k i : K) =
      (Units.map evaluate.toMonoidHom (substitute i) : K)
    have values : mutateTorusParameters charge c k i = Units.map evaluate.toMonoidHom (substitute i) := by
      by_cases same : i = k
      · simp only [mutateTorusParameters, substitute, same, ite_true, map_inv, atVariable]
      · simp only [mutateTorusParameters, substitute, exponent, same, ite_false, map_mul, map_zpow, atVariable]
    exact congrArg Units.val values
  apply (LaurentRing.aeval_injective_iff_algebraicIndependent _).mp
  rw [evaluateUpdated]
  exact ((LaurentRing.aeval_injective_iff_algebraicIndependent c).mpr independent).comp hinj

/-- Tau Ceti's substitution on all subtraction-free expressions agrees with the
Laurent function-field pullback in direction `k`. -/
theorem torusQsfZeroEvaluation_mutation
    (charge : I → ℤ × ℤ) (c : I → Kˣ) (k : I) (h : ℤ × ℤ) (d : rayDet h (charge k) = 1)
    (independent : AlgebraicIndependent ℤ (fun i => (c i : K))) :
    let seed : YSeed I (Qsf I) := ⟨Qsf.X, chargeExchangeMatrix charge⟩
    (torusQsfZeroEvaluation charge c independent).comp (QsfZero.eval (seed.mutation k).coefficient) =
      (mutationPullback h (charge k) d (c k)).toAlgHom.toRingHom.comp
        (torusQsfZeroEvaluation (mutateCharges charge k) (mutateTorusParameters charge c k)
          (mutateTorusParameters_algebraicIndependent charge c k independent)) := by
  dsimp only
  apply QsfZero.hom_ext
  intro i
  rw [RingHom.comp_apply, RingHom.comp_apply, QsfZero.eval_X, torusQsfZeroEvaluation_X]
  by_cases same : i = k
  · subst i
    rw [YSeed.mutation_coefficient_self]
    simp only [Units.val_inv_eq_inv_val, Qsf.val_X, map_inv₀,
      torusQsfZeroEvaluation_X, mutateCharges_apply, mutateTorusParameters]
    exact (mutationPullback_coefficient_self h (charge k) d (c k)).symm
  · rw [YSeed.mutation_coefficient_of_ne _ same]
    simp only [chargeExchangeMatrix_matrix, chargeMatrix_apply]
    simp only [Units.val_mul, Units.val_zpow_eq_zpow_val,
      Units.val_add_of_subsingleton_addUnits, Units.val_one, Qsf.val_X,
      map_mul, map_zpow₀, map_add, map_one, torusQsfZeroEvaluation_X,
      mutateCharges_apply, mutateTorusParameters, ite_eq_right same]
    rw [add_comm (torusCoefficient (charge k) (c k)) 1, ← mutationBinomial]
    exact (mutationPullback_coefficient_shear h (charge k) d (c k) (c i) (charge i)).symm

end ClusterFactorization.LaurentChart
