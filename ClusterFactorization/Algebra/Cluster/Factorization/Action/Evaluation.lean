/-
Copyright (c) 2026 The ClusterFactorization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ClusterFactorization contributors
-/

module

public import ClusterFactorization.Geometry.Toric.Algebraic.Lattice.Valuation
public import TauCeti.Algebra.Cluster.CoefficientSemifield.Universal

/-! # Evaluation of cluster coefficients in the Laurent function field -/

public section

noncomputable section

namespace ClusterFactorization.LaurentChart

open TauCeti

variable {K I : Type*} [Field K]

local notation "Laurent" => LaurentRing K (Option Unit)
local notation "FunctionField" => FractionRing Laurent

/-- Evaluate a torus coefficient at its character monomial and scalar parameter. -/
@[expose] def torusCoefficient (u : ℤ × ℤ) (c : Kˣ) : FunctionField :=
  algebraMap K FunctionField (c : K) * torusMonomial K u

variable (charge : I → ℤ × ℤ) (coefficient : I → Kˣ)

private def integralTorusCoefficient (i : I) : Laurent :=
  AddMonoidAlgebra.single (exponentPair.symm (charge i)) (coefficient i : K)

private theorem torusCoefficient_eq_algebraMap (i : I) :
    torusCoefficient (charge i) (coefficient i) =
      algebraMap Laurent FunctionField (integralTorusCoefficient charge coefficient i) := by
  rw [torusCoefficient, torusMonomial_eq_single, IsScalarTower.algebraMap_apply K Laurent FunctionField,
    ← map_mul]
  change algebraMap Laurent FunctionField (AddMonoidAlgebra.single 0 (coefficient i : K) *
    AddMonoidAlgebra.single (exponentPair.symm (charge i)) 1) = _
  rw [AddMonoidAlgebra.single_mul_single, zero_add, mul_one]
  rfl

/-- Independent scalar parameters remain independent after multiplying them by
their character monomials. Evaluating the Laurent variables at one recovers the scalar family. -/
theorem torusCoefficient_algebraicIndependent
    (independent : AlgebraicIndependent ℤ (fun i => (coefficient i : K))) :
    AlgebraicIndependent ℤ (fun i => torusCoefficient (charge i) (coefficient i)) := by
  rw [algebraicIndependent_iff_injective_aeval] at independent ⊢
  let f := MvPolynomial.aeval (R := ℤ) (integralTorusCoefficient charge coefficient)
  let specialize := (LaurentRing.aeval (R := K) (fun _ : Option Unit => (1 : Kˣ))).restrictScalars ℤ
  have recovers : specialize.comp f = MvPolynomial.aeval (R := ℤ) (fun i => (coefficient i : K)) := by
    apply MvPolynomial.algHom_ext
    intro i
    simp [f, specialize, integralTorusCoefficient, LaurentRing.aeval_single]
  have hf : Function.Injective f := by
    intro p q eq
    apply independent
    rw [← recovers, AlgHom.comp_apply, AlgHom.comp_apply, eq]
  let incl := IsScalarTower.toAlgHom ℤ Laurent FunctionField
  have factors : MvPolynomial.aeval (R := ℤ) (fun i => torusCoefficient (charge i) (coefficient i)) =
      incl.comp f := by
    apply MvPolynomial.algHom_ext
    intro i
    rw [MvPolynomial.aeval_X, AlgHom.comp_apply]
    change torusCoefficient (charge i) (coefficient i) = algebraMap Laurent FunctionField (f (.X i))
    rw [show f (.X i) = integralTorusCoefficient charge coefficient i from MvPolynomial.aeval_X _ _]
    exact torusCoefficient_eq_algebraMap charge coefficient i
  rw [factors]
  exact (IsFractionRing.injective Laurent FunctionField).comp hf

variable (independent : AlgebraicIndependent ℤ (fun i => (coefficient i : K)))

/-- Interpret rational functions of independent (X)-coordinates in the Laurent function field. -/
def torusEvaluation : FractionRing (MvPolynomial I ℤ) →ₐ[ℤ] FunctionField :=
  IsFractionRing.liftAlgHom
    (algebraicIndependent_iff_injective_aeval.mp (torusCoefficient_algebraicIndependent charge coefficient independent))

/-- Subtraction-free coefficient expressions are evaluated via Tau Ceti's fraction comparison. -/
def torusQsfZeroEvaluation : QsfZero I →+* FunctionField :=
  (torusEvaluation charge coefficient independent).toRingHom.comp (QsfZero.toFractionRing I)

theorem torusQsfZeroEvaluation_injective :
    Function.Injective (torusQsfZeroEvaluation charge coefficient independent) :=
  (torusEvaluation charge coefficient independent).injective.comp QsfZero.toFractionRing_injective

@[simp]
theorem torusQsfZeroEvaluation_X (i : I) :
    torusQsfZeroEvaluation charge coefficient independent (QsfZero.X i) =
      torusCoefficient (charge i) (coefficient i) := by
  rw [torusQsfZeroEvaluation, RingHom.comp_apply, QsfZero.toFractionRing_X]
  change torusEvaluation charge coefficient independent (algebraMap (MvPolynomial I ℤ) _ (.X i)) = _
  rw [torusEvaluation, IsFractionRing.coe_liftAlgHom, IsFractionRing.lift_algebraMap]
  exact MvPolynomial.aeval_X _ _

end ClusterFactorization.LaurentChart
