/-
Copyright (c) 2026 The ClusterFactorization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ClusterFactorization contributors
-/

module

public import ClusterFactorization.Algebra.Cluster.Factorization.Action.Mutation.Basic
public import ClusterFactorization.Algebra.MvPolynomial.Laurent.Factorization

/-! # The special Laurent prime of a mutation -/

public section

noncomputable section

namespace ClusterFactorization.LaurentChart

open TauCeti

variable {K : Type*} [Field K]

local notation "Laurent" => LaurentRing K (Option Unit)
local notation "FunctionField" => FractionRing Laurent

/-- The mutation binomial before passing to the fraction field. -/
def mutationLaurentBinomial (v : ℤ × ℤ) (c : Kˣ) : Laurent :=
  1 + algebraMap K Laurent (c : K) * AddMonoidAlgebra.single (exponentPair.symm v) 1

theorem algebraMap_mutationLaurentBinomial (v : ℤ × ℤ) (c : Kˣ) :
    algebraMap Laurent FunctionField (mutationLaurentBinomial v c) = mutationBinomial v c := by
  rw [mutationLaurentBinomial, mutationBinomial, torusCoefficient, torusMonomial_eq_single,
    map_add, map_one, map_mul, ← IsScalarTower.algebraMap_apply]

/-- In an oriented chart the mutation binomial is prime, since its tangent
coordinate vanishes at the nonzero center after multiplication by a unit. -/
theorem prime_mutationLaurentBinomial
    (h v : ℤ × ℤ) (d : rayDet h v = 1) (c : Kˣ) :
    Prime (mutationLaurentBinomial v c) := by
  apply (MulEquiv.prime_iff (rayLaurentChart K h v d)).mp
  rw [mutationLaurentBinomial, map_add, map_one, map_mul, rayLaurentChart_const, rayLaurentChart_tangent]
  let center := -(c : K)⁻¹
  have center_ne : center ≠ 0 := neg_ne_zero.mpr (inv_ne_zero c.ne_zero)
  have translated := prime_laurent_X_sub_const (some ()) center center_ne
  have associated :
      Associated (LaurentRing.X (some ()) - algebraMap K Laurent center)
        (1 + algebraMap K Laurent (c : K) * LaurentRing.X (some ())) := by
    refine ⟨Units.map (algebraMap K Laurent).toMonoidHom c, ?_⟩
    change (LaurentRing.X (some ()) - algebraMap K Laurent center) * algebraMap K Laurent (c : K) = _
    have inverse : algebraMap K Laurent ((c : K)⁻¹) * algebraMap K Laurent (c : K) = 1 := by
      rw [← map_mul, inv_mul_cancel₀ c.ne_zero, map_one]
    dsimp only [center]
    rw [map_neg, sub_neg_eq_add, add_mul, inverse, mul_comm (LaurentRing.X (some ())), add_comm]
  exact associated.prime_iff.mp translated

/-- Reversing the direction and inverting the parameter gives an associated
binomial, with unit factor given by the character of the original direction. -/
theorem mutationLaurentBinomial_associated (v : ℤ × ℤ) (c : Kˣ) :
    Associated (mutationLaurentBinomial (-v) c⁻¹) (mutationLaurentBinomial v c) := by
  let scalar := Units.map (algebraMap K Laurent).toMonoidHom c
  let character : Laurentˣ :=
    AddMonoidAlgebra.unitsSingle ((1 : Kˣ), Multiplicative.ofAdd (toAddUnits (exponentPair.symm v)))
  refine ⟨scalar * character, ?_⟩
  have unit_value : (↑(scalar * character) : Laurent) =
      algebraMap K Laurent (c : K) * AddMonoidAlgebra.single (exponentPair.symm v) 1 := by
    simp only [scalar, character, Units.val_mul, Units.coe_map,
      AddMonoidAlgebra.coe_unitsSingle, Units.val_one]
    rfl
  rw [unit_value, mutationLaurentBinomial, mutationLaurentBinomial, add_mul, one_mul,
    mul_mul_mul_comm, Units.val_inv_eq_inv_val, ← map_mul, inv_mul_cancel₀ c.ne_zero, map_one,
    map_neg, AddMonoidAlgebra.single_mul_single, neg_add_cancel, mul_one,
    ← AddMonoidAlgebra.one_def, one_mul, add_comm]

end ClusterFactorization.LaurentChart
