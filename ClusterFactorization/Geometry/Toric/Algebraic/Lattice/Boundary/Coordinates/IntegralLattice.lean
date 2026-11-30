/-
Copyright (c) 2026 The ClusterFactorization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ClusterFactorization contributors
-/

module

public import ClusterFactorization.Geometry.Toric.Algebraic.Lattice.Boundary.Coordinates.Basic
public import TauCeti.LinearAlgebra.IntegralLattice.Gram

/-! # The integral lattice represented by the minimal boundary coordinates -/

public section

namespace ClusterFactorization

open Matrix TauCeti

/-- The contracted Gram matrix interpreted as a standard-coordinate integral lattice. -/
noncomputable def CoordinateData.integralLattice (data : CoordinateData) :
    IntegralLattice (Fin 10 → ℚ) :=
  IntegralLattice.ofGramMatrix (Pi.basisFun ℚ _) data.contracted.gram
    (Matrix.isSymm_toBilin'_iff_isSymm.mp data.contracted.pairing_isSymm)

/-- The carrier basis indexed by the standard minimal integer coordinates. -/
noncomputable def CoordinateData.integralBasis (data : CoordinateData) :
    Module.Basis (Fin 10) ℤ data.integralLattice :=
  IntegralLattice.ofGramMatrix.basis (Pi.basisFun ℚ _) data.contracted.gram
    (Matrix.isSymm_toBilin'_iff_isSymm.mp data.contracted.pairing_isSymm)

@[simp] theorem CoordinateData.gramMatrix_integralBasis (data : CoordinateData) :
    data.integralLattice.gramMatrix data.integralBasis = data.contracted.gram :=
  IntegralLattice.gramMatrix_ofGramMatrix _ _ _

/-- Interpret the standard integer coordinates in the canonical carrier basis. -/
noncomputable def CoordinateData.integralCoordinatesEquiv (data : CoordinateData) :
    (Fin 10 → ℤ) ≃ₗ[ℤ] data.integralLattice :=
  data.integralBasis.equivFun.symm

theorem CoordinateData.integralCoordinatesEquiv_symm_apply (data : CoordinateData)
    (x : data.integralLattice) :
    data.integralCoordinatesEquiv.symm x = fun i => data.integralBasis.repr x i := by
  unfold integralCoordinatesEquiv
  rw [LinearEquiv.symm_symm, Module.Basis.equivFun_apply]

@[simp] theorem CoordinateData.integralCoordinatesEquiv_single (data : CoordinateData) (i : Fin 10) :
    data.integralCoordinatesEquiv (Pi.single i 1) = data.integralBasis i := by
  apply data.integralCoordinatesEquiv.symm.injective
  rw [LinearEquiv.symm_apply_apply, data.integralCoordinatesEquiv_symm_apply]
  funext j
  simpa only [Finsupp.single_apply, Pi.single_apply, eq_comm (a := i) (b := j)] using
    (DFunLike.congr_fun (data.integralBasis.repr_self i) j).symm

/-- The canonical carrier coordinates preserve the checked minimal pairing. -/
theorem CoordinateData.integralCoordinatesEquiv_pairing (data : CoordinateData) (x y : Fin 10 → ℤ) :
    data.integralLattice.integralForm (data.integralCoordinatesEquiv x)
      (data.integralCoordinatesEquiv y) = data.contracted.gram.toBilin' x y := by
  have forms : data.integralLattice.integralForm.comp data.integralCoordinatesEquiv.toLinearMap
      data.integralCoordinatesEquiv.toLinearMap = data.contracted.gram.toBilin' := by
    apply LinearMap.BilinForm.ext_basis (Pi.basisFun ℤ (Fin 10))
    intro i j
    simp only [Pi.basisFun_apply, LinearMap.BilinForm.comp_apply,
      LinearEquiv.coe_coe, integralCoordinatesEquiv_single, Matrix.toBilin'_single]
    rw [← IntegralLattice.gramMatrix_apply, data.gramMatrix_integralBasis]
  exact LinearMap.congr_fun (LinearMap.congr_fun forms x) y

end ClusterFactorization
