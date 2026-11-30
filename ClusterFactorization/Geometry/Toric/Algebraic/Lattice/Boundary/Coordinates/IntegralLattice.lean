/-
Copyright (c) 2026 The ClusterFactorization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ClusterFactorization contributors
-/

module

public import ClusterFactorization.Geometry.Toric.Algebraic.Lattice.Boundary.Coordinates.Contraction
public import TauCeti.LinearAlgebra.IntegralLattice.StandardCoordinates

/-! # The integral lattice represented by the minimal boundary coordinates -/

public section

namespace ClusterFactorization

open Matrix TauCeti

/-- The contracted Gram matrix interpreted as a standard-coordinate integral lattice. -/
noncomputable def Boundary.Coordinates.integralLattice {p : PresentationShape} {d : ℕ} (data : Boundary.Coordinates p d) :
    IntegralLattice (Fin d → ℚ) :=
  IntegralLattice.ofGramMatrix (Pi.basisFun ℚ _) data.gram
    (Matrix.isSymm_toBilin'_iff_isSymm.mp data.pairing_isSymm)

/-- The carrier basis indexed by the standard minimal integer coordinates. -/
noncomputable def Boundary.Coordinates.integralBasis {p : PresentationShape} {d : ℕ} (data : Boundary.Coordinates p d) :
    Module.Basis (Fin d) ℤ data.integralLattice :=
  IntegralLattice.ofGramMatrix.basis (Pi.basisFun ℚ _) data.gram
    (Matrix.isSymm_toBilin'_iff_isSymm.mp data.pairing_isSymm)

@[simp] theorem Boundary.Coordinates.gramMatrix_integralBasis {p : PresentationShape} {d : ℕ} (data : Boundary.Coordinates p d) :
    data.integralLattice.gramMatrix data.integralBasis = data.gram :=
  IntegralLattice.gramMatrix_ofGramMatrix _ _ _

/-- Interpret the standard integer coordinates in the canonical carrier basis. -/
noncomputable def Boundary.Coordinates.integralCoordinatesEquiv {p : PresentationShape} {d : ℕ} (data : Boundary.Coordinates p d) :
    (Fin d → ℤ) ≃ₗ[ℤ] data.integralLattice :=
  IntegralLattice.ofGramMatrixBasisFunEquiv data.gram
    (Matrix.isSymm_toBilin'_iff_isSymm.mp data.pairing_isSymm)

theorem Boundary.Coordinates.integralCoordinatesEquiv_symm_apply {p : PresentationShape} {d : ℕ} (data : Boundary.Coordinates p d)
    (x : data.integralLattice) :
    data.integralCoordinatesEquiv.symm x = fun i => data.integralBasis.repr x i := by
  have eq : data.integralCoordinatesEquiv = data.integralBasis.equivFun.symm := by
    apply LinearEquiv.ext
    intro a
    apply Subtype.ext
    unfold integralCoordinatesEquiv integralBasis integralLattice
    rw [IntegralLattice.coe_ofGramMatrixBasisFunEquiv_apply]
    funext i
    simp [Module.Basis.equivFun_symm_apply, Pi.single_apply]
  rw [eq, LinearEquiv.symm_symm, Module.Basis.equivFun_apply]

@[simp] theorem Boundary.Coordinates.integralCoordinatesEquiv_single {p : PresentationShape} {d : ℕ} (data : Boundary.Coordinates p d) (i : Fin d) :
    data.integralCoordinatesEquiv (Pi.single i 1) = data.integralBasis i := by
  apply data.integralCoordinatesEquiv.symm.injective
  rw [LinearEquiv.symm_apply_apply, data.integralCoordinatesEquiv_symm_apply]
  funext j
  simpa only [Finsupp.single_apply, Pi.single_apply, eq_comm (a := i) (b := j)] using
    (DFunLike.congr_fun (data.integralBasis.repr_self i) j).symm

/-- The canonical carrier coordinates preserve the checked minimal pairing. -/
theorem Boundary.Coordinates.integralCoordinatesEquiv_pairing {p : PresentationShape} {d : ℕ} (data : Boundary.Coordinates p d) (x y : Fin d → ℤ) :
    data.integralLattice.integralForm (data.integralCoordinatesEquiv x)
      (data.integralCoordinatesEquiv y) = data.gram.toBilin' x y := by
  apply Int.cast_injective (α := ℚ)
  rw [IntegralLattice.integralForm_cast]
  unfold integralCoordinatesEquiv integralLattice
  rw [IntegralLattice.coe_ofGramMatrixBasisFunEquiv_apply,
    IntegralLattice.coe_ofGramMatrixBasisFunEquiv_apply]
  change (IntegralLattice.ofGramMatrix _ data.gram _).form (fun i => (x i : ℚ)) (fun i => (y i : ℚ)) = _
  rw [IntegralLattice.form_ofGramMatrix_basisFun_intCast, ← dotProduct_mulVec, ← Matrix.toBilin'_apply']

end ClusterFactorization
