/-
Copyright (c) 2026 The ClusterFactorization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ClusterFactorization contributors
-/

module

public import ClusterFactorization.Algebra.Cluster.Factorization.Input.Basic
public import ClusterFactorization.Geometry.Toric.Algebraic.Lattice.Boundary.Coordinates.IntegralLattice
public import TauCeti.LinearAlgebra.IntegralLattice.Isometry.Matrix

/-! # Comparison of checked pullbacks with Tau Ceti integral isometries -/

public section

namespace ClusterFactorization

open Matrix TauCeti

/-- A validated pullback determines an integral lattice isometry from target to source. -/
noncomputable def RankTenInput.integralIsometry (input : RankTenInput) :
    IntegralLattice.Isometry input.target.contracted.integralLattice input.source.contracted.integralLattice := by
  let e := input.target.contracted.integralCoordinatesEquiv.symm.trans
    (input.pullbackEquiv.trans input.source.contracted.integralCoordinatesEquiv)
  apply IntegralLattice.Isometry.ofCarrierEquiv e
  intro x y
  change input.source.contracted.integralLattice.integralForm
    (input.source.contracted.integralCoordinatesEquiv (input.pullbackEquiv (input.target.contracted.integralCoordinatesEquiv.symm x)))
    (input.source.contracted.integralCoordinatesEquiv (input.pullbackEquiv (input.target.contracted.integralCoordinatesEquiv.symm y))) = _
  rw [Boundary.Coordinates.integralCoordinatesEquiv_pairing, input.preserves_pairing,
    ← Boundary.Coordinates.integralCoordinatesEquiv_pairing, LinearEquiv.apply_symm_apply,
    LinearEquiv.apply_symm_apply]

/-- Tau Ceti's matrix of the pullback in the two minimal bases is the validated input matrix. -/
theorem RankTenInput.integralIsometry_toMatrix (input : RankTenInput) :
    LinearMap.toMatrix input.target.contracted.integralBasis input.source.contracted.integralBasis
      input.integralIsometry.carrierEquiv.toLinearMap = input.pullback := by
  ext i j
  rw [LinearMap.toMatrix_apply]
  unfold integralIsometry
  rw [IntegralLattice.Isometry.carrierEquiv_ofCarrierEquiv]
  simp only [LinearEquiv.coe_coe, LinearEquiv.trans_apply]
  rw [← congrFun (input.source.contracted.integralCoordinatesEquiv_symm_apply _) i]
  change (input.source.contracted.integralCoordinatesEquiv.symm (input.source.contracted.integralCoordinatesEquiv
    (input.pullbackEquiv (input.target.contracted.integralCoordinatesEquiv.symm (input.target.contracted.integralBasis j))))) i = _
  rw [LinearEquiv.symm_apply_apply, ← input.target.contracted.integralCoordinatesEquiv_single,
    LinearEquiv.symm_apply_apply, ← LinearEquiv.coe_coe, input.pullbackEquiv_toLinearMap, Matrix.toLin'_apply]
  rw [Matrix.mulVec_single, MulOpposite.op_one, one_smul, Matrix.col_apply]

/-- With equal endpoint presentations, the validated matrix is the matrix of the
corresponding Tau Ceti self-isometry. -/
theorem RankTenInput.exists_toIsometryMatrices_eq (input : RankTenInput) (same : input.target = input.source) :
    ∃ e : IntegralLattice.Isometry input.source.contracted.integralLattice input.source.contracted.integralLattice,
      (e.toIsometryMatrices input.source.contracted.integralBasis : Matrix (Fin 10) (Fin 10) ℤ) = input.pullback := by
  rcases input with ⟨source, target, size, marking, matrix, cert⟩
  dsimp only at same
  subst target
  let input : RankTenInput := ⟨source, source, size, marking, matrix, cert⟩
  refine ⟨input.integralIsometry, ?_⟩
  rw [IntegralLattice.Isometry.coe_toIsometryMatrices_apply]
  exact input.integralIsometry_toMatrix

end ClusterFactorization
