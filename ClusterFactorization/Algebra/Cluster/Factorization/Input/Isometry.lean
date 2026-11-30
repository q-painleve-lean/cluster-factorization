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
noncomputable def ValidInput.integralIsometry (input : ValidInput) :
    IntegralLattice.Isometry input.target.integralLattice input.source.integralLattice := by
  let e := input.target.integralCoordinatesEquiv.symm.trans
    (input.pullbackEquiv.trans input.source.integralCoordinatesEquiv)
  apply IntegralLattice.Isometry.ofCarrierEquiv e
  intro x y
  change input.source.integralLattice.integralForm
    (input.source.integralCoordinatesEquiv (input.pullbackEquiv (input.target.integralCoordinatesEquiv.symm x)))
    (input.source.integralCoordinatesEquiv (input.pullbackEquiv (input.target.integralCoordinatesEquiv.symm y))) = _
  rw [CoordinateData.integralCoordinatesEquiv_pairing, input.preserves_pairing,
    ← CoordinateData.integralCoordinatesEquiv_pairing, LinearEquiv.apply_symm_apply,
    LinearEquiv.apply_symm_apply]

/-- Tau Ceti's matrix of the pullback in the two minimal bases is the validated input matrix. -/
theorem ValidInput.integralIsometry_toMatrix (input : ValidInput) :
    LinearMap.toMatrix input.target.integralBasis input.source.integralBasis
      input.integralIsometry.carrierEquiv.toLinearMap = input.pullback := by
  ext i j
  rw [LinearMap.toMatrix_apply]
  unfold integralIsometry
  rw [IntegralLattice.Isometry.carrierEquiv_ofCarrierEquiv]
  simp only [LinearEquiv.coe_coe, LinearEquiv.trans_apply]
  rw [← congrFun (input.source.integralCoordinatesEquiv_symm_apply _) i]
  change (input.source.integralCoordinatesEquiv.symm (input.source.integralCoordinatesEquiv
    (input.pullbackEquiv (input.target.integralCoordinatesEquiv.symm (input.target.integralBasis j))))) i = _
  rw [LinearEquiv.symm_apply_apply, ← input.target.integralCoordinatesEquiv_single,
    LinearEquiv.symm_apply_apply, ← LinearEquiv.coe_coe, input.pullback_eq, Matrix.toLin'_apply]
  rw [Matrix.mulVec_single, MulOpposite.op_one, one_smul, Matrix.col_apply]

/-- With equal endpoint presentations, the validated matrix is the matrix of the
corresponding Tau Ceti self-isometry. -/
theorem ValidInput.exists_toIsometryMatrices_eq (input : ValidInput) (same : input.target = input.source) :
    ∃ e : IntegralLattice.Isometry input.source.integralLattice input.source.integralLattice,
      (e.toIsometryMatrices input.source.integralBasis : Matrix (Fin 10) (Fin 10) ℤ) = input.pullback := by
  rcases input with ⟨source, target, size, marking, matrix, equiv, hL, hG, hB⟩
  dsimp only at same
  subst target
  let input : ValidInput := ⟨source, source, size, marking, matrix, equiv, hL, hG, hB⟩
  refine ⟨input.integralIsometry, ?_⟩
  rw [IntegralLattice.Isometry.coe_toIsometryMatrices_apply]
  exact input.integralIsometry_toMatrix

end ClusterFactorization
