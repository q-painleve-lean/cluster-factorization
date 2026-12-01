/-
Copyright (c) 2026 The ClusterFactorization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ClusterFactorization contributors
-/

module

public import ClusterFactorization.Algebra.Cluster.Factorization.Input.Structure
public import ClusterFactorization.Geometry.Toric.Algebraic.Lattice.Boundary.Coordinates.IntegralLattice
public import TauCeti.LinearAlgebra.IntegralLattice.Isometry.Matrix

/-! # Comparison of checked pullbacks with Tau Ceti integral isometries -/

public section

namespace ClusterFactorization

open Matrix TauCeti

/-- A validated pullback determines an integral lattice isometry from target to source. -/
noncomputable def StructuralInput.integralIsometry (input : StructuralInput) :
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

/-- In the two minimal bases, the validated matrix uses the target numbering for its columns. -/
theorem StructuralInput.integralIsometry_toMatrix (input : StructuralInput) :
    LinearMap.toMatrix input.target.contracted.integralBasis input.source.contracted.integralBasis
      input.integralIsometry.carrierEquiv.toLinearMap = input.matrix.submatrix id (finCongr input.sameRank) := by
  ext i j
  rw [LinearMap.toMatrix_apply]
  unfold integralIsometry
  rw [IntegralLattice.Isometry.carrierEquiv_ofCarrierEquiv]
  simp only [LinearEquiv.coe_coe, LinearEquiv.trans_apply]
  rw [← congrFun (input.source.contracted.integralCoordinatesEquiv_symm_apply _) i]
  change (input.source.contracted.integralCoordinatesEquiv.symm (input.source.contracted.integralCoordinatesEquiv
    (input.pullbackEquiv (input.target.contracted.integralCoordinatesEquiv.symm (input.target.contracted.integralBasis j))))) i = _
  rw [LinearEquiv.symm_apply_apply, ← input.target.contracted.integralCoordinatesEquiv_single,
    LinearEquiv.symm_apply_apply]
  let e := finCongr input.sameRank
  let reindex : (Fin input.target.rank → ℤ) ≃ₗ[ℤ] (Fin input.source.rank → ℤ) :=
    LinearEquiv.piCongrLeft' ℤ (fun _ => ℤ) e
  have basisVector : reindex (Pi.single j (1 : ℤ)) = Pi.single (e j) 1 := by
    funext k
    change (Pi.single j 1 : Fin input.target.rank → ℤ) (e.symm k) =
      (Pi.single (e j) 1 : Fin input.source.rank → ℤ) k
    simp [Pi.single_apply, Equiv.symm_apply_eq]
  -- The certificate stores columns in the source numbering after reindexing.
  change (input.pullback.equiv.toLinearMap (reindex (Pi.single j 1))) i = _
  rw [basisVector, input.pullback.equiv_eq, Matrix.toLin'_apply, Matrix.mulVec_single_one, Matrix.col_apply]
  rfl

/-- With equal endpoint presentations, the validated matrix is the matrix of the
corresponding Tau Ceti self-isometry. -/
theorem StructuralInput.exists_toIsometryMatrices_eq (input : StructuralInput) (same : input.target = input.source) :
    ∃ e : IntegralLattice.Isometry input.source.contracted.integralLattice input.source.contracted.integralLattice,
      (e.toIsometryMatrices input.source.contracted.integralBasis :
        Matrix (Fin input.source.rank) (Fin input.source.rank) ℤ) = input.matrix := by
  rcases input with ⟨source, target, rank, size, marking, matrix, cert⟩
  dsimp only at same
  subst target
  let input : StructuralInput := ⟨source, source, rank, size, marking, matrix, cert⟩
  refine ⟨input.integralIsometry, ?_⟩
  rw [IntegralLattice.Isometry.coe_toIsometryMatrices_apply]
  exact input.integralIsometry_toMatrix.trans (Matrix.submatrix_id_id input.matrix)

end ClusterFactorization
