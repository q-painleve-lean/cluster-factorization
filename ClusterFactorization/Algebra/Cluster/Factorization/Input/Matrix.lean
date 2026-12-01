/-
Copyright (c) 2026 The ClusterFactorization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ClusterFactorization contributors
-/

module

public import ClusterFactorization.LinearAlgebra.FreeModule.Int.Coordinates
public import Mathlib.LinearAlgebra.Matrix.BilinearForm

import Mathlib.LinearAlgebra.Determinant

/-! # Finite matrix certification of boundary pullbacks -/

public section

namespace ClusterFactorization

open Matrix

/-- A matrix carries the target bilinear form and ordered boundary family to the source. -/
structure BoundaryPullback {d n : ℕ}
    (sourceGram targetGram : Matrix (Fin d) (Fin d) ℤ)
    (sourceBoundary targetBoundary : Fin n → Fin d → ℤ)
    (A : Matrix (Fin d) (Fin d) ℤ) where
  /-- The integer linear equivalence underlying the checked boundary pullback. -/
  equiv : (Fin d → ℤ) ≃ₗ[ℤ] (Fin d → ℤ)
  equiv_eq : equiv.toLinearMap = A.toLin'
  gram_eq : Aᵀ * sourceGram * A = targetGram
  boundary_eq : ∀ j, A *ᵥ targetBoundary j = sourceBoundary j

instance {d n : ℕ} {sourceGram targetGram : Matrix (Fin d) (Fin d) ℤ}
    {sourceBoundary targetBoundary : Fin n → Fin d → ℤ} {A : Matrix (Fin d) (Fin d) ℤ} :
    Subsingleton (BoundaryPullback sourceGram targetGram sourceBoundary targetBoundary A) where
  allEq a b := by
    cases a with
    | mk E hE _ _ =>
      cases b with
      | mk F hF _ _ =>
        have same : E = F := LinearEquiv.toLinearMap_injective (hE.trans hF.symm)
        subst F
        rfl

/-- Tabulate an integral boundary isometry using the standard coordinates. -/
def BoundaryPullback.ofLinearEquiv {d n : ℕ}
    (sourceGram targetGram : Matrix (Fin d) (Fin d) ℤ)
    (sourceBoundary targetBoundary : Fin n → Fin d → ℤ)
    (L : (Fin d → ℤ) ≃ₗ[ℤ] (Fin d → ℤ))
    (isometry : ∀ x y, sourceGram.toBilin' (L x) (L y) = targetGram.toBilin' x y)
    (boundary : ∀ j, L (targetBoundary j) = sourceBoundary j) :
    Σ A, BoundaryPullback sourceGram targetGram sourceBoundary targetBoundary A := by
  let columns := Thunk.mk fun _ => LinearMap.cachedMatrix L.toLinearMap
  let A := Matrix.of fun i j => columns.get.toMatrix i j
  let inverse := LinearMap.cache L.symm.toLinearMap
  have hA : A = L.toLinearMap.toMatrix' := LinearMap.cachedMatrix_eq _
  have hL : L.toLinearMap = A.toLin' := by
    rw [hA, Matrix.toLin'_toMatrix']
  have hInverse : inverse = L.symm.toLinearMap := LinearMap.cache_eq _
  let E : (Fin d → ℤ) ≃ₗ[ℤ] (Fin d → ℤ) := LinearEquiv.ofLinearMap A.toLin' inverse
    (by rw [← hL, hInverse]; exact L.comp_symm)
    (by rw [← hL, hInverse]; exact L.symm_comp)
  have gram : Aᵀ * sourceGram * A = targetGram := by
    apply Matrix.toBilin'.injective
    rw [← Matrix.toBilin'_comp, ← hL]
    exact LinearMap.ext fun x => LinearMap.ext fun y => isometry x y
  exact ⟨A, E, rfl, gram, fun j => by
    rw [← Matrix.toLin'_apply, ← hL]
    exact boundary j⟩

/-- Tabulation returns the standard matrix of the supplied equivalence. -/
@[simp] theorem BoundaryPullback.ofLinearEquiv_matrix {d n : ℕ}
    {sourceGram targetGram : Matrix (Fin d) (Fin d) ℤ}
    {sourceBoundary targetBoundary : Fin n → Fin d → ℤ}
    {L : (Fin d → ℤ) ≃ₗ[ℤ] (Fin d → ℤ)} {isometry boundary} :
    (ofLinearEquiv sourceGram targetGram sourceBoundary targetBoundary L isometry boundary).1 =
      L.toLinearMap.toMatrix' := by
  exact LinearMap.cachedMatrix_eq _

@[simp] theorem BoundaryPullback.ofLinearEquiv_equiv {d n : ℕ}
    {sourceGram targetGram : Matrix (Fin d) (Fin d) ℤ}
    {sourceBoundary targetBoundary : Fin n → Fin d → ℤ}
    {L : (Fin d → ℤ) ≃ₗ[ℤ] (Fin d → ℤ)} {isometry boundary} :
    (ofLinearEquiv sourceGram targetGram sourceBoundary targetBoundary L isometry boundary).2.equiv = L := by
  apply LinearEquiv.toLinearMap_injective
  rw [(ofLinearEquiv sourceGram targetGram sourceBoundary targetBoundary L isometry boundary).2.equiv_eq,
    ofLinearEquiv_matrix, Matrix.toLin'_toMatrix']

theorem BoundaryPullback.preserves_pairing {d n : ℕ}
    {sourceGram targetGram : Matrix (Fin d) (Fin d) ℤ}
    {sourceBoundary targetBoundary : Fin n → Fin d → ℤ} {A : Matrix (Fin d) (Fin d) ℤ}
    (pullback : BoundaryPullback sourceGram targetGram sourceBoundary targetBoundary A) (x y : Fin d → ℤ) :
    sourceGram.toBilin' (pullback.equiv x) (pullback.equiv y) = targetGram.toBilin' x y := by
  have applyMatrix (z : Fin d → ℤ) : pullback.equiv z = A.toLin' z :=
    DFunLike.congr_fun pullback.equiv_eq z
  rw [applyMatrix, applyMatrix, ← LinearMap.BilinForm.comp_apply]
  rw [Matrix.toBilin'_comp, pullback.gram_eq]

theorem BoundaryPullback.equiv_boundary {d n : ℕ}
    {sourceGram targetGram : Matrix (Fin d) (Fin d) ℤ}
    {sourceBoundary targetBoundary : Fin n → Fin d → ℤ} {A : Matrix (Fin d) (Fin d) ℤ}
    (pullback : BoundaryPullback sourceGram targetGram sourceBoundary targetBoundary A) (j : Fin n) :
    pullback.equiv (targetBoundary j) = sourceBoundary j := by
  calc
    _ = A.toLin' (targetBoundary j) := DFunLike.congr_fun pullback.equiv_eq _
    _ = _ := by rw [Matrix.toLin'_apply, pullback.boundary_eq]

/-- The matrix of a certified integral pullback is unimodular in every rank. -/
theorem BoundaryPullback.isUnit_det {d n : ℕ}
    {sourceGram targetGram : Matrix (Fin d) (Fin d) ℤ}
    {sourceBoundary targetBoundary : Fin n → Fin d → ℤ} {A : Matrix (Fin d) (Fin d) ℤ}
    (pullback : BoundaryPullback sourceGram targetGram sourceBoundary targetBoundary A) :
    IsUnit A.det := by
  let standard := Pi.basisFun ℤ (Fin d)
  have unit := pullback.equiv.isUnit_det standard standard
  -- The matrix in the two standard bases is the standard-coordinate matrix.
  change IsUnit pullback.equiv.toLinearMap.toMatrix'.det at unit
  rwa [pullback.equiv_eq, LinearMap.toMatrix'_toLin'] at unit

/-- The identity pullback on the given lattice and ordered boundary. -/
@[expose] def BoundaryPullback.refl {d n : ℕ} (gram : Matrix (Fin d) (Fin d) ℤ)
    (boundary : Fin n → Fin d → ℤ) : BoundaryPullback gram gram boundary boundary 1 :=
  ⟨LinearEquiv.refl ℤ _, by simp, by simp, fun j => Matrix.one_mulVec (boundary j)⟩

/-- Failures of the finite pullback checks in validation order. -/
inductive BoundaryPullback.Error
  | nonunimodular
  | nonisometric
  | boundaryMismatch
  deriving DecidableEq, Repr

/-- Check the inverse, the two forms and the prescribed boundary images by integer arithmetic. -/
def BoundaryPullback.validate {d n : ℕ}
    (sourceGram targetGram : Matrix (Fin d) (Fin d) ℤ)
    (sourceBoundary targetBoundary : Fin n → Fin d → ℤ)
    (A : Matrix (Fin d) (Fin d) ℤ) :
    Except Error (BoundaryPullback sourceGram targetGram sourceBoundary targetBoundary A) := do
  let some ⟨e, he⟩ := Lattice.unimodularCoordinates d A | throw .nonunimodular
  if hgram : Aᵀ * sourceGram * A = targetGram then
    if hboundary : ∀ j, A *ᵥ targetBoundary j = sourceBoundary j then
      return ⟨e, he, hgram, hboundary⟩
    else
      throw .boundaryMismatch
  else
    throw .nonisometric

/-- An already certified matrix passes the same finite checks. -/
theorem BoundaryPullback.validate_eq_ok {d n : ℕ}
    {G H A : Matrix (Fin d) (Fin d) ℤ} {source target : Fin n → Fin d → ℤ}
    (p : BoundaryPullback G H source target A) :
    validate G H source target A = .ok p := by
  obtain ⟨e, he⟩ := Lattice.unimodularCoordinates_complete A (by
    rw [← p.equiv_eq]
    exact p.equiv.surjective)
  simp only [validate, he, dite_eq_left p.gram_eq, dite_eq_left p.boundary_eq]
  have same : e.val = p.equiv := LinearEquiv.toLinearMap_injective (e.property.trans p.equiv_eq.symm)
  cases p
  cases e
  cases same
  rfl

end ClusterFactorization
