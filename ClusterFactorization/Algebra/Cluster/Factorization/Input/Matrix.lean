/-
Copyright (c) 2026 The ClusterFactorization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ClusterFactorization contributors
-/

module

public import ClusterFactorization.LinearAlgebra.FreeModule.Int.Coordinates
public import Mathlib.LinearAlgebra.Matrix.BilinearForm

/-! # Finite matrix certification of boundary pullbacks -/

public section

namespace ClusterFactorization

open Matrix

/-- Serialize a square integer matrix in row order. -/
def matrixRows {d : ℕ} (A : Matrix (Fin d) (Fin d) ℤ) : Array (Array ℤ) :=
  Array.ofFn fun i : Fin d => Array.ofFn fun j : Fin d => A i j

/-- Read a square integer matrix, checking each supplied row length. -/
def readMatrix {d : ℕ} (rows : Array (Array ℤ)) :
    Option (Matrix (Fin d) (Fin d) ℤ) :=
  if hrows : rows.size = d then
    let row := fun i : Fin d => rows[i.val]'(hrows.symm ▸ i.isLt)
    if hcols : ∀ i, (row i).size = d then
      some fun i j => (row i)[j.val]'((hcols i).symm ▸ j.isLt)
    else
      none
  else
    none

/-- A successful read preserves every supplied row and entry. -/
theorem readMatrix_serializes {d : ℕ} {rows : Array (Array ℤ)} {A : Matrix (Fin d) (Fin d) ℤ}
    (checked : readMatrix rows = some A) : matrixRows A = rows := by
  unfold readMatrix at checked
  split at checked
  · rename_i hrows
    dsimp only at checked
    split at checked
    · rename_i hcols
      cases checked
      apply Array.ext (Array.size_ofFn.trans hrows.symm)
      intro i hi hr
      let row : Fin d := ⟨i, hrows ▸ hr⟩
      have count : rows[i].size = d := hcols row
      simp only [Array.getElem_ofFn]
      apply Array.ext (by rw [Array.size_ofFn, count])
      intro j hj hw
      simp only [Array.getElem_ofFn]
    · cases checked
  · cases checked

/-- Reading a serialized square matrix recovers its entries. -/
@[simp] theorem readMatrix_rows {d : ℕ} (A : Matrix (Fin d) (Fin d) ℤ) :
    readMatrix (matrixRows A) = some A := by
  unfold readMatrix matrixRows
  rw [dite_eq_left Array.size_ofFn]
  dsimp only
  split
  · apply congrArg some
    ext i j
    simp only [Array.getElem_ofFn]
  · rename_i absent
    exact (absent (fun _ => by simp only [Array.getElem_ofFn, Array.size_ofFn])).elim

/-- A matrix carries the target bilinear form and ordered boundary family to the source. -/
structure BoundaryPullback {d n : ℕ}
    (sourceGram targetGram : Matrix (Fin d) (Fin d) ℤ)
    (sourceBoundary targetBoundary : Fin n → Fin d → ℤ)
    (A : Matrix (Fin d) (Fin d) ℤ) where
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
theorem BoundaryPullback.ofLinearEquiv_matrix {d n : ℕ}
    {sourceGram targetGram : Matrix (Fin d) (Fin d) ℤ}
    {sourceBoundary targetBoundary : Fin n → Fin d → ℤ}
    {L : (Fin d → ℤ) ≃ₗ[ℤ] (Fin d → ℤ)} {isometry boundary} :
    (ofLinearEquiv sourceGram targetGram sourceBoundary targetBoundary L isometry boundary).1 =
      L.toLinearMap.toMatrix' := by
  exact LinearMap.cachedMatrix_eq _

theorem BoundaryPullback.ofLinearEquiv_equiv {d n : ℕ}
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
  change sourceGram.toBilin' (pullback.equiv.toLinearMap x) (pullback.equiv.toLinearMap y) = _
  rw [pullback.equiv_eq]
  change (sourceGram.toBilin'.comp A.toLin' A.toLin') x y = _
  rw [Matrix.toBilin'_comp, pullback.gram_eq]

theorem BoundaryPullback.equiv_boundary {d n : ℕ}
    {sourceGram targetGram : Matrix (Fin d) (Fin d) ℤ}
    {sourceBoundary targetBoundary : Fin n → Fin d → ℤ} {A : Matrix (Fin d) (Fin d) ℤ}
    (pullback : BoundaryPullback sourceGram targetGram sourceBoundary targetBoundary A) (j : Fin n) :
    pullback.equiv (targetBoundary j) = sourceBoundary j := by
  change pullback.equiv.toLinearMap (targetBoundary j) = _
  rw [pullback.equiv_eq, Matrix.toLin'_apply, pullback.boundary_eq]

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
