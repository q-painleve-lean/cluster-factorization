/-
Copyright (c) 2026 The ClusterFactorization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ClusterFactorization contributors
-/

module

public import ClusterFactorization.Geometry.Toric.Algebraic.Lattice.Boundary.Coordinates.Identities

import ClusterFactorization.Geometry.Toric.Algebraic.Lattice.Boundary.Coordinates.Independence

/-! # Finite validation of a compactified presentation -/

public section

namespace ClusterFactorization.Boundary

/-- The algebraic and finite data required of a compactified seed.
The coordinates are computed from the specified contraction history. -/
structure ValidatedPresentation where
  /-- The decorated fan and contraction history after validating the finite input. -/
  shape : PresentationShape
  /-- The rank of the retained lattice produced by the contraction. -/
  rank : ℕ
  /-- The computed coordinates of the retained lattice. -/
  contracted : Coordinates shape rank
  contraction_eq : coordinates shape = .ok ⟨rank, contracted⟩
  chargesRankTwo : shape.HasRankTwoCharges

/-- The boundary class is the sum of the ordered retained components. -/
def ValidatedPresentation.boundarySum (p : ValidatedPresentation) : Fin p.rank → ℤ :=
  ∑ j, p.contracted.boundaryAt j

theorem ValidatedPresentation.boundarySum_def (p : ValidatedPresentation) :
    p.boundarySum = ∑ j, p.contracted.boundaryAt j := by
  unfold ValidatedPresentation.boundarySum
  rfl

theorem ValidatedPresentation.embedding_boundarySum (p : ValidatedPresentation) :
    p.contracted.embedding p.boundarySum = p.shape.weightedBoundary := by
  rw [p.boundarySum_def]
  exact (coordinates_identities p.contraction_eq).embedding_delta

theorem ValidatedPresentation.boundarySum_ne_zero (p : ValidatedPresentation) : p.boundarySum ≠ 0 := by
  intro zero
  have relation := Fintype.linearIndependent_iff.mp
    (Coordinates.boundaryAt_linearIndependent p.contraction_eq p.chargesRankTwo) (fun _ => 1)
    (by simpa only [one_smul, p.boundarySum_def] using zero)
  exact one_ne_zero (relation ⟨0, p.shape.history.base_pos⟩)

theorem ValidatedPresentation.projection_canonicalClass (p : ValidatedPresentation) :
    p.contracted.projection p.shape.canonicalClass = -p.boundarySum := by
  rw [p.boundarySum_def]
  exact coordinates_projection_canonical p.contraction_eq

/-- The canonical class decomposes into the negative boundary sum and the contracted classes. -/
theorem ValidatedPresentation.orthogonalCoordinates_canonicalClass (p : ValidatedPresentation) :
    p.contracted.orthogonalCoordinates p.shape.canonicalClass = (-p.boundarySum, fun _ => 1) :=
  p.contracted.orthogonalCoordinates_canonicalClass p.contraction_eq

theorem ValidatedPresentation.rank_eq (p : ValidatedPresentation) :
    p.rank = p.shape.n + p.shape.labels.size - 2 :=
  coordinates_rank_eq p.contraction_eq

theorem ValidatedPresentation.boundary_square_add_rank (p : ValidatedPresentation) :
    p.contracted.gram.toBilin' p.boundarySum p.boundarySum + p.rank = 10 :=
  coordinates_boundary_square_add_rank p.contraction_eq

/-- Errors of finite presentation validation. -/
inductive PresentationError
  | shape (error : RawPresentation.ShapeError)
  | chargeRank
  | contraction (error : CoordinateError)
  deriving DecidableEq, Repr

/-- Check the charge rank and contraction history of a presentation whose fan is certified. -/
def _root_.ClusterFactorization.PresentationShape.validate (shape : PresentationShape) :
    Except PresentationError {p : ValidatedPresentation // p.shape = shape} := do
  if charges : shape.HasRankTwoCharges then
    match checked : coordinates shape with
    | .error err => throw (.contraction err)
    | .ok ⟨rank, contracted⟩ => return ⟨⟨shape, rank, contracted, checked, charges⟩, rfl⟩
  else
    throw .chargeRank

/-- Check a complete fan, two independent charges and the specified contraction history. -/
def _root_.ClusterFactorization.RawPresentation.validate (raw : RawPresentation) :
    Except PresentationError ValidatedPresentation := do
  let shape ← raw.validateShape.mapError .shape
  return (← shape.validate).val

/-- Reindex basis coordinates along equality of validated presentations. -/
theorem ValidatedPresentation.rankPiCongr_apply {p q : ValidatedPresentation} (h : p = q) (x : Fin p.rank → ℤ) :
    (LinearEquiv.piCongrLeft' ℤ (fun _ => ℤ) (finCongr (congrArg ValidatedPresentation.rank h))) x =
      (h ▸ x : Fin q.rank → ℤ) := by
  cases h
  rfl

/-- Casting rank coordinates to an equal presentation and back preserves the vector. -/
theorem ValidatedPresentation.rank_cast_cast_symm {p q : ValidatedPresentation} (h : p = q)
    (x : Fin q.rank → ℤ) : (h ▸ (h.symm ▸ x : Fin p.rank → ℤ) : Fin q.rank → ℤ) = x := by
  cases h
  rfl

/-- Inverse reindexing followed by transport preserves the rank coordinates. -/
theorem ValidatedPresentation.rank_cast_piCongr_symm {p q : ValidatedPresentation} (h : p = q)
    (x : Fin q.rank → ℤ) :
    (h ▸ (LinearEquiv.piCongrLeft' ℤ (fun _ => ℤ) (finCongr (congrArg ValidatedPresentation.rank h).symm)) x :
      Fin q.rank → ℤ) = x := by
  have move := ValidatedPresentation.rankPiCongr_apply h.symm x
  exact (congrArg (fun z : Fin p.rank → ℤ => (h ▸ z : Fin q.rank → ℤ)) move).trans
    (ValidatedPresentation.rank_cast_cast_symm h x)

/-- Validating the shape recovers its computed basis. -/
theorem ValidatedPresentation.shape_validate (p : ValidatedPresentation) :
    p.shape.validate = .ok ⟨p, rfl⟩ := by
  cases p with
  | mk shape rank contracted checked charges =>
    unfold PresentationShape.validate
    rw [dite_eq_left charges]
    split
    · rename_i error found
      rw [checked] at found
      cases found
    · rename_i d state found
      have same := Except.ok.inj (found.symm.trans checked)
      cases same
      rfl

/-- The general validator recovers the exact serialized presentation and the computed basis. -/
theorem ValidatedPresentation.validate_toRaw (p : ValidatedPresentation) :
    p.shape.toRaw.validate = .ok p := by
  unfold RawPresentation.validate
  simp only [p.shape.validateShape_toRaw, Except.mapError, bind, Except.bind,
    p.shape_validate, pure, Except.pure]

/-- The marked shape determines its validated lattice coordinates. -/
@[ext] theorem ValidatedPresentation.ext {p q : ValidatedPresentation} (same : p.shape = q.shape) : p = q := by
  have validation := congrArg (fun s : PresentationShape => s.toRaw.validate) same
  exact Except.ok.inj (p.validate_toRaw.symm.trans (validation.trans q.validate_toRaw))

/-- Successful validation retains the exact fan, labels, history and boundary origin. -/
theorem _root_.ClusterFactorization.RawPresentation.validate_serializes {raw : RawPresentation}
    {p : ValidatedPresentation} (checked : raw.validate = .ok p) : p.shape.toRaw = raw := by
  unfold RawPresentation.validate at checked
  cases found : raw.validateShape with
  | error err => simp [found, Except.mapError, bind, Except.bind] at checked
  | ok shape =>
    cases validation : shape.validate with
    | error err => simp [found, validation, Except.mapError, bind, Except.bind] at checked
    | ok target =>
      simp only [found, validation, Except.mapError, bind, Except.bind, pure, Except.pure] at checked
      cases checked
      rw [target.property]
      exact RawPresentation.validateShape_serializes found

end ClusterFactorization.Boundary
