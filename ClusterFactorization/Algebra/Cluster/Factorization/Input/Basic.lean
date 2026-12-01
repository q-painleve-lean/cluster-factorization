/-
Copyright (c) 2026 The ClusterFactorization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ClusterFactorization contributors
-/

module

public import ClusterFactorization.Algebra.Cluster.Factorization.Input.Structure
public import ClusterFactorization.Geometry.Toric.Algebraic.Lattice.Boundary.Coordinates.Null.Validation
public import ClusterFactorization.Geometry.Toric.Algebraic.Lattice.Charge.Null

import ClusterFactorization.Geometry.Toric.Algebraic.Lattice.Boundary.Coordinates.Restriction
import Mathlib.Tactic.Abel

/-!
# The specified minimal-lattice pullback

The columns of the submitted matrix are the images of the target basis
vectors in the source basis.
-/

public section

open Matrix

namespace ClusterFactorization

/-- Changing an error type does not change a successful result. -/
theorem except_of_mapError_ok {E F A : Type*} {value : Except E A} {f : E → F} {result : A}
    (mapped : value.mapError f = .ok result) : value = .ok result := by
  cases value with
  | error => cases mapped
  | ok v =>
    exact congrArg Except.ok (Except.ok.inj mapped)

/-- A verified integral isometry with its specified action on the directed boundary. -/
structure RankTenInput where
  source : RankTenBoundaryCoordinates
  target : RankTenBoundaryCoordinates
  boundary_size : target.shape.n = source.shape.n
  marking : BoundaryMarking source.shape.n
  pullback : Matrix (Fin 10) (Fin 10) ℤ
  certificate : BoundaryPullback source.contracted.gram target.contracted.gram
    (fun j => source.contracted.boundaryAt (marking.vertices (finCongr boundary_size j)))
    target.contracted.boundaryAt pullback

/-- Regard the specialized isometry as the same structural certificate. -/
@[expose] def RankTenInput.toStructuralInput (input : RankTenInput) : StructuralInput :=
  ⟨input.source.toValidatedPresentation, input.target.toValidatedPresentation, rfl, input.boundary_size,
    input.marking, input.pullback, input.certificate⟩

/-- The certified pullback on the specialized coordinates. -/
abbrev RankTenInput.pullbackEquiv (input : RankTenInput) : (Fin 10 → ℤ) ≃ₗ[ℤ] (Fin 10 → ℤ) :=
  input.certificate.equiv

theorem RankTenInput.pullbackEquiv_toLinearMap (input : RankTenInput) :
    input.pullbackEquiv.toLinearMap = input.pullback.toLin' :=
  input.certificate.equiv_eq

/-- The marking retains the directed minimal boundary numbering. -/
@[expose] def RankTenInput.HasIdentityMarking (action : RankTenInput) : Prop :=
  action.marking = ⟨.preserving, ⟨0, action.source.shape.history.base_pos⟩⟩

/-- The exact endpoints, directed boundary marking and integer matrix determine a checked step. -/
@[ext] theorem RankTenInput.ext {a b : RankTenInput}
    (source : a.source = b.source) (target : a.target = b.target)
    (marking : HEq a.marking b.marking) (pullback : a.pullback = b.pullback) : a = b := by
  cases a with
  | mk s t n m A cert =>
    cases b with
    | mk s' t' n' m' A' cert' =>
      dsimp only at source target marking pullback
      subst s' t' A'
      cases marking
      exact congrArg (RankTenInput.mk s t n m A) (Subsingleton.elim cert cert')

/-- Tabulate a certified minimal-lattice equivalence in the standard coordinates. -/
def RankTenInput.ofLinearEquiv (source target : RankTenBoundaryCoordinates) (hn : target.shape.n = source.shape.n)
    (marking : BoundaryMarking source.shape.n) (L : (Fin 10 → ℤ) ≃ₗ[ℤ] (Fin 10 → ℤ))
    (isometry : ∀ x y, source.contracted.gram.toBilin' (L x) (L y) = target.contracted.gram.toBilin' x y)
    (boundary : ∀ j, L (target.boundary j) = source.boundary (marking.vertices (finCongr hn j))) : RankTenInput := by
  let checked := BoundaryPullback.ofLinearEquiv source.contracted.gram target.contracted.gram
    (fun j => source.contracted.boundaryAt (marking.vertices (finCongr hn j))) target.contracted.boundaryAt
    L isometry (fun j => (congrArg L (target.boundaryAt_eq j)).trans
      ((boundary j).trans (source.boundaryAt_eq _).symm))
  exact ⟨source, target, hn, marking, checked.1, checked.2⟩

theorem RankTenInput.ofLinearEquiv_source {source target : RankTenBoundaryCoordinates}
    {hn : target.shape.n = source.shape.n} {marking : BoundaryMarking source.shape.n}
    {L : (Fin 10 → ℤ) ≃ₗ[ℤ] (Fin 10 → ℤ)} {isometry boundary} :
    (RankTenInput.ofLinearEquiv source target hn marking L isometry boundary).source = source := by
  unfold ofLinearEquiv
  rfl

theorem RankTenInput.ofLinearEquiv_target {source target : RankTenBoundaryCoordinates}
    {hn : target.shape.n = source.shape.n} {marking : BoundaryMarking source.shape.n}
    {L : (Fin 10 → ℤ) ≃ₗ[ℤ] (Fin 10 → ℤ)} {isometry boundary} :
    (RankTenInput.ofLinearEquiv source target hn marking L isometry boundary).target = target := by
  unfold ofLinearEquiv
  rfl

theorem RankTenInput.ofLinearEquiv_marking {source target : RankTenBoundaryCoordinates}
    {hn : target.shape.n = source.shape.n} {marking : BoundaryMarking source.shape.n}
    {L : (Fin 10 → ℤ) ≃ₗ[ℤ] (Fin 10 → ℤ)} {isometry boundary} :
    HEq (RankTenInput.ofLinearEquiv source target hn marking L isometry boundary).marking marking := by
  unfold ofLinearEquiv
  rfl

theorem RankTenInput.ofLinearEquiv_pullbackEquiv {source target : RankTenBoundaryCoordinates}
    {hn : target.shape.n = source.shape.n} {marking : BoundaryMarking source.shape.n}
    {L : (Fin 10 → ℤ) ≃ₗ[ℤ] (Fin 10 → ℤ)} {isometry boundary} :
    (RankTenInput.ofLinearEquiv source target hn marking L isometry boundary).pullbackEquiv = L := by
  exact BoundaryPullback.ofLinearEquiv_equiv

/-- A checked boundary-preserving move together with its lift to the auxiliary lattices. -/
structure RankTenInput.AuxiliaryStep {p q : PresentationShape}
    (auxiliary : q.LatticeCoordinates ≃ₗ[ℤ] p.LatticeCoordinates)
    (source : { c : RankTenBoundaryCoordinates // c.shape = p }) where
  input : RankTenInput
  source_eq : input.source = source.val
  target_shape : input.target.shape = q
  marking_eq : input.HasIdentityMarking
  embedding_apply : ∀ x,
    auxiliary ((target_shape ▸ input.target.contracted : Boundary.Coordinates q 10).embedding x) =
      (source.property ▸ source.val.contracted : Boundary.Coordinates p 10).embedding (input.pullbackEquiv x)

private def RankTenInput.AuxiliaryStep.ofCoordinates {p q : PresentationShape}
    (auxiliary : q.LatticeCoordinates ≃ₗ[ℤ] p.LatticeCoordinates)
    (isometry : ∀ x y, (p.fan.gram p.labels.size).toBilin' (auxiliary x) (auxiliary y) =
      (q.fan.gram q.labels.size).toBilin' x y)
    (hnShape : q.n = p.n)
    (source : { c : RankTenBoundaryCoordinates // c.shape = p })
    (target : { c : RankTenBoundaryCoordinates // c.shape = q })
    (related : let s : Boundary.Coordinates p 10 := source.property ▸ source.val.contracted
      let t : Boundary.Coordinates q 10 := target.property ▸ target.val.contracted
      t.boundaryClasses.map (Prod.map id auxiliary) = s.boundaryClasses ∧
        t.exceptional.map (Prod.map id auxiliary) = s.exceptional) : RankTenInput.AuxiliaryStep auxiliary source := by
  obtain ⟨source, sourceShape⟩ := source
  obtain ⟨target, targetShape⟩ := target
  subst p q
  let marking : BoundaryMarking source.shape.n := ⟨.preserving, ⟨0, source.shape.history.base_pos⟩⟩
  have exceptions : target.contracted.exceptional.map (Prod.map id auxiliary) = source.contracted.exceptional :=
    related.2
  have boundary (j : Fin target.shape.n) :
      auxiliary (target.contracted.embedding (target.contracted.boundaryAt j)) =
        source.contracted.embedding (source.contracted.boundaryAt (marking.vertices (finCongr hnShape j))) := by
    simpa only [marking, BoundaryMarking.vertices_preserving_zero, id_eq] using
      Boundary.coordinates_boundaryClasses_matching source.contraction_eq target.contraction_eq auxiliary id hnShape
        (by simpa only [Prod.map_id, List.map_id] using related.1) j
  let checked := StructuralInput.ofAuxiliary source.toValidatedPresentation target.toValidatedPresentation
    hnShape marking auxiliary isometry exceptions boundary
  let step : RankTenInput := ⟨source, target, hnShape, marking, checked.matrix, checked.pullback⟩
  refine ⟨step, rfl, rfl, rfl, fun x => ?_⟩
  exact (StructuralInput.ofAuxiliary_embedding
    (source := source.toValidatedPresentation) (target := target.toValidatedPresentation)
    (size := hnShape) (marking := marking) (L := auxiliary)
    (isometry := isometry) (exceptions := exceptions) (boundary := boundary) x).symm

/-- Restrict a marked auxiliary isometry to the independently computed minimal lattices. -/
def RankTenInput.ofMarkedAuxiliary {p q : PresentationShape}
    (auxiliary : q.LatticeCoordinates ≃ₗ[ℤ] p.LatticeCoordinates)
    (isometry : ∀ x y, (p.fan.gram p.labels.size).toBilin' (auxiliary x) (auxiliary y) =
      (q.fan.gram q.labels.size).toBilin' x y)
    (dimension : q.fan.rays.size - 2 + q.labels.size = p.fan.rays.size - 2 + p.labels.size)
    (size : q.n = p.n) (history : q.history.reverseInsertions = p.history.reverseInsertions)
    (vertices : q.cycle.vertices = p.cycle.vertices)
    (marked : ∀ i : Fin p.cycle.vertices.length,
      auxiliary (q.boundaryClass (q.rayOfVertex (finCongr (congrArg List.length vertices).symm i))) =
        p.boundaryClass (p.rayOfVertex i))
    (source : { c : RankTenBoundaryCoordinates // c.shape = p }) : RankTenInput.AuxiliaryStep auxiliary source := by
  have transported := p.rankTenCoordinatesWithShape_transport auxiliary isometry dimension size
    history vertices marked source
  exact match certificate : q.rankTenCoordinatesWithShape with
  | .error _ => False.elim (by
      obtain ⟨_, success, _⟩ := transported
      rw [certificate] at success
      cases success)
  | .ok target => RankTenInput.AuxiliaryStep.ofCoordinates auxiliary isometry size source target (by
      obtain ⟨out, success, relation⟩ := transported
      rw [certificate] at success
      exact (Except.ok.inj success).symm ▸ relation)

/-- The identity move on a checked presentation. -/
def RankTenInput.refl (data : RankTenBoundaryCoordinates) : RankTenInput := by
  let marking : BoundaryMarking data.shape.n :=
    ⟨.preserving, ⟨0, data.shape.history.base_pos⟩⟩
  refine ⟨data, data, rfl, marking, 1, ?_⟩
  simpa only [marking, BoundaryMarking.vertices_preserving_zero, finCongr_refl, Equiv.refl_apply] using
    BoundaryPullback.refl data.contracted.gram data.contracted.boundaryAt

@[simp] theorem RankTenInput.refl_source (data : RankTenBoundaryCoordinates) :
    (RankTenInput.refl data).source = data := by
  rfl

@[simp] theorem RankTenInput.refl_target (data : RankTenBoundaryCoordinates) :
    (RankTenInput.refl data).target = data := by
  rfl

@[simp] theorem RankTenInput.refl_hasIdentityMarking (data : RankTenBoundaryCoordinates) :
    (RankTenInput.refl data).HasIdentityMarking := by
  unfold HasIdentityMarking refl
  rfl

/-- Failed validation of an input presentation, matrix, or boundary identification. -/
inductive RankTenInputError
  | source (error : RankTenCoordinateError)
  | target (error : RankTenCoordinateError)
  | nonunimodular
  | nonisometric
  | boundaryMismatch
  | auxiliaryDoesNotRestrict
  deriving DecidableEq, Repr

private def pullbackError : BoundaryPullback.Error → RankTenInputError
  | .nonunimodular => .nonunimodular
  | .nonisometric => .nonisometric
  | .boundaryMismatch => .boundaryMismatch

/-- Verify a supplied pullback between two coordinate certificates. -/
def RankTenInput.validatePullback (source target : RankTenBoundaryCoordinates) (hn : target.shape.n = source.shape.n)
    (marking : BoundaryMarking source.shape.n) (pullback : Matrix (Fin 10) (Fin 10) ℤ) :
    Except RankTenInputError RankTenInput := do
  let checked ← (BoundaryPullback.validate source.contracted.gram target.contracted.gram
    (fun j => source.contracted.boundaryAt (marking.vertices (finCongr hn j)))
    target.contracted.boundaryAt pullback).mapError pullbackError
  return ⟨source, target, hn, marking, pullback, checked⟩

/-- Successful validation retains the submitted endpoints, signed marking and matrix. -/
theorem RankTenInput.validatePullback_fields {source target : RankTenBoundaryCoordinates}
    {hn : target.shape.n = source.shape.n} {marking : BoundaryMarking source.shape.n}
    {pullback : Matrix (Fin 10) (Fin 10) ℤ} {result : RankTenInput}
    (checked : validatePullback source target hn marking pullback = .ok result) :
    result.source = source ∧ result.target = target ∧ HEq result.marking marking ∧ result.pullback = pullback := by
  cases verified : BoundaryPullback.validate source.contracted.gram target.contracted.gram
    (fun j => source.contracted.boundaryAt (marking.vertices (finCongr hn j)))
    target.contracted.boundaryAt pullback with
  | error error => simp [validatePullback, verified, Except.mapError, bind, Except.bind] at checked
  | ok proof =>
    simp only [validatePullback, verified, Except.mapError, bind, Except.bind] at checked
    cases checked
    exact ⟨rfl, rfl, HEq.rfl, rfl⟩

/-- The finite matrix checks recover an already certified pullback. -/
theorem RankTenInput.validatePullback_eq_ok (input : RankTenInput) :
    validatePullback input.source input.target input.boundary_size input.marking input.pullback = .ok input := by
  unfold validatePullback
  rw [BoundaryPullback.validate_eq_ok input.certificate]
  cases input
  rfl

/-- Restrict an auxiliary pullback to the two marked minimal lattices and check the result. -/
def RankTenInput.restrictAuxiliary (source target : RankTenBoundaryCoordinates)
    (hn : target.shape.n = source.shape.n) (marking : BoundaryMarking source.shape.n)
    (pullback : target.shape.LatticeCoordinates →ₗ[ℤ] source.shape.LatticeCoordinates) :
    Except RankTenInputError RankTenInput := do
  let some matrix := source.contracted.restrictionMatrix target.contracted pullback
    | throw .auxiliaryDoesNotRestrict
  validatePullback source target hn marking matrix

/-- Restriction retains the supplied marking and agrees with the auxiliary map on the embedded lattice. -/
theorem RankTenInput.restrictAuxiliary_spec {source target : RankTenBoundaryCoordinates}
    {hn : target.shape.n = source.shape.n} {marking : BoundaryMarking source.shape.n}
    {lift : target.shape.LatticeCoordinates →ₗ[ℤ] source.shape.LatticeCoordinates} {result : RankTenInput}
    (checked : restrictAuxiliary source target hn marking lift = .ok result) :
    result.source = source ∧ result.target = target ∧ HEq result.marking marking ∧
      ∀ x, lift (target.contracted.embedding x) = source.contracted.embedding (result.pullbackEquiv x) := by
  unfold restrictAuxiliary at checked
  cases entries : source.contracted.restrictionMatrix target.contracted lift with
  | none => simp [entries] at checked
  | some A =>
    simp only [entries] at checked
    obtain ⟨hs, ht, hm, eq⟩ := validatePullback_fields checked
    refine ⟨hs, ht, hm, fun x => ?_⟩
    change _ = source.contracted.embedding (result.pullbackEquiv.toLinearMap x)
    rw [result.pullbackEquiv_toLinearMap, eq]
    exact (source.contracted.restrictionMatrix_eq_some target.contracted lift A).mp entries x

/-- Restricting a lift of a certified pullback recovers the same checked input. -/
theorem RankTenInput.restrictAuxiliary_eq_ok (input : RankTenInput)
    (lift : input.target.shape.LatticeCoordinates →ₗ[ℤ] input.source.shape.LatticeCoordinates)
    (action : ∀ x, lift (input.target.contracted.embedding x) =
      input.source.contracted.embedding (input.pullbackEquiv x)) :
    restrictAuxiliary input.source input.target input.boundary_size input.marking lift = .ok input := by
  have entries := (input.source.contracted.restrictionMatrix_eq_some input.target.contracted lift input.pullback).mpr (by
    intro x
    rw [action, ← input.pullbackEquiv_toLinearMap]
    rfl)
  unfold restrictAuxiliary
  rw [entries]
  exact input.validatePullback_eq_ok

/-- Compute the minimal action of a marked move from its auxiliary pullback. -/
def RankTenInput.validateMarkedStep (p q : PresentationShape) (hn : q.n = p.n)
    (marking : BoundaryMarking p.n)
    (pullback : q.LatticeCoordinates →ₗ[ℤ] p.LatticeCoordinates) : Except RankTenInputError RankTenInput := do
  let ⟨source, hs⟩ ← p.rankTenCoordinatesWithShape.mapError .source
  let ⟨target, ht⟩ ← q.rankTenCoordinatesWithShape.mapError .target
  have h : target.shape.n = source.shape.n := by rw [hs, ht, hn]
  let actual := marking.transport (congrArg PresentationShape.n hs).symm
  let typed : target.shape.LatticeCoordinates →ₗ[ℤ] source.shape.LatticeCoordinates :=
    hs.symm ▸ ht.symm ▸ pullback
  restrictAuxiliary source target h actual typed

/-- A successful marked-step check realizes a specified auxiliary action on the embedded lattice. -/
structure RankTenInput.MarkedStepSpec (p q : PresentationShape) (marking : BoundaryMarking p.n)
    (lift : q.LatticeCoordinates →ₗ[ℤ] p.LatticeCoordinates) (result : RankTenInput) : Prop where
  source_shape : result.source.shape = p
  target_shape : result.target.shape = q
  marking_eq : HEq result.marking marking
  action : ∀ x, lift ((target_shape ▸ result.target.contracted : Boundary.Coordinates q 10).embedding x) =
    (source_shape ▸ result.source.contracted : Boundary.Coordinates p 10).embedding (result.pullbackEquiv x)

/-- The marked step checker certifies the supplied presentations, marking and auxiliary action. -/
theorem RankTenInput.validateMarkedStep_spec {p q : PresentationShape} {hn : q.n = p.n}
    {marking : BoundaryMarking p.n} {lift : q.LatticeCoordinates →ₗ[ℤ] p.LatticeCoordinates}
    {result : RankTenInput} (checked : validateMarkedStep p q hn marking lift = .ok result) :
    MarkedStepSpec p q marking lift result := by
  have ok_eq_pure {α : Type} (a : α) : (Except.ok a : Except RankTenInputError α) = pure a := rfl
  unfold validateMarkedStep at checked
  cases hs : p.rankTenCoordinatesWithShape with
  | error =>
    simp only [hs, Except.mapError] at checked
    cases checked
  | ok source =>
    cases ht : q.rankTenCoordinatesWithShape with
    | error =>
      simp only [hs, ht, Except.mapError, ok_eq_pure, pure_bind] at checked
      cases checked
    | ok target =>
      simp only [hs, ht, Except.mapError, ok_eq_pure, pure_bind] at checked
      let actual := marking.transport (congrArg PresentationShape.n source.property).symm
      have checked' : restrictAuxiliary source.val target.val
          ((congrArg PresentationShape.n target.property).trans (hn.trans (congrArg PresentationShape.n source.property).symm))
          actual (source.property.symm ▸ target.property.symm ▸ lift) = .ok result := checked
      obtain ⟨hsource, htarget, hmarking, hlift⟩ := restrictAuxiliary_spec checked'
      refine ⟨(congrArg RankTenBoundaryCoordinates.shape hsource).trans source.property,
        (congrArg RankTenBoundaryCoordinates.shape htarget).trans target.property,
        hmarking.trans (marking.transport_heq _).symm, ?_⟩
      have transport (u v : PresentationShape) (hu : source.val.shape = u) (hv : target.val.shape = v)
          (L : v.LatticeCoordinates →ₗ[ℤ] u.LatticeCoordinates) (x y : Fin 10 → ℤ)
          (hL : (hu.symm ▸ hv.symm ▸ L : target.val.shape.LatticeCoordinates →ₗ[ℤ]
            source.val.shape.LatticeCoordinates) (target.val.contracted.embedding x) =
              source.val.contracted.embedding y) :
          L ((hv ▸ target.val.contracted : Boundary.Coordinates v 10).embedding x) =
            (hu ▸ source.val.contracted : Boundary.Coordinates u 10).embedding y := by
        subst u v
        exact hL
      intro x
      rw [RankTenBoundaryCoordinates.contracted_cast_of_eq hsource source.property,
        RankTenBoundaryCoordinates.contracted_cast_of_eq htarget target.property]
      exact transport p q source.property target.property lift x (result.pullbackEquiv x) (hlift x)

/-- Certify a move whose minimal boundary retains its directed numbering. -/
def RankTenInput.validatePreservingStep (p q : PresentationShape) (hn : q.n = p.n)
    (pullback : q.LatticeCoordinates →ₗ[ℤ] p.LatticeCoordinates) : Except RankTenInputError RankTenInput :=
  validateMarkedStep p q hn ⟨.preserving, ⟨0, p.history.base_pos⟩⟩ pullback

theorem RankTenInput.validateMarkedStep_eq_ok (input : RankTenInput) {p q : PresentationShape}
    (hp : input.source.shape = p) (hq : input.target.shape = q) (hn : q.n = p.n)
    {marking : BoundaryMarking p.n} (same : HEq input.marking marking)
    (lift : q.LatticeCoordinates →ₗ[ℤ] p.LatticeCoordinates)
    (action : ∀ x, lift ((hq ▸ input.target.contracted : Boundary.Coordinates q 10).embedding x) =
      (hp ▸ input.source.contracted : Boundary.Coordinates p 10).embedding (input.pullbackEquiv x)) :
    validateMarkedStep p q hn marking lift = .ok input := by
  subst p q
  unfold validateMarkedStep
  rw [input.source.rankTenCoordinatesWithShape_eq, input.target.rankTenCoordinatesWithShape_eq]
  have ok_eq_pure {α : Type} (a : α) : (Except.ok a : Except RankTenInputError α) = pure a := rfl
  simp only [Except.mapError, ok_eq_pure, pure_bind]
  change restrictAuxiliary input.source input.target input.boundary_size
    marking lift = .ok input
  rw [← eq_of_heq same]
  exact input.restrictAuxiliary_eq_ok lift action

/-- A checked source and a marked auxiliary reindexing suffice for the marked-step checker. -/
theorem RankTenInput.validateMarkedStep_of_reindexing {q : PresentationShape}
    (source : RankTenBoundaryCoordinates) (hn : q.n = source.shape.n) (marking : BoundaryMarking source.shape.n)
    (L : q.LatticeCoordinates ≃ₗ[ℤ] source.shape.LatticeCoordinates)
    (isometry : ∀ x y, (source.shape.fan.gram source.shape.labels.size).toBilin' (L x) (L y) =
      (q.fan.gram q.labels.size).toBilin' x y)
    (rank : q.fan.rays.size - 2 + q.labels.size = source.shape.fan.rays.size - 2 + source.shape.labels.size)
    (rename : Equiv.Perm ℕ)
    (minimal : ∀ j : Fin source.shape.n, rename j.val = (marking.vertices.symm j).val)
    (history : List.Forall₂ (fun a b => rename a.insertedId = b.insertedId ∧
      ∀ i, a.expectedIntersection i = b.expectedIntersection (rename i))
      source.shape.history.reverseInsertions q.history.reverseInsertions)
    (marked : (source.shape.markedBoundaryClasses.map (Prod.map rename L.symm)).Perm q.markedBoundaryClasses) :
    ∃ result, validateMarkedStep source.shape q hn marking L.toLinearMap = .ok result ∧ result.source = source := by
  let index := (finCongr hn).trans marking.vertices
  have cycle (i j : Fin q.n) : Boundary.cyclePairing source.shape.n (index i) (index j) =
      Boundary.cyclePairing q.n i j := by
    change Boundary.cyclePairing source.shape.n (marking.vertices (finCongr hn i))
      (marking.vertices (finCongr hn j)) = _
    rw [marking.cyclePairing, Boundary.cyclePairing_cast]
  obtain ⟨⟨target, shape⟩, _, exceptional, boundary⟩ := q.rankTenCoordinatesWithShape_transport_reindexed
    source L isometry rank rename index (fun j => minimal j) cycle history marked
  let t : Boundary.Coordinates q 10 := shape ▸ target.contracted
  have contracted : t.exceptional.map (Prod.map rename.symm L) = source.contracted.exceptional := by
    rw [← exceptional, List.map_map]
    nth_rewrite 2 [← List.map_id source.contracted.exceptional]
    apply List.map_congr_left
    intro x _
    exact Prod.ext (rename.symm_apply_apply _) (L.apply_symm_apply _)
  let restriction := source.contracted.restrictEquivalence t L isometry rename.symm contracted
  have pairing (x y : Fin 10 → ℤ) :
      source.contracted.gram.toBilin' (restriction.val x) (restriction.val y) =
        target.contracted.gram.toBilin' x y := by
    rw [← target.contracted.gram_castShape shape]
    exact source.contracted.restrictEquivalence_pairing t L isometry rename.symm contracted x y
  have size : target.shape.n = source.shape.n := (congrArg PresentationShape.n shape).trans hn
  have onBoundary (j : Fin target.shape.n) :
      restriction.val (target.boundary j) = source.boundary (marking.vertices (finCongr size j)) := by
    apply Function.LeftInverse.injective source.contracted.project_embed
    rw [restriction.property]
    exact boundary (finCongr (congrArg PresentationShape.n shape) j)
  let step := RankTenInput.ofLinearEquiv source target size marking restriction.val pairing onBoundary
  refine ⟨step, step.validateMarkedStep_eq_ok rfl shape hn HEq.rfl _ ?_, rfl⟩
  intro x
  rw [RankTenInput.ofLinearEquiv_pullbackEquiv]
  exact (restriction.property x).symm

/-- A certified step retaining the boundary numbering is accepted by the preserving-step checker. -/
theorem RankTenInput.validatePreservingStep_eq_ok (input : RankTenInput) {p q : PresentationShape}
    (hp : input.source.shape = p) (hq : input.target.shape = q) (hn : q.n = p.n)
    (marking : input.HasIdentityMarking) (lift : q.LatticeCoordinates →ₗ[ℤ] p.LatticeCoordinates)
    (action : ∀ x, lift ((hq ▸ input.target.contracted : Boundary.Coordinates q 10).embedding x) =
      (hp ▸ input.source.contracted : Boundary.Coordinates p 10).embedding (input.pullbackEquiv x)) :
    validatePreservingStep p q hn lift = .ok input := by
  apply input.validateMarkedStep_eq_ok hp hq hn _ lift action
  subst p
  exact heq_of_eq marking

theorem RankTenInput.det_pullback (input : RankTenInput) :
    input.pullback.det = 1 ∨ input.pullback.det = -1 := by
  let standard := Pi.basisFun ℤ (Fin 10)
  have h := input.pullbackEquiv.isUnit_det standard standard
  change IsUnit input.pullbackEquiv.toLinearMap.toMatrix'.det at h
  rw [input.pullbackEquiv_toLinearMap, LinearMap.toMatrix'_toLin'] at h
  exact Int.isUnit_iff.mp h

theorem RankTenInput.preserves_pairing (input : RankTenInput) (x y : Fin 10 → ℤ) :
    input.source.contracted.gram.toBilin' (input.pullbackEquiv x) (input.pullbackEquiv y) =
      input.target.contracted.gram.toBilin' x y :=
  input.certificate.preserves_pairing x y

/-- The pullback equivalence implements the given boundary marking. -/
theorem RankTenInput.pullbackEquiv_boundary (input : RankTenInput) (i : Fin input.target.shape.n) :
    input.pullbackEquiv (input.target.boundary i) =
      input.source.boundary (input.marking.vertices (finCongr input.boundary_size i)) := by
  simpa only [input.source.boundaryAt_eq, input.target.boundaryAt_eq] using input.certificate.equiv_boundary i

/-- Reverse a certified pullback and its directed boundary marking. -/
def RankTenInput.symm (input : RankTenInput) : RankTenInput :=
  let checked := input.toStructuralInput.symm
  ⟨input.target, input.source, input.boundary_size.symm, checked.marking, checked.matrix, checked.pullback⟩

@[simp] theorem RankTenInput.symm_source (input : RankTenInput) : input.symm.source = input.target := by
  unfold RankTenInput.symm
  rfl

@[simp] theorem RankTenInput.symm_target (input : RankTenInput) : input.symm.target = input.source := by
  unfold RankTenInput.symm
  rfl

@[simp] theorem RankTenInput.symm_pullbackEquiv (input : RankTenInput) :
    input.symm.pullbackEquiv = input.pullbackEquiv.symm :=
  input.toStructuralInput.symm_pullbackEquiv

/-- Inverting the checked action inverts its independent signed marking. -/
theorem RankTenInput.symm_marking (input : RankTenInput) {n : ℕ} (size : input.source.shape.n = n)
    {marking : BoundaryMarking n} (given : HEq input.marking marking) :
    HEq input.symm.marking marking.symm := by
  have moved := eq_of_heq ((input.marking.transport_heq size).symm.trans given)
  have inverse := congrArg BoundaryMarking.symm moved
  rw [BoundaryMarking.symm_transport] at inverse
  change HEq (input.marking.symm.transport input.boundary_size.symm) marking.symm
  exact (input.marking.symm.transport_heq input.boundary_size.symm).symm.trans
    ((input.marking.symm.transport_heq size).trans (heq_of_eq inverse))

/-- Reversing an identity marking preserves the directed boundary numbering. -/
theorem RankTenInput.symm_marking_of_preserving_zero (input : RankTenInput)
    (marking : input.HasIdentityMarking) : input.symm.HasIdentityMarking := by
  unfold HasIdentityMarking at marking
  change input.marking.symm.transport input.boundary_size.symm =
    (⟨.preserving, ⟨0, input.target.shape.history.base_pos⟩⟩ : BoundaryMarking input.target.shape.n)
  rw [marking]
  apply congrArg (BoundaryMarking.mk .preserving)
  apply Fin.ext
  have := (⟨0, input.source.shape.history.base_pos⟩ : Fin input.source.shape.n).neZero
  change (-((⟨0, input.source.shape.history.base_pos⟩ : Fin input.source.shape.n))).val = 0
  exact congrArg Fin.val (neg_zero : -(0 : Fin input.source.shape.n) = 0)

/-- Compose adjacent pullbacks in source-to-target order. -/
def RankTenInput.comp (first second : RankTenInput) (agrees : second.source = first.target) : RankTenInput :=
  let checked := first.toStructuralInput.comp second.toStructuralInput
    (congrArg RankTenBoundaryCoordinates.toValidatedPresentation agrees)
  ⟨first.source, second.target, checked.sameBoundarySize, checked.marking, checked.matrix, checked.pullback⟩

@[simp] theorem RankTenInput.comp_source (first second : RankTenInput) (h : second.source = first.target) :
    (first.comp second h).source = first.source := by
  unfold comp
  rfl

@[simp] theorem RankTenInput.comp_target (first second : RankTenInput) (h : second.source = first.target) :
    (first.comp second h).target = second.target := by
  unfold comp
  rfl

@[simp] theorem RankTenInput.comp_pullbackEquiv (first second : RankTenInput) (h : second.source = first.target) :
    (first.comp second h).pullbackEquiv = second.pullbackEquiv.trans first.pullbackEquiv := by
  have action := first.toStructuralInput.comp_pullbackEquiv second.toStructuralInput
    (congrArg RankTenBoundaryCoordinates.toValidatedPresentation h)
  change (first.comp second h).pullbackEquiv =
    second.pullbackEquiv.trans ((LinearEquiv.refl ℤ _).trans first.pullbackEquiv) at action
  simpa only [LinearEquiv.refl_trans] using action

/-- Retaining the directed numbering is closed under concatenation. -/
theorem RankTenInput.comp_hasIdentityMarking {first second : RankTenInput} (h : second.source = first.target)
    (left : first.HasIdentityMarking) (right : second.HasIdentityMarking) :
    (first.comp second h).HasIdentityMarking := by
  let mid := (congrArg (fun data : RankTenBoundaryCoordinates => data.shape.n) h).trans first.boundary_size
  change first.marking.comp (second.marking.transport mid) =
    ⟨.preserving, ⟨0, first.source.shape.history.base_pos⟩⟩
  unfold HasIdentityMarking at left right
  rw [left, right]
  simp only [BoundaryMarking.transport, BoundaryMarking.comp, ite_true, BoundaryMarking.vertices_preserving_zero]
  congr

/-- Read the marking of a composite in any common boundary numbering size. -/
theorem RankTenInput.comp_marking {first second : RankTenInput} (h : second.source = first.target)
    {n : ℕ} (hn : first.source.shape.n = n) {left right : BoundaryMarking n}
    (hl : HEq first.marking left) (hr : HEq second.marking right) :
    HEq (first.comp second h).marking (left.comp right) := by
  let mid := (congrArg (fun data : RankTenBoundaryCoordinates => data.shape.n) h).trans first.boundary_size
  let m := first.marking.comp (second.marking.transport mid)
  have hl' : first.marking.transport hn = left :=
    eq_of_heq ((first.marking.transport_heq hn).symm.trans hl)
  have hr' : second.marking.transport (mid.trans hn) = right :=
    eq_of_heq ((second.marking.transport_heq (mid.trans hn)).symm.trans hr)
  have together : m.transport hn = left.comp right := by
    unfold m
    rw [BoundaryMarking.transport_comp, BoundaryMarking.transport_transport, hl', hr']
  change HEq m (left.comp right)
  exact (m.transport_heq hn).trans (heq_of_eq together)

/-- Compose certified auxiliary actions while retaining their checked minimal action. -/
def RankTenInput.AuxiliaryStep.comp {p q r : PresentationShape} {source : { c : RankTenBoundaryCoordinates // c.shape = p }}
    {A : q.LatticeCoordinates ≃ₗ[ℤ] p.LatticeCoordinates} {B : r.LatticeCoordinates ≃ₗ[ℤ] q.LatticeCoordinates}
    (first : RankTenInput.AuxiliaryStep A source)
    (second : RankTenInput.AuxiliaryStep B ⟨first.input.target, first.target_shape⟩) :
    RankTenInput.AuxiliaryStep (B.trans A) source := by
  let result := first.input.comp second.input second.source_eq
  have htarget : result.target = second.input.target := RankTenInput.comp_target _ _ _
  refine ⟨result, (RankTenInput.comp_source _ _ _).trans first.source_eq,
    (congrArg RankTenBoundaryCoordinates.shape htarget).trans second.target_shape,
    RankTenInput.comp_hasIdentityMarking second.source_eq first.marking_eq second.marking_eq, ?_⟩
  intro x
  rw [RankTenBoundaryCoordinates.contracted_cast_of_eq htarget second.target_shape, LinearEquiv.trans_apply,
    second.embedding_apply, first.embedding_apply, RankTenInput.comp_pullbackEquiv]
  rfl

@[simp] theorem RankTenInput.AuxiliaryStep.comp_input {p q r : PresentationShape}
    {source : { c : RankTenBoundaryCoordinates // c.shape = p }}
    {A : q.LatticeCoordinates ≃ₗ[ℤ] p.LatticeCoordinates} {B : r.LatticeCoordinates ≃ₗ[ℤ] q.LatticeCoordinates}
    (first : RankTenInput.AuxiliaryStep A source)
    (second : RankTenInput.AuxiliaryStep B ⟨first.input.target, first.target_shape⟩) :
    (first.comp second).input = first.input.comp second.input second.source_eq := by
  unfold RankTenInput.AuxiliaryStep.comp
  rfl

/-- The standard matrix of a composite uses the same order as its two pullbacks. -/
theorem RankTenInput.comp_pullback (first second : RankTenInput) (h : second.source = first.target) :
    (first.comp second h).pullback = first.pullback * second.pullback := by
  apply Matrix.toLin'.injective
  rw [← (first.comp second h).pullbackEquiv_toLinearMap, RankTenInput.comp_pullbackEquiv, Matrix.toLin'_mul,
    ← first.pullbackEquiv_toLinearMap, ← second.pullbackEquiv_toLinearMap]
  rfl

/-- A checked move followed by its inverse has the identity matrix and marking. -/
theorem RankTenInput.comp_symm (input : RankTenInput) :
    input.comp input.symm input.symm_source = RankTenInput.refl input.source := by
  apply RankTenInput.ext
  · exact input.comp_source _ _
  · exact (input.comp_target _ _).trans input.symm_target
  · change HEq (input.marking.comp ((input.marking.symm.transport input.boundary_size.symm).transport
      input.boundary_size)) (RankTenInput.refl input.source).marking
    have mark : (input.marking.symm.transport input.boundary_size.symm).transport input.boundary_size =
        input.marking.symm := by
      rw [BoundaryMarking.transport_transport]
      rfl
    rw [mark, input.marking.comp_symm input.source.shape.history.base_pos]
    rfl
  · apply Matrix.toLin'.injective
    rw [← (input.comp input.symm input.symm_source).pullbackEquiv_toLinearMap, RankTenInput.comp_pullbackEquiv,
      RankTenInput.symm_pullbackEquiv]
    change (input.pullbackEquiv.symm.trans input.pullbackEquiv).toLinearMap = Matrix.toLin' 1
    rw [LinearEquiv.symm_trans_self, Matrix.toLin'_one]
    rfl

/-- The inverse of the identity is the identity on the same checked presentation. -/
@[simp] theorem RankTenInput.symm_refl (data : RankTenBoundaryCoordinates) : (RankTenInput.refl data).symm = RankTenInput.refl data := by
  let identity := RankTenInput.refl data
  apply RankTenInput.ext identity.symm_source identity.symm_target
  · exact heq_of_eq (identity.symm_marking_of_preserving_zero rfl)
  · apply Matrix.toLin'.injective
    rw [← identity.symm.pullbackEquiv_toLinearMap, RankTenInput.symm_pullbackEquiv, ← identity.pullbackEquiv_toLinearMap]
    have same : identity.pullbackEquiv = LinearEquiv.refl ℤ (Fin 10 → ℤ) := by
      apply LinearEquiv.toLinearMap_injective
      rw [identity.pullbackEquiv_toLinearMap]
      change Matrix.toLin' (1 : Matrix (Fin 10) (Fin 10) ℤ) = _
      rw [Matrix.toLin'_one]
      rfl
    simp [same]

/-- Invert a composite checked action in the reverse order. -/
theorem RankTenInput.symm_comp (first second : RankTenInput) (h : second.source = first.target) :
    (first.comp second h).symm = second.symm.comp first.symm
      (first.symm_source.trans (h.symm.trans second.symm_target.symm)) := by
  let reversed := first.symm_source.trans (h.symm.trans second.symm_target.symm)
  apply RankTenInput.ext
  · rw [RankTenInput.symm_source, RankTenInput.comp_target, RankTenInput.comp_source, RankTenInput.symm_source]
  · rw [RankTenInput.symm_target, RankTenInput.comp_source, RankTenInput.comp_target, RankTenInput.symm_target]
  · let adjacent := congrArg (fun data : RankTenBoundaryCoordinates => data.shape.n) h
    let mid := adjacent.trans first.boundary_size
    let total := second.boundary_size.trans mid
    let back := adjacent.symm.trans second.boundary_size.symm
    change HEq (((first.marking.comp (second.marking.transport mid)).symm).transport total.symm)
      ((second.marking.symm.transport second.boundary_size.symm).comp
        ((first.marking.symm.transport first.boundary_size.symm).transport back))
    apply heq_of_eq
    simp only [BoundaryMarking.symm_comp, BoundaryMarking.symm_transport, BoundaryMarking.transport_comp,
      BoundaryMarking.transport_transport]
  · apply Matrix.toLin'.injective
    rw [← (first.comp second h).symm.pullbackEquiv_toLinearMap, ← (second.symm.comp first.symm reversed).pullbackEquiv_toLinearMap,
      RankTenInput.symm_pullbackEquiv, RankTenInput.comp_pullbackEquiv, RankTenInput.comp_pullbackEquiv,
      LinearEquiv.trans_symm, RankTenInput.symm_pullbackEquiv, RankTenInput.symm_pullbackEquiv]

@[simp] theorem RankTenInput.symm_symm (input : RankTenInput) : input.symm.symm = input := by
  apply RankTenInput.ext
  · simp
  · simp
  · change HEq ((input.marking.symm.transport input.boundary_size.symm).symm.transport input.boundary_size)
      input.marking
    apply heq_of_eq
    rw [BoundaryMarking.symm_transport, BoundaryMarking.symm_symm, BoundaryMarking.transport_transport]
    rfl
  · apply Matrix.toLin'.injective
    rw [← input.symm.symm.pullbackEquiv_toLinearMap, ← input.pullbackEquiv_toLinearMap, RankTenInput.symm_pullbackEquiv,
      RankTenInput.symm_pullbackEquiv, LinearEquiv.symm_symm]

/-- Composing in the opposite order gives the identity on the other endpoint. -/
theorem RankTenInput.symm_comp_self (input : RankTenInput) :
    input.symm.comp input input.symm_target.symm = RankTenInput.refl input.target := by
  have compose (other : RankTenInput) (eq : other = input) (adjacent : other.source = input.symm.target) :
      input.symm.comp other adjacent = input.symm.comp input input.symm_target.symm := by
    subst other
    rfl
  exact (compose _ input.symm_symm input.symm.symm_source).symm.trans
    (input.symm.comp_symm.trans (congrArg RankTenInput.refl input.symm_source))

/-- Starting a checked composite with the identity leaves the step unchanged. -/
theorem RankTenInput.refl_comp (input : RankTenInput) (first : RankTenBoundaryCoordinates) (agrees : input.source = first) :
    (RankTenInput.refl first).comp input (agrees.trans (RankTenInput.refl_target first).symm) = input := by
  subst first
  apply RankTenInput.ext
  · rfl
  · exact RankTenInput.comp_target _ _ _
  · change HEq ((⟨.preserving, ⟨0, input.source.shape.history.base_pos⟩⟩ :
      BoundaryMarking input.source.shape.n).comp input.marking) input.marking
    apply heq_of_eq
    rcases input.marking with ⟨orientation, shift⟩
    cases orientation <;> simp [BoundaryMarking.comp]
  · rw [RankTenInput.comp_pullback]
    exact Matrix.one_mul _

/-- Composition is associative on checked maps, including their directed boundary markings. -/
theorem RankTenInput.comp_assoc (a b c : RankTenInput) (ab : b.source = a.target) (bc : c.source = b.target) :
    (a.comp b ab).comp c (bc.trans (RankTenInput.comp_target a b ab).symm) =
      a.comp (b.comp c bc) ((RankTenInput.comp_source b c bc).trans ab) := by
  apply RankTenInput.ext
  · simp
  · simp
  · let h := (congrArg (fun data : RankTenBoundaryCoordinates => data.shape.n) ab).trans a.boundary_size
    let g := (congrArg (fun data : RankTenBoundaryCoordinates => data.shape.n) bc).trans b.boundary_size
    change HEq ((a.marking.comp (b.marking.transport h)).comp (c.marking.transport (g.trans h)))
      (a.marking.comp ((b.marking.comp (c.marking.transport g)).transport h))
    apply heq_of_eq
    rw [BoundaryMarking.comp_assoc, BoundaryMarking.transport_comp, BoundaryMarking.transport_transport]
  · simp only [RankTenInput.comp_pullback, Matrix.mul_assoc]

/-- A checked composite ends with the same map after appending the identity. -/
theorem RankTenInput.comp_refl (input : RankTenInput) :
    input.comp (RankTenInput.refl input.target) (RankTenInput.refl_source _) = input := by
  apply RankTenInput.ext
  · rfl
  · rfl
  · change HEq (input.marking.comp ⟨.preserving, ⟨0, input.source.shape.history.base_pos⟩⟩) input.marking
    apply heq_of_eq
    obtain ⟨orientation, shift⟩ := input.marking
    have := shift.neZero
    cases orientation <;> simp [BoundaryMarking.comp, BoundaryMarking.vertices, Equiv.trans_apply]
  · rw [RankTenInput.comp_pullback]
    exact Matrix.mul_one _

/-- A verified boundary permutation preserves the sum of the minimal boundary classes. -/
theorem RankTenInput.preserves_delta (input : RankTenInput) :
    input.pullbackEquiv input.target.delta = input.source.delta := by
  simp only [input.target.delta_eq, input.source.delta_eq, map_sum, input.pullbackEquiv_boundary]
  exact Equiv.sum_comp ((finCongr input.boundary_size).trans input.marking.vertices) _

end ClusterFactorization
