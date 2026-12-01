/-
Copyright (c) 2026 The ClusterFactorization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ClusterFactorization contributors
-/

module

public import ClusterFactorization.Algebra.Cluster.Factorization.Input.Matrix
public import ClusterFactorization.Combinatorics.Graph.Cycle.Marking
public import ClusterFactorization.Geometry.Toric.Algebraic.Lattice.Boundary.Coordinates.Presentation
public import ClusterFactorization.Geometry.Toric.Algebraic.Lattice.Boundary.Coordinates.Restriction
public import ClusterFactorization.LinearAlgebra.Matrix.Rows
import ClusterFactorization.LinearAlgebra.Pi

/-! # Finite data and structural certification of a signed boundary isometry -/

public section

namespace ClusterFactorization

/-- Finite candidate input, with matrix entries indexed first by row, then by column. -/
structure RawInput where
  /-- The raw decorated presentation at the domain of the proposed move word. -/
  source : RawPresentation
  /-- The raw decorated presentation at the codomain of the proposed move word. -/
  target : RawPresentation
  /-- The proposed integer pullback matrix, stored by rows. -/
  pullback : Array (Array ℤ)
  /-- The proposed sign of the boundary orientation. -/
  orientation : ℤ
  /-- The cyclic shift of the boundary origin. -/
  shift : ℕ
  deriving Repr

/-- Validation errors for a serialized pair of presentations and its proposed pullback. -/
inductive RawInput.DecodeError
  | badOrientation
  | shiftOutOfRange
  | wrongMatrixSize
  deriving DecidableEq, Repr

/-- Decode the signed marking and matrix at the validated boundary size and rank. -/
def RawInput.decodePullback (raw : RawInput) (n d : ℕ) :
    Except RawInput.DecodeError (BoundaryMarking n × Matrix (Fin d) (Fin d) ℤ) := do
  let some orientation := Orientation.ofSign raw.orientation | throw .badOrientation
  if bound : raw.shift < n then
    let some matrix := Matrix.ofRows? (m := d) (n := d) raw.pullback | throw .wrongMatrixSize
    return (⟨orientation, ⟨raw.shift, bound⟩⟩, matrix)
  else throw .shiftOutOfRange

theorem RawInput.decodePullback_rows {n d : ℕ} (source target : RawPresentation)
    (marking : BoundaryMarking n) (matrix : Matrix (Fin d) (Fin d) ℤ) :
    (⟨source, target, matrix.toRows, marking.orientation.sign, marking.shift.val⟩ : RawInput).decodePullback n d =
      .ok (marking, matrix) := by
  simp only [decodePullback, Orientation.ofSign_sign, dite_eq_left marking.shift.isLt, Matrix.ofRows?_toRows]
  cases marking
  rfl

theorem RawInput.decodePullback_serializes {raw : RawInput} {n d : ℕ}
    {marking : BoundaryMarking n} {matrix : Matrix (Fin d) (Fin d) ℤ}
    (checked : raw.decodePullback n d = .ok (marking, matrix)) :
    matrix.toRows = raw.pullback ∧ marking.orientation.sign = raw.orientation ∧ marking.shift.val = raw.shift := by
  unfold decodePullback at checked
  cases direction : Orientation.ofSign raw.orientation with
  | none => simp [direction] at checked
  | some orientation =>
    simp only [direction] at checked
    split at checked
    · cases entries : Matrix.ofRows? (m := d) (n := d) raw.pullback with
      | none => simp [entries] at checked
      | some A =>
        simp only [entries] at checked
        cases checked
        exact ⟨Matrix.toRows_ofRows? entries, Orientation.sign_of_ofSign direction, rfl⟩
    · cases checked

/-- Two validated presentations and an exact signed isometry between their specified lattices. -/
structure StructuralInput where
  /-- The validated source presentation of the factorization problem. -/
  source : Boundary.ValidatedPresentation
  /-- The validated target presentation of the factorization problem. -/
  target : Boundary.ValidatedPresentation
  sameRank : target.rank = source.rank
  sameBoundarySize : target.shape.n = source.shape.n
  /-- The orientation and cyclic shift relating the ordered boundaries. -/
  marking : BoundaryMarking source.shape.n
  /-- The integral matrix of the prescribed pullback in the computed lattice bases. -/
  matrix : Matrix (Fin source.rank) (Fin source.rank) ℤ
  /-- The certificate that the matrix defines the signed boundary pullback. -/
  pullback :
    let t : Boundary.Coordinates target.shape source.rank := sameRank ▸ target.contracted
    BoundaryPullback source.contracted.gram t.gram
      (fun j => source.contracted.boundaryAt (marking.vertices (finCongr sameBoundarySize j)))
      t.boundaryAt matrix

/-- The boundary directions and its starting vertex are unchanged by this marking. -/
def StructuralInput.HasIdentityMarking (input : StructuralInput) : Prop :=
  input.marking = ⟨.preserving, ⟨0, input.source.shape.history.base_pos⟩⟩

theorem StructuralInput.hasIdentityMarking_iff (input : StructuralInput) :
    input.HasIdentityMarking ↔
      input.marking = ⟨.preserving, ⟨0, input.source.shape.history.base_pos⟩⟩ := Iff.rfl

/-- The checked matrix acts from the target's own coordinate type to the source's. -/
@[expose] def StructuralInput.pullbackEquiv (input : StructuralInput) :
    (Fin input.target.rank → ℤ) ≃ₗ[ℤ] (Fin input.source.rank → ℤ) :=
  (LinearEquiv.piCongrLeft' ℤ (fun _ => ℤ) (finCongr input.sameRank)).trans input.pullback.equiv

private theorem reindex_pairing {p : PresentationShape} {d e : ℕ} (same : d = e)
    (c : Boundary.Coordinates p d) (x y : Fin d → ℤ) :
    let reindex := LinearEquiv.piCongrLeft' ℤ (fun _ => ℤ) (finCongr same)
    (show Boundary.Coordinates p e from same ▸ c).gram.toBilin' (reindex x) (reindex y) =
      c.gram.toBilin' x y := by
  subst e
  rfl

private theorem reindex_boundary {p : PresentationShape} {d e : ℕ} (same : d = e)
    (c : Boundary.Coordinates p d) (j : Fin p.n) :
    (LinearEquiv.piCongrLeft' ℤ (fun _ => ℤ) (finCongr same)) (c.boundaryAt j) =
      (show Boundary.Coordinates p e from same ▸ c).boundaryAt j := by
  subst e
  rfl

/-- The checked pullback preserves the two specified intersection forms. -/
theorem StructuralInput.preserves_pairing (input : StructuralInput) (x y : Fin input.target.rank → ℤ) :
    input.source.contracted.gram.toBilin' (input.pullbackEquiv x) (input.pullbackEquiv y) =
      input.target.contracted.gram.toBilin' x y := by
  unfold StructuralInput.pullbackEquiv
  rw [LinearEquiv.trans_apply, LinearEquiv.trans_apply, input.pullback.preserves_pairing]
  exact reindex_pairing input.sameRank input.target.contracted x y

/-- The checked equivalence carries each retained class to the marked source class. -/
theorem StructuralInput.pullbackEquiv_boundary (input : StructuralInput) (j : Fin input.target.shape.n) :
    input.pullbackEquiv (input.target.contracted.boundaryAt j) =
      input.source.contracted.boundaryAt (input.marking.vertices (finCongr input.sameBoundarySize j)) := by
  unfold StructuralInput.pullbackEquiv
  rw [LinearEquiv.trans_apply, reindex_boundary input.sameRank input.target.contracted]
  exact input.pullback.equiv_boundary j

theorem StructuralInput.preserves_boundarySum (input : StructuralInput) :
    input.pullbackEquiv input.target.boundarySum = input.source.boundarySum := by
  simp only [Boundary.ValidatedPresentation.boundarySum_def, map_sum, input.pullbackEquiv_boundary]
  exact Equiv.sum_comp ((finCongr input.sameBoundarySize).trans input.marking.vertices) _

/-- Construct the structural certificate of an exact signed boundary isometry
in the coordinate types of its two presentations. -/
@[expose] def StructuralInput.ofLinearEquiv (source target : Boundary.ValidatedPresentation)
    (rank : target.rank = source.rank) (size : target.shape.n = source.shape.n)
    (marking : BoundaryMarking source.shape.n)
    (L : (Fin target.rank → ℤ) ≃ₗ[ℤ] (Fin source.rank → ℤ))
    (pairing : ∀ x y, source.contracted.gram.toBilin' (L x) (L y) = target.contracted.gram.toBilin' x y)
    (boundary : ∀ j, L (target.contracted.boundaryAt j) =
      source.contracted.boundaryAt (marking.vertices (finCongr size j))) : StructuralInput := by
  let reindex := LinearEquiv.piCongrLeft' ℤ (fun _ => ℤ) (finCongr rank)
  let t : Boundary.Coordinates target.shape source.rank := rank ▸ target.contracted
  let g := reindex.symm.trans L
  let checked := BoundaryPullback.ofLinearEquiv source.contracted.gram t.gram
    (fun j => source.contracted.boundaryAt (marking.vertices (finCongr size j))) t.boundaryAt g
    (fun x y => by
      simp only [g, LinearEquiv.trans_apply]
      rw [pairing]
      have cast : t.gram.toBilin' (reindex (reindex.symm x)) (reindex (reindex.symm y)) =
          target.contracted.gram.toBilin' (reindex.symm x) (reindex.symm y) :=
        reindex_pairing rank target.contracted (reindex.symm x) (reindex.symm y)
      simpa only [LinearEquiv.apply_symm_apply] using cast.symm)
    (fun j => by
      have cast : reindex (target.contracted.boundaryAt j) = t.boundaryAt j :=
        reindex_boundary rank target.contracted j
      simp only [g, LinearEquiv.trans_apply, ← cast, LinearEquiv.symm_apply_apply, boundary])
  exact ⟨source, target, rank, size, marking, checked.1, checked.2⟩

theorem StructuralInput.ofLinearEquiv_pullbackEquiv {source target : Boundary.ValidatedPresentation}
    {rank : target.rank = source.rank} {size : target.shape.n = source.shape.n}
    {marking : BoundaryMarking source.shape.n} {L : (Fin target.rank → ℤ) ≃ₗ[ℤ] (Fin source.rank → ℤ)}
    {pairing boundary} : (StructuralInput.ofLinearEquiv source target rank size marking L pairing boundary).pullbackEquiv = L := by
  unfold StructuralInput.ofLinearEquiv StructuralInput.pullbackEquiv
  dsimp only
  rw [BoundaryPullback.ofLinearEquiv_equiv, ← LinearEquiv.trans_assoc, LinearEquiv.self_trans_symm,
    LinearEquiv.refl_trans]

/-- Restrict an auxiliary isometry that transports the contracted classes and
the retained boundary, then tabulate its action on the specified coordinates. -/
@[expose] def StructuralInput.ofAuxiliary (source target : Boundary.ValidatedPresentation)
    (size : target.shape.n = source.shape.n) (marking : BoundaryMarking source.shape.n)
    (L : target.shape.LatticeCoordinates ≃ₗ[ℤ] source.shape.LatticeCoordinates)
    (isometry : ∀ x y, (source.shape.fan.gram source.shape.labels.size).toBilin' (L x) (L y) =
      (target.shape.fan.gram target.shape.labels.size).toBilin' x y)
    (exceptions : target.contracted.exceptional.map (Prod.map id L) = source.contracted.exceptional)
    (boundary : ∀ j, L (target.contracted.embedding (target.contracted.boundaryAt j)) =
      source.contracted.embedding (source.contracted.boundaryAt (marking.vertices (finCongr size j)))) :
    StructuralInput := by
  let R := source.contracted.restrictEquivalence target.contracted L isometry id exceptions
  have rank : target.rank = source.rank := by
    simpa only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] using R.val.finrank_eq
  refine StructuralInput.ofLinearEquiv source target rank size marking R.val
    (source.contracted.restrictEquivalence_pairing target.contracted L isometry id exceptions) ?_
  intro j
  apply (Function.LeftInverse.injective source.contracted.project_embed)
  rw [R.property, boundary]

theorem StructuralInput.ofAuxiliary_embedding {source target : Boundary.ValidatedPresentation}
    {size : target.shape.n = source.shape.n} {marking : BoundaryMarking source.shape.n}
    {L : target.shape.LatticeCoordinates ≃ₗ[ℤ] source.shape.LatticeCoordinates}
    {isometry exceptions boundary} (x : Fin target.rank → ℤ) :
    source.contracted.embedding
      ((StructuralInput.ofAuxiliary source target size marking L isometry exceptions boundary).pullbackEquiv x) =
      L (target.contracted.embedding x) := by
  unfold StructuralInput.ofAuxiliary
  rw [StructuralInput.ofLinearEquiv_pullbackEquiv]
  exact (source.contracted.restrictEquivalence target.contracted L isometry id exceptions).property x

/-- An exact action is the restriction of the given linear map in the auxiliary coordinates. -/
structure StructuralInput.RestrictsAuxiliaryMap (a : StructuralInput)
    (source : Boundary.ValidatedPresentation) (q : PresentationShape)
    (marking : BoundaryMarking source.shape.n)
    (L : q.LatticeCoordinates →ₗ[ℤ] source.shape.LatticeCoordinates) : Prop where
  source_eq : a.source = source
  target_shape : a.target.shape = q
  marking_eq : HEq a.marking marking
  embedding_apply (x : Fin a.target.rank → ℤ) :
    L ((target_shape ▸ a.target.contracted : Boundary.Coordinates q a.target.rank).embedding x) =
      source.contracted.embedding (source_eq ▸ a.pullbackEquiv x)

/-- The specified action obtained by restricting an auxiliary isometry to the contracted lattice. -/
structure StructuralInput.AuxiliaryRestriction (source : Boundary.ValidatedPresentation)
    (q : PresentationShape) (L : q.LatticeCoordinates ≃ₗ[ℤ] source.shape.LatticeCoordinates)
    (marking : BoundaryMarking source.shape.n) where
  /-- The checked structural input obtained by restricting the auxiliary action. -/
  input : StructuralInput
  restriction : input.RestrictsAuxiliaryMap source q marking L.toLinearMap

theorem StructuralInput.AuxiliaryRestriction.hasIdentityMarking
    {source : Boundary.ValidatedPresentation} {q : PresentationShape}
    {L : q.LatticeCoordinates ≃ₗ[ℤ] source.shape.LatticeCoordinates}
    (step : StructuralInput.AuxiliaryRestriction source q L ⟨.preserving, ⟨0, source.shape.history.base_pos⟩⟩) :
    step.input.HasIdentityMarking :=
  eq_of_heq (step.restriction.marking_eq.trans
    (BoundaryMarking.heq_of_fields (congrArg (fun p : Boundary.ValidatedPresentation => p.shape.n) step.restriction.source_eq.symm)
      rfl rfl))

/-- Identify the auxiliary target of a checked restriction along presentation equality. -/
def StructuralInput.AuxiliaryRestriction.transportTarget {source : Boundary.ValidatedPresentation}
    {q r : PresentationShape} {L : q.LatticeCoordinates ≃ₗ[ℤ] source.shape.LatticeCoordinates}
    {M : r.LatticeCoordinates ≃ₗ[ℤ] source.shape.LatticeCoordinates}
    {marking : BoundaryMarking source.shape.n}
    (step : StructuralInput.AuxiliaryRestriction source q L marking) (shape : q = r)
    (action : ∀ x, M (shape ▸ x) = L x) :
    StructuralInput.AuxiliaryRestriction source r M marking where
  input := step.input
  restriction := by
    refine ⟨step.restriction.source_eq, step.restriction.target_shape.trans shape,
      step.restriction.marking_eq, fun x => ?_⟩
    subst r
    exact (action _).trans (step.restriction.embedding_apply x)

@[simp] theorem StructuralInput.AuxiliaryRestriction.transportTarget_input
    {source : Boundary.ValidatedPresentation} {q r : PresentationShape}
    {L : q.LatticeCoordinates ≃ₗ[ℤ] source.shape.LatticeCoordinates}
    {M : r.LatticeCoordinates ≃ₗ[ℤ] source.shape.LatticeCoordinates}
    {marking : BoundaryMarking source.shape.n}
    (step : StructuralInput.AuxiliaryRestriction source q L marking) (shape : q = r)
    (action : ∀ x, M (shape ▸ x) = L x) :
    (step.transportTarget shape action).input = step.input := by
  unfold transportTarget
  rfl

/-- Restrict an auxiliary isometry that matches the marked boundary and the
contraction history. The target coordinates are computed canonically. -/
def StructuralInput.ofMarkedAuxiliary {q : PresentationShape}
    (source : Boundary.ValidatedPresentation) (charges : q.HasRankTwoCharges)
    (L : q.LatticeCoordinates ≃ₗ[ℤ] source.shape.LatticeCoordinates)
    (isometry : ∀ x y, (source.shape.fan.gram source.shape.labels.size).toBilin' (L x) (L y) =
      (q.fan.gram q.labels.size).toBilin' x y)
    (dimension : q.fan.rays.size - 2 + q.labels.size =
      source.shape.fan.rays.size - 2 + source.shape.labels.size)
    (size : q.n = source.shape.n) (history : q.history.reverseInsertions = source.shape.history.reverseInsertions)
    (vertices : q.cycle.vertices = source.shape.cycle.vertices)
    (marked : ∀ i : Fin source.shape.cycle.vertices.length,
      L (q.boundaryClass (q.rayOfVertex (finCongr (congrArg List.length vertices).symm i))) =
        source.shape.boundaryClass (source.shape.rayOfVertex i)) :
    StructuralInput.AuxiliaryRestriction source q L ⟨.preserving, ⟨0, source.shape.history.base_pos⟩⟩ := by
  let marking : BoundaryMarking source.shape.n := ⟨.preserving, ⟨0, source.shape.history.base_pos⟩⟩
  have related := Boundary.coordinates_transport L isometry dimension history vertices marked source.contraction_eq
  exact match checked : Boundary.coordinates q with
  | .error _ => False.elim (by
    obtain ⟨_, success, _⟩ := related
    rw [checked] at success
    cases success)
  | .ok ⟨rank, contracted⟩ => by
    let target : Boundary.ValidatedPresentation := ⟨q, rank, contracted, checked, charges⟩
    have matching : contracted.boundaryClasses.map (Prod.map id L) = source.contracted.boundaryClasses ∧
        contracted.exceptional.map (Prod.map id L) = source.contracted.exceptional := by
      obtain ⟨_, success, eq⟩ := related
      rw [checked] at success
      cases success
      exact eq
    have boundary (j : Fin target.shape.n) :
        L (target.contracted.embedding (target.contracted.boundaryAt j)) =
          source.contracted.embedding (source.contracted.boundaryAt (marking.vertices (finCongr size j))) := by
      simpa only [marking, BoundaryMarking.vertices_preserving_zero, id_eq] using
        Boundary.coordinates_boundaryClasses_matching source.contraction_eq checked L id size
          (by simpa only [Prod.map_id, List.map_id] using matching.1) j
    exact ⟨StructuralInput.ofAuxiliary source target size marking L isometry matching.2 boundary, rfl, rfl, HEq.rfl,
      fun x => (StructuralInput.ofAuxiliary_embedding x).symm⟩

/-- Identity on a validated presentation. -/
@[expose] def StructuralInput.refl (p : Boundary.ValidatedPresentation) : StructuralInput := by
  let marking : BoundaryMarking p.shape.n := ⟨.preserving, ⟨0, p.shape.history.base_pos⟩⟩
  refine ⟨p, p, rfl, rfl, marking, 1, ?_⟩
  simpa only [marking, BoundaryMarking.vertices_preserving_zero, finCongr_refl, Equiv.refl_apply] using
    BoundaryPullback.refl p.contracted.gram p.contracted.boundaryAt

theorem StructuralInput.refl_marking (p : Boundary.ValidatedPresentation) :
    (StructuralInput.refl p).marking = ⟨.preserving, ⟨0, p.shape.history.base_pos⟩⟩ := rfl

@[simp] theorem StructuralInput.refl_hasIdentityMarking (p : Boundary.ValidatedPresentation) :
    (StructuralInput.refl p).HasIdentityMarking :=
  (StructuralInput.refl p).hasIdentityMarking_iff.mpr (StructuralInput.refl_marking p)

/-- Invert the structural isometry and its signed boundary marking. -/
@[expose] def StructuralInput.symm (input : StructuralInput) : StructuralInput := by
  let size := input.sameBoundarySize.symm
  let marking := input.marking.symm.transport size
  refine StructuralInput.ofLinearEquiv input.target input.source input.sameRank.symm size marking
    input.pullbackEquiv.symm ?_ ?_
  · intro x y
    simpa only [LinearEquiv.apply_symm_apply] using
      (input.preserves_pairing (input.pullbackEquiv.symm x) (input.pullbackEquiv.symm y)).symm
  · intro j
    have moved : marking.vertices (finCongr size j) = finCongr size (input.marking.vertices.symm j) :=
      (input.marking.symm.transport_vertices size j).trans (congrArg _ (input.marking.symm_vertices j))
    rw [moved]
    apply input.pullbackEquiv.injective
    rw [LinearEquiv.apply_symm_apply, input.pullbackEquiv_boundary]
    have index : finCongr input.sameBoundarySize (finCongr size (input.marking.vertices.symm j)) =
        input.marking.vertices.symm j := Fin.ext rfl
    rw [index, Equiv.apply_symm_apply]

@[simp] theorem StructuralInput.symm_pullbackEquiv (input : StructuralInput) :
    input.symm.pullbackEquiv = input.pullbackEquiv.symm := by
  unfold StructuralInput.symm
  apply StructuralInput.ofLinearEquiv_pullbackEquiv

theorem StructuralInput.symm_marking (input : StructuralInput) :
    input.symm.marking = input.marking.symm.transport input.sameBoundarySize.symm := rfl

theorem StructuralInput.symm_marking_heq (input : StructuralInput)
    {n : ℕ} (size : input.source.shape.n = n) {marking : BoundaryMarking n}
    (same : HEq input.marking marking) : HEq input.symm.marking marking.symm := by
  have forward := eq_of_heq ((input.marking.transport_heq size).symm.trans same)
  have backward := congrArg BoundaryMarking.symm forward
  rw [BoundaryMarking.symm_transport] at backward
  exact (heq_of_eq input.symm_marking).trans
    ((input.marking.symm.transport_heq input.sameBoundarySize.symm).symm.trans
      ((input.marking.symm.transport_heq size).trans (heq_of_eq backward)))

theorem StructuralInput.symm_hasIdentityMarking (input : StructuralInput)
    (marking : input.HasIdentityMarking) : input.symm.HasIdentityMarking := by
  rw [hasIdentityMarking_iff, input.symm_marking, input.hasIdentityMarking_iff.mp marking]
  apply congrArg (BoundaryMarking.mk .preserving)
  apply Fin.ext
  have := (⟨0, input.source.shape.history.base_pos⟩ : Fin input.source.shape.n).neZero
  change (-((⟨0, input.source.shape.history.base_pos⟩ : Fin input.source.shape.n))).val = 0
  exact congrArg Fin.val (neg_zero : -(0 : Fin input.source.shape.n) = 0)

theorem StructuralInput.endpoint_pairing {p q : Boundary.ValidatedPresentation} (same : p = q)
    (x y : Fin p.rank → ℤ) :
    let cast := LinearEquiv.piCongrLeft' ℤ (fun _ => ℤ) (finCongr (congrArg Boundary.ValidatedPresentation.rank same))
    q.contracted.gram.toBilin' (cast x) (cast y) = p.contracted.gram.toBilin' x y := by
  subst q
  rfl

theorem StructuralInput.endpoint_boundary {p q : Boundary.ValidatedPresentation} (same : p = q)
    (j : Fin p.shape.n) :
    (LinearEquiv.piCongrLeft' ℤ (fun _ => ℤ) (finCongr (congrArg Boundary.ValidatedPresentation.rank same)))
      (p.contracted.boundaryAt j) =
        q.contracted.boundaryAt (finCongr (congrArg (fun p : Boundary.ValidatedPresentation => p.shape.n) same) j) := by
  subst q
  rfl

/-- Compose structural isometries with an identical intermediate presentation. -/
@[expose] def StructuralInput.comp (first second : StructuralInput) (adjacent : second.source = first.target) :
    StructuralInput := by
  let rank := congrArg Boundary.ValidatedPresentation.rank adjacent
  let rankCast := LinearEquiv.piCongrLeft' ℤ (fun _ => ℤ) (finCongr rank)
  let size := congrArg (fun p : Boundary.ValidatedPresentation => p.shape.n) adjacent
  let middle := size.trans first.sameBoundarySize
  let total := second.sameBoundarySize.trans middle
  let marking := first.marking.comp (second.marking.transport middle)
  refine StructuralInput.ofLinearEquiv first.source second.target
    (second.sameRank.trans (rank.trans first.sameRank)) total marking
    (second.pullbackEquiv.trans (rankCast.trans first.pullbackEquiv)) ?_ ?_
  · intro x y
    exact (first.preserves_pairing _ _).trans
      ((StructuralInput.endpoint_pairing adjacent _ _).trans (second.preserves_pairing x y))
  · intro j
    simp only [LinearEquiv.trans_apply, second.pullbackEquiv_boundary]
    have cast (i : Fin second.source.shape.n) : rankCast (second.source.contracted.boundaryAt i) =
        first.target.contracted.boundaryAt (finCongr size i) := StructuralInput.endpoint_boundary adjacent i
    rw [cast, first.pullbackEquiv_boundary]
    dsimp only [marking]
    rw [BoundaryMarking.comp_vertices]
    have index : finCongr total j = finCongr middle (finCongr second.sameBoundarySize j) := Fin.ext rfl
    rw [index, second.marking.transport_vertices]
    rfl

theorem StructuralInput.comp_pullbackEquiv (first second : StructuralInput) (adjacent : second.source = first.target) :
    let cast := LinearEquiv.piCongrLeft' ℤ (fun _ => ℤ)
      (finCongr (congrArg Boundary.ValidatedPresentation.rank adjacent))
    (first.comp second adjacent).pullbackEquiv = second.pullbackEquiv.trans (cast.trans first.pullbackEquiv) := by
  unfold StructuralInput.comp
  apply StructuralInput.ofLinearEquiv_pullbackEquiv

theorem StructuralInput.comp_marking_eq (first second : StructuralInput)
    (adjacent : second.source = first.target) :
    (first.comp second adjacent).marking = first.marking.comp (second.marking.transport
      ((congrArg (fun p : Boundary.ValidatedPresentation => p.shape.n) adjacent).trans first.sameBoundarySize)) := rfl

theorem StructuralInput.comp_hasIdentityMarking {first second : StructuralInput}
    (adjacent : second.source = first.target) (a : first.HasIdentityMarking)
    (b : second.HasIdentityMarking) : (first.comp second adjacent).HasIdentityMarking := by
  rw [hasIdentityMarking_iff, first.comp_marking_eq second adjacent,
    first.hasIdentityMarking_iff.mp a, second.hasIdentityMarking_iff.mp b]
  simp only [BoundaryMarking.transport, BoundaryMarking.comp, ite_true, BoundaryMarking.vertices_preserving_zero]
  congr

/-- The composition of signed markings can be read in any common boundary numbering size. -/
theorem StructuralInput.comp_marking {first second : StructuralInput} (adjacent : second.source = first.target)
    {n : ℕ} (size : first.source.shape.n = n) {left right : BoundaryMarking n}
    (hl : HEq first.marking left) (hr : HEq second.marking right) :
    HEq (first.comp second adjacent).marking (left.comp right) := by
  let mid := (congrArg (fun p : Boundary.ValidatedPresentation => p.shape.n) adjacent).trans first.sameBoundarySize
  let m := first.marking.comp (second.marking.transport mid)
  have hl' : first.marking.transport size = left :=
    eq_of_heq ((first.marking.transport_heq size).symm.trans hl)
  have hr' : second.marking.transport (mid.trans size) = right :=
    eq_of_heq ((second.marking.transport_heq (mid.trans size)).symm.trans hr)
  have together : m.transport size = left.comp right := by
    unfold m
    rw [BoundaryMarking.transport_comp, BoundaryMarking.transport_transport, hl', hr']
  exact (heq_of_eq (first.comp_marking_eq second adjacent)).trans
    ((m.transport_heq size).trans (heq_of_eq together))

/-- Compose checked auxiliary restrictions that keep the directed marking. -/
def StructuralInput.AuxiliaryRestriction.comp {source : Boundary.ValidatedPresentation}
    {q r : PresentationShape} {L : q.LatticeCoordinates ≃ₗ[ℤ] source.shape.LatticeCoordinates}
    (first : StructuralInput.AuxiliaryRestriction source q L ⟨.preserving, ⟨0, source.shape.history.base_pos⟩⟩)
    {M : r.LatticeCoordinates ≃ₗ[ℤ] first.input.target.shape.LatticeCoordinates}
    (second : StructuralInput.AuxiliaryRestriction first.input.target r M
      ⟨.preserving, ⟨0, first.input.target.shape.history.base_pos⟩⟩) :
    StructuralInput.AuxiliaryRestriction source r
      (M.trans ((LinearEquiv.cast (R := ℤ) (M := fun p : PresentationShape => p.LatticeCoordinates)
        first.restriction.target_shape).trans L)) ⟨.preserving, ⟨0, source.shape.history.base_pos⟩⟩ := by
  let action := first.input.comp second.input second.restriction.source_eq
  have identity := StructuralInput.comp_hasIdentityMarking second.restriction.source_eq
    first.hasIdentityMarking second.hasIdentityMarking
  have mark : HEq action.marking (⟨.preserving, ⟨0, source.shape.history.base_pos⟩⟩ : BoundaryMarking source.shape.n) :=
    (heq_of_eq identity).trans (BoundaryMarking.heq_of_fields
      (congrArg (fun p : Boundary.ValidatedPresentation => p.shape.n) first.restriction.source_eq) rfl rfl)
  refine ⟨action, first.restriction.source_eq, second.restriction.target_shape, mark, fun x => ?_⟩
  let C := LinearEquiv.cast (R := ℤ) (M := fun p : PresentationShape => p.LatticeCoordinates) first.restriction.target_shape
  let y : Fin first.input.target.rank → ℤ := second.restriction.source_eq ▸ second.input.pullbackEquiv x
  let castSource (z : Fin first.input.source.rank → ℤ) : Fin source.rank → ℤ := first.restriction.source_eq ▸ z
  let t := Eq.rec (motive := fun p _ => Boundary.Coordinates p second.input.target.rank)
    second.input.target.contracted second.restriction.target_shape
  change L (C (M (t.embedding x))) =
    source.contracted.embedding (castSource (action.pullbackEquiv x))
  have act : action.pullbackEquiv x = first.input.pullbackEquiv y := by
    exact (LinearEquiv.congr_fun (first.input.comp_pullbackEquiv second.input second.restriction.source_eq) x).trans
      (congrArg first.input.pullbackEquiv (Boundary.ValidatedPresentation.rankPiCongr_apply second.restriction.source_eq _))
  calc
    _ = L (C (first.input.target.contracted.embedding y)) := congrArg (L ∘ C) (second.restriction.embedding_apply x)
    _ = L ((Eq.rec (motive := fun p _ => Boundary.Coordinates p first.input.target.rank)
          first.input.target.contracted first.restriction.target_shape).embedding y) :=
      congrArg L ((PresentationShape.latticeCoordinates_cast_apply first.restriction.target_shape _).trans
        (Boundary.Coordinates.embedding_castShape first.restriction.target_shape _ y).symm)
    _ = source.contracted.embedding (castSource (first.input.pullbackEquiv y)) := first.restriction.embedding_apply y
    _ = _ := congrArg (source.contracted.embedding ∘ castSource) act.symm

@[simp] theorem StructuralInput.AuxiliaryRestriction.comp_input
    {source : Boundary.ValidatedPresentation} {q r : PresentationShape}
    {L : q.LatticeCoordinates ≃ₗ[ℤ] source.shape.LatticeCoordinates}
    (first : StructuralInput.AuxiliaryRestriction source q L ⟨.preserving, ⟨0, source.shape.history.base_pos⟩⟩)
    {M : r.LatticeCoordinates ≃ₗ[ℤ] first.input.target.shape.LatticeCoordinates}
    (second : StructuralInput.AuxiliaryRestriction first.input.target r M
      ⟨.preserving, ⟨0, first.input.target.shape.history.base_pos⟩⟩) :
    (first.comp second).input = first.input.comp second.input second.restriction.source_eq := by
  unfold comp
  rfl

/-- The endpoints, boundary marking and linear action determine the structural certificate. -/
theorem StructuralInput.ext {a b : StructuralInput}
    (source : a.source = b.source) (target : a.target = b.target)
    (marking : HEq a.marking b.marking) (action : HEq a.pullbackEquiv b.pullbackEquiv) : a = b := by
  cases a with
  | mk s t rank size m A cert =>
    cases b with
    | mk s' t' rank' size' m' A' cert' =>
      dsimp only at source target marking action
      subst s' t'
      cases marking
      have linear := eq_of_heq action
      unfold StructuralInput.pullbackEquiv at linear
      have action_eq : cert.equiv = cert'.equiv := by
        apply LinearEquiv.ext
        intro x
        let e := LinearEquiv.piCongrLeft' ℤ (fun _ => ℤ) (finCongr rank)
        have same := LinearEquiv.congr_fun linear (e.symm x)
        simpa only [LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply, e] using same
      have matrices : A = A' := Matrix.toLin'.injective
        (cert.equiv_eq.symm.trans ((congrArg (fun e => e.toLinearMap) action_eq).trans cert'.equiv_eq))
      subst A'
      exact congrArg (StructuralInput.mk s t rank size m A) (Subsingleton.elim cert cert')

/-- The same marked auxiliary action has a unique contracted structural certificate. -/
theorem StructuralInput.ext_of_restrictsAuxiliaryMap {a b : StructuralInput}
    {source : Boundary.ValidatedPresentation} {q : PresentationShape}
    {marking : BoundaryMarking source.shape.n}
    {L : q.LatticeCoordinates →ₗ[ℤ] source.shape.LatticeCoordinates}
    (first : a.RestrictsAuxiliaryMap source q marking L)
    (second : b.RestrictsAuxiliaryMap source q marking L) : a = b := by
  have starts := first.source_eq.trans second.source_eq.symm
  have ends := Boundary.ValidatedPresentation.ext (first.target_shape.trans second.target_shape.symm)
  refine StructuralInput.ext starts ends (first.marking_eq.trans second.marking_eq.symm) ?_
  cases a with
  | mk s t ar an am aM ac =>
    cases b with
    | mk s' t' br bn bm bM bc =>
      -- Identify both ends so the two restriction equations use the same integer coordinates.
      change s = s' at starts
      change t = t' at ends
      subst s' t'
      have source_eq : s = source := first.source_eq
      subst source
      apply heq_of_eq
      apply LinearEquiv.ext
      intro x
      apply (Function.LeftInverse.injective s.contracted.project_embed)
      exact (first.embedding_apply x).symm.trans (second.embedding_apply x)

@[simp] theorem StructuralInput.refl_pullbackEquiv (p : Boundary.ValidatedPresentation) :
    (StructuralInput.refl p).pullbackEquiv = LinearEquiv.refl ℤ _ := by
  apply LinearEquiv.toLinearMap_injective
  change ((StructuralInput.refl p).pullback.equiv.toLinearMap) = _
  rw [(StructuralInput.refl p).pullback.equiv_eq]
  exact Matrix.toLin'_one

theorem StructuralInput.comp_refl (a : StructuralInput) :
    a.comp (StructuralInput.refl a.target) rfl = a := by
  refine StructuralInput.ext rfl rfl ?_ ?_
  · apply heq_of_eq
    refine (a.comp_marking_eq (StructuralInput.refl a.target) rfl).trans ?_
    rw [refl_marking]
    -- Transporting the identity marking casts the zero vertex to the source numbering.
    change a.marking.comp ⟨.preserving, ⟨0, a.source.shape.history.base_pos⟩⟩ = a.marking
    obtain ⟨orientation, shift⟩ := a.marking
    have := shift.neZero
    cases orientation <;> simp [BoundaryMarking.comp, BoundaryMarking.vertices, Equiv.trans_apply]
  · apply heq_of_eq
    refine (a.comp_pullbackEquiv (StructuralInput.refl a.target) rfl).trans ?_
    -- Both sides of the intermediate reindexing use the target rank of a.
    change (StructuralInput.refl a.target).pullbackEquiv.trans
      ((LinearEquiv.piCongrLeft' ℤ (fun _ : Fin a.target.rank => ℤ) (finCongr rfl)).trans
        a.pullbackEquiv) = a.pullbackEquiv
    simp only [LinearEquiv.piCongrLeft'_finCongr_self, StructuralInput.refl_pullbackEquiv]
    exact LinearEquiv.ext fun _ => rfl

theorem StructuralInput.refl_comp (a : StructuralInput) :
    (StructuralInput.refl a.source).comp a rfl = a := by
  refine StructuralInput.ext rfl rfl ?_ ?_
  · apply heq_of_eq
    refine ((StructuralInput.refl a.source).comp_marking_eq a rfl).trans ?_
    rw [refl_marking]
    -- The intermediate numbering is the source numbering, so this transport is the identity.
    change (⟨.preserving, ⟨0, a.source.shape.history.base_pos⟩⟩ :
      BoundaryMarking a.source.shape.n).comp a.marking = a.marking
    rcases a.marking with ⟨orientation, shift⟩
    cases orientation <;> simp [BoundaryMarking.comp]
  · apply heq_of_eq
    refine ((StructuralInput.refl a.source).comp_pullbackEquiv a rfl).trans ?_
    -- The intermediate coordinates come from the source rank of a.
    change a.pullbackEquiv.trans
      ((LinearEquiv.piCongrLeft' ℤ (fun _ : Fin a.source.rank => ℤ) (finCongr rfl)).trans
        (StructuralInput.refl a.source).pullbackEquiv) = a.pullbackEquiv
    simp only [LinearEquiv.piCongrLeft'_finCongr_self, StructuralInput.refl_pullbackEquiv]
    exact LinearEquiv.ext fun _ => rfl

theorem StructuralInput.refl_comp_of_source_eq (a : StructuralInput) {p : Boundary.ValidatedPresentation}
    (same : a.source = p) : (StructuralInput.refl p).comp a same = a := by
  subst p
  exact a.refl_comp

theorem StructuralInput.comp_refl_of_target_eq (a : StructuralInput) {p : Boundary.ValidatedPresentation}
    (same : p = a.target) : a.comp (StructuralInput.refl p) same = a := by
  subst p
  exact a.comp_refl

/-- Composition of computed pullbacks and directed markings is associative. -/
theorem StructuralInput.comp_assoc (a b c : StructuralInput)
    (ab : b.source = a.target) (bc : c.source = b.target) :
    (a.comp b ab).comp c bc = a.comp (b.comp c bc) ab := by
  refine StructuralInput.ext rfl rfl ?_ ?_
  · apply heq_of_eq
    refine ((a.comp b ab).comp_marking_eq c bc).trans ?_
    refine Eq.trans ?_ (a.comp_marking_eq (b.comp c bc) ab).symm
    rw [a.comp_marking_eq b ab, b.comp_marking_eq c bc]
    let h := (congrArg (fun p : Boundary.ValidatedPresentation => p.shape.n) ab).trans a.sameBoundarySize
    let g := (congrArg (fun p : Boundary.ValidatedPresentation => p.shape.n) bc).trans b.sameBoundarySize
    -- Express the nested transport in terms of the two intermediate boundary sizes.
    change (a.marking.comp (b.marking.transport h)).comp (c.marking.transport (g.trans h)) =
      a.marking.comp ((b.marking.comp (c.marking.transport g)).transport h)
    rw [BoundaryMarking.comp_assoc, BoundaryMarking.transport_comp, BoundaryMarking.transport_transport]
  · apply heq_of_eq
    let e := LinearEquiv.piCongrLeft' ℤ (fun _ => ℤ)
      (finCongr (congrArg Boundary.ValidatedPresentation.rank ab))
    let f := LinearEquiv.piCongrLeft' ℤ (fun _ => ℤ)
      (finCongr (congrArg Boundary.ValidatedPresentation.rank bc))
    have left := (a.comp b ab).comp_pullbackEquiv c bc
    have right := a.comp_pullbackEquiv (b.comp c bc) ab
    exact left.trans
      ((congrArg (fun g => c.pullbackEquiv.trans (f.trans g)) (a.comp_pullbackEquiv b ab)).trans
        ((LinearEquiv.ext fun _ => rfl :
          c.pullbackEquiv.trans (f.trans (b.pullbackEquiv.trans (e.trans a.pullbackEquiv))) =
            (c.pullbackEquiv.trans (f.trans b.pullbackEquiv)).trans (e.trans a.pullbackEquiv)).trans
          ((congrArg (fun g => g.trans (e.trans a.pullbackEquiv)) (b.comp_pullbackEquiv c bc).symm).trans
            right.symm)))

/-- Equality of two pairs of structural actions respects their composition. -/
theorem StructuralInput.comp_congr {a a' b b' : StructuralInput} (left : a = a') (right : b = b')
    (h : b.source = a.target) (h' : b'.source = a'.target) : a.comp b h = a'.comp b' h' := by
  subst a' b'
  rfl

/-- A structural action followed by its inverse restores the complete source certificate. -/
theorem StructuralInput.comp_symm (a : StructuralInput) :
    a.comp a.symm rfl = StructuralInput.refl a.source := by
  refine StructuralInput.ext rfl rfl ?_ ?_
  · apply heq_of_eq
    refine (a.comp_marking_eq a.symm rfl).trans ?_
    rw [a.symm_marking, refl_marking]
    -- The intermediate boundary of the inverse is the target boundary of a.
    change a.marking.comp ((a.marking.symm.transport a.sameBoundarySize.symm).transport a.sameBoundarySize) = _
    rw [BoundaryMarking.transport_transport]
    exact a.marking.comp_symm a.source.shape.history.base_pos
  · apply heq_of_eq
    refine (a.comp_pullbackEquiv a.symm rfl).trans ?_
    -- The source of a.symm is the target of a, so the reindexing uses the same rank.
    change a.symm.pullbackEquiv.trans
      ((LinearEquiv.piCongrLeft' ℤ (fun _ : Fin a.target.rank => ℤ) (finCongr rfl)).trans
        a.pullbackEquiv) = (StructuralInput.refl a.source).pullbackEquiv
    rw [LinearEquiv.piCongrLeft'_finCongr_self, LinearEquiv.refl_trans,
      StructuralInput.symm_pullbackEquiv, StructuralInput.refl_pullbackEquiv]
    exact LinearEquiv.ext fun x => a.pullbackEquiv.apply_symm_apply x

/-- Cancelling an appended certificate restores the original action with its exact marking. -/
theorem StructuralInput.comp_cancel_right (a b : StructuralInput) (adjacent : b.source = a.target) :
    (a.comp b adjacent).comp b.symm rfl = a := by
  refine (a.comp_assoc b b.symm adjacent rfl).trans ?_
  refine (StructuralInput.comp_congr rfl b.comp_symm adjacent adjacent).trans ?_
  exact a.comp_refl_of_target_eq adjacent

@[simp] theorem StructuralInput.symm_symm (a : StructuralInput) : a.symm.symm = a := by
  refine StructuralInput.ext rfl rfl ?_ ?_
  · apply heq_of_eq
    refine a.symm.symm_marking.trans ?_
    rw [a.symm_marking]
    -- The inverse reverses the equality between the two numbering sizes.
    change ((a.marking.symm.transport a.sameBoundarySize.symm).symm.transport a.sameBoundarySize) = a.marking
    simp only [BoundaryMarking.symm_transport, BoundaryMarking.symm_symm, BoundaryMarking.transport_transport]
    rfl
  · apply heq_of_eq
    exact a.symm.symm_pullbackEquiv.trans
      ((congrArg LinearEquiv.symm a.symm_pullbackEquiv).trans a.pullbackEquiv.symm_symm)

/-- A structural certificate that composes on the right to the identity is the inverse. -/
theorem StructuralInput.eq_symm_of_comp_eq_refl (a b : StructuralInput) (adjacent : b.source = a.target)
    (identity : a.comp b adjacent = StructuralInput.refl a.source) : b = a.symm := by
  have atSource : b.symm.source = a.source :=
    (congrArg StructuralInput.target identity)
  have eq := (b.symm.refl_comp_of_source_eq atSource).symm.trans
    ((StructuralInput.comp_congr identity rfl rfl atSource).symm.trans (a.comp_cancel_right b adjacent))
  exact b.symm_symm.symm.trans (congrArg StructuralInput.symm eq)

/-- Restriction of the identity auxiliary map on the same presentation is the identity certificate. -/
theorem StructuralInput.AuxiliaryRestriction.identity_input {source : Boundary.ValidatedPresentation}
    (step : StructuralInput.AuxiliaryRestriction source source.shape (LinearEquiv.refl ℤ _)
      ⟨.preserving, ⟨0, source.shape.history.base_pos⟩⟩) : step.input = StructuralInput.refl source := by
  have identity : (StructuralInput.refl source).RestrictsAuxiliaryMap source source.shape
      ⟨.preserving, ⟨0, source.shape.history.base_pos⟩⟩ (LinearEquiv.refl ℤ _).toLinearMap := by
    refine ⟨rfl, rfl, HEq.rfl, fun x => ?_⟩
    rw [StructuralInput.refl_pullbackEquiv]
    rfl
  exact StructuralInput.ext_of_restrictsAuxiliaryMap step.restriction identity

/-- Inverting a composed certificate reverses composition. -/
theorem StructuralInput.symm_comp (first second : StructuralInput) (adjacent : second.source = first.target) :
    (first.comp second adjacent).symm = second.symm.comp first.symm adjacent.symm := by
  refine StructuralInput.ext (a := (first.comp second adjacent).symm)
    (b := second.symm.comp first.symm adjacent.symm) rfl rfl ?_ ?_
  · apply heq_of_eq
    refine (first.comp second adjacent).symm_marking.trans ?_
    refine Eq.trans ?_ (second.symm.comp_marking_eq first.symm adjacent.symm).symm
    rw [first.comp_marking_eq second adjacent, first.symm_marking, second.symm_marking]
    let mid := (congrArg (fun p : Boundary.ValidatedPresentation => p.shape.n) adjacent).trans first.sameBoundarySize
    let total := second.sameBoundarySize.trans mid
    let back := (congrArg (fun p : Boundary.ValidatedPresentation => p.shape.n) adjacent.symm).trans
      second.sameBoundarySize.symm
    -- In the reverse order, the common numbering runs from the old middle to the old target.
    change ((first.marking.comp (second.marking.transport mid)).symm.transport total.symm) =
      (second.marking.symm.transport second.sameBoundarySize.symm).comp
        ((first.marking.symm.transport first.sameBoundarySize.symm).transport back)
    simp only [BoundaryMarking.symm_comp, BoundaryMarking.symm_transport, BoundaryMarking.transport_comp,
      BoundaryMarking.transport_transport]
  · apply heq_of_eq
    let e := LinearEquiv.piCongrLeft' ℤ (fun _ => ℤ) (finCongr (congrArg Boundary.ValidatedPresentation.rank adjacent))
    let back := LinearEquiv.piCongrLeft' ℤ (fun _ => ℤ)
      (finCongr (congrArg Boundary.ValidatedPresentation.rank adjacent.symm))
    have reverse : (second.pullbackEquiv.trans (e.trans first.pullbackEquiv)).symm =
        first.symm.pullbackEquiv.trans (back.trans second.symm.pullbackEquiv) := by
      rw [first.symm_pullbackEquiv, second.symm_pullbackEquiv]
      apply LinearEquiv.ext
      intro x
      rfl
    have firstAction := (first.comp second adjacent).symm_pullbackEquiv
    have reversedAction := congrArg (fun g : (Fin second.target.rank → ℤ) ≃ₗ[ℤ] (Fin first.source.rank → ℤ) =>
      g.symm) (first.comp_pullbackEquiv second adjacent)
    have secondAction := second.symm.comp_pullbackEquiv first.symm adjacent.symm
    exact firstAction.trans (reversedAction.trans (reverse.trans secondAction.symm))

@[simp] theorem StructuralInput.symm_refl (p : Boundary.ValidatedPresentation) :
    (StructuralInput.refl p).symm = StructuralInput.refl p := by
  refine StructuralInput.ext (a := (StructuralInput.refl p).symm) (b := StructuralInput.refl p) rfl rfl ?_ ?_
  · exact heq_of_eq ((StructuralInput.refl p).symm_hasIdentityMarking rfl)
  · apply heq_of_eq
    exact ((StructuralInput.refl p).symm_pullbackEquiv.trans
      (congrArg (fun g : (Fin p.rank → ℤ) ≃ₗ[ℤ] (Fin p.rank → ℤ) => g.symm)
        (StructuralInput.refl_pullbackEquiv p))).trans (StructuralInput.refl_pullbackEquiv p).symm

/-- Failed checks of the two presentations or their specified matrix and marking. -/
inductive StructuralInput.Error
  | source (error : Boundary.PresentationError)
  | target (error : Boundary.PresentationError)
  | differentBoundarySizes
  | differentRanks
  | auxiliaryDoesNotRestrict
  | generatorPullbackMismatch
  | badOrientation
  | shiftOutOfRange
  | wrongMatrixSize
  | pullback (error : BoundaryPullback.Error)
  deriving DecidableEq, Repr

private def StructuralInput.Error.ofDecode : RawInput.DecodeError → StructuralInput.Error
  | .badOrientation => .badOrientation
  | .shiftOutOfRange => .shiftOutOfRange
  | .wrongMatrixSize => .wrongMatrixSize

/-- Validate exactly the finite structural conditions for a candidate signed pullback.
Admissibility supplies an additional mathematical hypothesis for general descent. -/
def RawInput.validateStructure (raw : RawInput) : Except StructuralInput.Error StructuralInput := do
  let source ← raw.source.validate.mapError .source
  let target ← raw.target.validate.mapError .target
  if sameBoundarySize : target.shape.n = source.shape.n then
    if sameRank : target.rank = source.rank then
      let (marking, matrix) ← (raw.decodePullback source.shape.n source.rank).mapError
        StructuralInput.Error.ofDecode
      let t : Boundary.Coordinates target.shape source.rank := sameRank ▸ target.contracted
      let checked ← (BoundaryPullback.validate source.contracted.gram t.gram
        (fun j => source.contracted.boundaryAt (marking.vertices (finCongr sameBoundarySize j)))
        t.boundaryAt matrix).mapError .pullback
      return ⟨source, target, sameRank, sameBoundarySize, marking, matrix, checked⟩
    else
      throw .differentRanks
  else
    throw .differentBoundarySizes

private def certifyAuxiliaryMatrix (source target : Boundary.ValidatedPresentation) (q : PresentationShape)
    (same : target.shape = q) (size : target.shape.n = source.shape.n) (rank : target.rank = source.rank)
    (marking : BoundaryMarking source.shape.n) (A : Matrix (Fin source.rank) (Fin source.rank) ℤ) :
    Except StructuralInput.Error {step : StructuralInput // step.source = source ∧ step.target.shape = q} := do
  let t : Boundary.Coordinates target.shape source.rank := rank ▸ target.contracted
  let checked ← (BoundaryPullback.validate source.contracted.gram t.gram
    (fun j => source.contracted.boundaryAt (marking.vertices (finCongr size j)))
    t.boundaryAt A).mapError .pullback
  return ⟨⟨source, target, rank, size, marking, A, checked⟩, rfl, same⟩

private def validateAuxiliaryMoveAtRank (source target : Boundary.ValidatedPresentation) (q : PresentationShape)
    (same : target.shape = q) (size : target.shape.n = source.shape.n) (rank : target.rank = source.rank)
    (marking : BoundaryMarking source.shape.n)
    (L : target.shape.LatticeCoordinates →ₗ[ℤ] source.shape.LatticeCoordinates) :
    Except StructuralInput.Error {step : StructuralInput // step.source = source ∧ step.target.shape = q} := do
  let t : Boundary.Coordinates target.shape source.rank := rank ▸ target.contracted
  let some A := source.contracted.restrictionMatrix t L | throw .auxiliaryDoesNotRestrict
  certifyAuxiliaryMatrix source target q same size rank marking A

/-- Check the independently computed restriction of an auxiliary move. -/
def StructuralInput.validateAuxiliaryMove (source : Boundary.ValidatedPresentation)
    (q : PresentationShape) (size : q.n = source.shape.n) (marking : BoundaryMarking source.shape.n)
    (L : q.LatticeCoordinates →ₗ[ℤ] source.shape.LatticeCoordinates) :
    Except StructuralInput.Error {step : StructuralInput // step.source = source ∧ step.target.shape = q} := do
  let ⟨target, same⟩ ← q.validate.mapError .target
  let hn : target.shape.n = source.shape.n := (congrArg PresentationShape.n same).trans size
  if rank : target.rank = source.rank then
    validateAuxiliaryMoveAtRank source target q same hn rank marking (same.symm ▸ L)
  else
    throw .differentRanks

private theorem reindex_embedding {p : PresentationShape} {d e : ℕ} (same : d = e)
    (C : Boundary.Coordinates p d) (x : Fin d → ℤ) :
    (same ▸ C : Boundary.Coordinates p e).embedding
      ((LinearEquiv.piCongrLeft' ℤ (fun _ => ℤ) (finCongr same)) x) = C.embedding x := by
  subst e
  rfl

/-- Successful checking recovers the marked restriction of the auxiliary map. -/
theorem StructuralInput.validateAuxiliaryMove_sound {source : Boundary.ValidatedPresentation}
    {q : PresentationShape} {size : q.n = source.shape.n} {marking : BoundaryMarking source.shape.n}
    {L : q.LatticeCoordinates →ₗ[ℤ] source.shape.LatticeCoordinates}
    {out : {a : StructuralInput // a.source = source ∧ a.target.shape = q}}
    (checked : StructuralInput.validateAuxiliaryMove source q size marking L = .ok out) :
    out.val.RestrictsAuxiliaryMap source q marking L := by
  unfold StructuralInput.validateAuxiliaryMove at checked
  cases decoded : q.validate with
  | error err => simp only [decoded, Except.mapError, bind, Except.bind] at checked; cases checked
  | ok result =>
    obtain ⟨target, same⟩ := result
    subst q
    simp only [decoded, Except.mapError, bind, Except.bind] at checked
    split at checked
    · rename_i rank
      unfold validateAuxiliaryMoveAtRank at checked
      dsimp only at checked
      let t : Boundary.Coordinates target.shape source.rank := rank ▸ target.contracted
      cases rows : source.contracted.restrictionMatrix t L with
      | none => rw [rows] at checked; cases checked
      | some A =>
        rw [rows] at checked
        unfold certifyAuxiliaryMatrix at checked
        dsimp only at checked
        let boundary (j : Fin target.shape.n) :=
          source.contracted.boundaryAt (marking.vertices (finCongr size j))
        cases certificate : BoundaryPullback.validate source.contracted.gram t.gram boundary t.boundaryAt A with
        | error err =>
          dsimp only [t, boundary] at certificate
          simp only [certificate, Except.mapError, bind, Except.bind] at checked
          cases checked
        | ok valid =>
          dsimp only [t, boundary] at certificate
          simp only [certificate, Except.mapError, bind, Except.bind, pure, Except.pure] at checked
          cases Except.ok.inj checked
          refine ⟨rfl, rfl, HEq.rfl, fun x => ?_⟩
          let E := LinearEquiv.piCongrLeft' ℤ (fun _ => ℤ) (finCongr rank)
          have evaluation := (source.contracted.restrictionMatrix_eq_some t L A).mp rows (E x)
          rw [reindex_embedding rank target.contracted x] at evaluation
          exact evaluation.trans (congrArg source.contracted.embedding
            ((LinearMap.congr_fun valid.equiv_eq (E x)).symm))
    · cases checked

/-- If the supplied auxiliary action restricts to a structural certificate,
independent verification recovers that certificate and its exact matrix. -/
theorem StructuralInput.validateAuxiliaryMove_eq_ok (input : StructuralInput)
    {q : PresentationShape} (shape : input.target.shape = q)
    (size : q.n = input.source.shape.n)
    (L : q.LatticeCoordinates →ₗ[ℤ] input.source.shape.LatticeCoordinates)
    (embedded : ∀ x : Fin input.target.rank → ℤ,
      L ((shape ▸ input.target.contracted : Boundary.Coordinates q input.target.rank).embedding x) =
        input.source.contracted.embedding (input.pullbackEquiv x)) :
    StructuralInput.validateAuxiliaryMove input.source q size input.marking L = .ok ⟨input, rfl, shape⟩ := by
  subst q
  let source := input.source
  let target := input.target
  let t : Boundary.Coordinates target.shape source.rank := input.sameRank ▸ target.contracted
  have contained : source.contracted.restrictionMatrix t L = some input.matrix := by
    apply (source.contracted.restrictionMatrix_eq_some t L input.matrix).mpr
    let C := LinearEquiv.piCongrLeft' ℤ (fun _ => ℤ) (finCongr input.sameRank)
    intro x
    obtain ⟨y, rfl⟩ := C.surjective x
    rw [reindex_embedding input.sameRank target.contracted y]
    have matrix := LinearMap.congr_fun input.pullback.equiv_eq (C y)
    exact (embedded y).trans (congrArg source.contracted.embedding matrix)
  unfold StructuralInput.validateAuxiliaryMove
  have validated : input.target.shape.validate = .ok ⟨input.target, rfl⟩ := input.target.shape_validate
  simp only [validated, Except.mapError, bind, Except.bind]
  rw [dite_eq_left input.sameRank]
  let field (j : Fin target.shape.n) :=
    source.contracted.boundaryAt (input.marking.vertices (finCongr input.sameBoundarySize j))
  have matrixChecked : BoundaryPullback.validate source.contracted.gram t.gram field t.boundaryAt input.matrix =
      .ok input.pullback := BoundaryPullback.validate_eq_ok input.pullback
  unfold validateAuxiliaryMoveAtRank
  dsimp only
  rw [contained]
  unfold certifyAuxiliaryMatrix
  dsimp only
  dsimp only [source, target, t, field] at matrixChecked
  simp only [matrixChecked, Except.mapError, bind, Except.bind, pure, Except.pure]

/-- Checking the inverse auxiliary equivalence recovers the inverse contracted action. -/
theorem StructuralInput.RestrictsAuxiliaryMap.validateInverse {a : StructuralInput}
    {source : Boundary.ValidatedPresentation} {q r : PresentationShape}
    {marking : BoundaryMarking source.shape.n}
    {L : q.LatticeCoordinates ≃ₗ[ℤ] source.shape.LatticeCoordinates}
    (forward : a.RestrictsAuxiliaryMap source q marking L.toLinearMap)
    (restored : r = source.shape) (size : r.n = a.target.shape.n)
    (back : BoundaryMarking a.target.shape.n) (signed : HEq back marking.symm)
    (K : r.LatticeCoordinates →ₗ[ℤ] a.target.shape.LatticeCoordinates)
    (inverse : HEq K L.symm.toLinearMap) :
    StructuralInput.validateAuxiliaryMove a.target r size back K =
      .ok ⟨a.symm, rfl, (congrArg Boundary.ValidatedPresentation.shape forward.source_eq).trans restored.symm⟩ := by
  have same := a.symm_marking_heq
    (congrArg (fun p : Boundary.ValidatedPresentation => p.shape.n) forward.source_eq) forward.marking_eq
  have inverseMark : a.symm.marking = back := eq_of_heq (same.trans signed.symm)
  let shape : a.symm.target.shape = r :=
    (congrArg Boundary.ValidatedPresentation.shape forward.source_eq).trans restored.symm
  refine (congrArg (fun m => StructuralInput.validateAuxiliaryMove a.target r size m K) inverseMark.symm).trans ?_
  refine a.symm.validateAuxiliaryMove_eq_ok shape size K ?_
  obtain ⟨source_eq, target_shape, _, embedding⟩ := forward
  subst source q r
  -- The inverse has the original source as target, and the endpoint casts are reflexive.
  change ∀ x : Fin a.source.rank → ℤ,
    K (a.source.contracted.embedding x) = a.target.contracted.embedding (a.symm.pullbackEquiv x)
  intro x
  have image := embedding (a.pullbackEquiv.symm x)
  change L (a.target.contracted.embedding (a.pullbackEquiv.symm x)) =
    a.source.contracted.embedding (a.pullbackEquiv (a.pullbackEquiv.symm x)) at image
  rw [LinearEquiv.apply_symm_apply] at image
  rw [eq_of_heq inverse, a.symm_pullbackEquiv, ← image]
  exact L.symm_apply_apply _

/-- The finite restriction checker recovers an exact isometry of the
contracted lattices when its action is induced by the supplied auxiliary map. -/
theorem StructuralInput.validateAuxiliaryMove_ofEquiv {q : PresentationShape}
    (source : Boundary.ValidatedPresentation) (charges : q.HasRankTwoCharges)
    (size : q.n = source.shape.n) (marking : BoundaryMarking source.shape.n)
    (L : q.LatticeCoordinates ≃ₗ[ℤ] source.shape.LatticeCoordinates)
    (t : Boundary.Coordinates q source.rank) (computed : Boundary.coordinates q = .ok ⟨source.rank, t⟩)
    (R : (Fin source.rank → ℤ) ≃ₗ[ℤ] (Fin source.rank → ℤ))
    (pairing : ∀ x y, source.contracted.gram.toBilin' (R x) (R y) = t.gram.toBilin' x y)
    (boundary : ∀ i, R (t.boundaryAt i) =
      source.contracted.boundaryAt (marking.vertices (finCongr size i)))
    (embedded : ∀ x, source.contracted.embedding (R x) = L (t.embedding x)) :
    ∃ step : StructuralInput.AuxiliaryRestriction source q L marking,
      StructuralInput.validateAuxiliaryMove source q size marking L.toLinearMap =
        .ok ⟨step.input, step.restriction.source_eq, step.restriction.target_shape⟩ := by
  let target : Boundary.ValidatedPresentation := ⟨q, source.rank, t, computed, charges⟩
  let step := StructuralInput.ofLinearEquiv source target rfl size marking R pairing boundary
  have action : step.pullbackEquiv = R := StructuralInput.ofLinearEquiv_pullbackEquiv
  have restriction (x : Fin target.rank → ℤ) : L (t.embedding x) = source.contracted.embedding (step.pullbackEquiv x) :=
    (embedded x).symm.trans (congrArg source.contracted.embedding (LinearEquiv.congr_fun action x).symm)
  exact ⟨⟨step, rfl, rfl, HEq.rfl, restriction⟩, step.validateAuxiliaryMove_eq_ok rfl size L.toLinearMap restriction⟩

/-- A lattice isometry that reindexes the marked history succeeds under the
independent restriction checker, including its prescribed boundary marking. -/
theorem StructuralInput.validateAuxiliaryMove_of_reindexing {q : PresentationShape}
    (source : Boundary.ValidatedPresentation) (charges : q.HasRankTwoCharges)
    (size : q.n = source.shape.n) (marking : BoundaryMarking source.shape.n)
    (L : q.LatticeCoordinates ≃ₗ[ℤ] source.shape.LatticeCoordinates)
    (isometry : ∀ x y, (source.shape.fan.gram source.shape.labels.size).toBilin' (L x) (L y) =
      (q.fan.gram q.labels.size).toBilin' x y)
    (rank : q.fan.rays.size - 2 + q.labels.size = source.shape.fan.rays.size - 2 + source.shape.labels.size)
    (rename : Equiv.Perm ℕ)
    (minimum : ∀ j : Fin source.shape.n, rename j.val = (marking.vertices.symm j).val)
    (history : List.Forall₂ (Boundary.Insertion.ReindexedBy rename)
      source.shape.history.reverseInsertions q.history.reverseInsertions)
    (marked : (source.shape.markedBoundaryClasses.map (Prod.map rename L.symm)).Perm q.markedBoundaryClasses) :
    ∃ step : StructuralInput.AuxiliaryRestriction source q L marking,
      StructuralInput.validateAuxiliaryMove source q size marking L.toLinearMap =
        .ok ⟨step.input, step.restriction.source_eq, step.restriction.target_shape⟩ := by
  let J := L.symm.toLinearMap
  have inverse_pairing x y : (q.fan.gram q.labels.size).toBilin' (J x) (J y) =
      (source.shape.fan.gram source.shape.labels.size).toBilin' x y := by
    change (q.fan.gram q.labels.size).toBilin' (L.symm x) (L.symm y) = _
    rw [← isometry, L.apply_symm_apply, L.apply_symm_apply]
  obtain ⟨t, computed, boundaries, exceptionals⟩ :=
    Boundary.coordinates_transport_reindexed J inverse_pairing rank rename history marked source.contraction_eq
  have related : t.exceptional.map (Prod.map rename.symm L) = source.contracted.exceptional := by
    rw [← exceptionals, List.map_map]
    nth_rewrite 2 [← List.map_id source.contracted.exceptional]
    apply List.map_congr_left
    intro x _
    exact Prod.ext (rename.symm_apply_apply _) (L.apply_symm_apply _)
  let R := source.contracted.restrictEquivalence t L isometry rename.symm related
  let index := (finCongr size).trans marking.vertices
  have minimum_index (j : Fin source.shape.n) : rename j.val = (index.symm j).val := minimum j
  have boundary (i : Fin q.n) : R.val (t.boundaryAt i) = source.contracted.boundaryAt (index i) := by
    apply Function.LeftInverse.injective source.contracted.project_embed
    rw [R.property, Boundary.coordinates_boundaryClasses_reindexed source.contraction_eq computed
      J rename index minimum_index boundaries i]
    exact L.apply_symm_apply _
  exact StructuralInput.validateAuxiliaryMove_ofEquiv source charges size marking L t computed R.val
    (source.contracted.restrictEquivalence_pairing t L isometry rename.symm related) boundary R.property

/-- Reconstruct the raw endpoints, row-major matrix and directed marking. -/
def StructuralInput.toRaw (input : StructuralInput) : RawInput :=
  ⟨input.source.shape.toRaw, input.target.shape.toRaw, input.matrix.toRows,
    input.marking.orientation.sign, input.marking.shift.val⟩

/-- A serialized structural certificate is recovered by the finite validator. -/
theorem StructuralInput.validate_toRaw (input : StructuralInput) :
    input.toRaw.validateStructure = .ok input := by
  unfold RawInput.validateStructure
  simp only [StructuralInput.toRaw, input.source.validate_toRaw, input.target.validate_toRaw,
    Except.mapError, bind, Except.bind, dite_eq_left input.sameBoundarySize,
    dite_eq_left input.sameRank, RawInput.decodePullback_rows]
  rw [BoundaryPullback.validate_eq_ok input.pullback]
  cases input
  rfl

/-- Successful structural validation preserves the supplied endpoints, integer matrix and sign. -/
theorem RawInput.validateStructure_serializes {raw : RawInput} {input : StructuralInput}
    (checked : raw.validateStructure = .ok input) : input.toRaw = raw := by
  unfold validateStructure at checked
  cases source : raw.source.validate with
  | error err => simp [source, Except.mapError, bind, Except.bind] at checked
  | ok s =>
    cases target : raw.target.validate with
    | error err => simp [source, target, Except.mapError, bind, Except.bind] at checked
    | ok t =>
      simp only [source, target, Except.mapError, bind, Except.bind] at checked
      split at checked
      · rename_i n
        split at checked
        · rename_i rank
          cases decoded : raw.decodePullback s.shape.n s.rank with
          | error err => simp [decoded] at checked
          | ok fields =>
            obtain ⟨marking, A⟩ := fields
            simp only [decoded] at checked
            let tc : Boundary.Coordinates t.shape s.rank := rank ▸ t.contracted
            cases verified : BoundaryPullback.validate s.contracted.gram tc.gram
                (fun j => s.contracted.boundaryAt (marking.vertices (finCongr n j))) tc.boundaryAt A with
            | error err =>
              dsimp only [tc] at verified
              simp only [verified] at checked
              cases checked
            | ok cert =>
              dsimp only [tc] at verified
              simp only [verified] at checked
              cases checked
              obtain ⟨matrix, direction, shift⟩ := RawInput.decodePullback_serializes decoded
              cases raw
              simp only [StructuralInput.toRaw, RawInput.mk.injEq]
              exact ⟨RawPresentation.validate_serializes source, RawPresentation.validate_serializes target,
                matrix, direction, shift⟩
        · cases checked
      · cases checked

end ClusterFactorization
