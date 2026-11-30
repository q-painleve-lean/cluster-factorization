/-
Copyright (c) 2026 The ClusterFactorization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ClusterFactorization contributors
-/

module

public import ClusterFactorization.Geometry.Toric.Algebraic.Lattice.Mutation.Pairing
public import ClusterFactorization.Algebra.Cluster.Factorization.Move.StarSubdivision
public import ClusterFactorization.Algebra.Cluster.Factorization.Move.Equivalences
public import ClusterFactorization.Algebra.Cluster.Factorization.Move.History
public import ClusterFactorization.Algebra.Cluster.Factorization.Move.Mutation

/-!
# Independent replay of basic moves

The interpretation follows the supplied word and uses the coordinate
certificates attached to the individual operations.
-/

public section

namespace ClusterFactorization

/-- A move uses ray vectors, rather than positions that can change after a subdivision.
A label index is evaluated in the current presentation. -/
inductive Move
  | star (tail head : ℤ × ℤ)
  | unstar (ray : ℤ × ℤ)
  | mutate (label : ℕ)
  | reframe (matrix : Matrix (Fin 2) (Fin 2) ℤ)
  | relabel (permutation : Array ℕ)
  | reverseOrientation
  | rotateBoundary (shift : ℕ)
  | rotateRays (shift : ℕ)
  | reorderHistory (steps : Array ℕ)

/-- Encode the star at an edge in the ray-vector format used by replay. -/
def Move.starAt (shape : PresentationShape) (edge : Fin shape.cycle.vertices.length) : Move :=
  .star shape.fan.rays[shape.rayOfVertex edge] shape.fan.rays[shape.rayOfVertex (finRotate _ edge)]

/-- An error in interpreting a move or in composing the checked results. -/
inductive MoveError
  | invalidStart (error : Boundary.PresentationError)
  | invalidIsometry (error : InputError)
  | invalidStructure (error : StructuralInput.Error)
  | absentEdge
  | absentRay
  | absentLabel
  | badShift
  | unstar (error : PresentationShape.UnstarError)
  | mutation (error : PresentationShape.MutationError)
  | equivalence (error : PresentationShape.EquivalenceError)
  | historyOrder (error : PresentationShape.HistoryOrderError)
  | inconsistentIntermediate
  deriving DecidableEq, Repr

private def interpretUnstar (p : PresentationShape) (ray : ℤ × ℤ) : Except MoveError ValidInput := do
  let some i := (List.finRange p.fan.rays.size).find? (fun i => p.fan.rays[i] == ray) | throw .absentRay
  let r ← (p.unstarSubdivide i).mapError .unstar
  r.validatePullback.mapError .invalidIsometry

private def findStarEdge (p : PresentationShape) (tail head : ℤ × ℤ) :
    Option (Fin p.cycle.vertices.length) :=
  (List.finRange p.cycle.vertices.length).find? fun i =>
    p.fan.rays[p.rayOfVertex i] == tail && p.fan.rays[p.rayOfVertex (finRotate _ i)] == head

/-- Execute and check one move from the current standard coordinates. -/
def Move.interpret (data : CoordinateData) (move : Move) : Except MoveError ValidInput :=
  let p := data.shape
  match move with
  | .star tail head => do
    let some edge := findStarEdge p tail head | throw .absentEdge
    return (PresentationShape.starStep data edge).input
  | .unstar ray => interpretUnstar p ray
  | .mutate label => do
    if h : label < p.labels.size then
      let r ← (p.mutate ⟨label, h⟩).mapError .mutation
      return (r.auxiliaryPullback.minimalStep ⟨data, rfl⟩).input
    else
      throw .absentLabel
  | .reframe matrix => (p.reframe matrix).mapError .equivalence
  | .relabel permutation => (p.relabel permutation).mapError .equivalence
  | .reverseOrientation => p.reverseOrientation.mapError .equivalence
  | .rotateBoundary shift => do
    if h : shift < p.n then
      (p.rotateBoundary ⟨shift, h⟩).mapError .equivalence
    else
      throw .badShift
  | .rotateRays shift => do
    if h : shift < p.fan.rays.size then
      (p.rotateRays ⟨shift, h⟩).mapError .equivalence
    else
      throw .badShift
  | .reorderHistory steps => (p.reorderHistory steps).mapError .historyOrder

/-- Execute a basic operation in the canonical specified coordinates of a general presentation. -/
def Move.interpretStructural (source : Boundary.ValidatedPresentation) (move : Move) :
    Except MoveError {step : StructuralInput // step.source = source} :=
  let p := source.shape
  let identity : BoundaryMarking p.n := ⟨.preserving, ⟨0, p.history.base_pos⟩⟩
  match move with
  | .star tail head => do
    let some edge := findStarEdge p tail head | throw .absentEdge
    let step := PresentationShape.starStructuralStep source edge
    return ⟨step.input, step.source_eq⟩
  | .unstar ray => do
    let some i := (List.finRange p.fan.rays.size).find? (fun j => p.fan.rays[j] == ray)
      | throw .absentRay
    let result ← (p.unstarSubdivide i).mapError .unstar
    let step ← (StructuralInput.validateAuxiliaryMove source result.shape result.n_eq identity
      result.inclusion).mapError .invalidStructure
    return ⟨step.val, step.property.1⟩
  | .mutate label => do
    if h : label < p.labels.size then
      let result ← (p.mutate ⟨label, h⟩).mapError .mutation
      let step := result.auxiliaryPullback.structuralStep (source := source)
      return ⟨step.input, step.source_eq⟩
    else
      throw .absentLabel
  | .reframe matrix => (PresentationShape.reframeStructural source matrix).mapError .equivalence
  | .relabel order => (PresentationShape.relabelStructural source order).mapError .equivalence
  | .reverseOrientation => (PresentationShape.reverseOrientationStructural source).mapError .equivalence
  | .rotateBoundary shift =>
    if h : shift < p.n then
      (PresentationShape.rotateBoundaryStructural source ⟨shift, h⟩).mapError .equivalence
    else .error .badShift
  | .rotateRays shift =>
    if h : shift < p.fan.rays.size then
      .ok (PresentationShape.rotateRaysStructural source ⟨shift, h⟩)
    else .error .badShift
  | .reorderHistory steps => (PresentationShape.reorderHistoryStructural source steps).mapError .historyOrder

theorem Move.interpretStructural_reverseOrientation (start : Boundary.ValidatedPresentation) :
    Move.reverseOrientation.interpretStructural start =
      (PresentationShape.reverseOrientationStructural start).mapError MoveError.equivalence := by
  unfold Move.interpretStructural
  rfl

theorem Move.interpretStructural_rotateBoundary (start : Boundary.ValidatedPresentation)
    (shift : Fin start.shape.n) :
    (Move.rotateBoundary shift.val).interpretStructural start =
      (PresentationShape.rotateBoundaryStructural start shift).mapError MoveError.equivalence := by
  unfold Move.interpretStructural
  dsimp only
  rw [dite_eq_left shift.isLt]

theorem Move.interpretStructural_mutate (source : Boundary.ValidatedPresentation)
    {k : Fin source.shape.labels.size} {r : PresentationShape.MutationResult source.shape k}
    (computed : source.shape.mutate k = .ok r) :
    let step := r.auxiliaryPullback.structuralStep (source := source)
    (Move.mutate k.val).interpretStructural source = .ok ⟨step.input, step.source_eq⟩ := by
  dsimp only [Move.interpretStructural]
  simp only [dite_eq_left k.isLt, computed, Except.mapError, bind, Except.bind, pure, Except.pure]

theorem Move.interpretStructural_relabel (source : Boundary.ValidatedPresentation)
    (σ : Equiv.Perm (Fin source.shape.labels.size)) :
    let step := PresentationShape.relabelStructuralStep source σ
    (Move.relabel (Array.ofFn fun i => (σ i).val)).interpretStructural source =
      .ok ⟨step.input, step.source_eq⟩ := by
  have seen := PresentationShape.relabelStructural_eq source σ
  change (PresentationShape.relabelStructural source _).mapError MoveError.equivalence = _
  rw [seen]
  rfl

theorem Move.interpretStructural_reorderHistory (source : Boundary.ValidatedPresentation) (steps : Array ℕ) :
    (Move.reorderHistory steps).interpretStructural source =
      (PresentationShape.reorderHistoryStructural source steps).mapError MoveError.historyOrder := by
  unfold Move.interpretStructural
  rfl

/-- Independently replay the finite word at arbitrary rank, composing the checked pullbacks. -/
def replayStructural (source : Boundary.ValidatedPresentation) :
    List Move → Except MoveError {step : StructuralInput // step.source = source}
  | [] => .ok ⟨StructuralInput.refl source, rfl⟩
  | m :: rest => do
    let first ← m.interpretStructural source
    let tail ← replayStructural first.val.target rest
    let result := first.val.comp tail.val tail.property
    return ⟨result, first.property⟩

@[simp] theorem replayStructural_nil (source : Boundary.ValidatedPresentation) :
    replayStructural source [] = .ok ⟨StructuralInput.refl source, rfl⟩ := by
  unfold replayStructural
  rfl

/-- Replaying one move returns the structural certificate of that move. -/
theorem replayStructural_single {source : Boundary.ValidatedPresentation} {move : Move}
    {step : {a : StructuralInput // a.source = source}} (checked : move.interpretStructural source = .ok step) :
    replayStructural source [move] = .ok step := by
  simp only [replayStructural, checked, bind, Except.bind, pure, Except.pure]
  exact congrArg Except.ok (Subtype.ext step.val.comp_refl)

/-- Compose independently replayed words with their exact pullbacks and markings. -/
theorem replayStructural_append {source : Boundary.ValidatedPresentation} {words tail : List Move}
    {first : {a : StructuralInput // a.source = source}}
    {last : {a : StructuralInput // a.source = first.val.target}}
    (preceding : replayStructural source words = .ok first)
    (suffix : replayStructural first.val.target tail = .ok last) :
    replayStructural source (words ++ tail) = .ok ⟨first.val.comp last.val last.property, first.property⟩ := by
  induction words generalizing source with
  | nil =>
    change Except.ok ⟨StructuralInput.refl source, rfl⟩ = .ok first at preceding
    cases preceding
    change replayStructural source tail = .ok last at suffix
    rw [List.nil_append, suffix]
    apply congrArg Except.ok
    apply Subtype.ext
    have leftIdentity (a : StructuralInput) (p : Boundary.ValidatedPresentation) (h : a.source = p) :
        (StructuralInput.refl p).comp a h = a := by
      subst p
      exact a.refl_comp
    exact (leftIdentity _ _ last.property).symm
  | cons move rest ih =>
    cases checked : move.interpretStructural source with
    | error err =>
      simp only [replayStructural, checked, bind, Except.bind] at preceding
      cases preceding
    | ok step =>
      cases remaining : replayStructural step.val.target rest with
      | error err =>
        simp only [replayStructural, checked, remaining, bind, Except.bind] at preceding
        cases preceding
      | ok next =>
        simp only [replayStructural, checked, remaining, bind, Except.bind, pure, Except.pure] at preceding
        cases preceding
        have continuation := ih remaining suffix
        simp only [List.cons_append, replayStructural, checked, continuation, bind, Except.bind, pure, Except.pure]
        apply congrArg Except.ok
        apply Subtype.ext
        exact (step.val.comp_assoc next.val last.val next.property last.property).symm

/-- A directed-marking-preserving word and its certified auxiliary action. -/
structure AuxiliaryReplay (source : Boundary.ValidatedPresentation) (q : PresentationShape)
    (L : q.LatticeCoordinates ≃ₗ[ℤ] source.shape.LatticeCoordinates) (word : List Move) where
  step : StructuralInput.AuxiliaryRestriction source q L ⟨.preserving, ⟨0, source.shape.history.base_pos⟩⟩
  replayed : replayStructural source word = .ok ⟨step.input, step.source_eq⟩
  admissible : step.input.Admissible

/-- Replay one certified mutation in the specified lattice. -/
def mutationReplayStructural (source : Boundary.ValidatedPresentation) {k : Fin source.shape.labels.size}
    {r : PresentationShape.MutationResult source.shape k} (computed : source.shape.mutate k = .ok r) :
    AuxiliaryReplay source r.shape r.auxiliaryPullback.equivalence [.mutate k.val] :=
  ⟨r.auxiliaryPullback.structuralStep (source := source),
    replayStructural_single (Move.interpretStructural_mutate source computed), r.auxiliaryPullback.structuralStep_admissible⟩

/-- Validate the starting presentation and independently replay a finite word. -/
def replay (start : RawPresentation) (word : List Move) : Except MoveError StructuralInput := do
  let source ← start.validate.mapError .invalidStart
  return (← replayStructural source word).val

/-- The replay recovers the submitted presentation, full matrix and signed marking. -/
def StructuralInput.Realizes (input : StructuralInput) (word : List Move) : Prop :=
  ∃ result, replayStructural input.source word = .ok result ∧ result.val.toRaw = input.toRaw

/-- Replay the certified change of boundary insertion order. -/
theorem Move.interpret_reorderHistory (source : CoordinateData) {steps : Array ℕ} {out : ValidInput}
    (checked : source.shape.reorderHistory steps = .ok out) :
    (Move.reorderHistory steps).interpret source = .ok out :=
  congrArg (fun result => result.mapError MoveError.historyOrder) checked

/-- A checked presentation always admits the reflected orientation. -/
theorem Move.interpret_reverseOrientation_succeeds (source : CoordinateData) :
    ∃ action, Move.reverseOrientation.interpret source = .ok action ∧ action.source = source := by
  obtain ⟨action, checked, same⟩ := PresentationShape.reverseOrientation_succeeds source
  exact ⟨action, congrArg (fun out => out.mapError MoveError.equivalence) checked, same⟩

theorem Move.interpret_reverseOrientation_marking {data : CoordinateData} {result : ValidInput}
    (checked : Move.reverseOrientation.interpret data = .ok result) :
    HEq result.marking (⟨.reversing, ⟨0, data.shape.history.base_pos⟩⟩ : BoundaryMarking data.shape.n) :=
  PresentationShape.reverseOrientation_marking (except_of_mapError_ok checked)

/-- Interpreting a second reflection recovers the inverse of the checked action. -/
theorem Move.interpret_reverseOrientation_inverse {data : CoordinateData} {result : ValidInput}
    (checked : Move.reverseOrientation.interpret data = .ok result) :
    Move.reverseOrientation.interpret result.target = .ok result.symm :=
  congrArg (fun value => value.mapError MoveError.equivalence)
    (PresentationShape.reverseOrientation_inverse (except_of_mapError_ok checked))

/-- A boundary rotation in range can always be replayed from checked coordinates. -/
theorem Move.interpret_rotateBoundary_succeeds (source : CoordinateData) (shift : Fin source.shape.n) :
    ∃ action, (Move.rotateBoundary shift.val).interpret source = .ok action ∧ action.source = source := by
  obtain ⟨action, checked, same⟩ := PresentationShape.rotateBoundary_succeeds source shift
  use action
  simp only [Move.interpret, dite_eq_left shift.isLt, checked, Except.mapError, same, and_self]

theorem Move.interpret_rotateBoundary_marking {data : CoordinateData} (shift : Fin data.shape.n)
    {result : ValidInput} (checked : (Move.rotateBoundary shift.val).interpret data = .ok result) :
    HEq result.marking (⟨.preserving, shift⟩ : BoundaryMarking data.shape.n) := by
  simp only [interpret] at checked
  rw [dite_eq_left shift.isLt] at checked
  exact PresentationShape.rotateBoundary_marking (except_of_mapError_ok checked)

/-- The opposite shift replays the exact inverse of a checked rotation. -/
theorem Move.interpret_rotateBoundary_inverse {data : CoordinateData} (shift : Fin data.shape.n)
    {result : ValidInput} (checked : (Move.rotateBoundary shift.val).interpret data = .ok result) :
    haveI := shift.neZero
    (Move.rotateBoundary (-shift).val).interpret result.target = .ok result.symm := by
  have := shift.neZero
  simp only [interpret] at checked
  rw [dite_eq_left shift.isLt] at checked
  obtain ⟨undo, value, rotated⟩ := PresentationShape.rotateBoundary_inverse (except_of_mapError_ok checked)
  have undoReplay : (Move.rotateBoundary undo.val).interpret result.target = .ok result.symm := by
    simp only [interpret, dite_eq_left undo.isLt, rotated, Except.mapError]
  simpa only [value] using undoReplay

private theorem findStarEdge_at (p : PresentationShape) (edge : Fin p.cycle.vertices.length) :
    findStarEdge p p.fan.rays[p.rayOfVertex edge] p.fan.rays[p.rayOfVertex (finRotate _ edge)] = some edge := by
  let matchesEdge (i : Fin p.cycle.vertices.length) :=
    p.fan.rays[p.rayOfVertex i] == p.fan.rays[p.rayOfVertex edge] &&
      p.fan.rays[p.rayOfVertex (finRotate _ i)] == p.fan.rays[p.rayOfVertex (finRotate _ edge)]
  have atEdge : matchesEdge edge = true := by simp [matchesEdge]
  have unique (i : Fin p.cycle.vertices.length) (hi : matchesEdge i = true) : i = edge := by
    have hr := eq_of_beq ((Bool.and_eq_true_iff.mp hi).1)
    exact p.rayOfVertex.injective (p.fan.ray_index_injective hr)
  have found : (List.finRange p.cycle.vertices.length).find? matchesEdge = some edge := by
    cases h : (List.finRange p.cycle.vertices.length).find? matchesEdge with
    | none =>
      have hnot := List.find?_eq_none.mp h edge (List.mem_finRange edge)
      rw [atEdge] at hnot
      contradiction
    | some i => exact congrArg some (unique i (List.find?_some h))
  exact found

/-- The ray-vector encoding of a checked edge replays the certified star at that edge. -/
@[simp] theorem Move.interpret_starAt (data : CoordinateData) (edge : Fin data.shape.cycle.vertices.length) :
    (Move.starAt data.shape edge).interpret data = .ok (PresentationShape.starStep data edge).input := by
  simp only [starAt, interpret, findStarEdge_at]
  rfl

/-- The general replay of an edge uses its canonical contraction certificate. -/
theorem Move.interpretStructural_starAt (source : Boundary.ValidatedPresentation)
    (edge : Fin source.shape.cycle.vertices.length) :
    (Move.starAt source.shape edge).interpretStructural source =
      .ok ⟨(PresentationShape.starStructuralStep source edge).input,
        (PresentationShape.starStructuralStep source edge).source_eq⟩ := by
  simp only [starAt, interpretStructural, findStarEdge_at]
  rfl

/-- The ray added at a checked edge is the one removed by its inverse move. -/
def Move.unstarAt (shape : PresentationShape) (edge : Fin shape.cycle.vertices.length) : Move :=
  .unstar (shape.fan.rays[shape.rayOfVertex edge] + shape.fan.rays[shape.rayOfVertex (finRotate _ edge)])

private theorem findInsertedRay (p : PresentationShape) (edge : Fin p.cycle.vertices.length) :
    let q := p.starSubdivide edge
    let ray := p.fan.rays[p.rayOfVertex edge] + p.fan.rays[p.rayOfVertex (finRotate _ edge)]
    (List.finRange q.fan.rays.size).find? (fun i => q.fan.rays[i] == ray) =
      some (p.fan.starSubdivideInserted (p.rayOfVertex edge)) := by
  let f := p.fan
  let v := p.rayOfVertex edge
  let q := p.starSubdivide edge
  let j : Fin q.fan.rays.size := f.starSubdivideInserted v
  let ray := f.rays[v] + f.rays[p.rayOfVertex (finRotate _ edge)]
  have ray_eq : q.fan.rays[j] = ray := by
    exact (f.starSubdivide_get_inserted v).trans
      (congrArg (fun i : Fin f.rays.size => f.rays[v] + f.rays[i]) (p.rayOfVertex_succ edge).symm)
  have search : ((List.finRange q.fan.rays.size).find? (fun i => q.fan.rays[i] == ray)).isSome :=
    List.find?_isSome.mpr ⟨j, List.mem_finRange j, beq_iff_eq.mpr ray_eq⟩
  obtain ⟨i, hi⟩ := Option.isSome_iff_exists.mp search
  have matchesRay : (q.fan.rays[i] == ray) = true :=
    List.find?_some (p := fun k : Fin q.fan.rays.size => q.fan.rays[k] == ray) (a := i) hi
  have ident : i = j := q.fan.ray_index_injective ((eq_of_beq matchesRay).trans ray_eq.symm)
  exact hi.trans (congrArg some ident)

/-- The ordinary inverse move replays the exact inverse of the certified forward star,
including its endpoint and minimal lattice action. -/
theorem Move.interpret_unstarAt (data : CoordinateData) (edge : Fin data.shape.cycle.vertices.length) :
    let forward := (PresentationShape.starStep data edge).input
    (Move.unstarAt data.shape edge).interpret forward.target = .ok forward.symm := by
  let p := data.shape
  let step := PresentationShape.starStep data edge
  let q := p.starSubdivide edge
  let j : Fin q.fan.rays.size := p.fan.starSubdivideInserted (p.rayOfVertex edge)
  let ray := p.fan.rays[p.rayOfVertex edge] + p.fan.rays[p.rayOfVertex (finRotate _ edge)]
  have found := findInsertedRay p edge
  obtain ⟨r, decoded, restores⟩ := p.unstarSubdivide_starSubdivide edge
  have validated := r.validatePullback_of_star data edge restores
  change interpretUnstar step.input.target.shape ray = .ok step.input.symm
  rw [step.target_shape]
  unfold interpretUnstar
  rw [found]
  change (do
    let result ← (q.unstarSubdivide j).mapError MoveError.unstar
    result.validatePullback.mapError MoveError.invalidIsometry) = .ok step.input.symm
  rw [decoded]
  change r.validatePullback.mapError MoveError.invalidIsometry = _
  rw [validated]
  rfl

/-- General replay of the inverse star restores the preceding structural certificate. -/
theorem Move.interpretStructural_unstarAt (source : Boundary.ValidatedPresentation)
    (edge : Fin source.shape.cycle.vertices.length) :
    let step := PresentationShape.starStructuralStep source edge
    (Move.unstarAt source.shape edge).interpretStructural step.input.target = .ok ⟨step.input.symm, rfl⟩ := by
  let p := source.shape
  let step := PresentationShape.starStructuralStep source edge
  let forward := step.input
  let ray := p.fan.rays[p.rayOfVertex edge] + p.fan.rays[p.rayOfVertex (finRotate _ edge)]
  have execute (q : PresentationShape) (shape : forward.target.shape = q) (j : Fin q.fan.rays.size)
      (found : (List.finRange q.fan.rays.size).find? (fun i => q.fan.rays[i] == ray) = some j)
      (r : PresentationShape.UnstarResult q j) (decoded : q.unstarSubdivide j = .ok r)
      (target : forward.symm.target.shape = r.shape)
      (checked : StructuralInput.validateAuxiliaryMove forward.target r.shape
        (r.n_eq.trans (congrArg PresentationShape.n shape.symm))
        ⟨.preserving, ⟨0, forward.target.shape.history.base_pos⟩⟩
        (Eq.ndrec (motive := fun q => r.shape.LatticeCoordinates →ₗ[ℤ] q.LatticeCoordinates)
          r.inclusion shape.symm) = .ok ⟨forward.symm, rfl, target⟩) :
      (Move.unstar ray).interpretStructural forward.target = .ok ⟨forward.symm, rfl⟩ := by
    subst q
    dsimp only [Move.interpretStructural]
    rw [found]
    simp only [decoded, checked, Except.mapError, bind, Except.bind, pure, Except.pure]
  obtain ⟨r, decoded, restores⟩ := p.unstarSubdivide_starSubdivide edge
  exact execute (p.starSubdivide edge) step.target_shape _ (findInsertedRay p edge) r decoded
    ((congrArg Boundary.ValidatedPresentation.shape step.source_eq).trans restores.symm)
    (step.validateInverse r restores)

private theorem Move.interpret_star_of_ok {data : CoordinateData} {tail head : ℤ × ℤ}
    {action : ValidInput} (star : (Move.star tail head).interpret data = .ok action) :
    ∃ edge : Fin data.shape.cycle.vertices.length,
      action = (PresentationShape.starStep data edge).input ∧
      Move.unstarAt data.shape edge = .unstar (tail + head) := by
  simp only [interpret] at star
  cases found : findStarEdge data.shape tail head with
  | none =>
    rw [found] at star
    contradiction
  | some edge =>
    rw [found] at star
    have endpoints := List.find?_some (l := List.finRange data.shape.cycle.vertices.length)
      (p := fun i => data.shape.fan.rays[data.shape.rayOfVertex i] == tail &&
        data.shape.fan.rays[data.shape.rayOfVertex (finRotate _ i)] == head) found
    obtain ⟨tail_eq, head_eq⟩ := Bool.and_eq_true_iff.mp endpoints
    exact ⟨edge, (Except.ok.inj star).symm,
      congrArg Move.unstar (congrArg₂ (· + ·) (eq_of_beq tail_eq) (eq_of_beq head_eq))⟩

/-- Only subdivisions are undone by `inverseStars`. -/
def Move.IsStar : Move → Prop
  | .star _ _ => True
  | _ => False

@[simp] theorem Move.isStar_starAt (shape : PresentationShape) (edge : Fin shape.cycle.vertices.length) :
    (Move.starAt shape edge).IsStar := by
  trivial

private def Move.inverseStar? : Move → Option Move
  | .star tail head => some (.unstar (tail + head))
  | _ => none

/-- Remove the rays added by a subdivision word in reverse order. -/
def Move.inverseStars (word : List Move) : Option (List Move) :=
  (word.mapM Move.inverseStar?).map List.reverse

theorem Move.inverseStars_isSome {word : List Move} (stars : ∀ m ∈ word, m.IsStar) :
    (Move.inverseStars word).isSome := by
  have each (m : Move) (star : m.IsStar) : m.inverseStar?.isSome := by
    cases m <;> simp only [Move.IsStar, Move.inverseStar?, Option.isSome] at star ⊢
  unfold inverseStars
  rw [Option.isSome_map]
  induction word with
  | nil => rfl
  | cons m word ih =>
    obtain ⟨inverse, hm⟩ := Option.isSome_iff_exists.mp (each m (stars m List.mem_cons_self))
    obtain ⟨inverses, hw⟩ := Option.isSome_iff_exists.mp (ih
      (fun n hn => stars n (List.mem_cons_of_mem _ hn)))
    simp [hm, hw]

/-- Replaying a checked integer mutation uses its canonical auxiliary pullback. -/
theorem Move.interpret_mutate (data : CoordinateData) (k : Fin data.shape.labels.size)
    {r : PresentationShape.MutationResult data.shape k} (h : data.shape.mutate k = .ok r) :
    (Move.mutate k.val).interpret data = .ok (r.auxiliaryPullback.minimalStep ⟨data, rfl⟩).input := by
  simp only [interpret, dite_eq_left k.isLt, h]
  rfl

/-- Replaying a known label permutation uses the certified label-coordinate pullback. -/
theorem Move.interpret_relabel {p : PresentationShape} (source : {data : CoordinateData // data.shape = p})
    (σ : Equiv.Perm (Fin p.labels.size)) :
    (Move.relabel (Array.ofFn fun i => (σ i).val)).interpret source.val =
      .ok (p.relabelStep σ source).input := by
  obtain ⟨data, hd⟩ := source
  subst p
  change (data.shape.relabel (Array.ofFn fun i => (σ i).val)).mapError MoveError.equivalence = _
  rw [PresentationShape.relabel_eq]
  rfl

private def appendStep (first second : ValidInput) : Except MoveError ValidInput :=
  if hm : second.source.shape.toRaw = first.target.shape.toRaw then
    .ok (first.comp second (CoordinateData.eq_of_shape_eq (PresentationShape.toRaw_injective hm)))
  else
    .error .inconsistentIntermediate

private theorem appendStep_eq_comp (first second : ValidInput) (agrees : second.source = first.target) :
    appendStep first second = .ok (first.comp second agrees) := by
  unfold appendStep
  rw [dite_eq_left (congrArg (fun c : CoordinateData => c.shape.toRaw) agrees)]

private theorem appendStep_source {first second result : ValidInput}
    (h : appendStep first second = .ok result) : result.source = first.source := by
  unfold appendStep at h
  split at h
  · cases h
    exact ValidInput.comp_source _ _ _
  · contradiction

private def replayStep (state : ValidInput) (move : Move) : Except MoveError ValidInput := do
  let step ← move.interpret state.target
  appendStep state step

/-- Replay from a coordinate certificate already computed for the start presentation. -/
def replayChecked (start : CoordinateData) (word : List Move) : Except MoveError ValidInput :=
  word.foldlM replayStep (ValidInput.refl start)

@[simp] theorem replayChecked_nil (start : CoordinateData) :
    replayChecked start [] = .ok (ValidInput.refl start) := by
  unfold replayChecked
  rfl

private theorem replayStep_source {state next : ValidInput} {move : Move}
    (step : replayStep state move = .ok next) : next.source = state.source := by
  unfold replayStep at step
  cases hs : move.interpret state.target with
  | error =>
    rw [hs] at step
    contradiction
  | ok interpreted =>
    rw [hs] at step
    exact appendStep_source step

private theorem replayFold_source (word : List Move) {state result : ValidInput}
    (h : word.foldlM replayStep state = .ok result) : result.source = state.source := by
  induction word generalizing state with
  | nil =>
    cases h
    rfl
  | cons move tail ih =>
    rw [List.foldlM_cons] at h
    cases step : replayStep state move with
    | error error =>
      rw [step] at h
      contradiction
    | ok next =>
      rw [step] at h
      change tail.foldlM replayStep next = .ok result at h
      exact (ih h).trans (replayStep_source step)

/-- The successful replay retains the starting coordinate certificate. -/
theorem replayChecked_source {start : CoordinateData} {word : List Move} {result : ValidInput}
    (h : replayChecked start word = .ok result) : result.source = start := by
  simpa only [ValidInput.refl_source] using replayFold_source word h

private theorem replayStep_comp {preceding state next : ValidInput} {move : Move}
    (agrees : state.source = preceding.target) (step : replayStep state move = .ok next) :
    replayStep (preceding.comp state agrees) move =
      .ok (preceding.comp next ((replayStep_source step).trans agrees)) := by
  have h := step
  unfold replayStep at h ⊢
  rw [ValidInput.comp_target]
  cases interpreted : move.interpret state.target with
  | error =>
    rw [interpreted] at h
    contradiction
  | ok action =>
    rw [interpreted] at h
    change appendStep state action = .ok next at h
    unfold appendStep at h
    split at h
    · rename_i identifies
      have same : action.source = state.target :=
        CoordinateData.eq_of_shape_eq (PresentationShape.toRaw_injective identifies)
      have hn : state.comp action same = next := Except.ok.inj h
      subst next
      change appendStep (preceding.comp state agrees) action = _
      rw [appendStep_eq_comp _ _ (same.trans (ValidInput.comp_target _ _ _).symm)]
      exact congrArg Except.ok (ValidInput.comp_assoc preceding state action agrees same)
    · contradiction

private theorem replayFold_comp (word : List Move) {preceding state result : ValidInput}
    (agrees : state.source = preceding.target) (replayed : word.foldlM replayStep state = .ok result) :
    word.foldlM replayStep (preceding.comp state agrees) =
      .ok (preceding.comp result ((replayFold_source word replayed).trans agrees)) := by
  induction word generalizing state with
  | nil =>
    cases replayed
    rfl
  | cons move tail ih =>
    rw [List.foldlM_cons] at replayed ⊢
    cases step : replayStep state move with
    | error =>
      rw [step] at replayed
      contradiction
    | ok next =>
      rw [step] at replayed
      change tail.foldlM replayStep next = .ok result at replayed
      rw [replayStep_comp agrees step]
      exact ih _ replayed

/-- Replay a concatenation by composing the exact checked results for the two words. -/
theorem replayChecked_append {start : CoordinateData} {words tail : List Move}
    {first second : ValidInput} (preceding : replayChecked start words = .ok first)
    (suffix : replayChecked first.target tail = .ok second) :
    replayChecked start (words ++ tail) =
      .ok (first.comp second (replayChecked_source suffix)) := by
  unfold replayChecked at preceding ⊢
  rw [List.foldlM_append, preceding]
  change tail.foldlM replayStep first = _
  have agrees := ValidInput.refl_source first.target
  have h := replayFold_comp tail agrees suffix
  rw [ValidInput.comp_refl] at h
  exact h

/-- A replayed concatenation can be read as two replays and their checked composite. -/
theorem replayChecked_append_of_ok {start : CoordinateData} {earlier suffix : List Move} {result : ValidInput}
    (replayed : replayChecked start (earlier ++ suffix) = .ok result) :
    ∃ (first last : ValidInput) (_initial : replayChecked start earlier = .ok first)
      (final : replayChecked first.target suffix = .ok last),
      result = first.comp last (replayChecked_source final) := by
  have folded := replayed
  unfold replayChecked at folded
  rw [List.foldlM_append] at folded
  cases hp : replayChecked start earlier with
  | error err =>
    change earlier.foldlM replayStep (ValidInput.refl start) = .error err at hp
    rw [hp] at folded
    cases folded
  | ok first =>
    have hp' : earlier.foldlM replayStep (ValidInput.refl start) = .ok first := hp
    rw [hp'] at folded
    change suffix.foldlM replayStep first = .ok result at folded
    have rebased := replayFold_comp suffix first.symm_target.symm folded
    rw [ValidInput.symm_comp_self] at rebased
    change replayChecked first.target suffix = .ok _ at rebased
    exact ⟨first, _, rfl, rebased, Except.ok.inj (replayed.symm.trans (replayChecked_append hp rebased))⟩

/-- A recognized move replays as its checked action. -/
theorem replayChecked_single {start : CoordinateData} {move : Move} {action : ValidInput}
    (interpreted : move.interpret start = .ok action) (source : action.source = start) :
    replayChecked start [move] = .ok action := by
  have initial : replayStep (ValidInput.refl start) move = .ok action := by
    unfold replayStep
    rw [ValidInput.refl_target, interpreted]
    change appendStep (ValidInput.refl start) action = _
    exact (appendStep_eq_comp _ _ (source.trans (ValidInput.refl_target start).symm)).trans
      (congrArg Except.ok (ValidInput.refl_comp action start source))
  unfold replayChecked
  rw [List.foldlM_cons, initial]
  rfl

/-- Two independently recognized moves replay as their checked composite. -/
theorem replayChecked_pair (start : CoordinateData) (a b : Move) (first second : ValidInput)
    (first_eq : a.interpret start = .ok first) (source_eq : first.source = start)
    (second_eq : b.interpret first.target = .ok second) (agrees : second.source = first.target) :
    replayChecked start [a, b] = .ok (first.comp second agrees) :=
  replayChecked_append (replayChecked_single first_eq source_eq) (replayChecked_single second_eq agrees)

/-- A star followed by removal of its new ray restores the original checked input. -/
theorem replayChecked_star_unstar (start : CoordinateData) (edge : Fin start.shape.cycle.vertices.length) :
    replayChecked start [Move.starAt start.shape edge, Move.unstarAt start.shape edge] = .ok (ValidInput.refl start) := by
  let step := PresentationShape.starStep start edge
  rw [replayChecked_pair start _ _ step.input step.input.symm
    (Move.interpret_starAt start edge) step.source_eq (Move.interpret_unstarAt start edge) step.input.symm_source,
    ValidInput.comp_symm, step.source_eq]

/-- A successful singleton replay is exactly the corresponding interpreted move. -/
theorem replayChecked_single_of_ok {start : CoordinateData} {move : Move} {action : ValidInput}
    (replayed : replayChecked start [move] = .ok action) : move.interpret start = .ok action := by
  have single := replayed
  simp only [replayChecked, List.foldlM_cons, List.foldlM_nil, bind_pure] at single
  unfold replayStep at single
  rw [ValidInput.refl_target] at single
  cases hm : move.interpret start with
  | error err =>
    rw [hm] at single
    cases single
  | ok step =>
    rw [hm] at single
    change appendStep (ValidInput.refl start) step = .ok action at single
    have he : step.source = start := by
      unfold appendStep at single
      split at single
      · rename_i h
        exact (CoordinateData.eq_of_shape_eq (PresentationShape.toRaw_injective h)).trans
          (ValidInput.refl_target start)
      · contradiction
    have exactStep := Except.ok.inj (replayed.symm.trans (replayChecked_single hm he))
    subst action
    rfl

private theorem replayChecked_single_undoStar {start : CoordinateData} {move undo : Move} {action : ValidInput}
    (inverse : move.inverseStar? = some undo) (replayed : replayChecked start [move] = .ok action) :
    replayChecked action.target [undo] = .ok action.symm := by
  cases move <;> simp only [Move.inverseStar?, reduceCtorEq] at inverse
  have undo_eq := Option.some.inj inverse
  obtain ⟨edge, rfl, identifies⟩ := Move.interpret_star_of_ok (replayChecked_single_of_ok replayed)
  have replayedInv := Move.interpret_unstarAt start edge
  rw [identifies, undo_eq] at replayedInv
  exact replayChecked_single replayedInv ((PresentationShape.starStep start edge).input.symm_source)

/-- Star words preserve the directed minimal boundary numbering. -/
theorem replayChecked_stars_hasIdentityMarking {start : CoordinateData} {word : List Move} {action : ValidInput}
    (stars : ∀ m ∈ word, m.IsStar) (replayed : replayChecked start word = .ok action) :
    action.HasIdentityMarking := by
  induction word generalizing start action with
  | nil =>
    have eq : ValidInput.refl start = action := Except.ok.inj replayed
    exact eq ▸ ValidInput.refl_hasIdentityMarking _
  | cons head tail ih =>
    have combined : replayChecked start ([head] ++ tail) = .ok action := replayed
    obtain ⟨first, last, forward, later, rfl⟩ := replayChecked_append_of_ok combined
    have star : head.IsStar := stars head List.mem_cons_self
    have left : first.HasIdentityMarking := by
      cases head <;> simp only [Move.IsStar] at star
      obtain ⟨edge, rfl, _⟩ := Move.interpret_star_of_ok (replayChecked_single_of_ok forward)
      exact (PresentationShape.starStep start edge).marking_eq
    exact ValidInput.comp_hasIdentityMarking (replayChecked_source later) left
      (ih (fun m hm => stars m (List.mem_cons_of_mem _ hm)) later)

private theorem replayChecked_inverseStars_aux {start : CoordinateData} {word inverses : List Move}
    {action : ValidInput} (mapped : word.mapM Move.inverseStar? = some inverses)
    (replayed : replayChecked start word = .ok action) :
    replayChecked action.target inverses.reverse = .ok action.symm := by
  induction word generalizing start inverses action with
  | nil =>
    have eq : ([] : List Move) = inverses := Option.some.inj mapped
    subst inverses
    have result : ValidInput.refl start = action := Except.ok.inj replayed
    subst action
    simp only [List.reverse_nil, ValidInput.symm_refl, ValidInput.refl_target]
    rfl
  | cons head tail ih =>
    have hm : (head.inverseStar?).bind
        (fun undo => (tail.mapM Move.inverseStar?).map (List.cons undo)) = some inverses := by
      simpa only [List.mapM_cons, bind_pure_comp, Option.bind_eq_bind, Option.map_eq_map] using mapped
    obtain ⟨undo, hu, hm⟩ := Option.bind_eq_some_iff.mp hm
    obtain ⟨rest, hr, rfl⟩ := Option.map_eq_some_iff.mp hm
    have combined : replayChecked start ([head] ++ tail) = .ok action := replayed
    obtain ⟨first, last, forward, later, rfl⟩ := replayChecked_append_of_ok combined
    have undoRest := ih hr later
    have undoHead := replayChecked_single_undoStar hu forward
    have undoHead' : replayChecked last.symm.target [undo] = .ok first.symm := by
      rw [ValidInput.symm_target, replayChecked_source later]
      exact undoHead
    have total := replayChecked_append undoRest undoHead'
    rw [List.reverse_cons, ValidInput.comp_target, ValidInput.symm_comp]
    exact total

/-- Replaying the inverse of a subdivision word restores the exact checked input,
including its integer matrix and directed boundary marking. -/
theorem replayChecked_inverseStars {start : CoordinateData} {word undo : List Move} {action : ValidInput}
    (inverted : Move.inverseStars word = some undo) (replayed : replayChecked start word = .ok action) :
    replayChecked action.target undo = .ok action.symm := by
  obtain ⟨inverses, h, rfl⟩ := Option.map_eq_some_iff.mp inverted
  exact replayChecked_inverseStars_aux h replayed

private theorem Move.interpretStructural_undoStar {start : Boundary.ValidatedPresentation}
    {move undo : Move} {step : {a : StructuralInput // a.source = start}}
    (inverse : move.inverseStar? = some undo) (checked : move.interpretStructural start = .ok step) :
    undo.interpretStructural step.val.target = .ok ⟨step.val.symm, rfl⟩ := by
  cases move <;> try (solve | cases inverse)
  case star tail head =>
    have undo_eq : Move.unstar (tail + head) = undo := Option.some.inj inverse
    cases found : findStarEdge start.shape tail head with
    | none =>
      simp only [Move.interpretStructural, found] at checked
      cases checked
    | some edge =>
      simp only [Move.interpretStructural, found, pure, Except.pure] at checked
      have identified := Except.ok.inj checked
      subst step
      have endpoints := List.find?_some (l := List.finRange start.shape.cycle.vertices.length)
        (p := fun i => start.shape.fan.rays[start.shape.rayOfVertex i] == tail &&
          start.shape.fan.rays[start.shape.rayOfVertex (finRotate _ i)] == head) found
      obtain ⟨left, right⟩ := Bool.and_eq_true_iff.mp endpoints
      have same : Move.unstarAt start.shape edge = undo :=
        (congrArg Move.unstar (congrArg₂ (· + ·) (eq_of_beq left) (eq_of_beq right))).trans undo_eq
      rw [← same]
      exact Move.interpretStructural_unstarAt start edge

private theorem replayStructural_inverseStars_aux {start : Boundary.ValidatedPresentation} {word inverses : List Move}
    {action : {a : StructuralInput // a.source = start}} (mapped : word.mapM Move.inverseStar? = some inverses)
    (replayed : replayStructural start word = .ok action) :
    replayStructural action.val.target inverses.reverse = .ok ⟨action.val.symm, rfl⟩ := by
  induction word generalizing start inverses action with
  | nil =>
    have eq : ([] : List Move) = inverses := Option.some.inj mapped
    subst inverses
    have result : (⟨StructuralInput.refl start, rfl⟩ : {a : StructuralInput // a.source = start}) = action :=
      Except.ok.inj ((replayStructural_nil start).symm.trans replayed)
    subst action
    simp only [List.reverse_nil, replayStructural_nil, StructuralInput.symm_refl]
    rfl
  | cons head tail ih =>
    have hm : (head.inverseStar?).bind
        (fun undo => (tail.mapM Move.inverseStar?).map (List.cons undo)) = some inverses := by
      simpa only [List.mapM_cons, bind_pure_comp, Option.bind_eq_bind, Option.map_eq_map] using mapped
    obtain ⟨undo, hu, hm⟩ := Option.bind_eq_some_iff.mp hm
    obtain ⟨rest, hr, rfl⟩ := Option.map_eq_some_iff.mp hm
    cases first : head.interpretStructural start with
    | error err =>
      simp only [replayStructural, first, bind, Except.bind] at replayed
      cases replayed
    | ok left =>
      cases last : replayStructural left.val.target tail with
      | error err =>
        simp only [replayStructural, first, last, bind, Except.bind] at replayed
        cases replayed
      | ok right =>
        simp only [replayStructural, first, last, bind, Except.bind, pure, Except.pure] at replayed
        have identified := Except.ok.inj replayed
        subst action
        let a := left.val
        let b := right.val
        have undoRest := ih hr last
        have undoHead := replayStructural_single (Move.interpretStructural_undoStar hu first)
        have adjacent : a.symm.source = b.symm.target := right.property.symm
        have undoHead' : replayStructural b.symm.target [undo] = .ok ⟨a.symm, adjacent⟩ := by
          have transport (p : Boundary.ValidatedPresentation) (h : a.symm.source = p) :
              replayStructural p [undo] = .ok ⟨a.symm, h⟩ := by
            subst p
            exact undoHead
          exact transport _ adjacent
        have undoBoth := replayStructural_append undoRest undoHead'
        rw [List.reverse_cons]
        exact undoBoth.trans (congrArg Except.ok (Subtype.ext (a.symm_comp b right.property).symm))

/-- Inverse subdivisions replay to the exact inverse structural action at arbitrary rank. -/
theorem replayStructural_inverseStars {start : Boundary.ValidatedPresentation} {word undo : List Move}
    {action : {a : StructuralInput // a.source = start}}
    (inverted : Move.inverseStars word = some undo) (replayed : replayStructural start word = .ok action) :
    replayStructural action.val.target undo = .ok ⟨action.val.symm, rfl⟩ := by
  obtain ⟨inverses, found, rfl⟩ := Option.map_eq_some_iff.mp inverted
  exact replayStructural_inverseStars_aux found replayed

/-- A word independently replaying to the inverse of an exact structural certificate. -/
structure StructuralInput.InverseReplay (action : StructuralInput) where
  word : List Move
  replayed : replayStructural action.target word = .ok ⟨action.symm, rfl⟩

namespace StructuralInput.InverseReplay

/-- Reverse two known inverse words in composition order. -/
def append {a b : StructuralInput} (first : a.InverseReplay) (second : b.InverseReplay)
    (adjacent : b.source = a.target) : (a.comp b adjacent).InverseReplay := by
  have back (p : Boundary.ValidatedPresentation) (h : a.symm.source = p) :
      replayStructural p first.word = .ok ⟨a.symm, h⟩ := by
    subst p
    exact first.replayed
  have replayed := replayStructural_append second.replayed (back _ adjacent.symm)
  have equal : (⟨b.symm.comp a.symm adjacent.symm, rfl⟩ :
      {action : StructuralInput // action.source = b.target}) = ⟨(a.comp b adjacent).symm, rfl⟩ :=
    Subtype.ext (a.symm_comp b adjacent).symm
  exact ⟨second.word ++ first.word, replayed.trans (congrArg Except.ok equal)⟩

/-- Invert a replay of stars by the corresponding inverse stars in reverse order. -/
def ofStars {start : Boundary.ValidatedPresentation} {word : List Move}
    {action : {a : StructuralInput // a.source = start}}
    (replayed : replayStructural start word = .ok action) (stars : ∀ m ∈ word, m.IsStar) : action.val.InverseReplay :=
  match found : Move.inverseStars word with
  | none => False.elim (by
    have nonempty := Move.inverseStars_isSome stars
    simp only [found, Option.isSome, Bool.false_eq_true] at nonempty)
  | some undo => ⟨undo, replayStructural_inverseStars found replayed⟩

end StructuralInput.InverseReplay

/-- An accumulated certified action extended by replaying another word from its current target. -/
def ReplayExtends (first : ValidInput) (word : List Move) (next : ValidInput) : Prop :=
  ∃ (suffix : ValidInput) (replayed : replayChecked first.target word = .ok suffix),
    next = first.comp suffix (replayChecked_source replayed)

namespace ReplayExtends

/-- A successful replay extends the accumulated action by composition. -/
theorem ofSuffix {first suffix : ValidInput} {word : List Move}
    (replayed : replayChecked first.target word = .ok suffix) :
    ReplayExtends first word (first.comp suffix (replayChecked_source replayed)) :=
  ⟨suffix, replayed, rfl⟩

/-- The empty word leaves the accumulated action unchanged. -/
theorem nil (first : ValidInput) : ReplayExtends first [] first := by
  have h : replayChecked first.target [] = .ok (ValidInput.refl first.target) := rfl
  simpa only [ValidInput.comp_refl] using ofSuffix h

/-- Consecutive extensions compose by concatenating the two words. -/
theorem append {a b c : ValidInput} {left right : List Move}
    (hleft : ReplayExtends a left b) (hright : ReplayExtends b right c) :
    ReplayExtends a (left ++ right) c := by
  obtain ⟨suffix, hs, rfl⟩ := hleft
  obtain ⟨tail, ht, rfl⟩ := hright
  have ht' : replayChecked suffix.target right = .ok tail := by simpa only [ValidInput.comp_target] using ht
  have h := ofSuffix (replayChecked_append hs ht')
  rw [← ValidInput.comp_assoc a suffix tail (replayChecked_source hs) (replayChecked_source ht')] at h
  exact h

/-- The extended certified action is the result of replaying from the original start. -/
theorem replay {start : CoordinateData} {earlier word : List Move} {first next : ValidInput}
    (extension : ReplayExtends first word next) (initial : replayChecked start earlier = .ok first) :
    replayChecked start (earlier ++ word) = .ok next := by
  obtain ⟨suffix, replayed, rfl⟩ := extension
  exact replayChecked_append initial replayed

/-- An inverse suffix and its exact contribution to the inverse of the accumulated word. -/
structure InverseSuffix (first next : ValidInput) where
  word : List Move
  certified : ∃ (action : ValidInput) (adjacent : first.symm.source = action.target),
    replayChecked next.target word = .ok action ∧ action.HasIdentityMarking ∧
      next.symm = action.comp first.symm adjacent

/-- Certify the inverse of one already checked suffix. -/
def InverseSuffix.ofReplay {first suffix : ValidInput} {word : List Move}
    (forward : replayChecked first.target word = .ok suffix) (undo : List Move)
    (inverse : replayChecked suffix.target undo = .ok suffix.symm) (marking : suffix.HasIdentityMarking) :
    InverseSuffix first (first.comp suffix (replayChecked_source forward)) := by
  let source := replayChecked_source forward
  let adjacent := first.symm_source.trans (source.symm.trans suffix.symm_target.symm)
  refine ⟨undo, ⟨suffix.symm, adjacent, ?_, suffix.symm_marking_of_preserving_zero marking,
    ValidInput.symm_comp first suffix source⟩⟩
  rwa [ValidInput.comp_target]

/-- Undo two consecutive suffixes in reverse order. -/
def InverseSuffix.append {a b c : ValidInput} (first : InverseSuffix a b) (second : InverseSuffix b c) :
    InverseSuffix a c := ⟨second.word ++ first.word, by
  obtain ⟨left, leftAdjacent, leftReplay, leftMarking, leftInverse⟩ := first.certified
  obtain ⟨right, rightAdjacent, rightReplay, rightMarking, rightInverse⟩ := second.certified
  have endpoint : right.target = b.target := rightAdjacent.symm.trans b.symm_source
  have tail : replayChecked right.target first.word = .ok left := by
    rw [endpoint]
    exact leftReplay
  let joins := replayChecked_source tail
  let composite := right.comp left joins
  have adjacent : a.symm.source = composite.target :=
    leftAdjacent.trans (ValidInput.comp_target right left joins).symm
  have associate (middle : ValidInput) (h : middle = left.comp a.symm leftAdjacent)
      (atMiddle : middle.source = right.target) : right.comp middle atMiddle = composite.comp a.symm adjacent := by
    subst middle
    exact (ValidInput.comp_assoc right left a.symm joins leftAdjacent).symm
  exact ⟨composite, adjacent, replayChecked_append rightReplay tail,
    ValidInput.comp_hasIdentityMarking joins rightMarking leftMarking,
    rightInverse.trans (associate b.symm leftInverse rightAdjacent)⟩⟩

/-- Invert an extension consisting of star subdivisions. -/
def invertStars {first next : ValidInput} {word : List Move} (extension : ReplayExtends first word next)
    (stars : ∀ m ∈ word, m.IsStar) : InverseSuffix first next := by
  exact match hm : Move.inverseStars word with
  | none => False.elim (by
    have impossible := Move.inverseStars_isSome stars
    rw [hm] at impossible
    contradiction)
  | some undo => ⟨undo, by
    obtain ⟨suffix, replayed, rfl⟩ := extension
    let adjacent := first.symm_source.trans ((replayChecked_source replayed).symm.trans suffix.symm_target.symm)
    have marking := suffix.symm_marking_of_preserving_zero (replayChecked_stars_hasIdentityMarking stars replayed)
    refine ⟨suffix.symm, adjacent, ?_, marking, ValidInput.symm_comp first suffix (replayChecked_source replayed)⟩
    rw [ValidInput.comp_target]
    exact replayChecked_inverseStars hm replayed⟩

end ReplayExtends

/-- Express the normalization to a reference fan using the two existing frame moves. -/
def Move.frameWord {f g : Fan} (e : Fan.FrameChange f g) : List Move :=
  [.rotateRays (e.rays f.first).val, .reframe e.symm.matrix]

/-- The exact replay result of writing a checked presentation in a reference fan. -/
structure FrameReplay (source : CoordinateData) {f : Fan} (e : Fan.FrameChange f source.shape.fan) where
  step : ValidInput.AuxiliaryStep (source.shape.inFramePullback e) ⟨source, rfl⟩
  replay_eq : replayChecked source (Move.frameWord e) = .ok step.input

private theorem frameWord_target (p q : PresentationShape) {f : Fan} (e : Fan.FrameChange f p.fan)
    (hq : q = p.inFrame (p.fan.rotateRaysFrame (e.rays f.first)))
    (rays : f.rays = q.fan.rays.map (Fan.frameRay e.symm.matrix)) :
    q.inFrame (q.fan.frameChangeOfMap f e.symm.matrix e.symm.matrix_det rays) = p.inFrame e := by
  subst q
  exact (p.inFrame_trans (p.fan.rotateRaysFrame (e.rays f.first)) _).trans
    (congrArg p.inFrame e.rotated_map_frame_eq)

private theorem lattice_cast_trans {p q r : PresentationShape} (h₁ : p = q) (h₂ : q = r)
    (x : p.LatticeCoordinates) :
    (h₁.trans h₂ ▸ x : r.LatticeCoordinates) = (h₂ ▸ (h₁ ▸ x : q.LatticeCoordinates)) := by
  cases h₁
  cases h₂
  rfl

private theorem frameWord_pullback (p q : PresentationShape) {f : Fan} (e : Fan.FrameChange f p.fan)
    (hq : q = p.inFrame (p.fan.rotateRaysFrame (e.rays f.first)))
    (rays : f.rays = q.fan.rays.map (Fan.frameRay e.symm.matrix)) :
    let d := q.fan.frameChangeOfMap f e.symm.matrix e.symm.matrix_det rays
    ∀ x : (q.inFrame d).LatticeCoordinates,
      p.inFramePullback e (frameWord_target p q e hq rays ▸ x) =
        p.inFramePullback (p.fan.rotateRaysFrame (e.rays f.first)) (hq ▸ q.inFramePullback d x) := by
  subst q
  let c := p.fan.rotateRaysFrame (e.rays f.first)
  let d := (p.fan.rotateRays (e.rays f.first)).frameChangeOfMap f
    e.symm.matrix e.symm.matrix_det rays
  have identify : d.trans c = e := e.rotated_map_frame_eq
  dsimp only
  intro x
  have transport {a b : Fan.FrameChange f p.fan} (h : a = b) (z : (p.inFrame a).LatticeCoordinates) :
      p.inFramePullback b (congrArg p.inFrame h ▸ z) = p.inFramePullback a z := by
    cases h
    rfl
  rw [show frameWord_target p (p.inFrame c) e rfl rays =
      (p.inFrame_trans c d).trans (congrArg p.inFrame identify) from Subsingleton.elim _ _,
    lattice_cast_trans]
  exact (transport identify (p.inFrame_trans c d ▸ x)).trans (p.inFramePullback_trans c d x)

/-- Replay the frame word and certify its full auxiliary action. -/
def frameReplayStructural (source : Boundary.ValidatedPresentation) {f : Fan}
    (e : Fan.FrameChange f source.shape.fan) :
    AuxiliaryReplay source (source.shape.inFrame e) (source.shape.inFramePullback e) (Move.frameWord e) := by
  let p := source.shape
  let shift := e.rays f.first
  let c := p.fan.rotateRaysFrame shift
  let first := PresentationShape.frameStructuralStep source c
  let rotated := first.input.target
  let q := rotated.shape
  have fan : q.fan = p.fan.rotateRays shift := congrArg PresentationShape.fan first.target_shape
  have rays : f.rays = q.fan.rays.map (Fan.frameRay e.symm.matrix) := by
    rw [fan]
    exact e.rotated_map_eq.symm
  let d := q.fan.frameChangeOfMap f e.symm.matrix e.symm.matrix_det rays
  let second := PresentationShape.frameStructuralStep rotated d
  have r₁ : (Move.rotateRays shift.val).interpretStructural source = .ok ⟨first.input, first.source_eq⟩ := by
    dsimp only [Move.interpretStructural]
    rw [dite_eq_left shift.isLt]
    rfl
  have r₂ : (Move.reframe e.symm.matrix).interpretStructural rotated = .ok ⟨second.input, second.source_eq⟩ := by
    change (PresentationShape.reframeStructural rotated e.symm.matrix).mapError MoveError.equivalence = _
    rw [PresentationShape.reframeStructural_eq rotated f _ e.symm.matrix_det rays]
    rfl
  have checked := replayStructural_append (replayStructural_single r₁) (replayStructural_single r₂)
  let assembled := first.comp second
  let endpoint := frameWord_target p q e first.target_shape rays
  let step := assembled.transportTarget endpoint (fun x => by
    have transported {a b : PresentationShape} (same : a = b) (z : a.LatticeCoordinates) :
        (LinearEquiv.cast (R := ℤ) (M := fun a : PresentationShape => a.LatticeCoordinates) same) z =
          (same ▸ z : b.LatticeCoordinates) := by
      subst b
      rfl
    exact (frameWord_pullback p q e first.target_shape rays x).trans
      (congrArg (p.inFramePullback c) (transported first.target_shape (q.inFramePullback d x)).symm))
  have input : step.input = first.input.comp second.input second.source_eq := by
    simp only [step, assembled, StructuralInput.AuxiliaryRestriction.transportTarget_input,
      StructuralInput.AuxiliaryRestriction.comp_input]
  refine ⟨step, ?_, ?_⟩
  · exact checked.trans (congrArg Except.ok (Subtype.ext input.symm))
  · rw [input]
    exact StructuralInput.Admissible.comp second.source_eq (PresentationShape.frameStructuralStep_admissible source c)
      (PresentationShape.frameStructuralStep_admissible rotated d)

/-- Replaying the inverse frame restores the full structural action at arbitrary rank. -/
def frameReplayStructural_inverse {source : Boundary.ValidatedPresentation} {f : Fan}
    (e : Fan.FrameChange f source.shape.fan) : (frameReplayStructural source e).step.input.InverseReplay := by
  let forward := frameReplayStructural source e
  let p := source.shape
  let q := p.inFrame e
  let a := forward.step.input
  let mid := a.target
  let midShape : mid.shape = q := forward.step.target_shape
  let reverseFrame (m : PresentationShape) (h : m = q) : Fan.FrameChange p.fan m.fan :=
    (congrArg PresentationShape.fan h).symm ▸ e.symm
  have restored (m : PresentationShape) (h : m = q) : m.inFrame (reverseFrame m h) = p := by
    subst m
    exact p.inFrame_cancel e
  have restoredAction (m : PresentationShape) (h : m = q)
      (x : (m.inFrame (reverseFrame m h)).LatticeCoordinates) :
      p.inFramePullback e ((LinearEquiv.cast (R := ℤ) (M := fun p : PresentationShape => p.LatticeCoordinates) h)
        (m.inFramePullback (reverseFrame m h) x)) = (restored m h ▸ x : p.LatticeCoordinates) := by
    subst m
    exact p.inFramePullback_cancel e x
  let d := reverseFrame mid.shape midShape
  let back := frameReplayStructural mid d
  let combined := forward.step.comp back.step
  let closed := combined.transportTarget (M := LinearEquiv.refl ℤ _)
    (restored mid.shape midShape) (fun x => (restoredAction mid.shape midShape x).symm)
  have acted : a.comp back.step.input back.step.source_eq = StructuralInput.refl a.source :=
    ((StructuralInput.AuxiliaryRestriction.comp_input forward.step back.step).symm.trans
      ((StructuralInput.AuxiliaryRestriction.transportTarget_input combined _ _).symm.trans closed.identity_input)).trans
      (congrArg StructuralInput.refl forward.step.source_eq.symm)
  have action := a.eq_symm_of_comp_eq_refl back.step.input back.step.source_eq acted
  have equal : (⟨back.step.input, back.step.source_eq⟩ : {b : StructuralInput // b.source = mid}) =
      ⟨a.symm, rfl⟩ := Subtype.ext action
  exact ⟨Move.frameWord d, back.replayed.trans (congrArg Except.ok equal)⟩

private theorem contracted_cast_trans {p q r : PresentationShape} (h₁ : p = q) (h₂ : q = r)
    (C : Boundary.Coordinates p 10) :
    (h₁.trans h₂ ▸ C : Boundary.Coordinates r 10) =
      (h₂ ▸ (h₁ ▸ C : Boundary.Coordinates q 10)) := by
  cases h₁
  cases h₂
  rfl

/-- Compute and certify the two frame moves from a checked source. -/
def frameReplay (source : CoordinateData) {f : Fan} (e : Fan.FrameChange f source.shape.fan) :
    FrameReplay source e := by
  let p := source.shape
  let shift := e.rays f.first
  let c := p.fan.rotateRaysFrame shift
  let first := p.frameStep c ⟨source, rfl⟩
  let rotated := first.input.target
  let q := rotated.shape
  have fan : q.fan = p.fan.rotateRays shift := congrArg PresentationShape.fan first.target_shape
  have rays : f.rays = q.fan.rays.map (Fan.frameRay e.symm.matrix) := by
    rw [fan]
    exact e.rotated_map_eq.symm
  let d := q.fan.frameChangeOfMap f e.symm.matrix e.symm.matrix_det rays
  let second := q.frameStep d ⟨rotated, rfl⟩
  let result := first.input.comp second.input second.source_eq
  have source_eq : result.source = source :=
    (ValidInput.comp_source _ _ _).trans first.source_eq
  let composedShape : q.inFrame d = p.inFrame e := frameWord_target p q e first.target_shape rays
  have target_eq : result.target.shape = p.inFrame e :=
    ((congrArg CoordinateData.shape (ValidInput.comp_target _ _ _)).trans second.target_shape).trans
      composedShape
  have auxiliary (x : Fin 10 → ℤ) :
      p.inFramePullback e ((target_eq ▸ result.target.contracted :
        Boundary.Coordinates (p.inFrame e) 10).embedding x) =
        source.contracted.embedding (result.pullbackEquiv x) := by
    rw [CoordinateData.contracted_cast_of_eq (ValidInput.comp_target _ _ _)
      (second.target_shape.trans composedShape), ValidInput.comp_pullbackEquiv, LinearEquiv.trans_apply]
    rw [contracted_cast_trans second.target_shape composedShape, Boundary.Coordinates.embedding_castShape composedShape,
      frameWord_pullback p q e first.target_shape rays, second.embedding_apply,
      ← Boundary.Coordinates.embedding_castShape first.target_shape, first.embedding_apply]
  have r₁ : (Move.rotateRays shift.val).interpret source = .ok first.input := by
    change (if bound : shift.val < p.fan.rays.size then
      (p.rotateRays ⟨shift.val, bound⟩).mapError MoveError.equivalence
      else .error .badShift) = _
    rw [dite_eq_left shift.isLt]
    have h := PresentationShape.rotateRays_eq source shift
    rw [h]
    rfl
  have r₂ : (Move.reframe e.symm.matrix).interpret rotated = .ok second.input := by
    change (q.reframe e.symm.matrix).mapError MoveError.equivalence = _
    rw [PresentationShape.reframe_eq rotated f _ e.symm.matrix_det rays]
    rfl
  exact ⟨⟨result, source_eq, target_eq,
      ValidInput.comp_hasIdentityMarking second.source_eq first.marking_eq second.marking_eq, auxiliary⟩,
    replayChecked_pair source _ _ first.input second.input r₁ first.source_eq r₂ second.source_eq⟩

/-- The inverse frame change replays back to the original presentation and integer action. -/
def FrameReplay.inverse {source : CoordinateData} {f : Fan} {e : Fan.FrameChange f source.shape.fan}
    (forward : FrameReplay source e) :
    { word : List Move // replayChecked forward.step.input.target word = .ok forward.step.input.symm } := by
  let p := source.shape
  let q := p.inFrame e
  let a := forward.step.input
  let mid := a.target
  have midShape : mid.shape = q := forward.step.target_shape
  let reverseFrame (m : PresentationShape) (h : m = q) : Fan.FrameChange p.fan m.fan :=
    (congrArg PresentationShape.fan h).symm ▸ e.symm
  have restored (m : PresentationShape) (h : m = q) : m.inFrame (reverseFrame m h) = p := by
    subst m
    exact p.inFrame_cancel e
  have restoredAction (m : PresentationShape) (h : m = q) (x : p.LatticeCoordinates) :
      p.inFramePullback e (h ▸ (m.inFramePullback (reverseFrame m h)
        ((restored m h).symm ▸ x : (m.inFrame (reverseFrame m h)).LatticeCoordinates)) : q.LatticeCoordinates) = x := by
    subst m
    rw [p.inFramePullback_cancel]
    have cancel {x y : PresentationShape} (eq : x = y) (v : y.LatticeCoordinates) :
        (eq ▸ (eq.symm ▸ v : x.LatticeCoordinates) : y.LatticeCoordinates) = v := by
      subst x
      rfl
    exact cancel _ x
  let d := reverseFrame mid.shape midShape
  let back := frameReplay mid d
  let inverse := back.step.input
  have backTarget : inverse.target = source :=
    CoordinateData.eq_of_shape_eq (back.step.target_shape.trans (restored mid.shape midShape))
  have sameSource : inverse.source = a.symm.source := back.step.source_eq.trans a.symm_source.symm
  have sameTarget : inverse.target = a.symm.target := backTarget.trans (a.symm_target.trans forward.step.source_eq).symm
  have equal : inverse = a.symm := by
    apply ValidInput.ext sameSource sameTarget
    · have left := back.step.marking_eq
      have right := a.symm_marking_of_preserving_zero forward.step.marking_eq
      unfold ValidInput.HasIdentityMarking at left right
      rw [show inverse.marking = _ from left, right]
      exact BoundaryMarking.heq_of_fields (congrArg (fun x : CoordinateData => x.shape.n) sameSource) rfl rfl
    · apply Matrix.toLin'.injective
      rw [← inverse.pullbackEquiv_toLinearMap, ← a.symm.pullbackEquiv_toLinearMap, ValidInput.symm_pullbackEquiv]
      apply LinearMap.ext
      intro x
      change inverse.pullbackEquiv x = a.pullbackEquiv.symm x
      apply a.pullbackEquiv.injective
      rw [LinearEquiv.apply_symm_apply]
      apply (Function.LeftInverse.injective source.contracted.project_embed)
      rw [← forward.step.embedding_apply]
      change p.inFramePullback e ((midShape ▸ mid.contracted : Boundary.Coordinates q 10).embedding
        (inverse.pullbackEquiv x)) = _
      rw [Boundary.Coordinates.embedding_castShape midShape]
      have undoAction : mid.shape.inFramePullback d
          ((back.step.target_shape ▸ inverse.target.contracted :
            Boundary.Coordinates (mid.shape.inFrame d) 10).embedding x) =
            mid.contracted.embedding (inverse.pullbackEquiv x) := back.step.embedding_apply x
      rw [← undoAction, CoordinateData.contracted_cast_of_eq backTarget (restored mid.shape midShape).symm,
        Boundary.Coordinates.embedding_castShape]
      exact restoredAction mid.shape midShape (source.contracted.embedding x)
  exact ⟨Move.frameWord d, back.replay_eq.trans (congrArg Except.ok equal)⟩

/-- The legacy descent proof compares its checked output in the chosen bases. -/
def Realizes (input : ValidInput) (word : List Move) : Prop :=
  ∃ result, replayChecked input.source word = .ok result ∧
    result.target.shape.toRaw = input.target.shape.toRaw ∧
    result.pullback = input.pullback ∧
    result.marking.orientation = input.marking.orientation ∧
    result.marking.shift.val = input.marking.shift.val

/-- Returning the supplied checked input proves exact realization. -/
theorem Realizes.of_replayChecked {input : ValidInput} {word : List Move}
    (replayed : replayChecked input.source word = .ok input) : Realizes input word :=
  ⟨input, replayed, rfl, rfl, rfl, rfl⟩

end ClusterFactorization
