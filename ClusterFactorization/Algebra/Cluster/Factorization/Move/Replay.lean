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

import ClusterFactorization.Control.Except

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

private def findStarEdge (p : PresentationShape) (tail head : ℤ × ℤ) :
    Option (Fin p.cycle.vertices.length) :=
  (List.finRange p.cycle.vertices.length).find? fun i =>
    p.fan.rays[p.rayOfVertex i] == tail && p.fan.rays[p.rayOfVertex (finRotate _ i)] == head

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
      return ⟨step.input, step.restriction.source_eq⟩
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

/-- A successful named star selects the edge with the given endpoints. -/
theorem Move.interpretStructural_star_spec (S : Boundary.ValidatedPresentation) (u v : ℤ × ℤ)
    (out : {a : StructuralInput // a.source = S}) (checked : (Move.star u v).interpretStructural S = .ok out) :
    ∃ (edge : Fin S.shape.cycle.vertices.length),
      S.shape.fan.rays[S.shape.rayOfVertex edge] = u ∧
      S.shape.fan.rays[S.shape.rayOfVertex (finRotate _ edge)] = v ∧
      out = ⟨(PresentationShape.starStructuralStep S edge).input,
        (PresentationShape.starStructuralStep S edge).source_eq⟩ := by
  let p := S.shape
  unfold Move.interpretStructural at checked
  dsimp only at checked
  split at checked
  · rename_i edge found
    have test := List.find?_some found
    change (p.fan.rays[p.rayOfVertex edge] == u && p.fan.rays[p.rayOfVertex (finRotate _ edge)] == v) = true at test
    obtain ⟨a, b⟩ := Bool.and_eq_true_iff.mp test
    exact ⟨edge, eq_of_beq a, eq_of_beq b, (Except.ok.inj checked).symm⟩
  · cases checked

/-- A successful inverse star selects the named ray and restricts its inclusion. -/
theorem Move.interpretStructural_unstar_spec (S : Boundary.ValidatedPresentation) (u : ℤ × ℤ)
    (out : {a : StructuralInput // a.source = S}) (checked : (Move.unstar u).interpretStructural S = .ok out) :
    ∃ (i : Fin S.shape.fan.rays.size) (r : S.shape.UnstarResult i),
      S.shape.fan.rays[i] = u ∧ S.shape.unstarSubdivide i = .ok r ∧
      out.val.RestrictsAuxiliaryMap S r.shape ⟨.preserving, ⟨0, S.shape.history.base_pos⟩⟩ r.inclusion := by
  let p := S.shape
  unfold Move.interpretStructural at checked
  dsimp only at checked
  split at checked
  · rename_i i found
    have test := List.find?_some found
    have ray : p.fan.rays[i] = u := eq_of_beq test
    cases unstar : p.unstarSubdivide i with
    | error err => simp only [p, unstar, Except.mapError, bind, Except.bind] at checked; cases checked
    | ok r =>
      simp only [p, unstar, Except.mapError, bind, Except.bind] at checked
      cases seen : StructuralInput.validateAuxiliaryMove S r.shape r.n_eq
          ⟨.preserving, ⟨0, p.history.base_pos⟩⟩ r.inclusion with
      | error err => simp only [p, seen] at checked; cases checked
      | ok res =>
        simp only [p, seen, pure, Except.pure] at checked
        cases Except.ok.inj checked
        exact ⟨i, r, ray, unstar, StructuralInput.validateAuxiliaryMove_sound seen⟩
  · cases checked

/-- A successful mutation uses the requested label and the induced structural map. -/
theorem Move.interpretStructural_mutate_spec (S : Boundary.ValidatedPresentation) (label : ℕ)
    (out : {a : StructuralInput // a.source = S}) (checked : (Move.mutate label).interpretStructural S = .ok out) :
    ∃ (i : Fin S.shape.labels.size) (r : S.shape.MutationResult i), i.val = label ∧ S.shape.mutate i = .ok r ∧
      let step := r.auxiliaryPullback.structuralStep (source := S)
      out = ⟨step.input, step.restriction.source_eq⟩ := by
  unfold Move.interpretStructural at checked
  dsimp only at checked
  split at checked
  · rename_i bound
    let i : Fin S.shape.labels.size := ⟨label, bound⟩
    cases computed : S.shape.mutate i with
    | error err => simp only [i, computed, Except.mapError, bind, Except.bind] at checked; cases checked
    | ok r =>
      simp only [i, computed, Except.mapError, bind, Except.bind, pure, Except.pure] at checked
      exact ⟨i, r, rfl, computed, (Except.ok.inj checked).symm⟩
  · cases checked

theorem Move.interpretStructural_reframe (source : Boundary.ValidatedPresentation)
    (matrix : Matrix (Fin 2) (Fin 2) ℤ) :
    (Move.reframe matrix).interpretStructural source =
      (PresentationShape.reframeStructural source matrix).mapError MoveError.equivalence := by
  unfold Move.interpretStructural
  rfl

theorem Move.interpretStructural_relabel_order (source : Boundary.ValidatedPresentation) (order : Array ℕ) :
    (Move.relabel order).interpretStructural source =
      (PresentationShape.relabelStructural source order).mapError MoveError.equivalence := by
  unfold Move.interpretStructural
  rfl

/-- A successful ray rotation uses the requested cyclic offset. -/
theorem Move.interpretStructural_rotateRays_spec (S : Boundary.ValidatedPresentation) (shift : ℕ)
    (out : {a : StructuralInput // a.source = S}) (checked : (Move.rotateRays shift).interpretStructural S = .ok out) :
    ∃ i : Fin S.shape.fan.rays.size, i.val = shift ∧ out = PresentationShape.rotateRaysStructural S i := by
  unfold Move.interpretStructural at checked
  dsimp only at checked
  split at checked
  · rename_i bound
    exact ⟨⟨shift, bound⟩, rfl, (Except.ok.inj checked).symm⟩
  · cases checked

/-- A successful boundary rotation uses the requested offset in the minimal boundary. -/
theorem Move.interpretStructural_rotateBoundary_spec (S : Boundary.ValidatedPresentation) (shift : ℕ)
    (out : {a : StructuralInput // a.source = S}) (checked : (Move.rotateBoundary shift).interpretStructural S = .ok out) :
    ∃ i : Fin S.shape.n, i.val = shift ∧ PresentationShape.rotateBoundaryStructural S i = .ok out := by
  unfold Move.interpretStructural at checked
  dsimp only at checked
  split at checked
  · rename_i bound
    exact ⟨⟨shift, bound⟩, rfl, Except.eq_ok_of_mapError_eq_ok checked⟩
  · cases checked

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
    (Move.mutate k.val).interpretStructural source = .ok ⟨step.input, step.restriction.source_eq⟩ := by
  dsimp only [Move.interpretStructural]
  simp only [dite_eq_left k.isLt, computed, Except.mapError, bind, Except.bind, pure, Except.pure]

theorem Move.interpretStructural_relabel (source : Boundary.ValidatedPresentation)
    (σ : Equiv.Perm (Fin source.shape.labels.size)) :
    let step := PresentationShape.relabelStructuralStep source σ
    (Move.relabel (Array.ofFn fun i => (σ i).val)).interpretStructural source =
      .ok ⟨step.input, step.restriction.source_eq⟩ := by
  have seen := PresentationShape.relabelStructural_eq source σ
  rw [Move.interpretStructural_relabel_order, seen]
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
  replayed : replayStructural source word = .ok ⟨step.input, step.restriction.source_eq⟩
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

/-- Express the normalization to a reference fan using the two existing frame moves. -/
def Move.frameWord {f g : Fan} (e : Fan.FrameChange f g) : List Move :=
  [.rotateRays (e.rays f.first).val, .reframe e.symm.matrix]

private theorem frameWord_target (p q : PresentationShape) {f : Fan} (e : Fan.FrameChange f p.fan)
    (hq : q = p.inFrame (p.fan.rotateRaysFrame (e.rays f.first)))
    (rays : f.rays = q.fan.rays.map (ClusterFactorization.frameRay e.symm.matrix)) :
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
    (rays : f.rays = q.fan.rays.map (ClusterFactorization.frameRay e.symm.matrix)) :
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
  have fan : q.fan = p.fan.rotateRays shift := congrArg PresentationShape.fan first.restriction.target_shape
  have rays : f.rays = q.fan.rays.map (ClusterFactorization.frameRay e.symm.matrix) := by
    rw [fan]
    exact e.rotated_map_eq.symm
  let d := q.fan.frameChangeOfMap f e.symm.matrix e.symm.matrix_det rays
  let second := PresentationShape.frameStructuralStep rotated d
  have r₁ : (Move.rotateRays shift.val).interpretStructural source = .ok ⟨first.input, first.restriction.source_eq⟩ := by
    dsimp only [Move.interpretStructural]
    rw [dite_eq_left shift.isLt]
    rfl
  have r₂ : (Move.reframe e.symm.matrix).interpretStructural rotated = .ok ⟨second.input, second.restriction.source_eq⟩ := by
    change (PresentationShape.reframeStructural rotated e.symm.matrix).mapError MoveError.equivalence = _
    rw [PresentationShape.reframeStructural_eq rotated f _ e.symm.matrix_det rays]
    rfl
  have checked := replayStructural_append (replayStructural_single r₁) (replayStructural_single r₂)
  let assembled := first.comp second
  let endpoint := frameWord_target p q e first.restriction.target_shape rays
  let step := assembled.transportTarget endpoint (fun x => by
    have transported {a b : PresentationShape} (same : a = b) (z : a.LatticeCoordinates) :
        (LinearEquiv.cast (R := ℤ) (M := fun a : PresentationShape => a.LatticeCoordinates) same) z =
          (same ▸ z : b.LatticeCoordinates) := by
      subst b
      rfl
    exact (frameWord_pullback p q e first.restriction.target_shape rays x).trans
      (congrArg (p.inFramePullback c) (transported first.restriction.target_shape (q.inFramePullback d x)).symm))
  have input : step.input = first.input.comp second.input second.restriction.source_eq := by
    simp only [step, assembled, StructuralInput.AuxiliaryRestriction.transportTarget_input,
      StructuralInput.AuxiliaryRestriction.comp_input]
  refine ⟨step, ?_, ?_⟩
  · exact checked.trans (congrArg Except.ok (Subtype.ext input.symm))
  · rw [input]
    exact StructuralInput.Admissible.comp second.restriction.source_eq (PresentationShape.frameStructuralStep_admissible source c)
      (PresentationShape.frameStructuralStep_admissible rotated d)

/-- Replaying the inverse frame restores the full structural action at arbitrary rank. -/
def frameReplayStructural_inverse {source : Boundary.ValidatedPresentation} {f : Fan}
    (e : Fan.FrameChange f source.shape.fan) : (frameReplayStructural source e).step.input.InverseReplay := by
  let forward := frameReplayStructural source e
  let p := source.shape
  let q := p.inFrame e
  let a := forward.step.input
  let mid := a.target
  let midShape : mid.shape = q := forward.step.restriction.target_shape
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
  have acted : a.comp back.step.input back.step.restriction.source_eq = StructuralInput.refl a.source :=
    ((StructuralInput.AuxiliaryRestriction.comp_input forward.step back.step).symm.trans
      ((StructuralInput.AuxiliaryRestriction.transportTarget_input combined _ _).symm.trans closed.identity_input)).trans
      (congrArg StructuralInput.refl forward.step.restriction.source_eq.symm)
  have action := a.eq_symm_of_comp_eq_refl back.step.input back.step.restriction.source_eq acted
  have equal : (⟨back.step.input, back.step.restriction.source_eq⟩ : {b : StructuralInput // b.source = mid}) =
      ⟨a.symm, rfl⟩ := Subtype.ext action
  exact ⟨Move.frameWord d, back.replayed.trans (congrArg Except.ok equal)⟩

end ClusterFactorization
