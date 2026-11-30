/-
Copyright (c) 2026 The ClusterFactorization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ClusterFactorization contributors
-/

module

public import ClusterFactorization.Algebra.Cluster.Factorization.Boundary.Synchronize
public import ClusterFactorization.Geometry.Toric.Algebraic.Lattice.StarSubdivision.Order

/-! # Orthogonal extension across one paired boundary subdivision -/

public section

namespace ClusterFactorization.Boundary

/-- A side on which a prescribed fan refinement is to be executed. -/
inductive RefinementSide
  | source
  | target

private theorem pathPullback_castShape {base endFan : Fan}
    (path : Fan.StarPath base endFan) {p q : PresentationShape} (h : p = q) (he : endFan = q.fan)
    (x : (r : ℕ) → base.Coordinates r) :
    (h ▸ (path.toEndpoint (he.trans (congrArg PresentationShape.fan h).symm)).val.pullback p.labels.size (x _) :
      q.LatticeCoordinates) = (path.toEndpoint he).val.pullback q.labels.size (x _) := by
  cases h
  rfl

/-- In a paired refinement, appending the target star includes the old base pullback. -/
private theorem appendedStar_pullback {base : Fan} (q : PresentationShape)
    (path : Fan.StarPath base q.fan) (edge : Fin q.cycle.vertices.length)
    (y : (r : ℕ) → base.Coordinates r) :
    let q' := q.starSubdivide edge
    let star : Fan.StarPath q.fan q'.fan := .cons (q.rayOfVertex edge) (.nil q'.fan)
    ((path.append star).toEndpoint (rfl : q'.fan = q'.fan)).val.pullback q'.labels.size (y _) =
      q.starInclusion edge (path.pullback q.labels.size (y _)) := by
  let q' := q.starSubdivide edge
  let terminal := q.fan.starSubdivide (q.rayOfVertex edge)
  let star : Fan.StarPath q.fan terminal := .cons (q.rayOfVertex edge) (.nil terminal)
  change (path.append star).pullback q'.labels.size (y _) = _
  rw [Fan.StarPath.pullback_append, q.starInclusion_apply,
    q.starSplitting_family edge (fun r => path.pullback r (y r)), ← Fan.starPullback_apply]
  let value := path.pullback q'.labels.size (y _)
  exact (Fan.StarPath.pullback_cons (q.rayOfVertex edge) (.nil terminal) q'.labels.size value).trans
    (Fan.StarPath.pullback_nil terminal _ _)

private theorem pathCorner_castShape {base endFan : Fan} (path : Fan.StarPath base endFan)
    {p q : PresentationShape} (hs : p = q) (he : endFan = q.fan)
    (i : Fin path.edges.length) :
    (hs ▸ (path.toEndpoint (he.trans (congrArg PresentationShape.fan hs).symm)).val.cornerExceptional p.labels.size
      (finCongr (congrArg List.length
        (path.toEndpoint (he.trans (congrArg PresentationShape.fan hs).symm)).property.symm) i) :
      q.LatticeCoordinates) =
    (path.toEndpoint he).val.cornerExceptional q.labels.size
      (finCongr (congrArg List.length (path.toEndpoint he).property.symm) i) := by
  cases hs
  rfl

set_option backward.isDefEq.respectTransparency false in
private theorem rootCoordinates_at_intact {p : PresentationShape} {base : Fan} (root : Fin base.rays.size)
    (source : Fan.StarPath base p.fan) (position : Fin p.fan.rays.size)
    (rest : Fan.StarPath (base.starSubdivide root) (p.fan.starSubdivide position))
    (x : ∀ r, base.Coordinates r) (coeff : ℤ)
    (pullback : ∀ r, rest.pullback r (base.starCoordinatesEquiv root r (x r, coeff)) =
      p.fan.starCoordinatesEquiv position r (source.pullback r (x r), coeff)) :
    let edge := p.rayOfVertex.symm position
    let pp := p.starSubdivide edge
    let hp : p.fan.starSubdivide position = pp.fan :=
      congrArg p.fan.starSubdivide (p.rayOfVertex.apply_symm_apply position).symm
    (rest.toEndpoint hp).val.pullback pp.labels.size (base.starCoordinatesEquiv root _ (x _, coeff)) =
      p.starSplitting edge (source.pullback p.labels.size (x _), coeff) := by
  dsimp only
  rw [Fan.StarPath.pullback_toEndpoint, pullback,
    p.starSplitting_family _ (fun r => source.pullback r (x r))]
  have castStar (i j : Fin p.fan.rays.size) (h : i = j) (r : ℕ) (v : p.fan.Coordinates r) :
      (congrArg p.fan.starSubdivide h ▸ p.fan.starCoordinatesEquiv i r (v, coeff) :
        (p.fan.starSubdivide j).Coordinates r) = p.fan.starCoordinatesEquiv j r (v, coeff) := by
    subst j
    rfl
  exact castStar position _ (p.rayOfVertex.apply_symm_apply position).symm _ _

/-- Continue a checked word with the star at the specified edge of its terminal presentation. -/
def ReplayedSide.appendStar {start : ValidatedPresentation} {finish : PresentationShape}
    (previous : ReplayedSide start finish) (edge : Fin previous.action.val.target.shape.cycle.vertices.length) :
    ReplayedSide start (previous.action.val.target.shape.starSubdivide edge) :=
  let endpoint := previous.action.val.target
  let step := PresentationShape.starStructuralStep endpoint edge
  let out := previous.append step.source_eq (Move.interpretStructural_starAt endpoint edge)
    step.marking_eq step.admissible
  ⟨out.word, out.action, out.replayed, step.target_shape, out.marking, out.admissible⟩

private def ReplayedSide.appendStar_inverse {start : ValidatedPresentation} {finish : PresentationShape}
    (previous : ReplayedSide start finish) (undo : previous.action.val.InverseReplay)
    (edge : Fin previous.action.val.target.shape.cycle.vertices.length) :
    (previous.appendStar edge).action.val.InverseReplay := by
  let endpoint := previous.action.val.target
  let step := PresentationShape.starStructuralStep endpoint edge
  let replayed := replayStructural_single (Move.interpretStructural_starAt endpoint edge)
  have stars : ∀ m ∈ [Move.starAt endpoint.shape edge], m.IsStar := by
    intro m hm
    rw [List.mem_singleton.mp hm]
    exact Move.isStar_starAt _ _
  exact undo.append (StructuralInput.InverseReplay.ofStars replayed stars) step.source_eq

/-- The correspondence of the synchronized directed boundaries determines the other edge. -/
abbrev AlignedSynchronization.correspondingEdge {input : StructuralInput} (sync : AlignedSynchronization input)
    (edge : Fin sync.source.action.val.target.shape.cycle.vertices.length) :
    Fin sync.target.action.val.target.shape.cycle.vertices.length :=
  finCongr sync.cycleSize.symm edge

/-- Refine both sides of a synchronized boundary, preserving the original endpoints
and extending both independently replayed words. -/
def AlignedSynchronization.pairedStar {input : StructuralInput} (sync : AlignedSynchronization input)
    (edge : Fin sync.source.action.val.target.shape.cycle.vertices.length) : AlignedSynchronization input := by
  let p := sync.source.action.val.target.shape
  let q := sync.target.action.val.target.shape
  let other := sync.correspondingEdge edge
  have matching := History.addressed_insert_matching q.history p.history sync.same_leaves other edge rfl
  refine ⟨p.starSubdivide edge, q.starSubdivide other,
    sync.source.appendStar edge, sync.target.appendStar other, sync.target.appendStar_inverse sync.targetUndo other,
    matching.1, ?_⟩
  intro address
  change address ∈ (q.history.insert q.history.minimal_le other).addressed.splits.map Prod.fst ↔
    address ∈ (p.history.insert p.history.minimal_le edge).addressed.splits.map Prod.fst
  rw [q.history.addressed_insert_splits, p.history.addressed_insert_splits, matching.2, List.mem_append, List.mem_append]
  exact or_congr (sync.same_splits address) Iff.rfl

theorem AlignedSynchronization.pairedStar_source_shape {input : StructuralInput}
    (sync : AlignedSynchronization input) (edge : Fin sync.source.action.val.target.shape.cycle.vertices.length) :
    (sync.pairedStar edge).source.action.val.target.shape = sync.source.action.val.target.shape.starSubdivide edge :=
  (sync.pairedStar edge).source.shape

theorem AlignedSynchronization.pairedStar_target_shape {input : StructuralInput}
    (sync : AlignedSynchronization input) (edge : Fin sync.source.action.val.target.shape.cycle.vertices.length) :
    (sync.pairedStar edge).target.action.val.target.shape =
      sync.target.action.val.target.shape.starSubdivide (sync.correspondingEdge edge) :=
  (sync.pairedStar edge).target.shape

set_option maxHeartbeats 600000 in
set_option backward.isDefEq.respectTransparency false in
/-- The replayed refinement acts by the old isometry and the identity on the new corner. -/
theorem AlignedSynchronization.pairedStar_pullback {input : StructuralInput} (sync : AlignedSynchronization input)
    (marking : input.HasIdentityMarking) (edge : Fin sync.source.action.val.target.shape.cycle.vertices.length) :
    let next := sync.pairedStar edge
    ∀ x : next.target.action.val.target.shape.LatticeCoordinates,
      (sync.pairedStar_source_shape edge ▸ next.pullback marking x :
        (sync.source.action.val.target.shape.starSubdivide edge).LatticeCoordinates) =
        PresentationShape.pairedStarPullback sync.cycleSize (sync.pullback marking) edge
          ((sync.pairedStar_target_shape edge) ▸ x :
            (sync.target.action.val.target.shape.starSubdivide (sync.correspondingEdge edge)).LatticeCoordinates) := by
  let first := sync.source.action.val.target
  let last := sync.target.action.val.target
  let p := first.shape
  let q := last.shape
  let other := sync.correspondingEdge edge
  let left := PresentationShape.starStructuralStep first edge
  let right := PresentationShape.starStructuralStep last other
  let next := sync.pairedStar edge
  let ls := sync.pairedStar_source_shape edge
  let rs := sync.pairedStar_target_shape edge
  let A := LinearEquiv.cast (R := ℤ) (M := fun p : PresentationShape => p.LatticeCoordinates) ls
  let B := LinearEquiv.cast (R := ℤ) (M := fun p : PresentationShape => p.LatticeCoordinates) rs
  let expected := PresentationShape.pairedStarPullback sync.cycleSize (sync.pullback marking) edge
  have cast_apply {p q : PresentationShape} (same : p = q) (z : p.LatticeCoordinates) :
      (LinearEquiv.cast (R := ℤ) (M := fun a : PresentationShape => a.LatticeCoordinates) same) z =
        (same ▸ z : q.LatticeCoordinates) := by
    subst q
    rfl
  have rank_apply {a b : ValidatedPresentation} (same : a = b) (z : Fin a.rank → ℤ) :
      (LinearEquiv.piCongrLeft' ℤ (fun _ => ℤ) (finCongr (congrArg ValidatedPresentation.rank same))) z =
        (same ▸ z : Fin b.rank → ℤ) := by
    subst b
    rfl
  have boundary_cast {a b : PresentationShape} (same : a = b) (i : Fin a.cycle.vertices.length) :
      (same ▸ a.boundaryClass (a.rayOfVertex i) : b.LatticeCoordinates) =
        b.boundaryClass (b.rayOfVertex (finCongr
          (congrArg (fun p : PresentationShape => p.cycle.vertices.length) same) i)) := by
    subst b
    rfl
  have casts_cancel {a b : ValidatedPresentation} (h : a = b) (z : Fin b.rank → ℤ) :
      (h ▸ (h.symm ▸ z : Fin a.rank → ℤ) : Fin b.rank → ℤ) = z := by
    subst b
    rfl
  dsimp only
  intro x
  change (ls ▸ next.pullback marking x : (p.starSubdivide edge).LatticeCoordinates) =
    expected (rs ▸ x)
  rw [← cast_apply ls, ← cast_apply rs]
  let R := A.toLinearMap.comp (next.pullback marking).toLinearMap
  let T := expected.toLinearMap.comp B.toLinearMap
  change R x = T x
  let target := next.target.action.val.target
  apply LinearMap.congr_fun (target.contracted.auxiliaryMap_ext target.contraction_eq (A := R) (B := T) ?_ ?_)
  · intro y
    change A (next.pullback marking (target.contracted.embedding y)) =
      expected (B (target.contracted.embedding y))
    rw [cast_apply ls, cast_apply rs]
    let g := synchronizedResidual input sync.source.action sync.target.action
    let new := synchronizedResidual input next.source.action next.target.action
    let z : Fin last.rank → ℤ := right.source_eq ▸ right.input.pullbackEquiv y
    have newEmbed := next.pullback_embedding marking y
    change next.pullback marking (target.contracted.embedding y) =
      left.input.target.contracted.embedding (new.pullbackEquiv y) at newEmbed
    rw [newEmbed]
    have embedLeft := left.embedding_apply (new.pullbackEquiv y)
    have embedRight := right.embedding_apply y
    rw [Coordinates.embedding_castShape] at embedLeft embedRight
    have hSource := synchronizedResidual_appendSource input sync.source.action next.target.action
      left.input left.source_eq y
    have hTarget := synchronizedResidual_appendTarget input sync.source.action sync.target.action
      right.input right.source_eq y
    have update : (left.source_eq ▸ left.input.pullbackEquiv (new.pullbackEquiv y) : Fin first.rank → ℤ) =
        g.pullbackEquiv z := by
      have source : left.input.pullbackEquiv (new.pullbackEquiv y) =
          (left.source_eq.symm ▸ g.pullbackEquiv z : Fin left.input.source.rank → ℤ) := by
        exact hSource.trans ((congrArg
          (LinearEquiv.piCongrLeft' ℤ (fun _ => ℤ) (finCongr (congrArg ValidatedPresentation.rank left.source_eq.symm)))
          (hTarget.trans (congrArg g.pullbackEquiv (rank_apply right.source_eq _)))).trans
          (rank_apply left.source_eq.symm _))
      rw [source]
      exact casts_cancel left.source_eq (g.pullbackEquiv z)
    have included : p.starInclusion edge (first.contracted.embedding (g.pullbackEquiv z)) =
        expected (q.starInclusion other (last.contracted.embedding z)) := by
      have old := sync.pullback_embedding marking z
      change sync.pullback marking (last.contracted.embedding z) = first.contracted.embedding (g.pullbackEquiv z) at old
      rw [← old, PresentationShape.starInclusion_apply,
        PresentationShape.starInclusion_apply]
      exact (PresentationShape.pairedStarPullback_apply sync.cycleSize (sync.pullback marking) edge
        (last.contracted.embedding z) 0).symm
    change (left.target_shape ▸ left.input.target.contracted.embedding (new.pullbackEquiv y) :
      (p.starSubdivide edge).LatticeCoordinates) =
        expected (right.target_shape ▸ right.input.target.contracted.embedding y)
    exact embedLeft.trans
      ((congrArg (p.starInclusion edge ∘ first.contracted.embedding) update).trans
        (included.trans (congrArg expected embedRight).symm))
  · intro u
    let i := target.shape.rayOfVertex.symm u
    have ray : target.shape.rayOfVertex i = u := target.shape.rayOfVertex.apply_symm_apply u
    change A (next.pullback marking (target.shape.boundaryClass u)) = expected (B (target.shape.boundaryClass u))
    rw [cast_apply ls, cast_apply rs, ← ray, next.pullback_boundary marking, boundary_cast ls, boundary_cast rs]
    let length (p : PresentationShape) := p.cycle.vertices.length
    let j := finCongr (congrArg length rs) i
    have same : finCongr (congrArg length ls) (finCongr next.cycleSize i) =
        finCongr (PresentationShape.pairedStar_cycleSize sync.cycleSize edge) j := Fin.ext rfl
    change (p.starSubdivide edge).boundaryClass
      ((p.starSubdivide edge).rayOfVertex (finCongr (congrArg length ls) (finCongr next.cycleSize i))) =
        expected ((q.starSubdivide other).boundaryClass ((q.starSubdivide other).rayOfVertex j))
    rw [same]
    exact (PresentationShape.pairedStar_preservesBoundary sync.cycleSize (sync.pullback marking)
      (sync.pullback_boundary marking) edge j).symm

/-- The fan of the selected side of a synchronized pair. -/
@[expose] def AlignedSynchronization.refinementFan {input : StructuralInput}
    (sync : AlignedSynchronization input) : RefinementSide → Fan
  | .source => sync.source.action.val.target.shape.fan
  | .target => sync.target.action.val.target.shape.fan

/-- The new synchronized pair and the geometric refinements on both sides. -/
structure AlignedSynchronization.Refinement {input : StructuralInput} (initial : AlignedSynchronization input) where
  synchronized : AlignedSynchronization input
  sourcePath : Fan.StarPath (initial.refinementFan .source) (synchronized.refinementFan .source)
  targetPath : Fan.StarPath (initial.refinementFan .target) (synchronized.refinementFan .target)

private def AlignedSynchronization.refinementStep {input : StructuralInput} (sync : AlignedSynchronization input)
    (edge : Fin sync.source.action.val.target.shape.cycle.vertices.length) : sync.Refinement := by
  let p := sync.source.action.val.target.shape
  let q := sync.target.action.val.target.shape
  let next := sync.pairedStar edge
  let other := sync.correspondingEdge edge
  let left : Fan.StarPath p.fan (p.starSubdivide edge).fan := .cons (p.rayOfVertex edge) (.nil _)
  let right : Fan.StarPath q.fan (q.starSubdivide other).fan := .cons (q.rayOfVertex other) (.nil _)
  have source : next.source.action.val.target.shape = p.starSubdivide edge := next.source.shape
  have target : next.target.action.val.target.shape = q.starSubdivide other := next.target.shape
  exact ⟨next, (left.toEndpoint (congrArg PresentationShape.fan source).symm).val,
    (right.toEndpoint (congrArg PresentationShape.fan target).symm).val⟩

private def AlignedSynchronization.refinementEdge {input : StructuralInput} (sync : AlignedSynchronization input)
    (side : RefinementSide) (i : Fin (sync.refinementFan side).rays.size) :
    Fin sync.source.action.val.target.shape.cycle.vertices.length :=
  let p := sync.source.action.val.target.shape
  let q := sync.target.action.val.target.shape
  match side with
  | .source => p.rayOfVertex.symm i
  | .target => finCongr sync.cycleSize (q.rayOfVertex.symm i)

private theorem AlignedSynchronization.refinementStep_fan {input : StructuralInput}
    (sync : AlignedSynchronization input) (side : RefinementSide) (i : Fin (sync.refinementFan side).rays.size) :
    (sync.refinementStep (sync.refinementEdge side i)).synchronized.refinementFan side =
      (sync.refinementFan side).starSubdivide i := by
  cases side with
  | source =>
    let p := sync.source.action.val.target.shape
    let e := sync.refinementEdge .source i
    let next := sync.pairedStar e
    have shape : next.source.action.val.target.shape = p.starSubdivide e := next.source.shape
    exact (congrArg PresentationShape.fan shape).trans (congrArg p.fan.starSubdivide (p.rayOfVertex.apply_symm_apply i))
  | target =>
    let q := sync.target.action.val.target.shape
    let e := sync.refinementEdge .target i
    let next := sync.pairedStar e
    have shape : next.target.action.val.target.shape = q.starSubdivide (sync.correspondingEdge e) := next.target.shape
    have other : sync.correspondingEdge e = q.rayOfVertex.symm i := Fin.ext rfl
    exact (congrArg PresentationShape.fan shape).trans
      (congrArg q.fan.starSubdivide ((congrArg q.rayOfVertex other).trans (q.rayOfVertex.apply_symm_apply i)))

/-- Carry an arbitrary star path through synchronization at both ends. -/
def AlignedSynchronization.refineAlong {input : StructuralInput} (side : RefinementSide)
    {f g : Fan} (path : Fan.StarPath f g) (sync : AlignedSynchronization input)
    (start : sync.refinementFan side = f) :
    { result : sync.Refinement // result.synchronized.refinementFan side = g } :=
  match path with
  | .nil _ => ⟨⟨sync, .nil _, .nil _⟩, start⟩
  | @Fan.StarPath.cons f _ i rest =>
    let j := finCongr (congrArg (fun fan : Fan => fan.rays.size) start.symm) i
    let first := sync.refinementStep (sync.refinementEdge side j)
    have transport {a b : Fan} (eq : a = b) (i : Fin b.rays.size) :
        a.starSubdivide (finCongr (congrArg (fun fan : Fan => fan.rays.size) eq.symm) i) = b.starSubdivide i := by
      subst b
      rfl
    have reached : first.synchronized.refinementFan side = f.starSubdivide i :=
      (sync.refinementStep_fan side j).trans (transport start i)
    let last := refineAlong side rest first.synchronized reached
    ⟨⟨last.val.synchronized, first.sourcePath.append last.val.sourcePath,
      first.targetPath.append last.val.targetPath⟩, last.property⟩

namespace AlignedSynchronization

variable {input : StructuralInput} (s : AlignedSynchronization input)

/-- Add the selected paired subdivision, if there is one. -/
def subdivideAt (edge : Option (Fin s.source.action.val.target.shape.cycle.vertices.length)) :
    AlignedSynchronization input :=
  edge.elim s s.pairedStar

/-- Absorb the selected root into the source base and retain the target base. -/
structure PreparedRoot (sourceBase targetBase : Fan) (root : Fin sourceBase.rays.size) where
  insertedEdge : Option (Fin s.source.action.val.target.shape.cycle.vertices.length)
  sourcePath : Fan.StarPath (sourceBase.starSubdivide root) (s.subdivideAt insertedEdge).source.action.val.target.shape.fan
  targetPath : Fan.StarPath targetBase (s.subdivideAt insertedEdge).target.action.val.target.shape.fan

namespace PreparedRoot

variable {s} {sourceBase targetBase : Fan} {root : Fin sourceBase.rays.size}
  (out : s.PreparedRoot sourceBase targetBase root)

abbrev synchronized : AlignedSynchronization input :=
  s.subdivideAt out.insertedEdge

abbrev source : PresentationShape := out.synchronized.source.action.val.target.shape

abbrev target : PresentationShape := out.synchronized.target.action.val.target.shape

private theorem labelCount (edge : Option (Fin s.source.action.val.target.shape.cycle.vertices.length)) :
    (s.subdivideAt edge).source.action.val.target.shape.labels.size = s.source.action.val.target.shape.labels.size := by
  cases edge with
  | none => rfl
  | some edge =>
    exact (congrArg (fun p : PresentationShape => p.labels.size) (s.pairedStar_source_shape edge)).trans
      (PresentationShape.starSubdivide_labelCount _ _)

/-- Subdivision retains the original label order. -/
def labelIndex : Fin s.source.action.val.target.shape.labels.size ≃ Fin out.source.labels.size :=
  finCongr (labelCount out.insertedEdge).symm

@[simp] theorem labelIndex_val (i : Fin s.source.action.val.target.shape.labels.size) :
    (out.labelIndex i).val = i.val := by
  unfold labelIndex
  rfl

theorem preservesCharges (i : Fin s.source.action.val.target.shape.labels.size) :
    out.source.charge (out.labelIndex i) = s.source.action.val.target.shape.charge i := by
  let p := s.source.action.val.target.shape
  change ((s.subdivideAt out.insertedEdge).source.action.val.target.shape).charge
    (finCongr (labelCount out.insertedEdge).symm i) = p.charge i
  generalize out.insertedEdge = e
  cases e with
  | none => rfl
  | some edge =>
    have charge (q : PresentationShape) (h : q = p.starSubdivide edge)
        (n : q.labels.size = p.labels.size) : q.charge (finCongr n.symm i) = p.charge i := by
      subst q
      exact p.starSubdivide_charge edge i
    exact charge _ (s.pairedStar_source_shape edge) (labelCount (s := s) (some edge))

end PreparedRoot

private def prepareRootAt {sourceBase targetBase : Fan}
    {sourcePath : Fan.StarPath sourceBase s.source.action.val.target.shape.fan}
    {root : Fin sourceBase.rays.size} (targetPath : Fan.StarPath targetBase s.target.action.val.target.shape.fan)
    (front : sourcePath.Front root) : s.PreparedRoot sourceBase targetBase root :=
  match front with
  | .present rest => ⟨none, rest, targetPath⟩
  | .intact position _ _ rest =>
    let p := s.source.action.val.target.shape
    let q := s.target.action.val.target.shape
    let edge := p.rayOfVertex.symm position
    let other := s.correspondingEdge edge
    have same := p.rayOfVertex.apply_symm_apply position
    have hp : p.fan.starSubdivide position = (p.starSubdivide edge).fan :=
      congrArg p.fan.starSubdivide same.symm
    let star : Fan.StarPath q.fan (q.starSubdivide other).fan :=
      .cons (q.rayOfVertex other) (.nil _)
    ⟨some edge, (rest.toEndpoint (hp.trans (congrArg PresentationShape.fan (s.pairedStar_source_shape edge)).symm)).val,
      ((targetPath.append star).toEndpoint (congrArg PresentationShape.fan (s.pairedStar_target_shape edge)).symm).val⟩

/-- Bring the root to the front, performing a paired star when its ray is missing. -/
def prepareRoot {sourceBase targetBase : Fan}
    (source : Fan.StarPath sourceBase s.source.action.val.target.shape.fan)
    (target : Fan.StarPath targetBase s.target.action.val.target.shape.fan)
    (root : Fin sourceBase.rays.size) : s.PreparedRoot sourceBase targetBase root :=
  s.prepareRootAt target (source.front root)

/-- Preparing a root after a base ray with zero corner incidence adds an
actual paired star, and only the new root is incident to that ray. -/
theorem prepareRoot_of_no_incidence {sourceBase targetBase : Fan}
    (sourcePath : Fan.StarPath sourceBase s.source.action.val.target.shape.fan)
    (targetPath : Fan.StarPath targetBase s.target.action.val.target.shape.fan)
    (root : Fin sourceBase.rays.size)
    (absent : ∀ c, sourcePath.rayIncidence root c = 0) :
    let out := s.prepareRoot sourcePath targetPath root
    out.insertedEdge.isSome ∧
      ∀ c, out.sourcePath.rayIncidence (sourceBase.starSubdivideLift root root) c = 0 := by
  have hi := sourcePath.front_intact_of_no_incidence root absent
  have transported {f p q : Fan} (path : Fan.StarPath f p) (eq : p = q) (v : Fin f.rays.size)
      (none : ∀ c, path.rayIncidence v c = 0) :
      ∀ c, (path.toEndpoint eq).val.rayIncidence v c = 0 := by
    cases eq
    exact none
  unfold prepareRoot
  generalize sourcePath.front root = front at hi ⊢
  cases front with
  | present _ => exact hi.elim
  | intact position left right rest =>
    refine ⟨rfl, ?_⟩
    exact transported rest _ _ hi

set_option maxHeartbeats 600000 in
private theorem pairedStar_pairing (marking : input.HasIdentityMarking)
    (edge : Fin s.source.action.val.target.shape.cycle.vertices.length) :
    let next := s.pairedStar edge
    let p := next.source.action.val.target.shape
    let pp := s.source.action.val.target.shape.starSubdivide edge
    ∀ x : p.LatticeCoordinates, ∀ y : next.target.action.val.target.shape.LatticeCoordinates,
      (p.fan.gram p.labels.size).toBilin' (next.pullback marking y) x =
        (pp.fan.gram pp.labels.size).toBilin'
          (PresentationShape.pairedStarPullback s.cycleSize (s.pullback marking) edge
            (s.pairedStar_target_shape edge ▸ y))
          (Eq.rec (motive := fun q _ => q.LatticeCoordinates) x (s.pairedStar_source_shape edge)) := by
  dsimp only
  intro x y
  let pp := s.source.action.val.target.shape.starSubdivide edge
  have cast_pair {p q : PresentationShape} (eq : p = q) (u v : p.LatticeCoordinates) :
      (p.fan.gram p.labels.size).toBilin' u v =
        (q.fan.gram q.labels.size).toBilin' (eq ▸ u) (eq ▸ v) := by
    subst q
    rfl
  exact (cast_pair (s.pairedStar_source_shape edge) _ _).trans
    (congrArg (fun z : pp.LatticeCoordinates =>
      (pp.fan.gram pp.labels.size).toBilin' z
        (Eq.rec (motive := fun q _ => q.LatticeCoordinates) x (s.pairedStar_source_shape edge)))
      (s.pairedStar_pullback marking edge y))

set_option backward.isDefEq.respectTransparency false in
/-- Root preparation preserves pairing with a target base class, including orthogonality of an inserted root. -/
theorem prepareRoot_pairing_coordinates (marking : input.HasIdentityMarking) {sourceBase targetBase : Fan}
    (source : Fan.StarPath sourceBase s.source.action.val.target.shape.fan)
    (target : Fan.StarPath targetBase s.target.action.val.target.shape.fan)
    (root : Fin sourceBase.rays.size) (x : ∀ r, sourceBase.Coordinates r) (y : ∀ r, targetBase.Coordinates r)
    (newCornerCoeff : ℤ) :
    let p := s.source.action.val.target.shape
    let q := s.target.action.val.target.shape
    let out := s.prepareRoot source target root
    let a := out.source.labels.size
    let b := out.target.labels.size
    (out.source.fan.gram a).toBilin'
      (out.synchronized.pullback marking (out.targetPath.pullback b (y b)))
      (out.sourcePath.pullback a
      (sourceBase.starCoordinatesEquiv root a (x a, if out.insertedEdge.isSome then newCornerCoeff else 0))) =
    (p.fan.gram p.labels.size).toBilin'
      (s.pullback marking (target.pullback q.labels.size (y q.labels.size)))
      (source.pullback p.labels.size (x p.labels.size)) := by
  let p := s.source.action.val.target.shape
  let q := s.target.action.val.target.shape
  let pairing (out : s.PreparedRoot sourceBase targetBase root) : ℤ :=
    let a := out.source.labels.size
    let b := out.target.labels.size
    (out.source.fan.gram a).toBilin'
      (out.synchronized.pullback marking (out.targetPath.pullback b (y b)))
      (out.sourcePath.pullback a
      (sourceBase.starCoordinatesEquiv root a (x a, if out.insertedEdge.isSome then newCornerCoeff else 0)))
  change pairing (s.prepareRootAt target (source.front root)) = _
  suffices h : ∀ front : source.Front root, (∀ r, front.PreservesCoordinates r (x r) newCornerCoeff) →
      pairing (s.prepareRootAt target front) = _ from
    h _ (fun r => source.front_coordinates root r (x r) newCornerCoeff)
  intro front hfront
  cases front with
  | present rest =>
    dsimp only [pairing, prepareRootAt, Fan.StarPath.Front.PreservesCoordinates] at hfront ⊢
    have same : rest.pullback p.labels.size (sourceBase.starPullback root p.labels.size (x _)) =
        source.pullback p.labels.size (x _) := hfront p.labels.size
    simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, ← Fan.starPullback_apply]
    exact congrArg ((p.fan.gram p.labels.size).toBilin'
      (s.pullback marking (target.pullback q.labels.size (y _)))) same
  | intact pos _ _ rest =>
    dsimp only [pairing, prepareRootAt, Fan.StarPath.Front.PreservesCoordinates] at hfront ⊢
    let edge := p.rayOfVertex.symm pos
    let other := s.correspondingEdge edge
    let pp := p.starSubdivide edge
    let qq := q.starSubdivide other
    let after := s.pairedStar edge
    have hp : p.fan.starSubdivide pos = pp.fan :=
      congrArg p.fan.starSubdivide (p.rayOfVertex.apply_symm_apply pos).symm
    let star : Fan.StarPath q.fan qq.fan := .cons (q.rayOfVertex other) (.nil _)
    let z (r : ℕ) := sourceBase.starCoordinatesEquiv root r (x r, newCornerCoeff)
    have hx := rootCoordinates_at_intact root source pos rest x newCornerCoeff hfront
    simp only [Option.isSome_some, ↓reduceIte]
    let left := (rest.toEndpoint (hp.trans (congrArg PresentationShape.fan (s.pairedStar_source_shape edge)).symm)).val
    let right := ((target.append star).toEndpoint (congrArg PresentationShape.fan (s.pairedStar_target_shape edge)).symm).val
    have targetAdded :
        ((target.append star).toEndpoint (rfl : qq.fan = qq.fan)).val.pullback qq.labels.size (y _) =
          q.starInclusion other (target.pullback q.labels.size (y _)) :=
      appendedStar_pullback q target other y
    change (after.source.action.val.target.shape.fan.gram after.source.action.val.target.shape.labels.size).toBilin'
      (after.pullback marking (right.pullback after.target.action.val.target.shape.labels.size (y _)))
      (left.pullback after.source.action.val.target.shape.labels.size (z _)) = _
    rw [s.pairedStar_pairing marking edge,
      pathPullback_castShape rest (s.pairedStar_source_shape edge) hp z,
      pathPullback_castShape (target.append star) (s.pairedStar_target_shape edge) rfl y, hx,
      targetAdded, q.starInclusion_apply,
      PresentationShape.pairedStarPullback_apply, p.starSplitting_pairing]
    simp only [zero_mul, sub_zero]
    rfl

/-- Preparing the root preserves the intersection with any pullback from the target base. -/
theorem prepareRoot_pairing (marking : input.HasIdentityMarking) {sourceBase targetBase : Fan}
    (source : Fan.StarPath sourceBase s.source.action.val.target.shape.fan)
    (target : Fan.StarPath targetBase s.target.action.val.target.shape.fan)
    (root : Fin sourceBase.rays.size) (x : ∀ r, sourceBase.Coordinates r) (y : ∀ r, targetBase.Coordinates r) :
    let p := s.source.action.val.target.shape
    let q := s.target.action.val.target.shape
    let out := s.prepareRoot source target root
    let a := out.source.labels.size
    let b := out.target.labels.size
    (out.source.fan.gram a).toBilin'
      (out.synchronized.pullback marking (out.targetPath.pullback b (y b)))
      (out.sourcePath.pullback a (sourceBase.starPullback root a (x a))) =
    (p.fan.gram p.labels.size).toBilin'
      (s.pullback marking (target.pullback q.labels.size (y q.labels.size)))
      (source.pullback p.labels.size (x p.labels.size)) := by
  simpa only [ite_self, ← Fan.starPullback_apply] using
    s.prepareRoot_pairing_coordinates marking source target root x y 0

/-- Padding preserves the chronology and incidence of the old corners, and their
pairings with pullbacks of classes from the target base. -/
theorem prepareRoot_retainedCorners (marking : input.HasIdentityMarking) {sourceBase targetBase : Fan}
    (source : Fan.StarPath sourceBase s.source.action.val.target.shape.fan)
    (target : Fan.StarPath targetBase s.target.action.val.target.shape.fan) (root : Fin sourceBase.rays.size)
    (absent : ∀ i, source.rayIncidence root i = 0) :
    let out := s.prepareRoot source target root
    ∃ e : Fin source.edges.length ≃ Fin out.sourcePath.edges.length,
      (∀ i j, out.sourcePath.cornerIncidence (e i) (e j) = source.cornerIncidence i j) ∧
      (∀ u j, out.sourcePath.rayIncidence (sourceBase.starSubdivideLift root u) (e j) =
        source.rayIncidence u j) ∧
      (∀ i (y : (r : ℕ) → targetBase.Coordinates r),
        let p := s.source.action.val.target.shape
        let q := s.target.action.val.target.shape
        (out.source.fan.gram out.source.labels.size).toBilin'
          (out.synchronized.pullback marking (out.targetPath.pullback out.target.labels.size (y _)))
          (out.sourcePath.cornerExceptional out.source.labels.size (e i)) =
        (p.fan.gram p.labels.size).toBilin'
          (s.pullback marking (target.pullback q.labels.size (y _))) (source.cornerExceptional p.labels.size i)) := by
  have intact := source.front_intact_of_no_incidence root absent
  have retain := source.front_intact_retainedCorners root
  have incidence := source.front_intact_retainedIncidences root
  unfold prepareRoot
  generalize source.front root = computed at intact retain incidence ⊢
  cases computed with
  | present _ => exact intact.elim
  | intact pos hl hr rest =>
    obtain ⟨len, _, classes⟩ := retain
    obtain ⟨len', cornerInc, rayInc⟩ := incidence
    let p := s.source.action.val.target.shape
    let q := s.target.action.val.target.shape
    let edge := p.rayOfVertex.symm pos
    let te := s.correspondingEdge edge
    let pp := p.starSubdivide edge
    let qq := q.starSubdivide te
    let w := s.pairedStar edge
    have ray_eq : pos = p.rayOfVertex edge := (p.rayOfVertex.apply_symm_apply pos).symm
    have hp : p.fan.starSubdivide pos = pp.fan := congrArg p.fan.starSubdivide ray_eq
    let star : Fan.StarPath q.fan qq.fan := .cons (q.rayOfVertex te) (.nil qq.fan)
    let actual := hp.trans (congrArg PresentationShape.fan (s.pairedStar_source_shape edge)).symm
    let e := finCongr len.symm
    let f := finCongr (congrArg List.length (rest.toEndpoint actual).property.symm)
    refine ⟨e.trans f, ?_, ?_, ?_⟩
    · intro i j
      have transport {b c d : Fan} (path : Fan.StarPath b c) (eq : c = d)
          (i j : Fin path.edges.length) :
          let f := finCongr (congrArg List.length (path.toEndpoint eq).property.symm)
          (path.toEndpoint eq).val.cornerIncidence (f i) (f j) = path.cornerIncidence i j := by
        subst d
        rfl
      exact (transport rest actual (e i) (e j)).trans (cornerInc i j)
    · intro u j
      have transport {b c d : Fan} (path : Fan.StarPath b c) (eq : c = d)
          (v : Fin b.rays.size) (j : Fin path.edges.length) :
          let f := finCongr (congrArg List.length (path.toEndpoint eq).property.symm)
          (path.toEndpoint eq).val.rayIncidence v (f j) = path.rayIncidence v j := by
        subst d
        rfl
      exact (transport rest actual _ (e j)).trans (rayInc u j)
    · intro i y
      have hx : (rest.toEndpoint hp).val.cornerExceptional pp.labels.size
          (finCongr (congrArg List.length (rest.toEndpoint hp).property.symm) (e i)) =
          p.starInclusion edge (source.cornerExceptional p.labels.size i) := by
        have transport {b c d : Fan} (path : Fan.StarPath b c) (eq : c = d) (r : ℕ)
            (j : Fin path.edges.length) :
            (path.toEndpoint eq).val.cornerExceptional r
              (finCongr (congrArg List.length (path.toEndpoint eq).property.symm) j) =
              (eq ▸ path.cornerExceptional r j : d.Coordinates r) := by
          subst d
          rfl
        rw [transport, classes, p.starInclusion_apply,
          p.starSplitting_family edge (fun r => source.cornerExceptional r i), ← Fan.starPullback_apply]
        have castStar (u v : Fin p.fan.rays.size) (h : u = v) (r : ℕ) (x : p.fan.Coordinates r) :
            (congrArg p.fan.starSubdivide h ▸ p.fan.starPullback u r x : (p.fan.starSubdivide v).Coordinates r) =
            p.fan.starPullback v r x := by
          subst v
          rfl
        exact castStar pos (p.rayOfVertex edge) ray_eq _ _
      change (w.source.action.val.target.shape.fan.gram
          w.source.action.val.target.shape.labels.size).toBilin'
        (w.pullback marking (((target.append star).toEndpoint
          (congrArg PresentationShape.fan (s.pairedStar_target_shape edge)).symm).val.pullback _ (y _)))
        ((rest.toEndpoint actual).val.cornerExceptional _ (f (e i))) = _
      rw [s.pairedStar_pairing marking edge, pathCorner_castShape rest (s.pairedStar_source_shape edge) hp, hx,
        pathPullback_castShape (target.append star) (s.pairedStar_target_shape edge) rfl y, appendedStar_pullback q target te y,
        q.starInclusion_apply, p.starInclusion_apply, PresentationShape.pairedStarPullback_apply, p.starSplitting_pairing]
      simp only [zero_mul, sub_zero]
      rfl

end AlignedSynchronization

end ClusterFactorization.Boundary
