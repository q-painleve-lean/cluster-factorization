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

namespace ClusterFactorization.Boundary.SynchronizedInput

variable (s : SynchronizedInput)

/-- The target edge corresponding to the source edge under the directed marking. -/
def pairedStarTargetEdge (edge : Fin s.sourceSide.target.shape.cycle.vertices.length) :
    Fin s.targetSide.target.shape.cycle.vertices.length :=
  finCongr s.cycle_size.symm edge

/-- Extend the synchronized auxiliary map across one paired star by the identity
on the two new corner directions. -/
def pairedStarPullback (edge : Fin s.sourceSide.target.shape.cycle.vertices.length) :
    (s.targetSide.target.shape.starSubdivide (s.pairedStarTargetEdge edge)).LatticeCoordinates ≃ₗ[ℤ]
      (s.sourceSide.target.shape.starSubdivide edge).LatticeCoordinates :=
  ((s.targetSide.target.shape.starSplitting (s.pairedStarTargetEdge edge)).symm.trans
    (s.pullback.prodCongr (LinearEquiv.refl ℤ ℤ))).trans
    (s.sourceSide.target.shape.starSplitting edge)

/-- The extension has the old action on the old summand and fixes the new direction. -/
theorem pairedStarPullback_apply (edge : Fin s.sourceSide.target.shape.cycle.vertices.length)
    (x : s.targetSide.target.shape.LatticeCoordinates) (a : ℤ) :
    s.pairedStarPullback edge
      (s.targetSide.target.shape.starSplitting (s.pairedStarTargetEdge edge) (x, a)) =
        s.sourceSide.target.shape.starSplitting edge (s.pullback x, a) := by
  simp only [pairedStarPullback, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply,
    LinearEquiv.prodCongr_apply, LinearEquiv.refl_apply]

/-- The paired star extension preserves the full auxiliary pairing. -/
theorem pairedStarPullback_pairing (edge : Fin s.sourceSide.target.shape.cycle.vertices.length)
    (x y : (s.targetSide.target.shape.starSubdivide (s.pairedStarTargetEdge edge)).LatticeCoordinates) :
    let p := s.sourceSide.target.shape.starSubdivide edge
    let q := s.targetSide.target.shape.starSubdivide (s.pairedStarTargetEdge edge)
    (p.fan.gram p.labels.size).toBilin' (s.pairedStarPullback edge x) (s.pairedStarPullback edge y) =
      (q.fan.gram q.labels.size).toBilin' x y := by
  obtain ⟨⟨x, a⟩, rfl⟩ :=
    (s.targetSide.target.shape.starSplitting (s.pairedStarTargetEdge edge)).surjective x
  obtain ⟨⟨y, b⟩, rfl⟩ :=
    (s.targetSide.target.shape.starSplitting (s.pairedStarTargetEdge edge)).surjective y
  dsimp only
  rw [s.pairedStarPullback_apply, s.pairedStarPullback_apply,
    PresentationShape.starSplitting_pairing, PresentationShape.starSplitting_pairing, s.preservesPairing]

/-- A pulled-back class has multiplicity zero on a corner newly inserted by a paired star. -/
theorem pairedStarPullback_zero_new_corner (edge : Fin s.sourceSide.target.shape.cycle.vertices.length)
    (x : s.targetSide.target.shape.LatticeCoordinates) :
    let p := s.sourceSide.target.shape
    let p' := p.starSubdivide edge
    (p'.fan.gram p'.labels.size).toBilin'
      (s.pairedStarPullback edge
        (s.targetSide.target.shape.starSplitting (s.pairedStarTargetEdge edge) (x, 0)))
      (p.starSplitting edge (0, 1)) = 0 := by
  dsimp only
  rw [s.pairedStarPullback_apply, PresentationShape.starSplitting_pairing]
  simp

/-- The paired extension carries the inserted strict boundary to its corresponding ray. -/
theorem pairedStarPullback_inserted_boundary (edge : Fin s.sourceSide.target.shape.cycle.vertices.length) :
    let p := s.sourceSide.target.shape
    let q := s.targetSide.target.shape
    let te := s.pairedStarTargetEdge edge
    s.pairedStarPullback edge
      ((q.starSubdivide te).boundaryClass (q.fan.starSubdivideInserted (q.rayOfVertex te))) =
        (p.starSubdivide edge).boundaryClass (p.fan.starSubdivideInserted (p.rayOfVertex edge)) := by
  dsimp only
  rw [← PresentationShape.starSplitting_inserted_boundary,
    ← PresentationShape.starSplitting_inserted_boundary, s.pairedStarPullback_apply, map_zero]

/-- The paired extension carries every old strict boundary to its corresponding lifted ray. -/
theorem pairedStarPullback_old_boundary (edge : Fin s.sourceSide.target.shape.cycle.vertices.length)
    (i : Fin s.targetSide.target.shape.cycle.vertices.length) :
    let p := s.sourceSide.target.shape
    let q := s.targetSide.target.shape
    let te := s.pairedStarTargetEdge edge
    let j := finCongr s.cycle_size i
    s.pairedStarPullback edge ((q.starSubdivide te).boundaryClass
      (q.fan.starSubdivideLift (q.rayOfVertex te) (q.rayOfVertex i))) =
      (p.starSubdivide edge).boundaryClass
        (p.fan.starSubdivideLift (p.rayOfVertex edge) (p.rayOfVertex j)) := by
  let p := s.sourceSide.target.shape
  let q := s.targetSide.target.shape
  let te := s.pairedStarTargetEdge edge
  let e := finCongr s.cycle_size
  have het : e te = edge := e.apply_symm_apply edge
  have head : e (finRotate _ te) = finRotate _ edge := by
    exact (Fin.finCongr_rotate s.cycle_size te).trans (congrArg (finRotate _) het)
  have ht : (q.rayOfVertex i = q.rayOfVertex te) ↔
      (p.rayOfVertex (e i) = p.rayOfVertex edge) := by
    rw [← het, q.rayOfVertex.apply_eq_iff_eq, p.rayOfVertex.apply_eq_iff_eq, e.apply_eq_iff_eq]
  have hs : (q.rayOfVertex i = finRotate _ (q.rayOfVertex te)) ↔
      (p.rayOfVertex (e i) = finRotate _ (p.rayOfVertex edge)) := by
    rw [← q.rayOfVertex_succ, ← p.rayOfVertex_succ,
      q.rayOfVertex.apply_eq_iff_eq, p.rayOfVertex.apply_eq_iff_eq, ← head, e.apply_eq_iff_eq]
  have incidence : q.fan.starEndpointCoefficient (q.rayOfVertex te) (q.rayOfVertex i) =
      p.fan.starEndpointCoefficient (p.rayOfVertex edge) (p.rayOfVertex (e i)) := by
    unfold Fan.starEndpointCoefficient
    simp only [ht, hs]
  dsimp only
  rw [← PresentationShape.starSplitting_old_boundary, ← PresentationShape.starSplitting_old_boundary,
    s.pairedStarPullback_apply, s.preservesBoundary, incidence]

/-- The marked cycles remain equal in length after the paired star. -/
theorem pairedStar_cycleSize (edge : Fin s.sourceSide.target.shape.cycle.vertices.length) :
    (s.targetSide.target.shape.starSubdivide (s.pairedStarTargetEdge edge)).cycle.vertices.length =
      (s.sourceSide.target.shape.starSubdivide edge).cycle.vertices.length := by
  simp only [PresentationShape.starSubdivide, Cycle.length_subdivide, s.cycle_size]

private theorem pairedStar_leaves (edge : Fin s.sourceSide.target.shape.cycle.vertices.length) :
    (s.targetSide.target.shape.starSubdivide (s.pairedStarTargetEdge edge)).history.addressed.leaves =
      (s.sourceSide.target.shape.starSubdivide edge).history.addressed.leaves := by
  simp only [PresentationShape.starSubdivide, History.addressed_insert_leaves]
  have same {left right : List Address} (h : left = right) (i : Fin left.length) (j : Fin right.length)
      (position : i.val = j.val) :
      (left.set i.val left[i].left).insertIdx (i.val + 1) left[i].right =
        (right.set j.val right[j].left).insertIdx (j.val + 1) right[j].right := by
    subst right
    cases Fin.ext position
    rfl
  exact same s.leaves_eq _ _ rfl

/-- After a paired star, the extended map respects the full directed boundary. -/
theorem pairedStar_preservesBoundary (edge : Fin s.sourceSide.target.shape.cycle.vertices.length)
    (i : Fin (s.targetSide.target.shape.starSubdivide (s.pairedStarTargetEdge edge)).cycle.vertices.length) :
    let p := s.sourceSide.target.shape.starSubdivide edge
    let q := s.targetSide.target.shape.starSubdivide (s.pairedStarTargetEdge edge)
    s.pairedStarPullback edge (q.boundaryClass (q.rayOfVertex i)) =
      p.boundaryClass (p.rayOfVertex (finCongr (s.pairedStar_cycleSize edge) i)) := by
  let p := s.sourceSide.target.shape
  let q := s.targetSide.target.shape
  let te := s.pairedStarTargetEdge edge
  let e := finCongr (s.pairedStar_cycleSize edge)
  let e₀ := finCongr s.cycle_size
  let inserted := q.cycle.subdivideInserted q.history.minimal_le te
  have hInserted : e inserted = p.cycle.subdivideInserted p.history.minimal_le edge := by
    apply Fin.ext
    rfl
  have hLift (j : Fin q.cycle.vertices.length) :
      e (q.cycle.subdivideLift q.history.minimal_le te j) =
        p.cycle.subdivideLift p.history.minimal_le edge (e₀ j) := by
    apply Fin.ext
    change (te.succ.succAbove j).val = (edge.succ.succAbove (e₀ j)).val
    rw [Fin.succAbove_succ_val, Fin.succAbove_succ_val]
    rfl
  change s.pairedStarPullback edge ((q.starSubdivide te).boundaryClass ((q.starSubdivide te).rayOfVertex i)) =
    (p.starSubdivide edge).boundaryClass ((p.starSubdivide edge).rayOfVertex (e i))
  by_cases hi : i = inserted
  · rw [hi, hInserted]
    change s.pairedStarPullback edge ((q.starSubdivide te).boundaryClass ((q.starSubdivide te).rayOfVertex
      (q.cycle.subdivideInserted q.history.minimal_le te))) = _
    rw [q.starSubdivide_rayOfInsertedVertex, p.starSubdivide_rayOfInsertedVertex]
    exact s.pairedStarPullback_inserted_boundary edge
  · let c := finCongr (q.cycle.length_subdivide q.history.minimal_le te)
    have hc : c i ≠ te.succ := by
      intro h
      apply hi
      apply c.injective
      simpa only [inserted, Cycle.subdivideInserted, show finCongr (q.cycle.length_subdivide q.history.minimal_le te).symm =
        c.symm from rfl, Equiv.apply_symm_apply] using h
    obtain ⟨j, hj⟩ := Fin.exists_succAbove_eq hc
    have hj' : q.cycle.subdivideLift q.history.minimal_le te j = i := by
      apply c.injective
      have he : c (q.cycle.subdivideLift q.history.minimal_le te j) = te.succ.succAbove j :=
        c.apply_symm_apply _
      exact he.trans hj
    rw [← hj', hLift, q.starSubdivide_rayOfVertex, p.starSubdivide_rayOfVertex]
    exact s.pairedStarPullback_old_boundary edge j

/-- Subdivide both synchronized boundaries and transport the prescribed minimal action. -/
def pairedStar (edge : Fin s.sourceSide.target.shape.cycle.vertices.length) :
    SynchronizedInput.WithPullback s.input (s.sourceSide.target.shape.starSubdivide edge)
      (s.targetSide.target.shape.starSubdivide (s.pairedStarTargetEdge edge)) (s.pairedStarPullback edge) := by
  let left := PresentationShape.starStep s.sourceSide.target edge
  let right := PresentationShape.starStep s.targetSide.target (s.pairedStarTargetEdge edge)
  let leftSide := s.sourceSide.comp left.input left.source_eq
  let rightSide := s.targetSide.comp right.input right.source_eq
  have hleft : leftSide.target = left.input.target := ValidInput.comp_target _ _ _
  have hright : rightSide.target = right.input.target := ValidInput.comp_target _ _ _
  refine SynchronizedInput.ofSides s.input leftSide rightSide ((ValidInput.comp_source _ _ _).trans s.source_start)
    ((ValidInput.comp_source _ _ _).trans s.target_start)
    ((congrArg CoordinateData.shape hleft).trans left.target_shape)
    ((congrArg CoordinateData.shape hright).trans right.target_shape)
    (s.pairedStarPullback edge) (s.pairedStarPullback_pairing edge) ?_
    (s.pairedStar_cycleSize edge) (s.pairedStar_leaves edge) (s.pairedStar_preservesBoundary edge)
  intro x
  rw [CoordinateData.contracted_cast_of_eq hleft left.target_shape,
    CoordinateData.contracted_cast_of_eq hright right.target_shape,
    right.embedding_apply, left.embedding_apply]
  have hmin := LinearMap.congr_fun s.minimal_action (right.input.pullbackEquiv x)
  change s.pullback (s.targetSide.target.contracted.embedding (right.input.pullbackEquiv x)) =
    s.sourceSide.target.contracted.embedding
      (s.sourceSide.pullbackEquiv.symm (s.input.pullbackEquiv
        (s.targetSide.pullbackEquiv (right.input.pullbackEquiv x)))) at hmin
  rw [PresentationShape.starInclusion_apply, s.pairedStarPullback_apply, hmin,
    PresentationShape.starInclusion_apply]
  change _ = s.sourceSide.target.shape.starSplitting edge
    (s.sourceSide.target.contracted.embedding
      (left.input.pullbackEquiv (leftSide.pullbackEquiv.symm (s.input.pullbackEquiv (rightSide.pullbackEquiv x)))), 0)
  simp only [leftSide, rightSide, ValidInput.comp_pullbackEquiv,
    LinearEquiv.trans_apply, LinearEquiv.trans_symm, LinearEquiv.apply_symm_apply]

/-- A paired subdivision appends the two certified star moves. -/
theorem pairedStar_advances (edge : Fin s.sourceSide.target.shape.cycle.vertices.length) :
    s.Advances [Move.starAt s.sourceSide.target.shape edge]
      [Move.starAt s.targetSide.target.shape (s.pairedStarTargetEdge edge)] (s.pairedStar edge).synchronized := by
  let left := PresentationShape.starStep s.sourceSide.target edge
  let right := PresentationShape.starStep s.targetSide.target (s.pairedStarTargetEdge edge)
  refine ⟨(s.pairedStar edge).input_eq, ?_, ?_, ?_, ?_⟩
  · change ReplayExtends s.sourceSide _ (s.sourceSide.comp left.input left.source_eq)
    exact ReplayExtends.ofSuffix (replayChecked_single (Move.interpret_starAt _ _) left.source_eq)
  · change ReplayExtends s.targetSide _ (s.targetSide.comp right.input right.source_eq)
    exact ReplayExtends.ofSuffix (replayChecked_single (Move.interpret_starAt _ _) right.source_eq)
  · intro m hm
    rw [List.mem_singleton.mp hm]
    exact Move.isStar_starAt _ _
  · exact fun original => ValidInput.comp_hasIdentityMarking left.source_eq original left.marking_eq

/-- A side on which a prescribed fan refinement is to be executed. -/
inductive RefinementSide
  | source
  | target

/-- The current fan on the selected side. -/
@[expose] def refinementFan (s : SynchronizedInput) : RefinementSide → Fan
  | .source => s.sourceSide.target.shape.fan
  | .target => s.targetSide.target.shape.fan

/-- Paired stars are recorded as fan paths and as words for independent replay. -/
structure PairedRefinement (s : SynchronizedInput) where
  synchronized : SynchronizedInput
  sourcePath : Fan.StarPath s.sourceSide.target.shape.fan synchronized.sourceSide.target.shape.fan
  targetPath : Fan.StarPath s.targetSide.target.shape.fan synchronized.targetSide.target.shape.fan
  sourceWord : List Move
  targetWord : List Move
  advances : s.Advances sourceWord targetWord synchronized

private def pairedRefinementStep (edge : Fin s.sourceSide.target.shape.cycle.vertices.length) : s.PairedRefinement :=
  let p := s.sourceSide.target.shape
  let q := s.targetSide.target.shape
  let targetEdge := s.pairedStarTargetEdge edge
  let next := s.pairedStar edge
  let left : Fan.StarPath p.fan (p.starSubdivide edge).fan := .cons (p.rayOfVertex edge) (.nil _)
  let right : Fan.StarPath q.fan (q.starSubdivide targetEdge).fan := .cons (q.rayOfVertex targetEdge) (.nil _)
  ⟨next.synchronized, (left.toEndpoint (congrArg PresentationShape.fan next.source_shape).symm).val,
    (right.toEndpoint (congrArg PresentationShape.fan next.target_shape).symm).val,
    [Move.starAt p edge], [Move.starAt q targetEdge], s.pairedStar_advances edge⟩

private def refinementEdge (side : RefinementSide) (j : Fin (s.refinementFan side).rays.size) :
    Fin s.sourceSide.target.shape.cycle.vertices.length :=
  match side with
  | .source => s.sourceSide.target.shape.rayOfVertex.symm j
  | .target => finCongr s.cycle_size (s.targetSide.target.shape.rayOfVertex.symm j)

private theorem pairedRefinementStep_fan (side : RefinementSide) (j : Fin (s.refinementFan side).rays.size) :
    (s.pairedRefinementStep (s.refinementEdge side j)).synchronized.refinementFan side =
      (s.refinementFan side).starSubdivide j := by
  cases side with
  | source =>
    let p := s.sourceSide.target.shape
    let edge := p.rayOfVertex.symm j
    change (s.pairedStar edge).synchronized.sourceSide.target.shape.fan = p.fan.starSubdivide j
    exact (congrArg PresentationShape.fan (s.pairedStar edge).source_shape).trans
      (congrArg p.fan.starSubdivide (p.rayOfVertex.apply_symm_apply j))
  | target =>
    let q := s.targetSide.target.shape
    let edge := s.refinementEdge .target j
    change (s.pairedStar edge).synchronized.targetSide.target.shape.fan = q.fan.starSubdivide j
    have paired : s.pairedStarTargetEdge edge = q.rayOfVertex.symm j := Fin.ext rfl
    have ray : q.rayOfVertex (s.pairedStarTargetEdge edge) = j :=
      (congrArg q.rayOfVertex paired).trans (q.rayOfVertex.apply_symm_apply j)
    exact (congrArg PresentationShape.fan (s.pairedStar edge).target_shape).trans (congrArg q.fan.starSubdivide ray)

/-- Apply a star path to one side, refining the other side at the corresponding edges.
The result retains both certified words and a path on each side. -/
def refineAlong (side : RefinementSide) {f g : Fan} (path : Fan.StarPath f g) (s : SynchronizedInput)
    (start : s.refinementFan side = f) : { out : s.PairedRefinement // out.synchronized.refinementFan side = g } :=
  match path with
  | .nil _ => ⟨⟨s, .nil _, .nil _, [], [], .refl s⟩, start⟩
  | @Fan.StarPath.cons f g i rest =>
    let j := finCongr (congrArg (fun h : Fan => h.rays.size) start.symm) i
    let first := s.pairedRefinementStep (s.refinementEdge side j)
    have transported {a b : Fan} (h : a = b) (k : Fin b.rays.size) :
        a.starSubdivide (finCongr (congrArg (fun t : Fan => t.rays.size) h.symm) k) = b.starSubdivide k := by
      subst b
      rfl
    have reaches : first.synchronized.refinementFan side = f.starSubdivide i :=
      (s.pairedRefinementStep_fan side j).trans (transported start i)
    let last := refineAlong side rest first.synchronized reaches
    ⟨⟨last.val.synchronized, first.sourcePath.append last.val.sourcePath, first.targetPath.append last.val.targetPath,
      first.sourceWord ++ last.val.sourceWord, first.targetWord ++ last.val.targetWord,
      first.advances.append last.val.advances⟩, last.property⟩

/-- The source path after the chosen root has been absorbed into its base.
The target retains its original base and receives the corresponding star if needed. -/
structure PreparedRoot (sourceBase targetBase : Fan) (root : Fin sourceBase.rays.size) where
  synchronized : SynchronizedInput
  insertedEdge : Option (Fin s.sourceSide.target.shape.cycle.vertices.length)
  source_shape : synchronized.sourceSide.target.shape =
    (insertedEdge.map s.sourceSide.target.shape.starSubdivide).getD s.sourceSide.target.shape
  target_shape : synchronized.targetSide.target.shape =
    (insertedEdge.map fun edge =>
      s.targetSide.target.shape.starSubdivide (s.pairedStarTargetEdge edge)).getD s.targetSide.target.shape
  sourcePath : Fan.StarPath (sourceBase.starSubdivide root) synchronized.sourceSide.target.shape.fan
  targetPath : Fan.StarPath targetBase synchronized.targetSide.target.shape.fan
  labelCount_eq : synchronized.sourceSide.target.shape.labels.size = s.sourceSide.target.shape.labels.size
  charge_eq : ∀ i,
    synchronized.sourceSide.target.shape.charge (finCongr labelCount_eq.symm i) =
      s.sourceSide.target.shape.charge i
  advances : s.Advances (insertedEdge.toList.map (Move.starAt s.sourceSide.target.shape))
    (insertedEdge.toList.map (fun edge => Move.starAt s.targetSide.target.shape (s.pairedStarTargetEdge edge)))
    synchronized

namespace PreparedRoot

variable {s : SynchronizedInput} {sourceBase targetBase : Fan} {root : Fin sourceBase.rays.size}
variable (p : s.PreparedRoot sourceBase targetBase root)

abbrev source : PresentationShape := p.synchronized.sourceSide.target.shape

abbrev target : PresentationShape := p.synchronized.targetSide.target.shape

abbrev pullback : p.target.LatticeCoordinates ≃ₗ[ℤ] p.source.LatticeCoordinates :=
  p.synchronized.pullback

/-- The original label indices in the prepared source. -/
def labelIndex : Fin s.sourceSide.target.shape.labels.size ≃ Fin p.source.labels.size :=
  finCongr p.labelCount_eq.symm

@[simp] theorem labelIndex_val (i : Fin s.sourceSide.target.shape.labels.size) :
    (p.labelIndex i).val = i.val := by
  rfl

theorem preservesCharges (i : Fin s.sourceSide.target.shape.labels.size) :
    p.source.charge (p.labelIndex i) = s.sourceSide.target.shape.charge i := by
  unfold labelIndex
  exact p.charge_eq i

/-- The source word consists of the inserted star, if preparation changed the presentation. -/
@[expose] def sourceWord : List Move :=
  p.insertedEdge.toList.map (Move.starAt s.sourceSide.target.shape)

/-- If a source edge was split, split the corresponding edge on the target. -/
@[expose] def targetWord : List Move :=
  p.insertedEdge.toList.map (fun edge => Move.starAt s.targetSide.target.shape (s.pairedStarTargetEdge edge))

theorem preservesPairing (x y : p.target.LatticeCoordinates) :
    (p.source.fan.gram p.source.labels.size).toBilin' (p.pullback x) (p.pullback y) =
      (p.target.fan.gram p.target.labels.size).toBilin' x y :=
  p.synchronized.preservesPairing x y

theorem cycleSize : p.target.cycle.vertices.length = p.source.cycle.vertices.length :=
  p.synchronized.cycle_size

theorem preservesBoundary (i : Fin p.target.cycle.vertices.length) :
    p.pullback (p.target.boundaryClass (p.target.rayOfVertex i)) =
      p.source.boundaryClass (p.source.rayOfVertex (finCongr p.cycleSize i)) :=
  p.synchronized.preservesBoundary i

end PreparedRoot

private def prepareRootAt {sourceBase targetBase : Fan}
    {sourcePath : Fan.StarPath sourceBase s.sourceSide.target.shape.fan}
    {root : Fin sourceBase.rays.size}
    (targetPath : Fan.StarPath targetBase s.targetSide.target.shape.fan)
    (front : sourcePath.Front root) : s.PreparedRoot sourceBase targetBase root := by
  let p := s.sourceSide.target.shape
  let q := s.targetSide.target.shape
  exact match front with
  | .present rest => ⟨s, none, rfl, rfl, rest, targetPath, rfl, (fun _ => rfl), .refl s⟩
  | .intact position _ _ rest => by
    let edge := p.rayOfVertex.symm position
    let te := s.pairedStarTargetEdge edge
    let pp := p.starSubdivide edge
    let qq := q.starSubdivide te
    have hp : (p.fan.starSubdivide position) = pp.fan :=
      congrArg p.fan.starSubdivide (p.rayOfVertex.apply_symm_apply position).symm
    let targetEdge := q.rayOfVertex te
    let targetRest : Fan.StarPath q.fan qq.fan := .cons targetEdge (.nil qq.fan)
    let refined := s.pairedStar edge
    have hsource : refined.synchronized.sourceSide.target.shape = pp := refined.source_shape
    have htarget : refined.synchronized.targetSide.target.shape = qq := refined.target_shape
    let sourceRefinement := (rest.toEndpoint (hp.trans (congrArg PresentationShape.fan hsource).symm)).val
    let targetRefinement := ((targetPath.append targetRest).toEndpoint
      (congrArg PresentationShape.fan htarget).symm).val
    have hcount : refined.synchronized.sourceSide.target.shape.labels.size = p.labels.size :=
      (congrArg (fun shape : PresentationShape => shape.labels.size) hsource).trans
        (p.starSubdivide_labelCount edge)
    have hcharges (out : PresentationShape) (h : out = pp) (i : Fin p.labels.size) :
        out.charge (finCongr ((congrArg (fun shape : PresentationShape => shape.labels.size) h).trans
            (p.starSubdivide_labelCount edge)).symm i) = p.charge i := by
      subst out
      exact p.starSubdivide_charge edge i
    exact ⟨refined.synchronized, some edge, hsource, htarget,
      sourceRefinement, targetRefinement, hcount, hcharges _ hsource, s.pairedStar_advances edge⟩

/-- Absorb the chosen root in the source base. When the root is absent, insert it
on the corresponding directed edge of both synchronized presentations. -/
def prepareRoot {sourceBase targetBase : Fan}
    (sourcePath : Fan.StarPath sourceBase s.sourceSide.target.shape.fan)
    (targetPath : Fan.StarPath targetBase s.targetSide.target.shape.fan)
    (root : Fin sourceBase.rays.size) : s.PreparedRoot sourceBase targetBase root :=
  s.prepareRootAt targetPath (sourcePath.front root)

/-- Preparing a root after a base ray with zero corner incidence adds an
actual paired star, and only the new root is incident to that ray. -/
theorem prepareRoot_of_no_incidence {sourceBase targetBase : Fan}
    (sourcePath : Fan.StarPath sourceBase s.sourceSide.target.shape.fan)
    (targetPath : Fan.StarPath targetBase s.targetSide.target.shape.fan)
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

private theorem WithPullback.markedPairing {input : ValidInput} {p q : PresentationShape}
    {L : q.LatticeCoordinates ≃ₗ[ℤ] p.LatticeCoordinates} (w : SynchronizedInput.WithPullback input p q L)
    (x : w.synchronized.sourceSide.target.shape.LatticeCoordinates)
    (y : w.synchronized.targetSide.target.shape.LatticeCoordinates) :
    let p' := w.synchronized.sourceSide.target.shape
    (p'.fan.gram p'.labels.size).toBilin' (w.synchronized.pullback y) x =
      (p.fan.gram p.labels.size).toBilin' (L (w.target_shape ▸ y)) (w.source_shape ▸ x) := by
  obtain ⟨state, _, hs, ht, hl⟩ := w
  dsimp only at *
  subst p q L
  rfl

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

/-- Padding preserves the chronology and incidence of the old corners, and their
pairings with pullbacks of classes from the target base. -/
theorem prepareRoot_retainedCorners {sourceBase targetBase : Fan}
    (source : Fan.StarPath sourceBase s.sourceSide.target.shape.fan)
    (target : Fan.StarPath targetBase s.targetSide.target.shape.fan) (root : Fin sourceBase.rays.size)
    (absent : ∀ i, source.rayIncidence root i = 0) :
    let out := s.prepareRoot source target root
    ∃ e : Fin source.edges.length ≃ Fin out.sourcePath.edges.length,
      (∀ i j, out.sourcePath.cornerIncidence (e i) (e j) = source.cornerIncidence i j) ∧
      (∀ u j, out.sourcePath.rayIncidence (sourceBase.starSubdivideLift root u) (e j) =
        source.rayIncidence u j) ∧
      (∀ i (y : (r : ℕ) → targetBase.Coordinates r),
        let p := s.sourceSide.target.shape
        let q := s.targetSide.target.shape
        (out.source.fan.gram out.source.labels.size).toBilin'
          (out.pullback (out.targetPath.pullback out.target.labels.size (y _)))
          (out.sourcePath.cornerExceptional out.source.labels.size (e i)) =
        (p.fan.gram p.labels.size).toBilin'
          (s.pullback (target.pullback q.labels.size (y _))) (source.cornerExceptional p.labels.size i)) := by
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
    let p := s.sourceSide.target.shape
    let q := s.targetSide.target.shape
    let edge := p.rayOfVertex.symm pos
    let te := s.pairedStarTargetEdge edge
    let pp := p.starSubdivide edge
    let qq := q.starSubdivide te
    let w := s.pairedStar edge
    have ray_eq : pos = p.rayOfVertex edge := (p.rayOfVertex.apply_symm_apply pos).symm
    have hp : p.fan.starSubdivide pos = pp.fan := congrArg p.fan.starSubdivide ray_eq
    let star : Fan.StarPath q.fan qq.fan := .cons (q.rayOfVertex te) (.nil qq.fan)
    let actual := hp.trans (congrArg PresentationShape.fan w.source_shape).symm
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
      change (w.synchronized.sourceSide.target.shape.fan.gram
          w.synchronized.sourceSide.target.shape.labels.size).toBilin'
        (w.synchronized.pullback (((target.append star).toEndpoint
          (congrArg PresentationShape.fan w.target_shape).symm).val.pullback _ (y _)))
        ((rest.toEndpoint actual).val.cornerExceptional _ (f (e i))) = _
      rw [w.markedPairing, pathCorner_castShape rest w.source_shape hp, hx,
        pathPullback_castShape (target.append star) w.target_shape rfl y, appendedStar_pullback q target te y,
        q.starInclusion_apply, p.starInclusion_apply, s.pairedStarPullback_apply, p.starSplitting_pairing]
      simp only [zero_mul, sub_zero]
      rfl

/-- Re-rooting preserves the pairing with a target base class. The new corner,
if inserted, is orthogonal to that class. -/
theorem prepareRoot_pairing_coordinates {sourceBase targetBase : Fan}
    (sourcePath : Fan.StarPath sourceBase s.sourceSide.target.shape.fan)
    (targetPath : Fan.StarPath targetBase s.targetSide.target.shape.fan)
    (root : Fin sourceBase.rays.size)
    (x : (r : ℕ) → sourceBase.Coordinates r) (y : (r : ℕ) → targetBase.Coordinates r) (newCornerCoeff : ℤ) :
    let p := s.sourceSide.target.shape
    let q := s.targetSide.target.shape
    let out := s.prepareRoot sourcePath targetPath root
    let a := out.source.labels.size
    let b := out.target.labels.size
    (out.source.fan.gram a).toBilin'
      (out.pullback (out.targetPath.pullback b (y b)))
      (out.sourcePath.pullback a
        (sourceBase.starCoordinatesEquiv root a (x a, if out.insertedEdge.isSome then newCornerCoeff else 0))) =
    (p.fan.gram p.labels.size).toBilin'
      (s.pullback (targetPath.pullback q.labels.size (y q.labels.size)))
      (sourcePath.pullback p.labels.size (x p.labels.size)) := by
  let p := s.sourceSide.target.shape
  let q := s.targetSide.target.shape
  let pairing (out : s.PreparedRoot sourceBase targetBase root) : ℤ :=
    let a := out.source.labels.size
    let b := out.target.labels.size
    (out.source.fan.gram a).toBilin' (out.pullback (out.targetPath.pullback b (y b)))
      (out.sourcePath.pullback a
        (sourceBase.starCoordinatesEquiv root a (x a, if out.insertedEdge.isSome then newCornerCoeff else 0)))
  change pairing (s.prepareRootAt targetPath (sourcePath.front root)) = _
  suffices h : ∀ front : sourcePath.Front root, (∀ r, front.PreservesCoordinates r (x r) newCornerCoeff) →
      pairing (s.prepareRootAt targetPath front) = _ from
    h _ (fun r => sourcePath.front_coordinates root r (x r) newCornerCoeff)
  intro front hfront
  cases front with
  | present rest =>
    dsimp only [pairing, prepareRootAt, Fan.StarPath.Front.PreservesCoordinates] at hfront ⊢
    have he : rest.pullback p.labels.size (sourceBase.starPullback root p.labels.size (x _)) =
        sourcePath.pullback p.labels.size (x _) := hfront p.labels.size
    simpa only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, ← Fan.starPullback_apply] using
      congrArg ((p.fan.gram p.labels.size).toBilin'
        (s.pullback (targetPath.pullback q.labels.size (y _)))) he
  | intact position left right rest =>
    dsimp only [pairing, prepareRootAt, Fan.StarPath.Front.PreservesCoordinates] at hfront ⊢
    let edge := p.rayOfVertex.symm position
    let te := s.pairedStarTargetEdge edge
    let pp := p.starSubdivide edge
    let qq := q.starSubdivide te
    let w := s.pairedStar edge
    have hp : p.fan.starSubdivide position = pp.fan :=
      congrArg p.fan.starSubdivide (p.rayOfVertex.apply_symm_apply position).symm
    let targetRest : Fan.StarPath q.fan qq.fan := .cons (q.rayOfVertex te) (.nil qq.fan)
    let z (r : ℕ) := sourceBase.starCoordinatesEquiv root r (x r, newCornerCoeff)
    have hx : (rest.toEndpoint hp).val.pullback pp.labels.size (z _) =
        p.starSplitting edge (sourcePath.pullback p.labels.size (x _), newCornerCoeff) := by
      have he : rest.pullback pp.labels.size (z _) =
          p.fan.starCoordinatesEquiv position pp.labels.size
            (sourcePath.pullback pp.labels.size (x _), newCornerCoeff) := hfront pp.labels.size
      rw [Fan.StarPath.pullback_toEndpoint, he, p.starSplitting_family edge (fun r => sourcePath.pullback r (x r))]
      have castStar (i j : Fin p.fan.rays.size) (h : i = j) (r : ℕ) (v : p.fan.Coordinates r) :
          (congrArg p.fan.starSubdivide h ▸ p.fan.starCoordinatesEquiv i r (v, newCornerCoeff) :
            (p.fan.starSubdivide j).Coordinates r) = p.fan.starCoordinatesEquiv j r (v, newCornerCoeff) := by
        cases h
        rfl
      exact castStar position (p.rayOfVertex edge) (p.rayOfVertex.apply_symm_apply position).symm _ _
    simp only [Option.isSome_some, ↓reduceIte]
    change _ = (p.fan.gram p.labels.size).toBilin' (s.pullback _) _
    rw [w.markedPairing, pathPullback_castShape rest w.source_shape hp z,
      pathPullback_castShape (targetPath.append targetRest) w.target_shape rfl y, hx, appendedStar_pullback q targetPath te y,
      q.starInclusion_apply, s.pairedStarPullback_apply, p.starSplitting_pairing]
    simp only [zero_mul, sub_zero]
    rfl

/-- Bringing a root to the front preserves pairing with pullbacks from the original bases. -/
theorem prepareRoot_pairing {sourceBase targetBase : Fan}
    (sourcePath : Fan.StarPath sourceBase s.sourceSide.target.shape.fan)
    (targetPath : Fan.StarPath targetBase s.targetSide.target.shape.fan)
    (root : Fin sourceBase.rays.size)
    (x : (r : ℕ) → sourceBase.Coordinates r) (y : (r : ℕ) → targetBase.Coordinates r) :
    let p := s.sourceSide.target.shape
    let q := s.targetSide.target.shape
    let out := s.prepareRoot sourcePath targetPath root
    let a := out.source.labels.size
    let b := out.target.labels.size
    (out.source.fan.gram a).toBilin'
      (out.pullback (out.targetPath.pullback b (y b)))
      (out.sourcePath.pullback a (sourceBase.starPullback root a (x a))) =
    (p.fan.gram p.labels.size).toBilin'
      (s.pullback (targetPath.pullback q.labels.size (y q.labels.size)))
      (sourcePath.pullback p.labels.size (x p.labels.size)) := by
  simpa only [ite_self, ← Fan.starPullback_apply] using
    s.prepareRoot_pairing_coordinates sourcePath targetPath root x y 0

end ClusterFactorization.Boundary.SynchronizedInput
