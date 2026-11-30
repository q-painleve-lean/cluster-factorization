/-
Copyright (c) 2026 The ClusterFactorization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ClusterFactorization contributors
-/

module

public import ClusterFactorization.Algebra.Cluster.Factorization.Boundary.PairedStar
public import ClusterFactorization.Algebra.Cluster.Factorization.Descent.PositiveGoal
public import ClusterFactorization.Geometry.Toric.Algebraic.Lattice.Plane.Frame

import ClusterFactorization.Geometry.Toric.Algebraic.Fan.Refinement

/-! # Initialization of the degree descent in actual plane bases -/

public section

namespace ClusterFactorization.Descent

open Boundary

/-- A synchronized pair equipped with actual refinements of the plane on both sides. -/
structure PlanePreparation (input : StructuralInput) where
  synchronized : AlignedSynchronization input
  source : Fan.StarPath planeFan synchronized.source.action.val.target.shape.fan
  target : Fan.StarPath planeFan synchronized.target.action.val.target.shape.fan

/-- Normalize a marked plane basis by replaying its frame changes on the source. -/
def normalizePlane {input : StructuralInput} (sync : AlignedSynchronization input)
    (r : PlaneRefinement sync.source.action.val.target.shape.fan)
    (target : Fan.StarPath planeFan sync.target.action.val.target.shape.fan) : PlanePreparation input :=
  let out := sync.inSourceFrame r.frame
  let left := (r.path.toEndpoint out.property.1.symm).val
  ⟨out.val, left, sync.inSourceFrame_targetPath r.frame target⟩

/-- The plane degree of the actual normalized source is the old intersection with the new line. -/
theorem normalizePlane_degree {input : StructuralInput} (sync : AlignedSynchronization input)
    (marking : input.HasIdentityMarking) (r : PlaneRefinement sync.source.action.val.target.shape.fan)
    (target : Fan.StarPath planeFan sync.target.action.val.target.shape.fan) :
    let out := normalizePlane sync r target
    let p := sync.source.action.val.target.shape
    planeDegree _ out.source (out.synchronized.goalClass marking out.target) =
      (p.fan.gram p.labels.size).toBilin' (sync.goalClass marking target) (r.line p.labels.size) := by
  let p := sync.source.action.val.target.shape
  let out := normalizePlane sync r target
  let source_eq := sync.inSourceFrame_source_shape r.frame
  let H := out.synchronized.goalClass marking out.target
  have goal_eq := sync.goalClass_inSourceFrame marking r.frame target
  change (source_eq ▸ H : (p.inFrame r.frame).LatticeCoordinates) =
    (p.inFramePullback r.frame).symm (sync.goalClass marking target) at goal_eq
  have transport_degree {a b : PresentationShape} (same : a = b) (path : Fan.StarPath planeFan b.fan)
      (x : a.LatticeCoordinates) :
      planeDegree a (path.toEndpoint (congrArg PresentationShape.fan same).symm).val x =
        planeDegree b path (same ▸ x) := by
    subst b
    rfl
  have d := transport_degree source_eq r.path H
  rw [goal_eq] at d
  exact d.trans (PlaneRefinement.degree_inFrame p r (sync.goalClass marking target))

/-- Choose the common plane refinements, carry every star to both sides, and replay the
two frame changes. The resulting paths end at the actual replayed presentations. -/
def preparePlane {input : StructuralInput} (sync : AlignedSynchronization input) :
    PlanePreparation input := by
  let target := (sync.refinementFan .target).commonRefinement planeFan
  let targetRefined := sync.refineAlong .target target.leftPath rfl
  have targetFan : targetRefined.val.synchronized.target.action.val.target.shape.fan = target.left :=
    targetRefined.property
  let targetFrame : Fan.FrameChange target.right targetRefined.val.synchronized.target.action.val.target.shape.fan :=
    Eq.mp (congrArg (Fan.FrameChange target.right) targetFan.symm) target.frame
  let targetNormalized := targetRefined.val.synchronized.inTargetFrame targetFrame
  let targetPath := (target.rightPath.toEndpoint targetNormalized.property.1.symm).val
  let source := (targetNormalized.val.refinementFan .source).commonRefinement planeFan
  let sourceRefined := targetNormalized.val.refineAlong .source source.leftPath rfl
  have sourceFan : sourceRefined.val.synchronized.source.action.val.target.shape.fan = source.left :=
    sourceRefined.property
  let sourceFrame : Fan.FrameChange source.right sourceRefined.val.synchronized.source.action.val.target.shape.fan :=
    Eq.mp (congrArg (Fan.FrameChange source.right) sourceFan.symm) source.frame
  let sourceNormalized := sourceRefined.val.synchronized.inSourceFrame sourceFrame
  let sourcePath := (source.rightPath.toEndpoint sourceNormalized.property.1.symm).val
  let both := targetPath.append sourceRefined.val.targetPath
  have targetSame : sourceNormalized.val.target.action.val.target.shape.fan =
      sourceRefined.val.synchronized.target.action.val.target.shape.fan :=
    congrArg (fun a => a.val.target.shape.fan) sourceNormalized.property.2
  exact ⟨sourceNormalized.val, sourcePath, (both.toEndpoint targetSame.symm).val⟩

end ClusterFactorization.Descent
