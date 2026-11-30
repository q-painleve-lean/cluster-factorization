/-
Copyright (c) 2026 The ClusterFactorization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ClusterFactorization contributors
-/

module

public import ClusterFactorization.Algebra.Cluster.Factorization.Boundary.PairedStar
public import ClusterFactorization.Geometry.Toric.Algebraic.Lattice.Plane.Basic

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
