/-
Copyright (c) 2026 The ClusterFactorization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ClusterFactorization contributors
-/

module

public import ClusterFactorization.Algebra.Cluster.Factorization.Input.Basic
public import ClusterFactorization.Algebra.Cluster.Factorization.Boundary.Admissibility
public import ClusterFactorization.Geometry.Toric.Algebraic.Lattice.Presentation.Frame

import ClusterFactorization.Geometry.Toric.Algebraic.Lattice.Boundary.NumericalTransport

/-! # Restricting a marked fan frame change to the specified lattice -/

public section

namespace ClusterFactorization.PresentationShape

/-- Restrict a fan frame change without recomputing the source certificate. -/
def frameStep (p : PresentationShape) {f : Fan} (e : Fan.FrameChange f p.fan)
    (source : { c : RankTenBoundaryCoordinates // c.shape = p }) :
    RankTenInput.AuxiliaryStep (p.inFramePullback e) source := by
  have rays : f.rays.size = p.fan.rays.size := by
    simpa only [Fintype.card_fin] using Fintype.card_congr e.rays
  have dimension : f.rays.size - 2 + (p.inFrame e).labels.size =
      p.fan.rays.size - 2 + p.labels.size :=
    congrArg₂ (fun a b : ℕ => a - 2 + b) rays (p.inFrame_labelCount e)
  exact RankTenInput.ofMarkedAuxiliary (p.inFramePullback e) (p.inFramePullback_pairing e)
    dimension rfl rfl rfl (p.inFramePullback_marked e) source

/-- Restrict a frame change on any validated contracted lattice. -/
def frameStructuralStep (source : Boundary.ValidatedPresentation) {f : Fan}
    (e : Fan.FrameChange f source.shape.fan) :
    StructuralInput.AuxiliaryRestriction source (source.shape.inFrame e) (source.shape.inFramePullback e)
      ⟨.preserving, ⟨0, source.shape.history.base_pos⟩⟩ := by
  let p := source.shape
  have rays : f.rays.size = p.fan.rays.size := by
    simpa only [Fintype.card_fin] using Fintype.card_congr e.rays
  have dimension := congrArg₂ (fun a b : ℕ => a - 2 + b) rays (p.inFrame_labelCount e)
  exact StructuralInput.ofMarkedAuxiliary source (p.inFrame_hasRankTwoCharges e source.chargesRankTwo)
    (p.inFramePullback e) (p.inFramePullback_pairing e) dimension rfl rfl rfl (p.inFramePullback_marked e)

theorem frameStructuralStep_admissible (source : Boundary.ValidatedPresentation) {f : Fan}
    (e : Fan.FrameChange f source.shape.fan) : (frameStructuralStep source e).input.Admissible :=
  let p := source.shape
  (frameStructuralStep source e).admissible_of_numericalMonoid
    (p.mem_numericalMonoid_iff_of_reindex (p.inFramePullback e) (p.inFramePullback_pairing e) e.rays
      (finCongr (p.inFrame_labelCount e)) (p.inFramePullback_boundary e) (p.inFramePullback_exceptional e))

end ClusterFactorization.PresentationShape
