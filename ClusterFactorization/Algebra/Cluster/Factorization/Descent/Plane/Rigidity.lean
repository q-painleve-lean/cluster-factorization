/-
Copyright (c) 2026 The ClusterFactorization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ClusterFactorization contributors
-/

module

public import ClusterFactorization.Algebra.Cluster.Factorization.Descent.Plane.Preparation
public import ClusterFactorization.Geometry.Toric.Algebraic.Lattice.Plane.Rigidity
public import ClusterFactorization.Geometry.Toric.Algebraic.Lattice.StarSubdivision.Centers

/-! # Recovering the marked frame at plane degree one -/

public section

namespace ClusterFactorization.Descent

open PresentationShape (centerClass)

/-- The synchronized general lattices recover the center permutation at degree one. -/
def _root_.ClusterFactorization.Boundary.AlignedSynchronization.centerEquiv {input : StructuralInput}
    (sync : Boundary.AlignedSynchronization input) (marked : input.HasIdentityMarking)
    (source : Fan.StarPath planeFan sync.source.action.val.target.shape.fan)
    (target : Fan.StarPath planeFan sync.target.action.val.target.shape.fan)
    (one : planeDegree _ source (sync.goalClass marked target) = 1) :
    { e : (Fin target.edges.length ⊕ Fin sync.target.action.val.target.shape.labels.size) ≃
        (Fin source.edges.length ⊕ Fin sync.source.action.val.target.shape.labels.size) //
      ∀ i, sync.pullback marked (centerClass _ target i) = centerClass _ source (e i) } := by
  let L := sync.pullback marked
  let pairing := sync.pullback_pairing marked
  have line := eq_planeLine_of_degree_one _ source _ one (sync.goalClass_square marked target)
  exact planeCenterEquiv source target L pairing
    (by simpa only [Boundary.AlignedSynchronization.goalClass_def, planeLinePullback_def] using line)
    (sync.pullback_canonical marked)

/-- Recover the decorated frame directly from the synchronized arbitrary-rank plane state. -/
def PlanePreparation.recoverFrame {input : StructuralInput} (s : PlanePreparation input)
    (marked : input.HasIdentityMarking)
    (one : planeDegree _ s.source (s.synchronized.goalClass marked s.target) = 1) :
    DecoratedFrame s.synchronized.source.action.val.target.shape s.synchronized.target.action.val.target.shape
      (s.synchronized.pullback marked) s.synchronized.rayEquiv :=
  let w := s.synchronized
  DecoratedFrame.ofCenters s.source s.target (w.pullback marked) w.rayEquiv w.rayEquiv_succ
    (w.pullback_pairing marked) (w.pullback_boundaryClass marked) (w.centerEquiv marked s.source s.target one)

end ClusterFactorization.Descent
