/-
Copyright (c) 2026 The ClusterFactorization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ClusterFactorization contributors
-/

module

public import ClusterFactorization.Geometry.Toric.Algebraic.Lattice.Plane.Frame
public import ClusterFactorization.Geometry.Toric.Algebraic.Lattice.StarSubdivision.Centers
public import ClusterFactorization.Algebra.Cluster.Factorization.Descent.PositiveGoal

/-! # Changing the plane base at an existing corner -/

public section

namespace ClusterFactorization.Boundary.AlignedSynchronization

open Descent

/-- Put a proper high corner first in the source history and read the lower ruled degree. -/
def planeCornerPivot {input : StructuralInput} (sync : AlignedSynchronization input)
    (marking : input.HasIdentityMarking) (valid : input.Admissible)
    (source : Fan.StarPath planeFan sync.source.action.val.target.shape.fan)
    (target : Fan.StarPath planeFan sync.target.action.val.target.shape.fan)
    (c : Fin source.edges.length) (proper : IsProperCenter _ source (.inl c))
    (high : planeDegree _ source (sync.goalClass marking target) <
      3 * centerMultiplicity _ source (sync.goalClass marking target) (.inl c)) :
    { rebase : source.CornerFirst c //
      let p := sync.source.action.val.target.shape
      let x := sync.goalClass marking target
      let y := hirzebruchPathCoefficients p 1 (planeCornerFrame rebase.edge) rebase.remaining x
      0 < y.sectionCoeff ∧ 3 * y.sectionCoeff < 2 * planeDegree p source x } := by
  let p := sync.source.action.val.target.shape
  let x := sync.goalClass marking target
  let rebase := source.cornerFirst c ((isProperCenter_inl p source c).mp proper)
  have he := (Descent.planeCorner_ruledCoefficients p source x c rebase).2
  have square := planeLinePullback_square _ (sync.pullback_pairing marking) target
  have hlt := planeCenterMultiplicity_lt_degree p source x (.inl c)
    (sync.goalClass_planeDegree_pos marking valid source target) square
  refine ⟨rebase, ?_⟩
  dsimp only
  rw [he]
  change planeDegree p source x < 3 * centerMultiplicity p source x (.inl c) at high
  change 0 < planeDegree p source x - centerMultiplicity p source x (.inl c) ∧
    3 * (planeDegree p source x - centerMultiplicity p source x (.inl c)) < 2 * planeDegree p source x
  omega

end ClusterFactorization.Boundary.AlignedSynchronization
