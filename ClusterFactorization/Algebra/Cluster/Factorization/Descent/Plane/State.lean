/-
Copyright (c) 2026 The ClusterFactorization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ClusterFactorization contributors
-/

module

public import ClusterFactorization.Geometry.Toric.Algebraic.Lattice.Plane.Frame
public import ClusterFactorization.Algebra.Cluster.Factorization.Descent.Proximity

/-! # Synchronized plane states -/

public section

namespace ClusterFactorization.Descent

/-- A synchronized source and target, each equipped with a refinement of the plane. -/
structure PlaneState where
  synchronized : Boundary.SynchronizedInput
  source : Fan.StarPath planeFan synchronized.sourceSide.target.shape.fan
  target : Fan.StarPath planeFan synchronized.targetSide.target.shape.fan

namespace PlaneState

/-- The intersection of the source line with the transported target line. -/
@[expose] def degree (s : PlaneState) : ℤ :=
  planeDegree s.synchronized.sourceSide.target.shape s.source (s.synchronized.goalClass s.target)

theorem degree_pos (s : PlaneState) : 0 < s.degree :=
  s.synchronized.goalClass_planeDegree_pos s.source s.target

/-- Sum the multiplicities of the corner and interior centers. -/
@[expose] def totalMultiplicity (s : PlaneState) : ℤ :=
  ∑ c, centerMultiplicity s.synchronized.sourceSide.target.shape s.source (s.synchronized.goalClass s.target) c

theorem totalMultiplicity_nonnegative (s : PlaneState) : 0 ≤ s.totalMultiplicity :=
  Finset.sum_nonneg (fun c _ => s.synchronized.centerMultiplicity_nonnegative s.target s.source c)

/-- Transport the two plane paths to the checked output of a synchronized step. -/
def ofPullback {input : ValidInput} {p q : PresentationShape}
    {L : q.LatticeCoordinates ≃ₗ[ℤ] p.LatticeCoordinates}
    (out : Boundary.SynchronizedInput.WithPullback input p q L)
    (source : Fan.StarPath planeFan p.fan) (target : Fan.StarPath planeFan q.fan) : PlaneState :=
  ⟨out.synchronized, (congrArg PresentationShape.fan out.source_shape).symm ▸ source,
    (congrArg PresentationShape.fan out.target_shape).symm ▸ target⟩

theorem ofPullback_degree {input : ValidInput} {p q : PresentationShape}
    {L : q.LatticeCoordinates ≃ₗ[ℤ] p.LatticeCoordinates}
    (out : Boundary.SynchronizedInput.WithPullback input p q L)
    (source : Fan.StarPath planeFan p.fan) (target : Fan.StarPath planeFan q.fan) :
    (ofPullback out source target).degree =
      planeDegree p source (L (planePathClass q target 1 (fun _ => 0) (fun _ => 0))) := by
  obtain ⟨state, _, hs, ht, hL⟩ := out
  subst p q L
  rfl

/-- Normalize the actual source fan to the terminal frame of the plane path. -/
def normalize (s : Boundary.SynchronizedInput) (r : PlaneRefinement s.sourceSide.target.shape.fan)
    (target : Fan.StarPath planeFan s.targetSide.target.shape.fan) : PlaneState :=
  ofPullback (s.normalizeSource r.frame) r.path target

/-- The normalized plane state uses the synchronized replay of its frame change. -/
theorem normalize_advances (s : Boundary.SynchronizedInput) (r : PlaneRefinement s.sourceSide.target.shape.fan)
    (target : Fan.StarPath planeFan s.targetSide.target.shape.fan) :
    s.Advances (Move.frameWord r.frame) [] (normalize s r target).synchronized :=
  s.normalizeSource_advances r.frame

/-- Normalization reads the same plane degree as the line in the original frame. -/
theorem normalize_degree (s : Boundary.SynchronizedInput) (r : PlaneRefinement s.sourceSide.target.shape.fan)
    (target : Fan.StarPath planeFan s.targetSide.target.shape.fan) :
    let p := s.sourceSide.target.shape
    (normalize s r target).degree =
      (p.fan.gram p.labels.size).toBilin' (s.goalClass target) (r.line p.labels.size) := by
  let p := s.sourceSide.target.shape
  let e := r.frame
  let q := p.inFrame e
  let path : Fan.StarPath planeFan q.fan := r.path
  let A := p.inFramePullback e
  let H := s.goalClass target
  let line (n : ℕ) := path.pullback n (planeClass n 1 (fun _ => 0))
  have deg := ofPullback_degree (s.normalizeSource e) path target
  rw [LinearEquiv.trans_apply, ← Boundary.SynchronizedInput.goalClass] at deg
  change (ofPullback (s.normalizeSource e) path target).degree = _
  rw [deg]
  change planeDegree q path (A.symm H) = _
  rw [planeDegree_apply, planePathClass_line_eq_pullback]
  have form := p.inFramePullback_pairing e (A.symm H) (line q.labels.size)
  change (p.fan.gram p.labels.size).toBilin' (A (A.symm H)) (p.inFramePullback e (line q.labels.size)) = _ at form
  rw [A.apply_symm_apply, p.inFramePullback_family e line] at form
  change (r.fan.gram q.labels.size).toBilin' (line q.labels.size) (A.symm H) = _
  exact ((Matrix.isSymm_toBilin'_iff_isSymm.mpr (r.fan.gram_isSymm q.labels.size)).eq _ _).trans form.symm

end PlaneState

end ClusterFactorization.Descent
