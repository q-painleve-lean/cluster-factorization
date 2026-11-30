/-
Copyright (c) 2026 The ClusterFactorization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ClusterFactorization contributors
-/

module

public import ClusterFactorization.Geometry.Toric.Algebraic.Lattice.Plane.Frame
public import ClusterFactorization.Algebra.Cluster.Factorization.Descent.Ruled.Basic
public import ClusterFactorization.Geometry.Toric.Algebraic.Lattice.StarSubdivision.Order

/-! # Changing the plane base at an existing corner -/

public section

namespace ClusterFactorization.Descent

variable {p : PresentationShape} {source : Fan.StarPath planeFan p.fan} {c : Fin source.edges.length}
  (rebase : source.CornerFirst c)

/-- The new fiber on the blowup of the selected plane corner. -/
private def planeCornerFiber : p.LatticeCoordinates :=
  rebase.remaining.pullback p.labels.size ((planeFan.starSubdivide rebase.edge).fiber p.labels.size
    planeFan.rays[(finRotate _).symm rebase.edge])

/-- The negative section is the total transform of the ray inserted at the selected corner. -/
private def planeCornerSection : p.LatticeCoordinates :=
  rebase.remaining.pullback p.labels.size ((planeFan.starSubdivide rebase.edge).toricBoundary
    p.labels.size (planeFan.starSubdivideInserted rebase.edge))

private theorem planeCornerSection_frame :
    planeCornerSection rebase =
      rebase.remaining.pullback p.labels.size
        ((planeFan.starSubdivide rebase.edge).toricBoundary p.labels.size
          ((planeCornerFrame rebase.edge).rays (hirzebruchSectionRay 1))) := by
  rw [planeCornerSection, planeCornerFrame_section]

private theorem planeCornerFiber_frame :
    planeCornerFiber rebase =
      rebase.remaining.pullback p.labels.size
        ((planeFan.starSubdivide rebase.edge).toricBoundary p.labels.size
          ((planeCornerFrame rebase.edge).rays (hirzebruchFiberRay 1))) := by
  rw [planeCornerFiber, planeCornerFrame_fiber]

private theorem planeCornerSection_eq : planeCornerSection rebase = source.cornerExceptional p.labels.size c :=
  (rebase.cornerExceptional_eq p.labels.size).symm

private theorem corner_fiber (edge axis : Fin planeFan.rays.size)
    (h : edge = planeOppositeEdge axis) (r : ℕ) :
    (planeFan.starSubdivide edge).fiber r planeFan.rays[axis] =
      planeFan.starPullback edge r (planeClass r 1 (fun _ => 0)) -
        (planeFan.starSubdivide edge).toricBoundary r (planeFan.starSubdivideInserted edge) := by
  subst edge
  exact planeOpposite_fiber axis r

/-- The new fiber is the plane line minus the selected exceptional class. -/
private theorem planeCornerFiber_eq :
    planeCornerFiber rebase =
      planePathClass p source 1 (fun _ => 0) (fun _ => 0) - source.cornerExceptional p.labels.size c := by
  unfold planeCornerFiber
  have hf : rebase.edge = planeOppositeEdge ((finRotate _).symm rebase.edge) :=
    ((finRotate _).apply_symm_apply rebase.edge).symm
  rw [corner_fiber rebase.edge _ hf, map_sub, ← rebase.pullback_eq,
    ← rebase.cornerExceptional_eq, ← planePathClass_line_eq_pullback]

/-- The new fiber and negative section sum to the original plane line class. -/
private theorem planeCornerFiber_add_section :
    planeCornerFiber rebase + planeCornerSection rebase =
      planePathClass p source 1 (fun _ => 0) (fun _ => 0) := by
  rw [planeCornerFiber_eq, planeCornerSection_eq, sub_add_cancel]

/-- In the new ruled basis the section coefficient is the plane degree minus the selected
multiplicity, and the fiber coefficient is the original plane degree. -/
private theorem planeCornerDegrees (x : p.LatticeCoordinates) :
    let B := (p.fan.gram p.labels.size).toBilin' x
    B (planeCornerFiber rebase) = planeDegree p source x - centerMultiplicity p source x (.inl c) ∧
      B (planeCornerFiber rebase + planeCornerSection rebase) = planeDegree p source x := by
  let L := planePathClass p source 1 (fun _ => 0) (fun _ => 0)
  have hs := Matrix.isSymm_toBilin'_iff_isSymm.mpr (p.fan.gram_isSymm p.labels.size)
  have he : (p.fan.gram p.labels.size).toBilin' x L = planeDegree p source x :=
    (hs.eq x L).trans (planeDegree_apply p source x).symm
  dsimp only
  constructor
  · rw [planeCornerFiber_eq, map_sub, centerMultiplicity_corner, he]
  · rw [planeCornerFiber_add_section]
    exact he

end ClusterFactorization.Descent

namespace ClusterFactorization.Boundary.SynchronizedInput

open Descent

/-- The computed ruled degrees on the rebase are the original plane degree and
the difference between that degree and the corner multiplicity. -/
theorem planeCorner_ruledCoefficients (s : SynchronizedInput)
    (source : Fan.StarPath planeFan s.sourceSide.target.shape.fan)
    (target : Fan.StarPath planeFan s.targetSide.target.shape.fan)
    (c : Fin source.edges.length) (rebase : source.CornerFirst c) :
    let x := s.goalClass target
    let p := s.sourceSide.target.shape
    let y := s.ruledCoefficients (planeCornerFrame rebase.edge) rebase.remaining target
    y.fiberCoeff = planeDegree p source x ∧
      y.sectionCoeff = planeDegree p source x - centerMultiplicity p source x (.inl c) := by
  let p := s.sourceSide.target.shape
  let x := s.goalClass target
  have ⟨hF, hS⟩ := s.ruledCoefficients_pairings (planeCornerFrame rebase.edge) rebase.remaining target
  rw [← planeCornerFiber_frame (p := p) rebase] at hF
  rw [← planeCornerSection_frame (p := p) rebase] at hS
  have ⟨hdiff, hd⟩ := planeCornerDegrees (p := p) rebase x
  rw [map_add, hF, hS] at hd
  simp only [Nat.cast_one, one_mul] at hd
  change (s.ruledCoefficients (planeCornerFrame rebase.edge) rebase.remaining target).fiberCoeff =
    planeDegree p source x ∧ _
  exact ⟨by omega, hF.symm.trans hdiff⟩

/-- Absorb a proper high corner into the source base and certify the decrease
in fiber degree. The refinement retains the same two actual presentations. -/
def planeCornerPivot (s : SynchronizedInput)
    (source : Fan.StarPath planeFan s.sourceSide.target.shape.fan)
    (target : Fan.StarPath planeFan s.targetSide.target.shape.fan)
    (c : Fin source.edges.length) (proper : IsProperCenter s.sourceSide.target.shape source (.inl c))
    (high : planeDegree s.sourceSide.target.shape source (s.goalClass target) <
      3 * centerMultiplicity s.sourceSide.target.shape source (s.goalClass target) (.inl c)) :
    { rebase : source.CornerFirst c //
      let p := s.sourceSide.target.shape
      let b := (s.ruledCoefficients (planeCornerFrame rebase.edge) rebase.remaining target).sectionCoeff
      0 < b ∧ 3 * b < 2 * planeDegree p source (s.goalClass target) } := by
  let p := s.sourceSide.target.shape
  let x := s.goalClass target
  let rebase := source.cornerFirst c proper
  refine ⟨rebase, ?_⟩
  have he := (s.planeCorner_ruledCoefficients source target c rebase).2
  have hlt := planeCenterMultiplicity_lt_degree p source x (.inl c) (s.goalClass_planeDegree_pos source target)
    (s.goalClass_square target)
  dsimp only
  rw [he]
  let d := planeDegree p source x
  let m := centerMultiplicity p source x (.inl c)
  change d < 3 * m at high
  change m < d at hlt
  change 0 < d - m ∧ 3 * (d - m) < 2 * d
  omega

end ClusterFactorization.Boundary.SynchronizedInput
