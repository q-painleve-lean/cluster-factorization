/-
Copyright (c) 2026 The ClusterFactorization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ClusterFactorization contributors
-/

module

public import ClusterFactorization.Geometry.Toric.Algebraic.Lattice.Hirzebruch.Basic
public import ClusterFactorization.Geometry.Toric.Algebraic.Lattice.Plane.Subdivision
public import ClusterFactorization.Geometry.Toric.Algebraic.Lattice.Plane.Coordinates
public import ClusterFactorization.Geometry.Toric.Algebraic.Lattice.Presentation.Frame
public import ClusterFactorization.Geometry.Toric.Algebraic.Fan.Plane.Frame
public import ClusterFactorization.Geometry.Toric.Algebraic.Lattice.StarSubdivision.Order

import ClusterFactorization.Geometry.Toric.Algebraic.Lattice.StarSubdivision.Frame
import Mathlib.Tactic.FinCases

/-! # The plane corner in a Hirzebruch frame -/

public section

namespace ClusterFactorization.Descent

/-- The marked fiber is the toric fiber of the opposite plane ray. -/
theorem planeCornerFrame_fiber (edge : Fin planeFan.rays.size) (r : ℕ) :
    (planeFan.starSubdivide edge).toricBoundary r ((planeCornerFrame edge).rays (hirzebruchFiberRay 1)) =
      (planeFan.starSubdivide edge).fiber r planeFan.rays[(finRotate _).symm edge] := by
  let frame := planeCornerFrame edge
  let axis := (finRotate _).symm edge
  have hedge : edge = planeOppositeEdge axis := (planeOppositeEdge_pred edge).symm
  have ht (j a : Fin planeFan.rays.size) (he : j = planeOppositeEdge a) :
      (planeFan.starSubdivide j).fiber r planeFan.rays[a] =
        (planeFan.starSubdivide j).toricBoundary r (planeFan.starSubdivideLift j (finRotate _ j)) := by
    subst j
    exact planeSubdivision_fiber_toric a r
  have hnext : frame.rays (finRotate _ (hirzebruchSectionRay 1)) =
      planeFan.starSubdivideLift edge (finRotate _ edge) := by
    rw [frame.succ_eq, show frame.rays (hirzebruchSectionRay 1) = _ from planeCornerFrame_section _,
      planeFan.starSubdivide_succ_inserted]
  have hf := congrArg (frame.coordinates r) (hirzebruchFiber_eq_next 1 r)
  simp only [frame.coordinates_toricBoundary, hnext] at hf
  exact hf.symm.trans (ht edge axis hedge).symm

/-- The two marked ruled classes sum to the pullback of the plane line. -/
theorem planeCornerFrame_line (axis : Fin planeFan.rays.size) (r : ℕ) :
    let edge := planeOppositeEdge axis
    let base := planeFan.starSubdivide edge
    let frame := planeCornerFrame edge
    base.toricBoundary r (frame.rays (hirzebruchFiberRay 1)) +
      base.toricBoundary r (frame.rays (hirzebruchSectionRay 1)) =
        planeFan.starPullback edge r (planeClass r 1 (fun _ => 0)) := by
  dsimp only
  have ray := congrArg (fun i : Fin planeFan.rays.size => planeFan.rays[i]) (planeOppositeEdge_symm axis)
  rw [planeCornerFrame_fiber, planeCornerFrame_section, ray, planeOpposite_fiber, sub_add_cancel]

/-- Pull the standard line into the coordinates of the actual fan. -/
@[expose] def PlaneRefinement.line {actual : Fan} (p : PlaneRefinement actual) (r : ℕ) : actual.Coordinates r :=
  p.frame.coordinates r (p.path.pullback r (planeClass r 1 (fun _ => 0)))


/-- The normalized line degree is its intersection in the actual frame. -/
theorem PlaneRefinement.degree_inFrame (p : PresentationShape) (r : PlaneRefinement p.fan)
    (x : p.LatticeCoordinates) :
    planeDegree (p.inFrame r.frame) r.path ((p.inFramePullback r.frame).symm x) =
      (p.fan.gram p.labels.size).toBilin' x (r.line p.labels.size) := by
  let e := r.frame
  let q := p.inFrame e
  let path : Fan.StarPath planeFan q.fan := r.path
  let A := p.inFramePullback e
  let line (n : ℕ) := path.pullback n (planeClass n 1 (fun _ => 0))
  change planeDegree q path (A.symm x) = _
  rw [planeDegree_apply q path, planePathClass_line_eq_pullback q path]
  have form := p.inFramePullback_pairing e (A.symm x) (line q.labels.size)
  change (p.fan.gram p.labels.size).toBilin' (A (A.symm x)) (p.inFramePullback e (line q.labels.size)) = _ at form
  rw [A.apply_symm_apply, p.inFramePullback_family e line] at form
  change (r.fan.gram q.labels.size).toBilin' (line q.labels.size) (A.symm x) = _
  exact ((Matrix.isSymm_toBilin'_iff_isSymm.mpr (r.fan.gram_isSymm q.labels.size)).eq _ _).trans form.symm

section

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
    (planeOppositeEdge_pred rebase.edge).symm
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

/-- The basis change at a proper corner gives ruled coefficients d and d − m. -/
theorem planeCorner_ruledCoefficients (p : PresentationShape)
    (source : Fan.StarPath planeFan p.fan) (x : p.LatticeCoordinates) (c : Fin source.edges.length)
    (rebase : source.CornerFirst c) :
    let y := hirzebruchPathCoefficients p 1 (planeCornerFrame rebase.edge) rebase.remaining x
    y.fiberCoeff = planeDegree p source x ∧
      y.sectionCoeff = planeDegree p source x - centerMultiplicity p source x (.inl c) := by
  have ⟨hF, hS⟩ := hirzebruchPathCoefficients_pairings p 1 (planeCornerFrame rebase.edge) rebase.remaining x
  rw [← planeCornerFiber_frame (p := p) rebase] at hF
  rw [← planeCornerSection_frame (p := p) rebase] at hS
  have ⟨hdiff, hd⟩ := planeCornerDegrees (p := p) rebase x
  rw [map_add, hF, hS] at hd
  simp only [Nat.cast_one, one_mul] at hd
  dsimp only
  exact ⟨by omega, hF.symm.trans hdiff⟩

end

/-- The first plane corner is the total transform of the old negative section. -/
theorem ruledOneToPlane_first_corner {base actual : Fan}
    (frame : Fan.FrameChange (hirzebruchFan 1) base) (path : Fan.StarPath base actual) (r : ℕ) :
    let p := ruledOneToPlane frame path
    let first : Fin p.path.edges.length := finCongr (ruledOneToPlane_length frame path).symm 0
    p.frame.coordinates r (p.path.cornerExceptional r first) =
      path.pullback r (base.toricBoundary r (frame.rays (hirzebruchSectionRay 1))) := by
  let edge := planeOppositeEdge (0 : Fin 3)
  let e := frame.symm.trans (planeCornerFrame edge)
  let moved := path.reindexTo e
  let B := base.toricBoundary r (frame.rays (hirzebruchSectionRay 1))
  have index : e.rays (frame.rays (hirzebruchSectionRay 1)) = planeFan.starSubdivideInserted edge := by
    simp [e, planeCornerFrame_section]
  have h := path.reindexTo_pullback e r B
  dsimp only [B] at h
  rw [e.coordinates_toricBoundary, index] at h
  have first : finCongr (ruledOneToPlane_length frame path).symm (0 : Fin (path.edges.length + 1)) =
      (0 : Fin (moved.refinement.edges.length + 1)) := by
    apply Fin.ext
    rfl
  dsimp only
  rw [first]
  -- Read the first corner in the reindexed path before applying the inverse terminal frame.
  change moved.frame.symm.coordinates r ((Fan.StarPath.cons edge moved.refinement).cornerExceptional r 0) = _
  rw [Fan.StarPath.cornerExceptional_cons_zero, ← h, ← moved.frame.coordinates_symm, LinearEquiv.symm_apply_apply]

/-- Old ruled corners retain their classes in the tail of the new plane path. -/
theorem ruledOneToPlane_old_corner {base actual : Fan}
    (frame : Fan.FrameChange (hirzebruchFan 1) base) (path : Fan.StarPath base actual) (r : ℕ)
    (i : Fin path.edges.length) :
    let p := ruledOneToPlane frame path
    let next := finCongr (ruledOneToPlane_length frame path).symm i.succ
    p.frame.coordinates r (p.path.cornerExceptional r next) = path.cornerExceptional r i := by
  let edge := planeOppositeEdge (0 : Fin 3)
  let e := frame.symm.trans (planeCornerFrame edge)
  let moved := path.reindexTo e
  have index : finCongr (ruledOneToPlane_length frame path).symm i.succ =
      (finCongr moved.length_eq.symm i).succ := by
    apply Fin.ext
    rfl
  have h := path.reindexTo_corner e r i
  dsimp only at h
  dsimp only
  rw [index]
  -- The old corners occupy the tail of the reindexed path.
  change moved.frame.symm.coordinates r ((Fan.StarPath.cons edge moved.refinement).cornerExceptional r _) = _
  rw [Fan.StarPath.cornerExceptional_cons_succ, ← h, ← moved.frame.coordinates_symm, LinearEquiv.symm_apply_apply]

/-- On the actual source fan, the new plane line is the pullback of the two
ruled generators. -/
theorem ruledOneToPlane_line {base actual : Fan} (frame : Fan.FrameChange (hirzebruchFan 1) base)
    (path : Fan.StarPath base actual) (r : ℕ) :
    (ruledOneToPlane frame path).line r = path.pullback r
      (base.toricBoundary r (frame.rays (hirzebruchFiberRay 1)) +
        base.toricBoundary r (frame.rays (hirzebruchSectionRay 1))) := by
  let edge := planeOppositeEdge (0 : Fin 3)
  let e := frame.symm.trans (planeCornerFrame edge)
  let moved := path.reindexTo e
  let x := base.toricBoundary r (frame.rays (hirzebruchFiberRay 1)) +
    base.toricBoundary r (frame.rays (hirzebruchSectionRay 1))
  have hrays (i : Fin (hirzebruchFan 1).rays.size) : e.rays (frame.rays i) = (planeCornerFrame edge).rays i := by
    simp [e]
  have hx : e.coordinates r x = planeFan.starPullback edge r (planeClass r 1 (fun _ => 0)) := by
    dsimp only [x]
    rw [map_add, e.coordinates_toricBoundary, e.coordinates_toricBoundary, hrays, hrays]
    exact planeCornerFrame_line (0 : Fin 3) r
  have h := path.reindexTo_pullback e r x
  dsimp only at h
  rw [hx] at h
  rw [PlaneRefinement.line, ruledOneToPlane_def]
  -- The pullback along the plane path factors through its first subdivision.
  change moved.frame.symm.coordinates r ((Fan.StarPath.cons edge moved.refinement).pullback r _) = _
  rw [Fan.StarPath.pullback_cons, ← h, ← moved.frame.coordinates_symm, LinearEquiv.symm_apply_apply]

/-- Returning from the ruled index-one fan makes the fiber coefficient the plane degree. -/
theorem ruledOneToPlane_pairing (p : PresentationShape) {base : Fan}
    (frame : Fan.FrameChange (hirzebruchFan 1) base) (source : Fan.StarPath base p.fan)
    (x : p.LatticeCoordinates) :
    (p.fan.gram p.labels.size).toBilin' x ((ruledOneToPlane frame source).line p.labels.size) =
      (hirzebruchPathCoefficients p 1 frame source x).fiberCoeff := by
  have ⟨hf, hb⟩ := hirzebruchPathCoefficients_pairings p 1 frame source x
  rw [ruledOneToPlane_line, map_add, map_add, hf, hb]
  simp

end ClusterFactorization.Descent
