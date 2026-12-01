/-
Copyright (c) 2026 The ClusterFactorization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ClusterFactorization contributors
-/

module

public import ClusterFactorization.Geometry.Toric.Algebraic.Lattice.Hirzebruch.Basic
public import ClusterFactorization.Geometry.Toric.Algebraic.Lattice.Plane.Subdivision
public import ClusterFactorization.Geometry.Toric.Algebraic.Lattice.Presentation.Frame
public import ClusterFactorization.Geometry.Toric.Algebraic.Fan.StarSubdivision.Frame

import ClusterFactorization.Geometry.Toric.Algebraic.Fan.StarSubdivision.Order
import Mathlib.Tactic.FinCases

/-! # The plane corner in a Hirzebruch frame -/

public section

namespace ClusterFactorization.Descent

private def planeCornerMatrix (edge : Fin planeFan.rays.size) : Matrix (Fin 2) (Fin 2) ℤ :=
  let t := planeFan.rays[finRotate _ edge]
  let v := planeFan.rays[edge] + t
  !![t.2, -t.1; -v.2, v.1]

private theorem planeCornerMatrix_det (edge : Fin planeFan.rays.size) : (planeCornerMatrix edge).det = 1 := by
  change Fin 3 at edge
  fin_cases edge <;> decide

private def planeCornerIndices (edge : Fin planeFan.rays.size) :
    Fin (hirzebruchFan 1).rays.size ≃ Fin (planeFan.starSubdivide edge).rays.size :=
  Fin.cycleIndices (by rw [Fan.starSubdivide_size]; rfl) (planeFan.starSubdivideInserted edge)

private theorem planeCornerMatrix_ray (edge : Fin planeFan.rays.size)
    (i : Fin (hirzebruchFan 1).rays.size) :
    ClusterFactorization.frameRay (planeCornerMatrix edge) (planeFan.starSubdivide edge).rays[planeCornerIndices edge i] =
      (hirzebruchFan 1).rays[i] := by
  let f := planeFan.starSubdivide edge
  let anchor := planeFan.starSubdivideInserted edge
  let e := planeCornerIndices edge
  let rays := (planeFan.rays.toList.insertIdx (edge.val + 1)
    (planeFan.rays[edge] + planeFan.rays[finRotate _ edge])).toArray
  have hrays : f.rays = rays :=
    Array.toList_inj.mp ((planeFan.starSubdivide_toList edge).trans List.toList_toArray.symm)
  have hi : (e i).val = (i.val + edge.val + 1) % 4 := by
    have hs : f.rays.size = 4 := planeFan.starSubdivide_size edge
    have hanchor := planeFan.starSubdivideInserted_val edge
    let size : (hirzebruchFan 1).rays.size = f.rays.size := by rw [Fan.starSubdivide_size]; rfl
    let _ := anchor.neZero
    change (Fin.cycleIndices size anchor i).val = _
    rw [Fin.cycleIndices_apply]
    calc
      _ = (i.val + anchor.val) % f.rays.size := Fin.val_add _ _
      _ = (i.val + anchor.val) % 4 := congrArg ((i.val + anchor.val) % ·) hs
      _ = _ := by rw [show anchor.val = edge.val + 1 from hanchor, Nat.add_assoc]
  change ClusterFactorization.frameRay (planeCornerMatrix edge) (getElem f.rays (e i).val (e i).isLt) = _
  rw [getElem_congr hrays hi (e i).isLt]
  change Fin 4 at i
  change Fin 3 at edge
  rw [ClusterFactorization.frameRay_apply]
  fin_cases edge <;> fin_cases i <;> rfl

/-- In the ordered Hirzebruch frame the inserted ray is the negative section. -/
def planeCornerFrame (edge : Fin planeFan.rays.size) :
    Fan.FrameChange (hirzebruchFan 1) (planeFan.starSubdivide edge) where
  rays := planeCornerIndices edge
  succ_eq := Fin.cycleIndices_succ _ _
  det_eq i j := by
    have h := ClusterFactorization.frameRay_det (planeCornerMatrix edge)
      (planeFan.starSubdivide edge).rays[planeCornerIndices edge i]
      (planeFan.starSubdivide edge).rays[planeCornerIndices edge j]
    rw [planeCornerMatrix_ray, planeCornerMatrix_ray, planeCornerMatrix_det, one_mul] at h
    exact h.symm

theorem planeCornerFrame_section (edge : Fin planeFan.rays.size) :
    (planeCornerFrame edge).rays (hirzebruchSectionRay 1) = planeFan.starSubdivideInserted edge := by
  exact Fin.cycleIndices_first _ _ _ rfl

/-- The marked fiber is the toric fiber of the opposite plane ray. -/
theorem planeCornerFrame_fiber (edge : Fin planeFan.rays.size) (r : ℕ) :
    (planeFan.starSubdivide edge).toricBoundary r ((planeCornerFrame edge).rays (hirzebruchFiberRay 1)) =
      (planeFan.starSubdivide edge).fiber r planeFan.rays[(finRotate _).symm edge] := by
  let frame := planeCornerFrame edge
  let axis := (finRotate _).symm edge
  have hedge : edge = planeOppositeEdge axis := ((finRotate _).apply_symm_apply edge).symm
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
  have index : (finRotate _).symm (planeOppositeEdge axis) = axis := (finRotate _).symm_apply_apply axis
  have ray : planeFan.rays[(finRotate _).symm (planeOppositeEdge axis)] = planeFan.rays[axis] :=
    congrArg (fun i : Fin planeFan.rays.size => planeFan.rays[i]) index
  rw [planeCornerFrame_fiber, planeCornerFrame_section, ray, planeOpposite_fiber, sub_add_cancel]

/-- A plane refinement expressed in the standard frame and identified with the
actual source fan. -/
abbrev PlaneRefinement (actual : Fan) := Fan.FramedPath planeFan actual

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

end ClusterFactorization.Descent
