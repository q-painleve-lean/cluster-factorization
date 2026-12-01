/-
Copyright (c) 2026 The ClusterFactorization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ClusterFactorization contributors
-/

module

public import ClusterFactorization.Geometry.Toric.Algebraic.Fan.Hirzebruch.Basic
public import ClusterFactorization.Geometry.Toric.Algebraic.Fan.Plane.Subdivision
public import ClusterFactorization.Geometry.Toric.Algebraic.Fan.StarSubdivision.Frame

import ClusterFactorization.Geometry.Toric.Algebraic.Fan.StarSubdivision.Order
import Mathlib.Tactic.FinCases

/-! # The ruled frame of a plane corner -/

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
    Matrix.frameRay (planeCornerMatrix edge) (planeFan.starSubdivide edge).rays[planeCornerIndices edge i] =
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
  change Matrix.frameRay (planeCornerMatrix edge) (getElem f.rays (e i).val (e i).isLt) = _
  rw [getElem_congr hrays hi (e i).isLt]
  change Fin 4 at i
  change Fin 3 at edge
  rw [Matrix.frameRay_apply]
  fin_cases edge <;> fin_cases i <;> rfl

/-- In the ordered Hirzebruch frame the inserted ray is the negative section. -/
def planeCornerFrame (edge : Fin planeFan.rays.size) :
    Fan.FrameChange (hirzebruchFan 1) (planeFan.starSubdivide edge) where
  rays := planeCornerIndices edge
  succ_eq := Fin.cycleIndices_succ _ _
  det_eq i j := by
    have h := Matrix.frameRay_det (planeCornerMatrix edge)
      (planeFan.starSubdivide edge).rays[planeCornerIndices edge i]
      (planeFan.starSubdivide edge).rays[planeCornerIndices edge j]
    rw [planeCornerMatrix_ray, planeCornerMatrix_ray, planeCornerMatrix_det, one_mul] at h
    exact h.symm

theorem planeCornerFrame_section (edge : Fin planeFan.rays.size) :
    (planeCornerFrame edge).rays (hirzebruchSectionRay 1) = planeFan.starSubdivideInserted edge := by
  exact Fin.cycleIndices_first _ _ _ rfl

/-- A plane refinement expressed in the standard frame and identified with the
actual source fan. -/
abbrev PlaneRefinement (actual : Fan) := Fan.FramedPath planeFan actual

/-- Change the base to a plane while keeping the terminal fan identified with the actual fan.
The path and frame reduce with the chosen reference ray for dependent corner indices. -/
@[expose] def ruledOneToPlane {base actual : Fan} (frame : Fan.FrameChange (hirzebruchFan 1) base)
    (path : Fan.StarPath base actual) : PlaneRefinement actual :=
  let edge := planeOppositeEdge (0 : Fin 3)
  let moved := path.reindexTo (frame.symm.trans (planeCornerFrame edge))
  ⟨moved.fan, .cons edge moved.refinement, moved.frame.symm⟩

theorem ruledOneToPlane_def {base actual : Fan} (frame : Fan.FrameChange (hirzebruchFan 1) base)
    (path : Fan.StarPath base actual) : ruledOneToPlane frame path =
      let edge := planeOppositeEdge (0 : Fin 3)
      let moved := path.reindexTo (frame.symm.trans (planeCornerFrame edge))
      ⟨moved.fan, .cons edge moved.refinement, moved.frame.symm⟩ := by
  unfold ruledOneToPlane
  rfl

/-- The negative section becomes one additional corner in the plane path. -/
theorem ruledOneToPlane_length {base actual : Fan} (frame : Fan.FrameChange (hirzebruchFan 1) base)
    (path : Fan.StarPath base actual) :
    (ruledOneToPlane frame path).path.edges.length = path.edges.length + 1 :=
  congrArg Nat.succ (path.reindexTo (frame.symm.trans (planeCornerFrame (planeOppositeEdge (0 : Fin 3))))).length_eq

end ClusterFactorization.Descent
