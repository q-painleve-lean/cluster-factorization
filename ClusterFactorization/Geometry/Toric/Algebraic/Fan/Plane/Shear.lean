/-
Copyright (c) 2026 The ClusterFactorization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ClusterFactorization contributors
-/

module

public import ClusterFactorization.LinearAlgebra.IntegralLattice.Plane.Shear
public import ClusterFactorization.Geometry.Toric.Algebraic.Fan.Hirzebruch.Frame
public import ClusterFactorization.Geometry.Toric.Algebraic.Fan.Plane.Subdivision

import ClusterFactorization.Geometry.Toric.Algebraic.Fan.StarSubdivision.Order
import Mathlib.Tactic.FinCases

/-! # The sheared plane fan after inserting the opposite corner -/

public section

namespace ClusterFactorization.Descent

/-- The rays of the ruled base after the positive section pivot, in the indexing
of the subdivided plane and with no rotation of the actual boundary marking. -/
private def planePivotRays (axis : Fin planeFan.rays.size) : Array (ℤ × ℤ) :=
  ![#[(1, 0), (0, 1), (-1, 0), (0, -1)],
    #[(1, 1), (0, 1), (-1, -1), (0, -1)],
    #[(1, 0), (1, 1), (-1, 0), (-1, -1)]] axis

/-- The four-ray base after the interior plane pivot. -/
def planePivotBase (axis : Fin planeFan.rays.size) : Fan :=
  ⟨planePivotRays axis, by
    change Fin 3 at axis
    fin_cases axis <;> constructor <;> decide⟩

/-- The four-ray base is the shear of the plane with the opposite corner inserted. -/
theorem planePivotBase_rays (axis : Fin planeFan.rays.size) :
    (planePivotBase axis).rays =
      (planeFan.starSubdivide (planeOppositeEdge axis)).rays.map (shearRay planeFan.rays[axis]) := by
  change planePivotRays axis = _
  apply Array.toList_inj.mp
  rw [Array.toList_map, Fan.starSubdivide_toList, planeOppositeEdge_def]
  rw [funext (shearRay_def (planeFan.rays[axis]))]
  change Fin 3 at axis
  fin_cases axis <;> decide

private theorem planePivotBase_size (axis : Fin planeFan.rays.size) :
    (hirzebruchFan 0).rays.size = (planePivotBase axis).rays.size := by
  change Fin 3 at axis
  fin_cases axis <;> rfl

/-- Position of the mutation axis in the sheared fan. -/
def planePivotAxisRay (axis : Fin planeFan.rays.size) : Fin (planePivotBase axis).rays.size :=
  let e := finCongr (show (planeFan.starSubdivide (planeOppositeEdge axis)).rays.size =
      (planePivotBase axis).rays.size by rw [planePivotBase_rays, Array.size_map])
  e (planeFan.starSubdivideLift (planeOppositeEdge axis) axis)

theorem planePivotAxisRay_val (axis : Fin planeFan.rays.size) :
    (planePivotAxisRay axis).val = (planeFan.starSubdivideLift (planeOppositeEdge axis) axis).val := by
  unfold planePivotAxisRay
  rfl

private theorem planePivotBase_opposite (axis : Fin planeFan.rays.size)
    (i : Fin (planePivotBase axis).rays.size) :
    (planePivotBase axis).rays[finRotate _ (finRotate _ i)] = -(planePivotBase axis).rays[i] := by
  change Fin 3 at axis
  fin_cases axis <;> (change Fin 4 at i; fin_cases i) <;> decide

/-- Mark the new ruling with the fiber represented by the selected ray. -/
def planePivotFrame (axis : Fin planeFan.rays.size) :
    Fan.FrameChange (hirzebruchFan 0) (planePivotBase axis) where
  rays := Fin.cycleIndices (planePivotBase_size axis) (finRotate _ (planePivotAxisRay axis))
  succ_eq := Fin.cycleIndices_succ _ _
  det_eq := Fan.rayDet_eq_of_four_opposite_rays rfl _ (Fin.cycleIndices_succ _ _)
    hirzebruchFan_zero_opposite (planePivotBase_opposite axis)

/-- The frame marks the selected ray as the fiber. -/
theorem planePivotFrame_fiber (axis : Fin planeFan.rays.size) :
    (planePivotFrame axis).rays (hirzebruchFiberRay 0) = planePivotAxisRay axis := by
  have h : finRotate _ (hirzebruchFiberRay 0) = hirzebruchSectionRay 0 := by decide
  apply (finRotate _).injective
  rw [← (planePivotFrame axis).succ_eq, h]
  exact Fin.cycleIndices_first _ _ _ rfl

end ClusterFactorization.Descent
