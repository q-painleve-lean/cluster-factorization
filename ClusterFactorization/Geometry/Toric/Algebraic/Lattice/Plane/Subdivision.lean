/-
Copyright (c) 2026 The ClusterFactorization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ClusterFactorization contributors
-/

module

public import ClusterFactorization.Geometry.Toric.Algebraic.Lattice.Interpolation.Plane
public import ClusterFactorization.Geometry.Toric.Algebraic.Lattice.Fiber

import Mathlib.Tactic.FinCases

/-! # The first subdivision of the plane base -/

public section

namespace ClusterFactorization.Descent

/-- The edge opposite a ray of the plane base. -/
@[expose] def planeOppositeEdge (axis : Fin planeFan.rays.size) : Fin planeFan.rays.size :=
  finRotate _ axis

/-- The inserted ray on the opposite edge is the other ray on the mutation axis. -/
theorem planeOppositeRay (axis : Fin planeFan.rays.size) :
    let edge := planeOppositeEdge axis
    let f := planeFan.starSubdivide edge
    f.rays[planeFan.starSubdivideInserted edge] = -planeFan.rays[axis] := by
  dsimp only
  rw [Fan.starSubdivide_get_inserted]
  change Fin 3 at axis
  fin_cases axis <;> decide

/-- A neighbor of the inserted negative section represents the fiber on the subdivided plane. -/
theorem planeSubdivision_fiber_toric (axis : Fin planeFan.rays.size) (r : ℕ) :
    let edge := planeOppositeEdge axis
    let f := planeFan.starSubdivide edge
    f.fiber r planeFan.rays[axis] = f.toricBoundary r (planeFan.starSubdivideLift edge (finRotate _ edge)) := by
  let edge := planeOppositeEdge axis
  let f := planeFan.starSubdivide edge
  let u := finRotate _ edge
  let j := planeFan.starSubdivideLift edge u
  have hu (i : Fin planeFan.rays.size) : (rayDet planeFan.rays[i] planeFan.rays[axis])⁺ =
      if i = u then 1 else 0 := by
    change Fin 3 at axis i
    fin_cases axis <;> fin_cases i <;> decide
  have hcoef (i : Fin f.rays.size) : (rayDet f.rays[i] planeFan.rays[axis])⁺ =
      if i = j then 1 else 0 := by
    rcases planeFan.starSubdivide_eq_inserted_or_lift edge i with h | ⟨k, h⟩
    · subst i
      change (rayDet f.rays[planeFan.starSubdivideInserted edge] planeFan.rays[axis])⁺ = _
      rw [planeOppositeRay axis, ite_eq_right (Ne.symm (planeFan.starSubdivideLift_ne_inserted edge u))]
      have hzero : rayDet (-planeFan.rays[axis]) planeFan.rays[axis] = 0 := by
        simp [rayDet, Matrix.det_fin_two_of, mul_comm]
      rw [hzero, posPart_zero]
    · subst i
      change (rayDet f.rays[planeFan.starSubdivideLift edge k] planeFan.rays[axis])⁺ = _
      rw [planeFan.starSubdivide_get_lift, hu]
      change (if k = u then (1 : ℤ) else 0) =
        if planeFan.starSubdivideLift edge k = planeFan.starSubdivideLift edge u then 1 else 0
      simp only [(planeFan.starSubdivideLift_injective edge).eq_iff]
  change f.fiber r planeFan.rays[axis] = f.toricBoundary r j
  rw [Fan.fiber_eq_sum]
  simp only [hcoef, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- The original ruling pulls back to the plane line minus the opposite corner. -/
theorem planeOpposite_fiber (axis : Fin planeFan.rays.size) (r : ℕ) :
    let edge := planeOppositeEdge axis
    let f := planeFan.starSubdivide edge
    f.fiber r planeFan.rays[axis] =
      planeFan.starPullback edge r (planeClass r 1 (fun _ => 0)) -
        f.toricBoundary r (planeFan.starSubdivideInserted edge) := by
  let edge := planeOppositeEdge axis
  let f := planeFan.starSubdivide edge
  let u := finRotate _ edge
  let j := planeFan.starSubdivideLift edge u
  have hu_edge : u ≠ edge := planeFan.finRotate_ne_self edge
  change f.fiber r planeFan.rays[axis] = _
  rw [planeSubdivision_fiber_toric, ← plane_toricBoundary_eq_line r u, Fan.starPullback_toricBoundary]
  change f.toricBoundary r j = f.toricBoundary r j +
    ((if u = edge then (1 : ℤ) else 0) + (if u = u then 1 else 0)) •
      f.toricBoundary r (planeFan.starSubdivideInserted edge) -
        f.toricBoundary r (planeFan.starSubdivideInserted edge)
  simp only [hu_edge, ite_false, ite_true, zero_add, one_smul]
  abel

/-- The selected plane ray is disjoint from the opposite corner. -/
theorem planeOpposite_line (axis : Fin planeFan.rays.size) (r : ℕ) :
    let edge := planeOppositeEdge axis
    (planeFan.starSubdivide edge).toricBoundary r (planeFan.starSubdivideLift edge axis) =
      planeFan.starPullback edge r (planeClass r 1 (fun _ => 0)) := by
  have h₁ : axis ≠ planeOppositeEdge axis := Ne.symm (planeFan.finRotate_ne_self axis)
  have h₂ : axis ≠ finRotate _ (planeOppositeEdge axis) := by
    change Fin 3 at axis
    change axis ≠ finRotate 3 (finRotate 3 axis)
    fin_cases axis <;> decide
  dsimp only
  rw [← plane_toricBoundary_eq_line r axis, Fan.starPullback_toricBoundary]
  simp only [h₁, h₂, ite_false, add_zero, zero_smul]

end ClusterFactorization.Descent
