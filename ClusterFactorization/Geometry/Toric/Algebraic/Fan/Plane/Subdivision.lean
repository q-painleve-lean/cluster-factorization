/-
Copyright (c) 2026 The ClusterFactorization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ClusterFactorization contributors
-/

module

public import ClusterFactorization.Geometry.Toric.Algebraic.Fan.StarSubdivision.Basic

import Mathlib.Tactic.FinCases

/-! # The corner opposite a plane ray -/

public section

namespace ClusterFactorization.Descent

/-- The edge opposite a ray of the plane base. -/
def planeOppositeEdge (axis : Fin planeFan.rays.size) : Fin planeFan.rays.size :=
  finRotate _ axis

theorem planeOppositeEdge_def (axis : Fin planeFan.rays.size) : planeOppositeEdge axis = finRotate _ axis := by
  unfold planeOppositeEdge
  rfl

@[simp] theorem planeOppositeEdge_symm (axis : Fin planeFan.rays.size) :
    (finRotate _).symm (planeOppositeEdge axis) = axis := by
  rw [planeOppositeEdge_def, Equiv.symm_apply_apply]

@[simp] theorem planeOppositeEdge_pred (edge : Fin planeFan.rays.size) :
    planeOppositeEdge ((finRotate _).symm edge) = edge := by
  rw [planeOppositeEdge_def, Equiv.apply_symm_apply]

/-- Neither end of the opposite edge is the chosen ray. -/
theorem planeOppositeEdge_not_incident (axis : Fin planeFan.rays.size) :
    axis ≠ planeOppositeEdge axis ∧ axis ≠ finRotate _ (planeOppositeEdge axis) := by
  rw [planeOppositeEdge_def]
  refine ⟨(planeFan.finRotate_ne_self axis).symm, ?_⟩
  change Fin 3 at axis
  change axis ≠ finRotate 3 (finRotate 3 axis)
  fin_cases axis <;> decide

/-- The inserted ray on the opposite edge is the other ray on the mutation axis. -/
theorem planeOppositeRay (axis : Fin planeFan.rays.size) :
    let edge := planeOppositeEdge axis
    let f := planeFan.starSubdivide edge
    f.rays[planeFan.starSubdivideInserted edge] = -planeFan.rays[axis] := by
  dsimp only
  rw [Fan.starSubdivide_get_inserted]
  change Fin 3 at axis
  fin_cases axis <;> decide

end ClusterFactorization.Descent
