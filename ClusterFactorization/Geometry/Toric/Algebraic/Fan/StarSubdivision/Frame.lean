/-
Copyright (c) 2026 The ClusterFactorization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ClusterFactorization contributors
-/

module

public import ClusterFactorization.Geometry.Toric.Algebraic.Fan.Frame
public import ClusterFactorization.Geometry.Toric.Algebraic.Fan.Refinement

import Mathlib.Logic.Equiv.Option

/-! # Reindexing star subdivisions and refinements -/

public section

namespace ClusterFactorization.Fan

private def starIndices (f : Fan) (j : Fin f.rays.size) :
    Fin (f.starSubdivide j).rays.size ≃ Option (Fin f.rays.size) :=
  (finCongr (f.starSubdivide_size j)).trans (finSuccEquiv' j.succ)

private theorem starIndices_inserted (f : Fan) (j : Fin f.rays.size) :
    starIndices f j (f.starSubdivideInserted j) = none := by
  change (finSuccEquiv' j.succ)
    ((finCongr (f.starSubdivide_size j)) ((finCongr (f.starSubdivide_size j)).symm j.succ)) = _
  rw [Equiv.apply_symm_apply, finSuccEquiv'_at]

private theorem starIndices_lift (f : Fan) (j i : Fin f.rays.size) :
    starIndices f j (f.starSubdivideLift j i) = some i := by
  change (finSuccEquiv' j.succ) ((finCongr (f.starSubdivide_size j))
      ((finCongr (f.starSubdivide_size j)).symm (j.succ.succAbove i))) = _
  rw [Equiv.apply_symm_apply, finSuccEquiv'_succAbove]

namespace FrameChange

variable {f g : Fan} (e : FrameChange f g) (j : Fin f.rays.size)

private def starRays : Fin (f.starSubdivide j).rays.size ≃ Fin (g.starSubdivide (e.rays j)).rays.size :=
  ((starIndices f j).trans (Equiv.optionCongr e.rays)).trans (starIndices g (e.rays j)).symm

private theorem starRays_inserted :
    e.starRays j (f.starSubdivideInserted j) = g.starSubdivideInserted (e.rays j) := by
  apply (starIndices g (e.rays j)).injective
  simp only [starRays, Equiv.trans_apply, Equiv.apply_symm_apply, starIndices_inserted]
  rfl

private theorem starRays_lift (i : Fin f.rays.size) :
    e.starRays j (f.starSubdivideLift j i) = g.starSubdivideLift (e.rays j) (e.rays i) := by
  apply (starIndices g (e.rays j)).injective
  simp only [starRays, Equiv.trans_apply, Equiv.apply_symm_apply, starIndices_lift]
  rfl

/-- Subdivision commutes with an oriented identification of ray cycles. -/
def star : FrameChange (f.starSubdivide j) (g.starSubdivide (e.rays j)) where
  rays := e.starRays j
  succ_eq i := by
    rcases f.starSubdivide_eq_inserted_or_lift j i with rfl | ⟨i, rfl⟩
    · rw [f.starSubdivide_succ_inserted, e.starRays_lift, e.starRays_inserted,
        g.starSubdivide_succ_inserted, e.succ_eq]
    · by_cases h : i = j
      · subst i
        rw [f.starSubdivide_succ_edge, e.starRays_inserted, e.starRays_lift, g.starSubdivide_succ_edge]
      · rw [f.starSubdivide_succ_lift j i h, e.starRays_lift, e.starRays_lift,
          g.starSubdivide_succ_lift _ _ (e.rays.injective.ne h), e.succ_eq]
  det_eq i k := by
    rcases f.starSubdivide_eq_inserted_or_lift j i with rfl | ⟨i, rfl⟩ <;>
      rcases f.starSubdivide_eq_inserted_or_lift j k with rfl | ⟨k, rfl⟩ <;>
      simp only [e.starRays_lift, e.starRays_inserted, f.starSubdivide_get_lift,
        f.starSubdivide_get_inserted, g.starSubdivide_get_lift, g.starSubdivide_get_inserted,
        rayDet_add_left, rayDet_add_right, ← e.succ_eq, e.det_eq]

theorem star_rays_inserted :
    (e.star j).rays (f.starSubdivideInserted j) = g.starSubdivideInserted (e.rays j) :=
  e.starRays_inserted j

theorem star_rays_lift (i : Fin f.rays.size) :
    (e.star j).rays (f.starSubdivideLift j i) = g.starSubdivideLift (e.rays j) (e.rays i) :=
  e.starRays_lift j i

end FrameChange
end ClusterFactorization.Fan

namespace ClusterFactorization.Fan

/-- A star path ending in a chosen frame of the actual fan. -/
structure FramedPath (base actual : Fan) where
  /-- The final refinement fan before changing its lattice frame. -/
  fan : Fan
  /-- The subdivision history from the base fan to the final refinement fan. -/
  path : StarPath base fan
  /-- The identification of the final refinement fan with the actual fan. -/
  frame : FrameChange fan actual

namespace StarPath

/-- The same subdivision path based on an identified ray cycle. -/
structure Reindexed {f g : Fan} (path : StarPath f g) (base : Fan) where
  /-- The final fan after carrying the subdivision path through the frame. -/
  fan : Fan
  /-- The transported path from the new base to the reindexed fan. -/
  refinement : StarPath base fan
  /-- The induced frame from the original endpoint to the reindexed endpoint. -/
  frame : FrameChange g fan
  length_eq : refinement.edges.length = path.edges.length

/-- Reindex a path by carrying each chosen cone to its corresponding edge. -/
@[expose] def reindexTo {f g : Fan} (path : StarPath f g) {base : Fan} (e : FrameChange f base) :
    path.Reindexed base :=
  match path with
  | .nil _ => ⟨base, .nil base, e, rfl⟩
  | .cons edge tail =>
    let reindexed := tail.reindexTo (e.star edge)
    ⟨reindexed.fan, .cons (e.rays edge) reindexed.refinement, reindexed.frame,
      congrArg Nat.succ reindexed.length_eq⟩

end StarPath

end ClusterFactorization.Fan
