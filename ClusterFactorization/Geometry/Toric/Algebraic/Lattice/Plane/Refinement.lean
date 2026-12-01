/-
Copyright (c) 2026 The ClusterFactorization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ClusterFactorization contributors
-/

module

public import ClusterFactorization.Geometry.Toric.Algebraic.Lattice.Plane.Basic
public import ClusterFactorization.Geometry.Toric.Algebraic.Lattice.StarSubdivision.Incidence

import ClusterFactorization.Geometry.Toric.Algebraic.Lattice.Frame

/-! # The plane line on a common smooth refinement -/

public section

namespace ClusterFactorization.Fan.StarPath

/-- The total line pairs to one with the strict transform of any original plane ray. -/
theorem planeLine_pairing_baseRay {g : Fan} (path : StarPath planeFan g) (r : ℕ)
    (u : Fin planeFan.rays.size) :
    (g.gram r).toBilin' (path.pullback r (planeClass r 1 (fun _ => 0)))
      (g.toricBoundary r (path.rayPosition u)) = 1 := by
  rw [pullback_apply, ← path.coordinates_toric_ray, path.coordinates_pairing,
    plane_toricBoundary_eq_line, planeClass_pairing]
  simp

/-- The total line meets each strict transform of a toric boundary in zero or one. -/
theorem planeLine_pairing_toric {g : Fan} (path : StarPath planeFan g) (r : ℕ)
    (u : Fin g.rays.size) :
    let n := (g.gram r).toBilin' (path.pullback r (planeClass r 1 (fun _ => 0))) (g.toricBoundary r u)
    n = 0 ∨ n = 1 := by
  rcases path.rayPosition_or_cornerPosition u with ⟨j, rfl⟩ | ⟨i, rfl⟩
  · exact Or.inr (path.planeLine_pairing_baseRay r j)
  · left
    rw [pullback_apply, ← path.coordinates_toric_corner, path.coordinates_pairing]
    simp

end ClusterFactorization.Fan.StarPath

namespace ClusterFactorization.Fan

/-- The projection of a total plane line along a common smooth refinement
has positive square, nonnegative toric intersections, and zero label intersections.
Its class is a nonnegative sum of toric generators. -/
theorem exists_toricClass_positiveSquare (f : Fan) (r : ℕ) :
    ∃ A : f.Coordinates r, A ∈ AddSubmonoid.closure (Set.range (f.toricBoundary r)) ∧
      0 < (f.gram r).toBilin' A A ∧
      (∀ u, 0 ≤ (f.gram r).toBilin' A (f.toricBoundary r u)) ∧
      ∀ i : Fin r, (f.gram r).toBilin' A (Pi.single (.inr i) 1) = 0 := by
  let common := f.commonRefinement planeFan
  let left := common.leftPath.coordinates r
  let frame := common.frame.coordinates r
  let line := planeClass r 1 (fun _ => 0)
  let total := common.rightPath.pullback r line
  let y := left.symm (frame total)
  let project : common.left.Coordinates r →ₗ[ℤ] f.Coordinates r :=
    (LinearMap.fst ℤ _ _).comp left.symm.toLinearMap
  let M : AddSubmonoid (f.Coordinates r) := AddSubmonoid.closure (Set.range (f.toricBoundary r))
  have projected (u : Fin common.left.rays.size) : project (common.left.toricBoundary r u) ∈ M := by
    change (left.symm (common.left.toricBoundary r u)).1 ∈ M
    rcases common.leftPath.rayPosition_or_cornerPosition u with ⟨i, rfl⟩ | ⟨i, rfl⟩
    · rw [← common.leftPath.coordinates_toric_ray, left.symm_apply_apply]
      exact AddSubmonoid.subset_closure (Set.mem_range_self i)
    · rw [← common.leftPath.coordinates_toric_corner, left.symm_apply_apply]
      exact M.zero_mem
  have mem : y.1 ∈ M := by
    let N := M.comap (project.comp frame.toLinearMap).toAddMonoidHom
    have toric (u : Fin common.right.rays.size) : common.right.toricBoundary r u ∈ N := by
      change project (frame (common.right.toricBoundary r u)) ∈ M
      rw [common.frame.coordinates_toricBoundary]
      exact projected (common.frame.rays u)
    have total_mem := common.rightPath.pullback_toricBoundary_mem r N toric planeFan.first
    rw [plane_toricBoundary_eq_line] at total_mem
    exact total_mem
  have square_total : (common.right.gram r).toBilin' total total = 1 := by
    dsimp only [total, line]
    rw [StarPath.pullback_apply, StarPath.coordinates_pairing, planeClass_pairing]
    simp
  have square_left := common.leftPath.coordinates_pairing r y y
  change (common.left.gram r).toBilin' (left y) (left y) = _ at square_left
  rw [show left y = frame total from left.apply_symm_apply _, common.frame.coordinates_pairing,
    square_total] at square_left
  have square_y : 0 < (f.gram r).toBilin' y.1 y.1 := by
    have nonneg : 0 ≤ ∑ i, y.2 i * y.2 i := Finset.sum_nonneg fun i _ => mul_self_nonneg _
    omega
  have pairing (x : f.Coordinates r) : (f.gram r).toBilin' y.1 x =
      (common.left.gram r).toBilin' (frame total) (common.leftPath.pullback r x) := by
    rw [StarPath.pullback_apply, ← show left y = frame total from left.apply_symm_apply _,
      common.leftPath.coordinates_pairing]
    simp
  refine ⟨y.1, mem, square_y, fun u => ?_, fun i => ?_⟩
  · rw [pairing]
    let N := (AddSubmonoid.nonneg ℤ).comap ((common.left.gram r).toBilin' (frame total)).toAddMonoidHom
    have toric (v : Fin common.left.rays.size) : common.left.toricBoundary r v ∈ N := by
      obtain ⟨w, rfl⟩ := common.frame.rays.surjective v
      change 0 ≤ (common.left.gram r).toBilin' (frame total) (common.left.toricBoundary r (common.frame.rays w))
      rw [← common.frame.coordinates_toricBoundary, common.frame.coordinates_pairing]
      rcases common.rightPath.planeLine_pairing_toric r w with eq | eq
      · rw [show (common.right.gram r).toBilin' total (common.right.toricBoundary r w) = 0 from eq]
      · rw [show (common.right.gram r).toBilin' total (common.right.toricBoundary r w) = 1 from eq]
        exact zero_le_one
    exact common.leftPath.pullback_toricBoundary_mem r N toric u
  · rw [pairing, common.leftPath.pullback_label, ← common.frame.coordinates_label r i,
      common.frame.coordinates_pairing, ← common.rightPath.pullback_label r i]
    dsimp only [total]
    rw [StarPath.pullback_apply, StarPath.pullback_apply, common.rightPath.coordinates_pairing,
      planeFan.gram_pairing_label]
    simp [line, planeClass]

end ClusterFactorization.Fan
