/-
Copyright (c) 2026 The ClusterFactorization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ClusterFactorization contributors
-/

module

public import ClusterFactorization.Geometry.Toric.Algebraic.Fan.StarSubdivision.Frame
public import ClusterFactorization.Geometry.Toric.Algebraic.Lattice.Frame
public import ClusterFactorization.Geometry.Toric.Algebraic.Lattice.StarSubdivision.Incidence

/-! # Naturality of star pullback under reindexing -/

public section

namespace ClusterFactorization.Fan.FrameChange

/-- Relabeling the ray cycle commutes with pulling back through a star. -/
theorem star_pullback {f g : Fan} (e : FrameChange f g) (j : Fin f.rays.size)
    (r : ℕ) (x : f.Coordinates r) :
    (e.star j).coordinates r (f.starPullback j r x) =
      g.starPullback (e.rays j) r (e.coordinates r x) := by
  have h :
      (((e.star j).coordinates r).toLinearMap.comp (f.starPullback j r)).comp (f.reduce r) =
        ((g.starPullback (e.rays j) r).comp (e.coordinates r).toLinearMap).comp (f.reduce r) := by
    apply (Pi.basisFun ℤ _).ext
    intro i
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, Pi.basisFun_apply]
    cases i with
    | inl u =>
      rw [← f.toricBoundary_eq_reduce, e.coordinates_toricBoundary,
        f.starPullback_toricBoundary, g.starPullback_toricBoundary]
      simp only [map_add, map_smul, coordinates_toricBoundary, star_rays_inserted, star_rays_lift,
        ← e.succ_eq, e.rays.injective.eq_iff]
    | inr u =>
      rw [f.starPullback_label, (f.starSubdivide j).reduce_exceptional_unit, (e.star j).coordinates_label,
        f.reduce_exceptional_unit, e.coordinates_label, ← g.reduce_exceptional_unit,
        g.starPullback_label, reduce_exceptional_unit]
  have H := congrArg (fun A : f.Generators r →ₗ[ℤ] (g.starSubdivide (e.rays j)).Coordinates r =>
    A (f.expand r x)) h
  simpa only [LinearMap.comp_apply, LinearEquiv.coe_coe, f.reduce_expand] using H

end ClusterFactorization.Fan.FrameChange

namespace ClusterFactorization.Fan.StarPath

/-- Pullback of a base class commutes with reindexing the whole refinement. -/
theorem reindexTo_pullback {f g : Fan} (path : StarPath f g) {base : Fan} (e : FrameChange f base)
    (r : ℕ) (x : f.Coordinates r) :
    let moved := path.reindexTo e
    moved.frame.coordinates r (path.pullback r x) = moved.refinement.pullback r (e.coordinates r x) := by
  induction path generalizing base with
  | nil f =>
    rw [show (StarPath.nil f).pullback r x = x from pullback_nil f r x]
    exact (pullback_nil base r (e.coordinates r x)).symm
  | @cons f g j tail ih =>
    dsimp only [reindexTo]
    rw [pullback_cons, pullback_cons]
    rw [← FrameChange.star_pullback]
    exact ih _ _

/-- Reindexing a path follows the old strict transform of every base ray. -/
theorem reindexTo_rayPosition {f g b : Fan} (path : StarPath f g) (e : FrameChange f b)
    (u : Fin f.rays.size) :
    let moved := path.reindexTo e
    moved.frame.rays (path.rayPosition u) = moved.refinement.rayPosition (e.rays u) := by
  induction path generalizing b with
  | nil f =>
    dsimp only [reindexTo]
    rw [rayPosition_nil, rayPosition_nil]
  | @cons f g edge tail ih =>
    dsimp only [reindexTo]
    rw [rayPosition_cons, rayPosition_cons, ← (e.star_rays_lift edge u)]
    exact ih (e.star edge) (f.starSubdivideLift edge u)

/-- Reindexing transports the total-transform corner in each chronological position. -/
theorem reindexTo_corner {f g : Fan} (path : StarPath f g) {base : Fan} (e : FrameChange f base)
    (r : ℕ) (i : Fin path.edges.length) :
    let moved := path.reindexTo e
    moved.frame.coordinates r (path.cornerExceptional r i) =
      moved.refinement.cornerExceptional r (finCongr moved.length_eq.symm i) := by
  induction path generalizing base with
  | nil => exact i.elim0
  | @cons f g j tail ih =>
    let moved := tail.reindexTo (e.star j)
    dsimp only [reindexTo]
    refine Fin.cases ?_ (fun k => ?_) i
    · have index : finCongr (congrArg Nat.succ moved.length_eq).symm (0 : Fin (tail.edges.length + 1)) =
          (0 : Fin (moved.refinement.edges.length + 1)) := by
        apply Fin.ext
        rfl
      rw [index, cornerExceptional_cons_zero, cornerExceptional_cons_zero]
      have h := tail.reindexTo_pullback (e.star j) r
        ((f.starSubdivide j).toricBoundary r (f.starSubdivideInserted j))
      rw [(e.star j).coordinates_toricBoundary, e.star_rays_inserted] at h
      exact h
    · have index (k : Fin tail.edges.length) :
          finCongr (congrArg Nat.succ moved.length_eq).symm k.succ =
            (finCongr moved.length_eq.symm k).succ := by
        apply Fin.ext
        rfl
      rw [index, cornerExceptional_cons_succ, cornerExceptional_cons_succ]
      exact ih (e.star j) k

/-- A frame change carries the strict ray of each old corner to its new position. -/
theorem reindexTo_cornerPosition {f g b : Fan} (path : StarPath f g) (e : FrameChange f b)
    (i : Fin path.edges.length) :
    let moved := path.reindexTo e
    moved.frame.rays (path.cornerPosition i) =
      moved.refinement.cornerPosition (finCongr moved.length_eq.symm i) := by
  induction path generalizing b with
  | nil => exact i.elim0
  | @cons f g j tail ih =>
    let moved := tail.reindexTo (e.star j)
    dsimp only [reindexTo]
    refine Fin.cases ?_ (fun k => ?_) i
    · have idx : finCongr (congrArg Nat.succ moved.length_eq).symm (0 : Fin (tail.edges.length + 1)) =
          (0 : Fin (moved.refinement.edges.length + 1)) := Fin.ext rfl
      rw [idx, cornerPosition_cons_zero, cornerPosition_cons_zero, ← e.star_rays_inserted j]
      exact tail.reindexTo_rayPosition (e.star j) (f.starSubdivideInserted j)
    · have idx : finCongr (congrArg Nat.succ moved.length_eq).symm k.succ =
          (finCongr moved.length_eq.symm k).succ := Fin.ext rfl
      rw [idx, cornerPosition_cons_succ, cornerPosition_cons_succ]
      exact ih (e.star j) k

/-- Reindexing the refinement preserves its corner-to-corner incidence. -/
theorem reindexTo_cornerIncidence {f g b : Fan} (path : StarPath f g) (e : FrameChange f b)
    (i j : Fin path.edges.length) :
    let moved := path.reindexTo e
    let idx := finCongr moved.length_eq.symm
    moved.refinement.cornerIncidence (idx i) (idx j) = path.cornerIncidence i j := by
  let moved := path.reindexTo e
  let idx := finCongr moved.length_eq.symm
  let D := g.toricBoundary 0 (path.cornerPosition i)
  let E := path.cornerExceptional 0 j
  have h := moved.frame.coordinates_pairing 0 E D
  change (moved.fan.gram 0).toBilin' (moved.frame.coordinates 0 E) (moved.frame.coordinates 0 D) =
    (g.gram 0).toBilin' E D at h
  dsimp only [D, E] at h
  rw [path.reindexTo_corner e 0 j, moved.frame.coordinates_toricBoundary,
    path.reindexTo_cornerPosition e i, pairing_corner_toric_corner, pairing_corner_toric_corner] at h
  change moved.refinement.cornerIncidence (idx i) (idx j) - (if idx j = idx i then 1 else 0) =
    path.cornerIncidence i j - (if j = i then 1 else 0) at h
  simp only [idx.injective.eq_iff] at h
  exact (Int.sub_left_inj _).mp h

end ClusterFactorization.Fan.StarPath
