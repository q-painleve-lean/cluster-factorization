/-
Copyright (c) 2026 The ClusterFactorization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ClusterFactorization contributors
-/

module

public import ClusterFactorization.Geometry.Toric.Algebraic.Lattice.Boundary.Pairing

import ClusterFactorization.Geometry.Toric.Algebraic.Lattice.Frame
import ClusterFactorization.Geometry.Toric.Algebraic.Lattice.Plane.Basic
import ClusterFactorization.Geometry.Toric.Algebraic.Lattice.StarSubdivision.Path

/-! # The square of the auxiliary canonical class -/

public section

namespace ClusterFactorization

open Matrix

private abbrev canonicalCoordinates (f : Fan) (r : ℕ) : f.Coordinates r :=
  f.reduce r (Sum.elim (fun _ => -1) (fun _ => 1))

private theorem canonicalCoordinates_starPath {f g : Fan} (path : Fan.StarPath f g) (r : ℕ) :
    path.coordinates r (canonicalCoordinates f r, fun _ => 1) = canonicalCoordinates g r := by
  have h := path.reduce_toricCoefficients r (fun _ => -1) (fun _ => -1) (fun _ => 1)
  rw [path.toricCoefficients_canonical] at h
  simpa only [neg_neg] using h.symm

private theorem canonicalSquare_starPath {f g : Fan} (path : Fan.StarPath f g) (r : ℕ) :
    (g.gram r).toBilin' (canonicalCoordinates g r) (canonicalCoordinates g r) =
      (f.gram r).toBilin' (canonicalCoordinates f r) (canonicalCoordinates f r) -
        (path.edges.length : ℤ) := by
  have h := path.coordinates_pairing r (canonicalCoordinates f r, fun _ => 1)
    (canonicalCoordinates f r, fun _ => 1)
  dsimp only at h
  rw [canonicalCoordinates_starPath] at h
  simpa using h

/-- The square of the canonical class plus the auxiliary rank is ten. -/
theorem PresentationShape.canonicalClass_square_add_rank (p : PresentationShape) :
    (p.fan.gram p.labels.size).toBilin' p.canonicalClass p.canonicalClass +
      (p.fan.rays.size - 2 + p.labels.size : ℕ) = (10 : ℤ) := by
  let r := p.labels.size
  let common := p.fan.commonRefinement planeFan
  have auxiliary := canonicalSquare_starPath common.leftPath r
  have plane := canonicalSquare_starPath common.rightPath r
  have frame := common.frame.coordinates_pairing r (canonicalCoordinates common.right r)
    (canonicalCoordinates common.right r)
  have frameK : common.frame.coordinates r (canonicalCoordinates common.right r) =
      canonicalCoordinates common.left r := common.frame.coordinates_reduce_const r (-1) (fun _ => 1)
  rw [frameK] at frame
  have sizes : (common.right.rays.size : ℤ) = (common.left.rays.size : ℤ) := by
    have h : common.right.rays.size = common.left.rays.size := by
      simpa only [Fintype.card_fin] using Fintype.card_congr common.frame.rays
    exact_mod_cast h
  have left := common.leftPath.rayCount
  have right := common.rightPath.rayCount
  have planeSize : planeFan.rays.size = 3 := rfl
  rw [planeSize] at right
  have planeSquare : (planeFan.gram r).toBilin' (canonicalCoordinates planeFan r)
      (canonicalCoordinates planeFan r) = 9 - (r : ℤ) := by
    change (planeFan.gram r).toBilin' (planeFan.reduce r _) (planeFan.reduce r _) = _
    rw [planeCanonical_eq_reduce, planeClass_pairing]
    norm_num
  have enough := p.fan.smoothCycle.three_le
  rw [p.canonicalClass_eq_reduce]
  change (p.fan.gram r).toBilin' (canonicalCoordinates p.fan r) (canonicalCoordinates p.fan r) +
    ((p.fan.rays.size - 2 + r : ℕ) : ℤ) = 10
  omega

end ClusterFactorization
