/-
Copyright (c) 2026 The ClusterFactorization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ClusterFactorization contributors
-/

module

public import ClusterFactorization.Geometry.Toric.Algebraic.Lattice.Boundary.Pairing
public import ClusterFactorization.Geometry.Toric.Algebraic.Lattice.StarSubdivision.Incidence

import ClusterFactorization.Geometry.Toric.Algebraic.Lattice.Frame
import ClusterFactorization.Geometry.Toric.Algebraic.Lattice.Plane.Basic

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

/-- The canonical class has intersection minus one with every total-transform corner. -/
theorem PresentationShape.canonicalClass_pair_corner (p : PresentationShape) {f : Fan}
    (path : Fan.StarPath f p.fan) (i : Fin path.edges.length) :
    (p.fan.gram p.labels.size).toBilin' p.canonicalClass (path.cornerExceptional p.labels.size i) = -1 := by
  rw [p.canonicalClass_eq_reduce]
  change (p.fan.gram p.labels.size).toBilin' (canonicalCoordinates p.fan p.labels.size)
    (path.cornerExceptional p.labels.size i) = -1
  rw [← canonicalCoordinates_starPath path]
  simp only [Fan.StarPath.cornerExceptional, Fan.StarPath.coordinates_pairing, map_zero,
    one_mul, zero_sub, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- The canonical class has intersection minus one with each interior exception. -/
theorem PresentationShape.canonicalClass_pair_exceptional (p : PresentationShape) (i : Fin p.labels.size) :
    (p.fan.gram p.labels.size).toBilin' p.canonicalClass (p.exceptional i) = -1 := by
  simp only [PresentationShape.canonicalClass, map_neg, map_sum, LinearMap.neg_apply, LinearMap.sum_apply,
    p.boundaryClass_pairing_exceptional, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

/-- The canonical class pairs to minus one with every total-transform center class. -/
theorem PresentationShape.canonicalClass_pair_center (p : PresentationShape) {f : Fan}
    (path : Fan.StarPath f p.fan) (c : Fin path.edges.length ⊕ Fin p.labels.size) :
    (p.fan.gram p.labels.size).toBilin' p.canonicalClass (p.centerClass path c) = -1 := by
  cases c with
  | inl i => simpa only [PresentationShape.centerClass_inl] using p.canonicalClass_pair_corner path i
  | inr i => simpa only [PresentationShape.centerClass_inr] using p.canonicalClass_pair_exceptional i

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
