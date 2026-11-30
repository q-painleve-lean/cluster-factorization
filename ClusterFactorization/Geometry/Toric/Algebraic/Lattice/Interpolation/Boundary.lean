/-
Copyright (c) 2026 The ClusterFactorization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ClusterFactorization contributors
-/

module

public import ClusterFactorization.Geometry.Toric.Algebraic.Fan.Basic
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Algebra.Polynomial.Taylor

/-! # Bounding label orders on a one-variable boundary restriction -/

public section

namespace ClusterFactorization.Descent

open Polynomial

/-- The root multiplicities at distinct nonzero points are bounded by the width of the
polynomial support. A possible root at zero consumes the trailing degree. -/
theorem sum_boundary_rootMultiplicity_le {K : Type*} [Field K] {I : Type*} [Fintype I]
    (p : K[X]) (point : I → K) (distinct : Function.Injective point)
    (nonzero : ∀ i, point i ≠ 0) :
    (∑ i, p.rootMultiplicity (point i)) ≤ p.natDegree - p.natTrailingDegree := by
  classical
  let points := Finset.univ.image point
  have hz : (0 : K) ∉ points := by
    simp [points, nonzero]
  have hpoints : (∑ a ∈ points, p.rootMultiplicity a) = ∑ i, p.rootMultiplicity (point i) :=
    Finset.sum_image (fun _ _ _ _ eq => distinct eq)
  let all := insert 0 points ∪ p.roots.toFinset
  have hsubset : insert 0 points ⊆ all := Finset.subset_union_left (s₂ := p.roots.toFinset)
  have hsum : ∑ a ∈ all, p.rootMultiplicity a = p.roots.card := by
    simp only [← Polynomial.count_roots]
    exact Multiset.sum_count_eq_card (fun a ha => Finset.mem_union_right _
      (Multiset.mem_toFinset.mpr ha))
  have hbound := Finset.sum_le_sum_of_subset_of_nonneg hsubset
    (f := fun a => p.rootMultiplicity a) (fun _ _ _ => Nat.zero_le _)
  rw [Finset.sum_insert hz, hpoints, Polynomial.rootMultiplicity_eq_natTrailingDegree',
    hsum] at hbound
  have hdegree := p.card_roots'
  omega

/-- On the leading face for a ray, the two neighboring inequalities put the tangent
exponent in an interval whose length is the toric intersection with that ray. -/
theorem boundary_exponent_interval (prev u next h : ℤ × ℤ) (aPrev a aNext : ℤ)
    (left : rayDet prev u = 1) (right : rayDet u next = 1)
    (leading : a + rayDet h u = 0)
    (lower : 0 ≤ aPrev + rayDet h prev) (upper : 0 ≤ aNext + rayDet h next) :
    rayDet prev next * a - aNext ≤ rayDet prev h ∧ rayDet prev h ≤ aPrev := by
  have hwall := congrArg (rayDet h) (rayNeighbors_eq_smul prev u next left right)
  have hscale : rayDet h (rayDet prev next • u) = rayDet prev next * rayDet h u := by
    generalize rayDet prev next = b
    simp only [rayDet, Matrix.det_fin_two_of, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ring
  rw [rayDet_add_right, hscale, rayDet_flip h prev, show rayDet h u = -a by omega, mul_neg] at hwall
  rw [rayDet_flip h prev] at lower
  omega

end ClusterFactorization.Descent
