/-
Copyright (c) 2026 The ClusterFactorization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ClusterFactorization contributors
-/

module

public import ClusterFactorization.Geometry.Toric.Algebraic.Lattice.Interpolation.Sign
public import ClusterFactorization.Geometry.Toric.Algebraic.Lattice.Fiber

/-! # The fiber detects the positive side of an exceptional class -/

public section

namespace ClusterFactorization.PresentationShape

variable (p : PresentationShape)

private theorem fiber_mem_nonnegative (v : ℤ × ℤ) :
    let F := p.fan.fiber p.labels.size v
    F ∈ p.numericalMonoid ∧ ∀ x ∈ p.numericalMonoid, 0 ≤ (Matrix.toBilin' (p.fan.gram p.labels.size)) F x := by
  let B := (p.fan.gram p.labels.size).toBilin'
  let F := p.fan.fiber p.labels.size v
  have sum_mem (S : AddSubmonoid p.LatticeCoordinates) (toric : ∀ u, p.fan.toricBoundary p.labels.size u ∈ S) :
      F ∈ S := by
    change p.fan.fiber p.labels.size v ∈ S
    rw [p.fan.fiber_eq_sum]
    apply S.sum_mem
    intro u _
    have nonnegative : 0 ≤ (rayDet p.fan.rays[u] v)⁺ := posPart_nonneg _
    rw [← Int.toNat_of_nonneg nonnegative, natCast_zsmul]
    exact S.nsmul_mem (toric u) _
  have symm : (B).IsSymm := Matrix.isSymm_toBilin'_iff_isSymm.mpr (p.fan.gram_isSymm _)
  have exceptional (i : Fin p.labels.size) : B F (p.exceptional i) = 0 := by
    rw [symm.eq]
    exact p.fan.exceptional_pairing_fiber p.labels.size v i
  refine ⟨sum_mem _ p.toricBoundary_mem_numericalMonoid, p.numericalMonoid_le_nonneg (B F) ?_ ?_⟩
  · intro j
    cases j with
    | inl u =>
      rw [p.latticeMark_boundary, PresentationShape.boundaryClass, map_sub, map_sum]
      simp only [exceptional, Finset.sum_const_zero, sub_zero, symm.eq F]
      exact p.fan.toricBoundary_pairing_fiber_nonneg p.labels.size v u
    | inr i => rw [p.latticeMark_exceptional, exceptional]
  · intro x nonnegative
    rw [symm.eq]
    let S := (AddSubmonoid.nonneg ℤ).comap (B x).toAddMonoidHom
    apply sum_mem S
    intro u
    change 0 ≤ B x (p.fan.toricBoundary p.labels.size u)
    rw [p.toricBoundary_eq_boundary_add_exceptional, map_add, map_sum]
    apply add_nonneg
    · simpa only [p.latticeMark_boundary] using nonnegative (.inl u)
    · apply Finset.sum_nonneg
      intro i _
      simpa only [p.latticeMark_exceptional] using nonnegative (.inr i)

private theorem fiber_numerical_properties (v : ℤ × ℤ)
    (pos neg : Fin p.fan.rays.size) (hp : p.fan.rays[pos] = v) (hn : p.fan.rays[neg] = -v) :
    let F := p.fan.fiber p.labels.size v
    (Matrix.toBilin' (p.fan.gram p.labels.size)) F F = 0 ∧ (Matrix.toBilin' (p.fan.gram p.labels.size)) F p.canonicalClass = -2 ∧ F ≠ 0 := by
  let B := (p.fan.gram p.labels.size).toBilin'
  let F := p.fan.fiber p.labels.size v
  have symm : (B).IsSymm := Matrix.isSymm_toBilin'_iff_isSymm.mpr (p.fan.gram_isSymm _)
  have toric (u : Fin p.fan.rays.size) :
      B (p.fan.toricBoundary p.labels.size u) F =
        (if u = pos then 1 else 0) + (if u = neg then 1 else 0) :=
    p.fan.toricBoundary_pairing_fiber_eq p.labels.size v pos neg hp hn u
  have boundary (u : Fin p.fan.rays.size) : B F (p.boundaryClass u) = B (p.fan.toricBoundary p.labels.size u) F := by
    rw [PresentationShape.boundaryClass, map_sub, map_sum, symm.eq F]
    have exceptional (i : Fin p.labels.size) : B F (p.exceptional i) = 0 := by
      rw [symm.eq]
      exact p.fan.exceptional_pairing_fiber p.labels.size v i
    simp only [exceptional, Finset.sum_const_zero, sub_zero]
  refine ⟨?_, ?_, ?_⟩
  · change B F F = 0
    conv_lhs => arg 1; rw [show F = _ from p.fan.fiber_eq_sum p.labels.size v]
    simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, toric]
    apply Finset.sum_eq_zero
    intro u _
    by_cases left : u = pos
    · rw [left, hp, rayDet_self, posPart_zero, zero_smul]
    by_cases right : u = neg
    · rw [right, hn, ← neg_one_zsmul v, rayDet_smul_left, rayDet_self, mul_zero, posPart_zero, zero_smul]
    · rw [ite_eq_right left, ite_eq_right right, zero_add, smul_zero]
  · change B F p.canonicalClass = -2
    rw [PresentationShape.canonicalClass, map_neg, map_sum]
    simp only [boundary, toric, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rfl
  · intro zero
    change F = 0 at zero
    have once : B (p.fan.toricBoundary p.labels.size pos) F = 1 := by
      change B (p.fan.toricBoundary p.labels.size pos) (p.fan.fiber p.labels.size v) = 1
      rw [← hp, p.fan.toricBoundary_pairing_fiber_axis]
    rw [zero, map_zero] at once
    exact zero_ne_one once

/-- On numerical exceptional classes the positive side is exactly nonnegative fiber intersection. -/
theorem numericalExceptional_mem_iff_fiber_nonneg (v : ℤ × ℤ)
    (pos neg : Fin p.fan.rays.size) (hp : p.fan.rays[pos] = v) (hn : p.fan.rays[neg] = -v)
    (x : p.LatticeCoordinates) (square : (Matrix.toBilin' (p.fan.gram p.labels.size)) x x = -1) (canonical : (Matrix.toBilin' (p.fan.gram p.labels.size)) p.canonicalClass x = -1) :
    x ∈ p.numericalMonoid ↔ 0 ≤ (Matrix.toBilin' (p.fan.gram p.labels.size)) (p.fan.fiber p.labels.size v) x := by
  let B := (p.fan.gram p.labels.size).toBilin'
  let F := p.fan.fiber p.labels.size v
  have nonnegative : ∀ y ∈ p.numericalMonoid, 0 ≤ B F y := (p.fiber_mem_nonnegative v).2
  obtain ⟨_, canonical_fiber, _⟩ := p.fiber_numerical_properties v pos neg hp hn
  refine ⟨nonnegative x, fun hx => ?_⟩
  by_contra outside
  have opposite := (p.commonPlaneDegree_spec x (square.trans canonical.symm)).2.resolve_left outside
  have bound := nonnegative _ opposite
  rw [map_sub] at bound
  change B F p.canonicalClass = -2 at canonical_fiber
  rw [canonical_fiber] at bound
  change 0 ≤ B F x at hx
  omega

/-- The nonzero isotropic fiber selects the same positive component as the numerical monoid. -/
theorem mem_positiveCone_iff_fiber_pos (v : ℤ × ℤ)
    (pos neg : Fin p.fan.rays.size) (hp : p.fan.rays[pos] = v) (hn : p.fan.rays[neg] = -v)
    (x : p.LatticeCoordinates) :
    x ∈ Lattice.positiveCone (Matrix.toBilin' (p.fan.gram p.labels.size)) p.numericalMonoid ↔ 0 < (Matrix.toBilin' (p.fan.gram p.labels.size)) x x ∧ 0 < (Matrix.toBilin' (p.fan.gram p.labels.size)) (p.fan.fiber p.labels.size v) x := by
  let B := (p.fan.gram p.labels.size).toBilin'
  let F := p.fan.fiber p.labels.size v
  change (0 < B x x ∧ Lattice.positiveOrientation B p.numericalMonoid x) ↔ _
  refine and_congr_right (fun hs => ?_)
  obtain ⟨A, A_mem, A_square, nonnegative, _⟩ := p.exists_numericalClass_positiveSquare
  obtain ⟨F_square, _, F_ne⟩ := p.fiber_numerical_properties v pos neg hp hn
  have symm : (B).IsSymm := Matrix.isSymm_toBilin'_iff_isSymm.mpr (p.fan.gram_isSymm _)
  have A_F : 0 < B A F :=
    lt_of_le_of_ne (nonnegative F (p.fiber_mem_nonnegative v).1)
      (p.fan.gram_pair_ne_zero_of_pos_of_nonneg _ A F A_square F_square.ge F_ne).symm
  have test (y : p.LatticeCoordinates) (ys : 0 < B y y) (Ay : 0 < B A y) : 0 < B F y := by
    rw [symm.eq]
    exact (p.fan.gram_pair_pos_iff_of_pair_pos _ A y F A_square ys F_square.ge Ay).mp A_F
  rw [p.positiveOrientation_iff_pairing A x A_mem A_square nonnegative hs.le]
  refine ⟨test x hs, fun Fx => ?_⟩
  by_contra! h
  have xne : x ≠ 0 := by
    intro zero
    rw [zero, map_zero] at hs
    exact (lt_irrefl 0) hs
  have ne := p.fan.gram_pair_ne_zero_of_pos_of_nonneg _ A x A_square hs.le xne
  have neg := lt_of_le_of_ne h ne
  have new_square : 0 < B (-x) (-x) := by simpa only [map_neg, LinearMap.neg_apply, neg_neg] using hs
  have new_pair : 0 < B A (-x) := by simpa only [map_neg] using neg_pos.mpr neg
  have smaller := test (-x) new_square new_pair
  rw [map_neg] at smaller
  change 0 < B F x at Fx
  omega

end ClusterFactorization.PresentationShape
