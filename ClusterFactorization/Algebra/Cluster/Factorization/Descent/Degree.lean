/-
Copyright (c) 2026 The ClusterFactorization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ClusterFactorization contributors
-/

module

public import ClusterFactorization.Algebra.Cluster.Factorization.Descent.Multiplicity

import ClusterFactorization.LinearAlgebra.IntegralLattice.Orthogonal.Lorentz

/-! # Positivity of the degree of the transported plane line -/

public section

namespace ClusterFactorization.Descent

/-- The positive side of the isotropic total boundary determines the sign of the
degree of every nonnegative-square class. -/
theorem planeDegree_pos_of_weighted_pair_pos (c : CoordinateData)
    (plane : Fan.StarPath planeFan c.shape.fan) (e : c.shape.LatticeCoordinates)
    (sq : 0 ≤ (c.shape.fan.gram c.shape.labels.size).toBilin' e e)
    (pairing : 0 < (c.shape.fan.gram c.shape.labels.size).toBilin' c.shape.weightedBoundary e) :
    0 < planeDegree c.shape plane e := by
  let z := planePathCoefficients c.shape plane c.shape.weightedBoundary
  let x := planePathCoefficients c.shape plane e
  have hz : planePathClass c.shape plane z.1 z.2.1 z.2.2 = c.shape.weightedBoundary :=
    planePathClass_coefficients c.shape plane _
  have hx : planePathClass c.shape plane x.1 x.2.1 x.2.2 = e :=
    planePathClass_coefficients c.shape plane _
  have iso : (c.shape.fan.gram c.shape.labels.size).toBilin'
      c.shape.weightedBoundary c.shape.weightedBoundary = 0 := by
    rw [← c.identities.1, c.contracted.pairing, c.delta_square]
  have hp := planeDegree_weightedBoundary_pos c.shape plane
  rw [← hz, planeDegree_class] at hp
  rw [← hz, planePathClass_pairing] at iso
  rw [← hx, ← hz, planePathClass_pairing] at pairing
  rw [← hx, planePathClass_pairing] at sq
  rw [← hx, planeDegree_class]
  exact Lattice.time_pos_of_isotropic_pair_pos z.1 x.1 (Sum.elim z.2.1 z.2.2) (Sum.elim x.2.1 x.2.2)
    hp (by simpa only [pow_two] using (sub_eq_zero.mp iso).symm)
    (by simpa only [pow_two] using sub_nonneg.mp sq) pairing

/-- A positive-square class and an isotropic class that both meet the total
boundary positively have positive intersection. -/
theorem isotropic_pair_pos_of_weighted_pair_pos (c : CoordinateData)
    (plane : Fan.StarPath planeFan c.shape.fan) (f x : c.shape.LatticeCoordinates)
    (hf : (c.shape.fan.gram c.shape.labels.size).toBilin' f f = 0)
    (hx : 0 < (c.shape.fan.gram c.shape.labels.size).toBilin' x x)
    (wf : 0 < (c.shape.fan.gram c.shape.labels.size).toBilin' c.shape.weightedBoundary f)
    (wx : 0 < (c.shape.fan.gram c.shape.labels.size).toBilin' c.shape.weightedBoundary x) :
    0 < (c.shape.fan.gram c.shape.labels.size).toBilin' f x := by
  have df := planeDegree_pos_of_weighted_pair_pos c plane f (hf.symm ▸ le_rfl) wf
  have dx := planeDegree_pos_of_weighted_pair_pos c plane x hx.le wx
  obtain ⟨a, m, n, rfl⟩ := exists_planePathClass c.shape plane f
  obtain ⟨b, m', n', rfl⟩ := exists_planePathClass c.shape plane x
  rw [planeDegree_class] at df dx
  rw [planePathClass_pairing] at hf hx ⊢
  exact Lattice.pair_pos_of_time_pos a b (Sum.elim m n) (Sum.elim m' n') df dx
    (by simpa only [pow_two] using (sub_eq_zero.mp hf).symm)
    (by simpa only [pow_two] using sub_pos.mp hx)

end ClusterFactorization.Descent

namespace ClusterFactorization.Boundary.SynchronizedInput

open Descent

/-- The current goal class is the pullback of the line on the target plane. -/
@[expose] def goalClass (s : SynchronizedInput) (targetPlane : Fan.StarPath planeFan s.targetSide.target.shape.fan) :
    s.sourceSide.target.shape.LatticeCoordinates :=
  s.pullback (planePathClass s.targetSide.target.shape targetPlane 1 (fun _ => 0) (fun _ => 0))

/-- Moving the terminal presentation indices transports the goal class by the same pullback. -/
theorem WithPullback.goalClass_eq {input : ValidInput} {p q : PresentationShape}
    {L : q.LatticeCoordinates ≃ₗ[ℤ] p.LatticeCoordinates}
    (w : SynchronizedInput.WithPullback input p q L) (path : Fan.StarPath planeFan q.fan) :
    (w.source_shape ▸ w.synchronized.goalClass
        ((congrArg PresentationShape.fan w.target_shape).symm ▸ path) : p.LatticeCoordinates) =
      L (planePathClass q path 1 (fun _ => 0) (fun _ => 0)) := by
  obtain ⟨state, _, hs, ht, hL⟩ := w
  dsimp only at *
  subst p q L
  simp [SynchronizedInput.goalClass]

/-- Intersections with the goal class can be evaluated as degrees on the target. -/
theorem goalClass_pairing (s : SynchronizedInput)
    (targetPlane : Fan.StarPath planeFan s.targetSide.target.shape.fan)
    (x : s.sourceSide.target.shape.LatticeCoordinates) :
    (s.sourceSide.target.shape.fan.gram s.sourceSide.target.shape.labels.size).toBilin'
      (s.goalClass targetPlane) x =
      planeDegree s.targetSide.target.shape targetPlane (s.pullback.symm x) := by
  rw [goalClass, planeDegree_apply]
  conv_lhs =>
    arg 2
    rw [← s.pullback.apply_symm_apply x]
  exact s.preservesPairing _ _

theorem goalClass_square (s : SynchronizedInput)
    (targetPlane : Fan.StarPath planeFan s.targetSide.target.shape.fan) :
    (s.sourceSide.target.shape.fan.gram s.sourceSide.target.shape.labels.size).toBilin'
      (s.goalClass targetPlane) (s.goalClass targetPlane) = 1 := by
  simp only [goalClass, s.preservesPairing, planePathClass_pairing, Fintype.sum_sum_type, Sum.elim_inl,
    Sum.elim_inr, zero_mul, one_mul, Finset.sum_const_zero, add_zero, sub_zero]

theorem goalClass_canonical (s : SynchronizedInput)
    (targetPlane : Fan.StarPath planeFan s.targetSide.target.shape.fan) :
    (s.sourceSide.target.shape.fan.gram s.sourceSide.target.shape.labels.size).toBilin'
      s.sourceSide.target.shape.canonicalClass (s.goalClass targetPlane) = -3 := by
  rw [goalClass, ← s.preserves_canonical, s.preservesPairing,
    canonicalClass_planePath _ targetPlane, planePathClass_pairing]
  simp

theorem goalClass_boundary (s : SynchronizedInput)
    (targetPlane : Fan.StarPath planeFan s.targetSide.target.shape.fan)
    (u : Fin s.sourceSide.target.shape.fan.rays.size) :
    let B := (s.sourceSide.target.shape.fan.gram s.sourceSide.target.shape.labels.size).toBilin'
    let D := s.sourceSide.target.shape.boundaryClass u
    B (s.goalClass targetPlane) D = 0 ∨ B (s.goalClass targetPlane) D = 1 := by
  let u' := s.rayEquiv.symm u
  have he := s.pullback_boundaryClass u'
  rw [s.rayEquiv.apply_symm_apply] at he
  dsimp only
  rw [goalClass, ← he, s.preservesPairing]
  simpa only [planeDegree_apply] using
    planeDegree_boundary_zero_or_one s.targetSide.target.shape targetPlane u'

/-- Every current toric ray meets the goal class nonnegatively. -/
theorem goalClass_toric_nonnegative (s : SynchronizedInput)
    (targetPlane : Fan.StarPath planeFan s.targetSide.target.shape.fan)
    (u : Fin s.sourceSide.target.shape.fan.rays.size) :
    let p := s.sourceSide.target.shape
    0 ≤ (p.fan.gram p.labels.size).toBilin' (s.goalClass targetPlane) (p.fan.toricBoundary p.labels.size u) := by
  dsimp only
  rw [PresentationShape.toricBoundary_eq_boundary_add_exceptional, map_add, map_sum]
  apply add_nonneg
  · rcases s.goalClass_boundary targetPlane u with h | h
    · rw [h]
    · rw [h]
      decide
  · apply Finset.sum_nonneg
    intro i _
    rw [s.goalClass_pairing]
    exact s.label_multiplicity_nonnegative targetPlane i

theorem goalClass_planeDegree_pos (s : SynchronizedInput)
    (sourcePlane : Fan.StarPath planeFan s.sourceSide.target.shape.fan)
    (targetPlane : Fan.StarPath planeFan s.targetSide.target.shape.fan) :
    0 < planeDegree s.sourceSide.target.shape sourcePlane (s.goalClass targetPlane) := by
  apply planeDegree_pos_of_weighted_pair_pos s.sourceSide.target sourcePlane
  · rw [s.goalClass_square]
    decide
  · rw [goalClass, ← s.preserves_weightedBoundary, s.preservesPairing]
    have hs := Matrix.isSymm_toBilin'_iff_isSymm.mpr
      (s.targetSide.target.shape.fan.gram_isSymm s.targetSide.target.shape.labels.size)
    rw [hs.eq]
    simpa only [planeDegree_apply] using planeDegree_weightedBoundary_pos _ targetPlane

/-- At degree one the transported class is the source line, and all its corner
and label coefficients vanish by the square identity. -/
theorem goalClass_eq_line_of_degree_one (s : SynchronizedInput)
    (sourcePlane : Fan.StarPath planeFan s.sourceSide.target.shape.fan)
    (targetPlane : Fan.StarPath planeFan s.targetSide.target.shape.fan)
    (h : planeDegree s.sourceSide.target.shape sourcePlane (s.goalClass targetPlane) = 1) :
    s.goalClass targetPlane =
      planePathClass s.sourceSide.target.shape sourcePlane 1 (fun _ => 0) (fun _ => 0) := by
  let p := s.sourceSide.target.shape
  let a := planePathCoefficients p sourcePlane (s.goalClass targetPlane)
  have hr : planePathClass p sourcePlane a.1 a.2.1 a.2.2 = s.goalClass targetPlane :=
    planePathClass_coefficients p sourcePlane _
  have hd : a.1 = 1 := (planeDegree_eq_coefficient p sourcePlane _).symm.trans h
  have hs := s.goalClass_square targetPlane
  rw [← hr, planePathClass_pairing, hd, one_mul, sub_eq_self] at hs
  let m := Sum.elim a.2.1 a.2.2
  have hzero : (∑ i, m i ^ 2) = 0 := by simpa only [m, pow_two] using hs
  have he (i) : m i = 0 := (Finset.sum_sq_eq_zero_iff _ _).mp hzero i (Finset.mem_univ i)
  rw [← hr, hd]
  exact congrArg₂ (planePathClass p sourcePlane 1)
    (funext fun i => he (.inl i)) (funext fun i => he (.inr i))

end ClusterFactorization.Boundary.SynchronizedInput
