/-
Copyright (c) 2026 The ClusterFactorization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ClusterFactorization contributors
-/

module

public import ClusterFactorization.Geometry.Toric.Algebraic.Lattice.Intersection

import ClusterFactorization.Geometry.Toric.Algebraic.Lattice.Frame
import ClusterFactorization.LinearAlgebra.IntegralLattice.Orthogonal.Lorentz
import ClusterFactorization.Geometry.Toric.Algebraic.Lattice.Plane.Basic
import ClusterFactorization.Geometry.Toric.Algebraic.Lattice.StarSubdivision.Path

/-! # The auxiliary intersection form on isotropic orthogonal complements -/

public section

namespace ClusterFactorization.Fan

open Matrix

/-- An auxiliary vector orthogonal to a nonzero isotropic class has nonpositive
square. If its square is zero, the two classes are integrally proportional. -/
theorem gram_isotropic_orthogonal (f : Fan) (r : ℕ) (z x : f.Coordinates r)
    (hne : z ≠ 0) (iso : (f.gram r).toBilin' z z = 0)
    (orthogonal : (f.gram r).toBilin' z x = 0) :
    (f.gram r).toBilin' x x ≤ 0 ∧
      ((f.gram r).toBilin' x x = 0 → ∃ a b : ℤ, a ≠ 0 ∧ a • x = b • z) := by
  let common := f.commonRefinement planeFan
  let left := common.leftPath.coordinates r
  let frame := common.frame.coordinates r
  let right := common.rightPath.coordinates r
  let C := ((right.symm.toLinearMap.comp frame.symm.toLinearMap).comp left.toLinearMap).comp
    (LinearMap.inl ℤ (f.Coordinates r) (Fin common.leftPath.edges.length → ℤ))
  have coordinates (v : f.Coordinates r) : right (C v) = frame.symm (left (v, 0)) := by
    change right (right.symm (frame.symm (left (v, 0)))) = _
    exact right.apply_symm_apply _
  have injective : Function.Injective C := by
    intro v w eq
    have lifted : frame.symm (left (v, 0)) = frame.symm (left (w, 0)) := by
      rw [← coordinates v, ← coordinates w, eq]
    exact congrArg Prod.fst (left.injective (frame.symm.injective lifted))
  let d (v : f.Coordinates r) := (C v).1 (.inl planeDegreeIndex)
  let m (v : f.Coordinates r) : Fin r → ℤ := fun i => -(C v).1 (.inr i)
  let n (v : f.Coordinates r) : Fin common.rightPath.edges.length → ℤ := (C v).2
  let e (v : f.Coordinates r) := Sum.elim (m v) (n v)
  have form (v w : f.Coordinates r) :
      (f.gram r).toBilin' v w = d v * d w - ∑ i, e v i * e w i := by
    have hl := common.leftPath.coordinates_pairing r (v, 0) (w, 0)
    have hr := common.rightPath.coordinates_pairing r (C v) (C w)
    change (common.right.gram r).toBilin' (right (C v)) (right (C w)) =
      (planeFan.gram r).toBilin' (C v).1 (C w).1 - ∑ i, n v i * n w i at hr
    have hf := common.frame.coordinates_pairing r (right (C v)) (right (C w))
    change (common.left.gram r).toBilin' (frame (right (C v))) (frame (right (C w))) = _ at hf
    rw [coordinates v, coordinates w, frame.apply_symm_apply, frame.apply_symm_apply] at hf
    have hp (y : f.Coordinates r) : planeClass r (d y) (m y) = (C y).1 :=
      planeClass_coordinates r (C y).1
    rw [← hp v, ← hp w, planeClass_pairing] at hr
    change (common.left.gram r).toBilin' (left (v, 0)) (left (w, 0)) = _ at hl
    rw [hf, ← coordinates v, ← coordinates w, hr] at hl
    simpa [e, Fintype.sum_sum_type, sub_sub] using hl.symm
  have determine {v w : f.Coordinates r} (degree : d v = d w) (coeffs : e v = e w) : v = w := by
    apply injective
    have hm : m v = m w := funext fun i => congrFun coeffs (.inl i)
    have hn : n v = n w := funext fun i => congrFun coeffs (.inr i)
    apply Prod.ext
    · calc
        _ = planeClass r (d v) (m v) := (planeClass_coordinates r (C v).1).symm
        _ = planeClass r (d w) (m w) := by rw [degree, hm]
        _ = _ := planeClass_coordinates r (C w).1
    · exact hn
  have isotropic : (∑ i, e z i ^ 2) = d z ^ 2 := by
    rw [form z z] at iso
    simpa [pow_two] using (sub_eq_zero.mp iso).symm
  have orth : (∑ i, e z i * e x i) = d z * d x := by
    rw [form z x] at orthogonal
    exact (sub_eq_zero.mp orthogonal).symm
  have dz : d z ≠ 0 := by
    intro zero
    rw [zero, zero_pow (by decide : 2 ≠ 0)] at isotropic
    apply hne (determine (by simpa [d] using zero) ?_)
    funext i
    have eq := (Finset.sum_sq_eq_zero_iff _ _).mp isotropic i (Finset.mem_univ i)
    cases i <;> simpa [e, m, n] using eq
  obtain ⟨le, prop⟩ := Lattice.isotropic_orthogonal (d z) (d x) (e z) (e x) dz isotropic orth
  rw [form x x]
  refine ⟨sub_nonpos.mpr (by simpa [pow_two] using le), fun eq => ⟨d z, d x, dz, ?_⟩⟩
  have hx : (∑ i, e x i ^ 2) = d x ^ 2 := by
    simpa [pow_two] using (sub_eq_zero.mp eq).symm
  apply determine
  · simp only [d, map_smul, Prod.smul_fst, Pi.smul_apply, smul_eq_mul]
    exact mul_comm _ _
  · funext i
    cases i with
    | inl i =>
      simpa only [e, Sum.elim_inl, m, map_smul, Prod.smul_fst, Pi.smul_apply,
        smul_eq_mul, ← mul_neg] using prop hx (.inl i)
    | inr i =>
      simpa only [e, Sum.elim_inr, n, map_smul, Prod.smul_snd, Pi.smul_apply,
        smul_eq_mul] using prop hx (.inr i)

end ClusterFactorization.Fan
