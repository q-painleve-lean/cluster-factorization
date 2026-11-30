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

private theorem exists_lorentzCoordinates (f : Fan) (r : ℕ) :
    ∃ n : ℕ, ∃ d : f.Coordinates r →ₗ[ℤ] ℤ,
      ∃ e : f.Coordinates r →ₗ[ℤ] (Fin r ⊕ Fin n → ℤ),
        (∀ v w, d v = d w → e v = e w → v = w) ∧
        ∀ v w, (f.gram r).toBilin' v w = d v * d w - ∑ i, e v i * e w i := by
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
  let base := (LinearMap.fst ℤ _ _).comp C
  let corner := (LinearMap.snd ℤ _ _).comp C
  let D := (LinearMap.proj (.inl planeDegreeIndex)).comp base
  let E : f.Coordinates r →ₗ[ℤ] (Fin r ⊕ Fin common.rightPath.edges.length → ℤ) :=
    LinearMap.pi (Sum.elim (fun i => -((LinearMap.proj (.inr i)).comp base))
      (fun i => (LinearMap.proj i).comp corner))
  have E_apply (v : f.Coordinates r) : E v = e v := by
    funext i
    cases i <;> rfl
  refine ⟨_, D, E, fun v w hd he => determine hd ?_, fun v w => ?_⟩
  · rw [E_apply, E_apply] at he
    exact he
  · rw [E_apply, E_apply]
    exact form v w

/-- An auxiliary vector orthogonal to a nonzero isotropic class has nonpositive
square. If its square is zero, the two classes are integrally proportional. -/
theorem gram_isotropic_orthogonal (f : Fan) (r : ℕ) (z x : f.Coordinates r)
    (hne : z ≠ 0) (iso : (f.gram r).toBilin' z z = 0)
    (orthogonal : (f.gram r).toBilin' z x = 0) :
    (f.gram r).toBilin' x x ≤ 0 ∧
      ((f.gram r).toBilin' x x = 0 → ∃ a b : ℤ, a ≠ 0 ∧ a • x = b • z) := by
  obtain ⟨_, d, e, determine, form⟩ := f.exists_lorentzCoordinates r
  have isotropic : (∑ i, e z i ^ 2) = d z ^ 2 := by
    rw [form z z] at iso
    simpa [pow_two] using (sub_eq_zero.mp iso).symm
  have orth : (∑ i, e z i * e x i) = d z * d x := by
    rw [form z x] at orthogonal
    exact (sub_eq_zero.mp orthogonal).symm
  have dz : d z ≠ 0 := by
    intro zero
    rw [zero, zero_pow (by decide : 2 ≠ 0)] at isotropic
    apply hne (determine z 0 (by simpa only [map_zero] using zero) ?_)
    funext i
    have eq := (Finset.sum_sq_eq_zero_iff _ _).mp isotropic i (Finset.mem_univ i)
    simpa only [map_zero, Pi.zero_apply] using eq
  obtain ⟨le, prop⟩ := Lattice.isotropic_orthogonal (d z) (d x) (e z) (e x) dz isotropic orth
  rw [form x x]
  refine ⟨sub_nonpos.mpr (by simpa [pow_two] using le), fun eq => ⟨d z, d x, dz, ?_⟩⟩
  have hx : (∑ i, e x i ^ 2) = d x ^ 2 := by
    simpa [pow_two] using (sub_eq_zero.mp eq).symm
  apply determine
  · simp only [map_smul, smul_eq_mul]
    exact mul_comm _ _
  · funext i
    simpa only [map_smul, Pi.smul_apply, smul_eq_mul] using prop hx i

/-- A positive-square vector is never orthogonal to a nonzero vector of nonnegative square. -/
theorem gram_pair_ne_zero_of_pos_of_nonneg (f : Fan) (r : ℕ) (h x : f.Coordinates r)
    (h_square : 0 < (f.gram r).toBilin' h h) (x_square : 0 ≤ (f.gram r).toBilin' x x)
    (hne : x ≠ 0) : (f.gram r).toBilin' h x ≠ 0 := by
  obtain ⟨_, d, e, determine, form⟩ := f.exists_lorentzCoordinates r
  have hs : ∑ i, e h i ^ 2 < d h ^ 2 := by
    rw [form h h] at h_square
    simpa only [pow_two] using sub_pos.mp h_square
  have xs : ∑ i, e x i ^ 2 ≤ d x ^ 2 := by
    rw [form x x] at x_square
    simpa only [pow_two] using sub_nonneg.mp x_square
  have dh : d h ≠ 0 := by
    intro zero
    rw [zero, zero_pow (by decide : 2 ≠ 0)] at hs
    exact (not_lt_of_ge (Finset.sum_nonneg fun i _ => sq_nonneg (e h i))) hs
  have dx : d x ≠ 0 := by
    intro zero
    rw [zero, zero_pow (by decide : 2 ≠ 0)] at xs
    have eq : ∑ i, e x i ^ 2 = 0 := le_antisymm xs (Finset.sum_nonneg fun i _ => sq_nonneg (e x i))
    apply hne (determine x 0 (by simpa only [map_zero] using zero) ?_)
    funext i
    simpa only [map_zero, Pi.zero_apply] using (Finset.sum_sq_eq_zero_iff _ _).mp eq i (Finset.mem_univ i)
  have symm := Matrix.isSymm_toBilin'_iff_isSymm.mpr (f.gram_isSymm r)
  rcases lt_or_gt_of_ne (mul_ne_zero dx dh) with neg | pos
  · have opposite : 0 < (f.gram r).toBilin' (-x) h := by
      rw [form, map_neg, map_neg]
      apply Lattice.lorentzPair_pos_of_time_mul_pos
      · rw [neg_mul]; exact neg_pos.mpr neg
      · simpa only [Pi.neg_apply, neg_sq] using xs
      · exact hs
    rw [map_neg, LinearMap.neg_apply, symm.eq] at opposite
    exact (neg_pos.mp opposite).ne
  · rw [symm.eq, form]
    exact (Lattice.lorentzPair_pos_of_time_mul_pos _ _ _ _ pos xs hs).ne'

/-- Positive-square vectors of positive mutual intersection determine the same
orientation on every vector of nonnegative square. -/
theorem gram_pair_pos_iff_of_pair_pos (f : Fan) (r : ℕ) (h A x : f.Coordinates r)
    (h_square : 0 < (f.gram r).toBilin' h h) (A_square : 0 < (f.gram r).toBilin' A A)
    (x_square : 0 ≤ (f.gram r).toBilin' x x) (orientation : 0 < (f.gram r).toBilin' h A) :
    0 < (f.gram r).toBilin' h x ↔ 0 < (f.gram r).toBilin' A x := by
  obtain ⟨_, d, e, _, form⟩ := f.exists_lorentzCoordinates r
  have symm := Matrix.isSymm_toBilin'_iff_isSymm.mpr (f.gram_isSymm r)
  rw [form h h] at h_square
  rw [form A A] at A_square
  rw [form x x] at x_square
  rw [form h A] at orientation
  have hs : ∑ i, e h i ^ 2 < d h ^ 2 := by simpa only [pow_two] using sub_pos.mp h_square
  have As : ∑ i, e A i ^ 2 < d A ^ 2 := by simpa only [pow_two] using sub_pos.mp A_square
  have xs : ∑ i, e x i ^ 2 ≤ d x ^ 2 := by simpa only [pow_two] using sub_nonneg.mp x_square
  have aligned := Lattice.time_mul_pos_of_lorentzPair_pos _ _ _ _ hs.le As.le orientation
  have transfer {a b c : ℤ} (ab : 0 < a * b) (ca : 0 < c * a) : 0 < c * b := by
    have positive := mul_pos ab ca
    rw [show (a * b) * (c * a) = a ^ 2 * (c * b) by ring] at positive
    exact pos_of_mul_pos_right positive (sq_nonneg a)
  rw [symm.eq h x, symm.eq A x, form x h, form x A]
  constructor
  · intro hx
    have current := Lattice.time_mul_pos_of_lorentzPair_pos _ _ _ _ xs hs.le hx
    exact Lattice.lorentzPair_pos_of_time_mul_pos _ _ _ _ (transfer aligned current) xs As
  · intro Ax
    have current := Lattice.time_mul_pos_of_lorentzPair_pos _ _ _ _ xs As.le Ax
    have reverse : 0 < d A * d h := by rwa [mul_comm]
    exact Lattice.lorentzPair_pos_of_time_mul_pos _ _ _ _ (transfer reverse current) xs hs

end ClusterFactorization.Fan
