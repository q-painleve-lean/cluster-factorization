/-
Copyright (c) 2026 The ClusterFactorization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ClusterFactorization contributors
-/

module

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Prod

import Mathlib.Algebra.Module.Prod
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! # The oriented determinant on the integer plane -/

public section

namespace ClusterFactorization

/-- The matrix determinant with the two rays as columns, in the fixed orientation. -/
abbrev rayDet (u v : ℤ × ℤ) : ℤ := (!![u.1, v.1; u.2, v.2]).det

/-- Apply an integer matrix to a ray expressed as a pair. -/
def _root_.Matrix.frameRay (A : Matrix (Fin 2) (Fin 2) ℤ) (v : ℤ × ℤ) : ℤ × ℤ :=
  let w := A.mulVec ![v.1, v.2]
  (w 0, w 1)

theorem _root_.Matrix.frameRay_apply (A : Matrix (Fin 2) (Fin 2) ℤ) (v : ℤ × ℤ) :
    Matrix.frameRay A v = (A.mulVec ![v.1, v.2] 0, A.mulVec ![v.1, v.2] 1) := by rfl

theorem _root_.Matrix.frameRay_det (A : Matrix (Fin 2) (Fin 2) ℤ) (v w : ℤ × ℤ) :
    rayDet (Matrix.frameRay A v) (Matrix.frameRay A w) = A.det * rayDet v w := by
  have h : !![(Matrix.frameRay A v).1, (Matrix.frameRay A w).1; (Matrix.frameRay A v).2, (Matrix.frameRay A w).2] =
      A * !![v.1, w.1; v.2, w.2] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.frameRay_apply, Matrix.mulVec_apply_eq_sum, Matrix.mul_apply, Fin.sum_univ_two]
  rw [rayDet, h, Matrix.det_mul]

/-- Exchanging the two ray columns reverses the determinant. -/
theorem rayDet_flip (a b : ℤ × ℤ) : rayDet a b = -rayDet b a := by
  simp only [rayDet, Matrix.det_fin_two_of]
  ring

/-- The ray determinant is additive in its first ray. -/
theorem rayDet_add_left (u v w : ℤ × ℤ) :
    rayDet (u + v) w = rayDet u w + rayDet v w := by
  simp only [rayDet, Matrix.det_fin_two_of, Prod.fst_add, Prod.snd_add]
  ring

/-- The ray determinant is additive in its second ray. -/
theorem rayDet_add_right (u v w : ℤ × ℤ) :
    rayDet u (v + w) = rayDet u v + rayDet u w := by
  simp only [rayDet, Matrix.det_fin_two_of, Prod.fst_add, Prod.snd_add]
  ring

theorem rayDet_smul_left (a : ℤ) (u v : ℤ × ℤ) : rayDet (a • u) v = a * rayDet u v := by
  simp only [rayDet, Matrix.det_fin_two_of, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

theorem rayDet_smul_right (a : ℤ) (u v : ℤ × ℤ) : rayDet u (a • v) = a * rayDet u v := by
  have h := rayDet_smul_left a v u
  rw [rayDet_flip (a • v) u, rayDet_flip v u, mul_neg] at h
  exact neg_injective h

theorem rayDet_self (u : ℤ × ℤ) : rayDet u u = 0 := by
  simp [rayDet, Matrix.det_fin_two_of]

/-- Negating the second vector negates the oriented determinant. -/
@[simp] theorem rayDet_neg_right (a b : ℤ × ℤ) : rayDet a (-b) = -rayDet a b := by
  rw [← neg_one_zsmul b, rayDet_smul_right, neg_one_mul]

/-- Adjacent determinant-one pairs give the wall relation for their shared ray. -/
theorem rayNeighbors_eq_smul (x y z : ℤ × ℤ)
    (hxy : rayDet x y = 1) (hyz : rayDet y z = 1) :
    x + z = rayDet x z • y := by
  simp only [rayDet, Matrix.det_fin_two_of] at hxy hyz ⊢
  apply Prod.ext
  · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
    linear_combination -z.1 * hxy - x.1 * hyz
  · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
    linear_combination -z.2 * hxy - x.2 * hyz

namespace Fan

/-- Read the integer coordinates of a vector in a determinant-one pair of rays. -/
theorem determinant_coordinates (u v w : ℤ × ℤ) (h : rayDet u v = 1) :
    rayDet w v • u + rayDet u w • v = w := by
  simp only [rayDet, Matrix.det_fin_two_of] at h ⊢
  apply Prod.ext
  · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
    linear_combination w.1 * h
  · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
    linear_combination w.2 * h

/-- Compute a ray determinant from the coordinates in an oriented integer basis. -/
theorem rayDet_basis_coordinates (u v x y : ℤ × ℤ) (basis : rayDet u v = 1) :
    rayDet x y = rayDet x v * rayDet u y - rayDet u x * rayDet y v := by
  calc
    _ = rayDet (rayDet x v • u + rayDet u x • v) y :=
      congrArg (fun z => rayDet z y) (determinant_coordinates _ _ _ basis).symm
    _ = _ := by
      rw [rayDet_add_left, rayDet_smul_left, rayDet_smul_left, rayDet_flip v y]
      ring

/-- Pair with the first ray in the standard alternating form. -/
def rayDetLinear (u : ℤ × ℤ) : (ℤ × ℤ) →ₗ[ℤ] ℤ :=
  u.1 • LinearMap.snd ℤ ℤ ℤ - u.2 • LinearMap.fst ℤ ℤ ℤ

@[simp] theorem rayDetLinear_apply (u v : ℤ × ℤ) : rayDetLinear u v = rayDet u v := by
  simp [rayDetLinear, rayDet, Matrix.det_fin_two_of, mul_comm]

/-- Read coordinates in an oriented pair of determinant-one rays. -/
def rayBasisCoordinates (u v : ℤ × ℤ) (det : rayDet u v = 1) : (ℤ × ℤ) ≃ₗ[ℤ] ℤ × ℤ where
  toLinearMap := (-rayDetLinear v).prod (rayDetLinear u)
  invFun x := x.1 • u + x.2 • v
  left_inv x := by
    change (-rayDetLinear v x) • u + rayDetLinear u x • v = x
    rw [rayDetLinear_apply, rayDetLinear_apply, ← rayDet_flip x v]
    exact determinant_coordinates u v x det
  right_inv x := by
    apply Prod.ext
    · change -rayDetLinear v (x.1 • u + x.2 • v) = x.1
      rw [rayDetLinear_apply, ← rayDet_flip (x.1 • u + x.2 • v) v]
      simp only [rayDet_add_left, rayDet_smul_left, det, rayDet_self, mul_one, mul_zero, add_zero]
    · change rayDetLinear u (x.1 • u + x.2 • v) = x.2
      simp only [rayDetLinear_apply, rayDet_add_right, rayDet_smul_right, det, rayDet_self,
        mul_one, mul_zero, zero_add]

theorem rayBasisCoordinates_apply (u v : ℤ × ℤ) (det : rayDet u v = 1) (x : ℤ × ℤ) :
    rayBasisCoordinates u v det x = (rayDet x v, rayDet u x) := by
  change (-rayDetLinear v x, rayDetLinear u x) = _
  rw [rayDetLinear_apply, rayDetLinear_apply, rayDet_flip x v]

theorem rayBasisCoordinates_symm_apply (u v : ℤ × ℤ) (det : rayDet u v = 1) (x : ℤ × ℤ) :
    (rayBasisCoordinates u v det).symm x = x.1 • u + x.2 • v := by
  unfold rayBasisCoordinates
  rfl

theorem rayBasisCoordinates_preserves_det (u v : ℤ × ℤ) (det : rayDet u v = 1) (x y : ℤ × ℤ) :
    rayDet (rayBasisCoordinates u v det x) (rayBasisCoordinates u v det y) = rayDet x y := by
  rw [rayBasisCoordinates_apply, rayBasisCoordinates_apply, rayDet_basis_coordinates u v x y det]
  simp [rayDet, Matrix.det_fin_two_of, mul_comm]

end Fan

end ClusterFactorization
