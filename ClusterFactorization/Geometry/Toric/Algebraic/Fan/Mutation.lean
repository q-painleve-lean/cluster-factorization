/-
Copyright (c) 2026 The ClusterFactorization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ClusterFactorization contributors
-/

module

public import ClusterFactorization.Geometry.Toric.Algebraic.Fan.Basic
import Mathlib.Algebra.Order.Group.Unbundled.Abs

/-!
# Piecewise-linear mutation of toric rays

The shear fixes its axis and commutes with insertion of the sum along
an edge whose determinant is preserved.
-/

public section

namespace ClusterFactorization

/-- The piecewise-linear shear with axis the ray `v`. -/
@[expose] def shearRay (v u : ℤ × ℤ) : ℤ × ℤ :=
  u + (rayDet u v)⁺ • v

/-- Transport the charges by the shear, sending the charge at the chosen label to its negative. -/
def mutateCharges {I : Type*} [DecidableEq I] (charges : I → ℤ × ℤ) (k : I) :
    I → ℤ × ℤ :=
  fun i => if i = k then -charges k else shearRay (charges k) (charges i)

theorem mutateCharges_apply {I : Type*} [DecidableEq I] (charges : I → ℤ × ℤ) (k i : I) :
    mutateCharges charges k i = if i = k then -charges k else shearRay (charges k) (charges i) := by
  rfl

theorem shearRay_opposite (v : ℤ × ℤ) : shearRay v (-v) = -v := by
  have h : rayDet (-v) v = 0 := by simp [rayDet, Matrix.det_fin_two_of, mul_comm]
  simp [shearRay, h]

/-- A shear preserves the determinant with its axis. -/
theorem det_through_shear (u v : ℤ × ℤ) :
    rayDet (shearRay v u) v = rayDet u v := by
  unfold shearRay
  generalize (rayDet u v)⁺ = a
  simp only [rayDet, Matrix.det_fin_two_of, Prod.fst_add, Prod.snd_add,
    Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

/-- A ray is recovered from its sheared image by subtracting its displacement. -/
theorem shearRay_injective (v : ℤ × ℤ) : Function.Injective (shearRay v) := by
  intro x y h
  have hd := congrArg (fun u => rayDet u v) h
  simp only [det_through_shear] at hd
  exact add_right_cancel (by simpa only [shearRay, hd] using h)

private theorem shear_det (u w v : ℤ × ℤ) :
    rayDet (shearRay v u) (shearRay v w) =
    rayDet u w + (rayDet w v)⁺ * rayDet u v - (rayDet u v)⁺ * rayDet w v := by
  unfold shearRay
  generalize (rayDet u v)⁺ = a
  generalize (rayDet w v)⁺ = b
  simp only [rayDet, Matrix.det_fin_two_of, Prod.fst_add, Prod.snd_add,
    Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

/-- When an edge and its sheared image have the same determinant, the fiber
coefficients add at the inserted ray. -/
theorem shear_fiber_coefficient_add (v u w : ℤ × ℤ)
    (h : rayDet (shearRay v u) (shearRay v w) = rayDet u w) :
    (rayDet (u + w) v)⁺ = (rayDet u v)⁺ + (rayDet w v)⁺ := by
  let a := rayDet u v
  let b := rayDet w v
  have eq : b⁺ * a = a⁺ * b := by
    have hd := shear_det u w v
    rw [h] at hd
    change rayDet u w = rayDet u w + b⁺ * a - a⁺ * b at hd
    omega
  rw [rayDet_add_left]
  change (a + b)⁺ = a⁺ + b⁺
  by_cases ha : 0 < a
  · by_cases hb : 0 < b
    · simp only [posPart_def, max_eq_left ha.le, max_eq_left hb.le,
        max_eq_left (add_nonneg ha.le hb.le)]
    · have hbn : b ≤ 0 := le_of_not_gt hb
      rw [posPart_def, max_eq_right hbn, posPart_def, max_eq_left ha.le, zero_mul] at eq
      have hz : b = 0 := (mul_eq_zero.mp eq.symm).resolve_left ha.ne'
      simp [hz]
  · by_cases hb : 0 < b
    · have han : a ≤ 0 := le_of_not_gt ha
      rw [posPart_def, max_eq_left hb.le, posPart_def, max_eq_right han, zero_mul] at eq
      have hz : a = 0 := (mul_eq_zero.mp eq).resolve_left hb.ne'
      simp [hz]
    · simp only [posPart_def, max_eq_right (le_of_not_gt ha), max_eq_right (le_of_not_gt hb),
        max_eq_right (add_nonpos (le_of_not_gt ha) (le_of_not_gt hb)), add_zero]

/-- On an edge whose determinant is preserved, the shear commutes with inserting
the sum of its rays. -/
theorem shearRay_add_of_det_eq (v u w : ℤ × ℤ)
    (h : rayDet (shearRay v u) (shearRay v w) = rayDet u w) :
    shearRay v (u + w) = shearRay v u + shearRay v w := by
  simp only [shearRay, shear_fiber_coefficient_add v u w h, add_smul]
  abel

private theorem det_neg_right (a b : ℤ × ℤ) : rayDet a (-b) = - rayDet a b := by
  simp [rayDet, Matrix.det_fin_two_of, sub_eq_add_neg, add_comm]

/-- The two shears of successive mutations in the same direction compose to a linear shear. -/
theorem shearRay_neg_shearRay (u v : ℤ × ℤ) :
    shearRay (-v) (shearRay v u) = u + rayDet u v • v := by
  change shearRay v u + (rayDet (shearRay v u) (-v))⁺ • (-v) = _
  rw [det_neg_right, det_through_shear, posPart_neg, smul_neg]
  unfold shearRay
  rw [← sub_eq_add_neg, add_sub_assoc, ← sub_smul, posPart_sub_negPart]

end ClusterFactorization
