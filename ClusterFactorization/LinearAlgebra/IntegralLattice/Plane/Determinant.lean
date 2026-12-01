/-
Copyright (c) 2026 The ClusterFactorization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ClusterFactorization contributors
-/

module

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

import Mathlib.Algebra.Module.Prod
import Mathlib.Tactic.Ring

/-! # The oriented determinant on the integer plane -/

public section

namespace ClusterFactorization

/-- The matrix determinant with the two rays as columns, in the fixed orientation. -/
abbrev rayDet (u v : ℤ × ℤ) : ℤ := (!![u.1, v.1; u.2, v.2]).det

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

end ClusterFactorization
