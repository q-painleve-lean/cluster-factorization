/-
Copyright (c) 2026 The ClusterFactorization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ClusterFactorization contributors
-/

module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Field.ZMod

/-! # Three-coordinate identities modulo three -/

public section

namespace ZMod

/-- Three squares summing to zero modulo three have either all zero
coordinates or all nonzero coordinates. -/
theorem forall_ne_zero_of_sum_sq_eq_zero_modThree (w : Fin 3 → ZMod 3) :
    (∑ i, w i ^ 2) = 0 → (∃ i, w i ≠ 0) → ∀ i, w i ≠ 0 := by
  revert w
  decide

/-- Three nonzero residues summing to zero modulo three are equal. -/
theorem eq_of_sum_eq_zero_of_forall_ne_zero_modThree (w : Fin 3 → ZMod 3) :
    (∑ i, w i) = 0 → (∀ i, w i ≠ 0) → ∀ i j, w i = w j := by
  revert w
  decide

/-- The coefficient joining two rows with the same weighted sum is divisible by
three under the stated nonvanishing, square-sum, and pivot conditions. -/
theorem three_dvd_scalar_of_weighted_rows (a a' c w u : Fin 3 → ℤ) (t : ℤ) (pivot : Fin 3)
    (before : ∀ i, ¬ (3 : ℤ) ∣ a i) (after : ∀ i, ¬ (3 : ℤ) ∣ a' i) (atPivot : c pivot = 0)
    (slope : ∀ i, a' i = a i + t * c i)
    (bezout : ∑ i, c i * u i = 1)
    (sumA : ∑ i, a i * w i = 0) (sumC : ∑ i, c i * w i = 0)
    (sumSquares : (3 : ℤ) ∣ ∑ i, w i ^ 2) (nonzero : ∃ i, ¬ (3 : ℤ) ∣ w i) : (3 : ℤ) ∣ t := by
  have castSquares : ∑ i, (w i : ZMod 3) ^ 2 = 0 := by
    have h := (ZMod.intCast_zmod_eq_zero_iff_dvd (∑ i, w i ^ 2) 3).mpr sumSquares
    change Int.castRingHom (ZMod 3) (∑ i, w i ^ 2) = 0 at h
    simpa only [map_sum, map_pow, Int.coe_castRingHom] using h
  have castNonzero : ∃ i, (w i : ZMod 3) ≠ 0 := by
    obtain ⟨i, hi⟩ := nonzero
    exact ⟨i, fun zero => hi ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp zero)⟩
  let _ : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hw := forall_ne_zero_of_sum_sq_eq_zero_modThree _ castSquares castNonzero
  have sumA' : ∑ i, a' i * w i = 0 := by
    simp_rw [slope, add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum, sumA, sumC, mul_zero,
      add_zero]
  let v (i : Fin 3) := (a i : ZMod 3) * (w i : ZMod 3)
  let v' (i : Fin 3) := (a' i : ZMod 3) * (w i : ZMod 3)
  have sv : ∑ i, v i = 0 := by
    simpa only [v, map_sum, map_mul, map_zero, Int.coe_castRingHom] using
      congrArg (Int.castRingHom (ZMod 3)) sumA
  have sv' : ∑ i, v' i = 0 := by
    simpa only [v', map_sum, map_mul, map_zero, Int.coe_castRingHom] using
      congrArg (Int.castRingHom (ZMod 3)) sumA'
  have hv (i : Fin 3) : v i ≠ 0 := mul_ne_zero
    (fun z => before i ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp z)) (hw i)
  have hv' (i : Fin 3) : v' i ≠ 0 := mul_ne_zero
    (fun z => after i ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp z)) (hw i)
  have matching : v' pivot = v pivot := by simp [v', v, slope, atPivot]
  have all (i : Fin 3) : v' i = v i :=
    (eq_of_sum_eq_zero_of_forall_ne_zero_modThree _ sv' hv' i pivot).trans
      (matching.trans (eq_of_sum_eq_zero_of_forall_ne_zero_modThree _ sv hv pivot i))
  have castBezout : ∑ i, (c i : ZMod 3) * (u i : ZMod 3) = 1 := by
    simpa only [map_sum, map_mul, map_one, Int.coe_castRingHom] using
      congrArg (Int.castRingHom (ZMod 3)) bezout
  obtain ⟨j, hj⟩ : ∃ i, (c i : ZMod 3) ≠ 0 := by
    by_contra! allZero
    simp [allZero] at castBezout
  have matchingA : (a' j : ZMod 3) = (a j : ZMod 3) :=
    mul_right_cancel₀ (hw j) (all j)
  have castSlope : (a' j : ZMod 3) = (a j : ZMod 3) + (t : ZMod 3) * (c j : ZMod 3) := by
    simpa only [map_add, map_mul, Int.coe_castRingHom] using
      congrArg (Int.castRingHom (ZMod 3)) (slope j)
  have zero : (t : ZMod 3) * (c j : ZMod 3) = 0 := by
    rw [matchingA] at castSlope
    exact add_left_cancel (castSlope.symm.trans (add_zero _).symm)
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp ((mul_eq_zero.mp zero).resolve_right hj)

end ZMod
