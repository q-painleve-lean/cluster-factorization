/-
Copyright (c) 2026 The ClusterFactorization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ClusterFactorization contributors
-/

module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Field.ZMod

/-! # Parity of residue rows -/

public section

namespace ZMod

/-- A nonzero residue remains nonzero after adding a multiple of another
nonzero residue only if the multiplier is zero modulo two. -/
theorem eq_zero_of_add_mul_ne_zero_modTwo (a c t : ZMod 2) :
    a ≠ 0 → c ≠ 0 → a + t * c ≠ 0 → t = 0 := by
  revert a c t
  decide

/-- The coefficient of a primitive direction joining two odd rows is even. -/
theorem two_dvd_scalar_of_odd_rows {I : Type*} [Fintype I] (a a' c : I → ℤ) (t : ℤ)
    (before : ∀ i, ¬ (2 : ℤ) ∣ a i) (after : ∀ i, ¬ (2 : ℤ) ∣ a' i)
    (slope : ∀ i, a' i = a i + t * c i)
    (u : I → ℤ) (bezout : ∑ i, c i * u i = 1) : (2 : ℤ) ∣ t := by
  have castBezout : ∑ i, (c i : ZMod 2) * (u i : ZMod 2) = 1 := by
    simpa only [map_sum, map_mul, map_one, Int.coe_castRingHom] using
      congrArg (Int.castRingHom (ZMod 2)) bezout
  obtain ⟨j, hj⟩ : ∃ i, (c i : ZMod 2) ≠ 0 := by
    by_contra! all
    simp [all] at castBezout
  have castSlope : (a' j : ZMod 2) = (a j : ZMod 2) + (t : ZMod 2) * (c j : ZMod 2) := by
    simpa only [map_add, map_mul, Int.coe_castRingHom] using
      congrArg (Int.castRingHom (ZMod 2)) (slope j)
  have ha : (a j : ZMod 2) ≠ 0 := fun z => before j ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp z)
  have ha' : (a' j : ZMod 2) ≠ 0 := fun z => after j ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp z)
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (eq_zero_of_add_mul_ne_zero_modTwo _ _ _ ha hj (castSlope ▸ ha'))

end ZMod
