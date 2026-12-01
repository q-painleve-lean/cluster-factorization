/-
Copyright (c) 2026 The ClusterFactorization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ClusterFactorization contributors
-/

module

public import TauCeti.Algebra.Module.Primitive
public import Mathlib.Algebra.GCDMonoid.Finset

import Mathlib.Algebra.Module.Torsion.Free

/-! # Divisibility and saturation of primitive integer vectors -/

public section

namespace TauCeti

/-- In a torsion-free integer module the span of a primitive vector is saturated. -/
theorem IsPrimitive.exists_eq_zsmul_of_smul_eq_smul {M : Type*} [AddCommGroup M]
    [Module.IsTorsionFree ℤ M] {p x : M} (primitive : IsPrimitive p)
    {a b : ℤ} (ha : a ≠ 0) (h : a • x = b • p) : ∃ t : ℤ, x = t • p := by
  obtain ⟨f, hf⟩ := isPrimitive_def.mp primitive
  have scale : a * f x = b := by
    simpa only [map_smul, smul_eq_mul, hf, mul_one] using congrArg f h
  have multiply : b • p = a • (f x • p) :=
    (congrArg (fun c : ℤ => c • p) scale.symm).trans (mul_smul a (f x) p)
  exact ⟨f x, smul_right_injective M ha (h.trans multiply)⟩

/-- If a two-coordinate primitive vector has its second component divisible
by a natural number other than one, its first component is not divisible by it. -/
theorem IsPrimitive.not_dvd_fst_of_dvd_snd {v : ℤ × ℤ} (primitive : TauCeti.IsPrimitive v)
    {d : ℕ} (nonunit : d ≠ 1) (second : (d : ℤ) ∣ v.2) : ¬ (d : ℤ) ∣ v.1 := by
  rintro ⟨a, ha⟩
  obtain ⟨b, hb⟩ := second
  refine nonunit (primitive.eq_one_of_eq_nsmul (w := (a, b)) ?_)
  ext <;> simp [ha, hb]

/-- A linear image with coordinate gcd one has a preimage with coordinate gcd one. -/
theorem _root_.LinearMap.gcd_natAbs_eq_one_of_map {I J : Type*} [Fintype I] [Fintype J]
    (A : (I → ℤ) →ₗ[ℤ] (J → ℤ))
    (x : I → ℤ) (h : Finset.univ.gcd (fun i => (A x i).natAbs) = 1) :
    Finset.univ.gcd (fun i => (x i).natAbs) = 1 := by
  let d := Finset.univ.gcd (fun i => (x i).natAbs)
  have hd (i : I) : (d : ℤ) ∣ x i :=
    Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr (Finset.gcd_dvd (Finset.mem_univ i)))
  choose y hy using hd
  have hx : x = (d : ℤ) • y := funext hy
  change d = 1
  apply Nat.dvd_one.mp
  rw [← h]
  apply Finset.dvd_gcd
  intro i _
  apply Int.natCast_dvd_natCast.mp
  apply Int.dvd_natAbs.mpr
  refine ⟨A y i, ?_⟩
  rw [hx, map_smul]
  rfl

/-- Bézout's identity makes a pair of integers with gcd one primitive. -/
theorem isPrimitive_pair_of_gcd_eq_one {v : ℤ × ℤ} (coprime : v.1.gcd v.2 = 1) :
    IsPrimitive v := by
  have bezout : (1 : ℤ) = v.1 * v.1.gcdA v.2 + v.2 * v.1.gcdB v.2 := by
    simpa [coprime] using Int.gcd_eq_gcd_ab v.1 v.2
  refine isPrimitive_def.mpr ⟨v.1.gcdA v.2 • LinearMap.fst ℤ ℤ ℤ +
    v.1.gcdB v.2 • LinearMap.snd ℤ ℤ ℤ, ?_⟩
  simpa only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.fst_apply,
    LinearMap.snd_apply, smul_eq_mul, mul_comm] using bezout.symm

/-- The coefficients of a primitive vector expressed as two natural multiples are coprime. -/
theorem IsPrimitive.coprime_of_eq_nsmul_add_nsmul {M : Type*} [AddCommGroup M]
    {u v w : M} (primitive : IsPrimitive w) {a b : ℕ} (h : a • u + b • v = w) :
    a.Coprime b := by
  obtain ⟨c, hc⟩ := Nat.gcd_dvd_left a b
  obtain ⟨d, hd⟩ := Nat.gcd_dvd_right a b
  apply primitive.eq_one_of_eq_nsmul (w := c • u + d • v)
  rw [smul_add, smul_smul, smul_smul, ← hc, ← hd, h]

end TauCeti
