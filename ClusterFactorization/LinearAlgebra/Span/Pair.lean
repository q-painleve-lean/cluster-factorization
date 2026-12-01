/-
Copyright (c) 2026 The ClusterFactorization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ClusterFactorization contributors
-/

module

public import Mathlib.LinearAlgebra.Span.Basic
public import TauCeti.Algebra.Module.Primitive

/-! # Membership in spans of split pairs -/

public section

namespace Submodule

/-- In a split pair, subtracting the first direction leaves a multiple of the scaled second direction. -/
theorem mem_span_pair_smul_iff {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    {u v : M} {c : R} (pivot : M →ₗ[R] R)
    (hu : pivot u = 1) (hv : pivot v = 0) (x : M) :
    x ∈ span R ({u, c • v} : Set M) ↔
      ∃ k : R, x - pivot x • u = (k * c) • v := by
  rw [mem_span_pair]
  constructor
  · rintro ⟨a, k, rfl⟩
    refine ⟨k, ?_⟩
    simp only [map_add, map_smul, hu, hv, smul_eq_mul, mul_one, mul_zero,
      add_zero, smul_smul, add_sub_cancel_left]
  · rintro ⟨k, h⟩
    exact ⟨pivot x, k, by rw [smul_smul, ← h, add_comm, sub_add_cancel]⟩

/-- A multiple of the second primitive direction lies in the span exactly when its scalar is divisible
by the scaling factor. -/
theorem zsmul_mem_span_pair_smul_iff_dvd {M : Type*} [AddCommGroup M] {u v : M} {c : ℤ}
    (pivot : M →ₗ[ℤ] ℤ)
    (hu : pivot u = 1) (hv : pivot v = 0) (primitive : TauCeti.IsPrimitive v) (a : ℤ) :
    a • v ∈ span ℤ ({u, c • v} : Set M) ↔ c ∣ a := by
  rw [mem_span_pair_smul_iff pivot hu hv]
  simp only [map_smul, hv, smul_zero, zero_smul, sub_zero]
  constructor
  · rintro ⟨k, eq⟩
    exact ⟨k, (primitive.zsmul_left_injective eq).trans (mul_comm _ _)⟩
  · rintro ⟨k, rfl⟩
    exact ⟨k, congrArg (· • v) (mul_comm _ _)⟩

end Submodule
