/-
Copyright (c) 2026 The ClusterFactorization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ClusterFactorization contributors
-/

module

public import ClusterFactorization.Algebra.Module.Primitive
public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.LinearAlgebra.Span.Basic

/-! # Torsion after quotienting by two split directions -/

public section

namespace Submodule

section

variable {M : Type*} [AddCommGroup M]
variable {u v : M} {n : ℕ}

private theorem mem_span_pair_smul_iff (pivot : M →ₗ[ℤ] ℤ)
    (hu : pivot u = 1) (hv : pivot v = 0) (x : M) :
    x ∈ span ℤ ({u, (n : ℤ) • v} : Set M) ↔
      ∃ k : ℤ, x - pivot x • u = (k * (n : ℤ)) • v := by
  rw [mem_span_pair]
  constructor
  · rintro ⟨a, k, rfl⟩
    refine ⟨k, ?_⟩
    simp only [map_add, map_smul, hu, hv, smul_eq_mul, mul_one, mul_zero,
      add_zero, smul_smul, add_sub_cancel_left]
  · rintro ⟨k, h⟩
    exact ⟨pivot x, k, by rw [smul_smul, ← h, add_comm, sub_add_cancel]⟩

private theorem zsmul_mem_span_pair_smul_iff_dvd (pivot : M →ₗ[ℤ] ℤ)
    (hu : pivot u = 1) (hv : pivot v = 0) (primitive : TauCeti.IsPrimitive v) (a : ℤ) :
    a • v ∈ span ℤ ({u, (n : ℤ) • v} : Set M) ↔ (n : ℤ) ∣ a := by
  rw [mem_span_pair_smul_iff pivot hu hv]
  simp only [map_smul, hv, smul_zero, zero_smul, sub_zero]
  constructor
  · rintro ⟨k, eq⟩
    exact ⟨k, (primitive.zsmul_left_injective eq).trans (mul_comm _ _)⟩
  · rintro ⟨k, rfl⟩
    exact ⟨k, congrArg (· • v) (mul_comm _ _)⟩

variable [Module.IsTorsionFree ℤ M]

private theorem exists_zsmul_mkQ_of_torsion_span_pair_smul (pivot : M →ₗ[ℤ] ℤ)
    (hu : pivot u = 1) (hv : pivot v = 0) (primitive : TauCeti.IsPrimitive v) :
    let S := span ℤ ({u, (n : ℤ) • v} : Set M)
    ∀ z ∈ torsion ℤ (M ⧸ S), ∃ a : ℤ, S.mkQ (a • v) = z := by
  intro S z hz
  obtain ⟨x, quotient⟩ := S.mkQ_surjective z
  obtain ⟨t, kills⟩ := (mem_torsion_iff (R := ℤ) z).mp hz
  have killed_x : (t : ℤ) • x ∈ S := by
    apply (Quotient.mk_eq_zero S).mp
    rw [← mkQ_apply, map_smul, quotient]
    exact kills
  obtain ⟨k, normal⟩ := (mem_span_pair_smul_iff pivot hu hv _).mp killed_x
  have scaled : (t : ℤ) • (x - pivot x • u) = (k * (n : ℤ)) • v := by
    simpa only [map_smul, smul_sub, smul_smul, smul_eq_mul] using normal
  obtain ⟨a, repr⟩ := primitive.exists_eq_zsmul_of_smul_eq_smul
    (mem_nonZeroDivisors_iff_ne_zero.mp t.property) scaled
  have u_zero : S.mkQ u = 0 := (Quotient.mk_eq_zero S).mpr (subset_span (by simp))
  refine ⟨a, ?_⟩
  rw [← repr, map_sub, map_smul, u_zero, smul_zero, sub_zero, quotient]

/-- If a linear functional takes value one on `u` and zero on a primitive `v`, the torsion
of the quotient by `u` and `n • v` is exactly the cyclic group of order `n`. -/
noncomputable def torsionQuotientSpanPairEquivZMod (hn : n ≠ 0) (u v : M)
    (pivot : M →ₗ[ℤ] ℤ) (hu : pivot u = 1) (hv : pivot v = 0)
    (primitive : TauCeti.IsPrimitive v) :
    torsion ℤ (M ⧸ span ℤ ({u, (n : ℤ) • v} : Set M)) ≃ₗ[ℤ] ZMod n := by
  let S := span ℤ ({u, (n : ℤ) • v} : Set M)
  let T := torsion ℤ (M ⧸ S)
  have v_torsion : S.mkQ v ∈ T := by
    have nonzero : (n : ℤ) ≠ 0 := by exact_mod_cast hn
    refine (mem_torsion_iff (R := ℤ) (S.mkQ v)).mpr
      ⟨⟨n, mem_nonZeroDivisors_iff_ne_zero.mpr nonzero⟩, ?_⟩
    exact (S.mkQ.map_smul (n : ℤ) v).symm.trans
      ((Quotient.mk_eq_zero S).mpr (subset_span (by simp)))
  let f : ℤ →ₗ[ℤ] T := (LinearMap.id : ℤ →ₗ[ℤ] ℤ).smulRight ⟨S.mkQ v, v_torsion⟩
  have f_apply (a : ℤ) : (f a).val = S.mkQ (a • v) :=
    (S.mkQ.map_smul a v).symm
  let cast := (Int.castAddHom (ZMod n)).toIntLinearMap
  have kernels : f.ker = cast.ker := by
    ext a
    rw [LinearMap.mem_ker, LinearMap.mem_ker]
    have zero : f a = 0 ↔ S.mkQ (a • v) = 0 := by
      rw [← f_apply]
      exact ⟨congrArg Subtype.val, fun h => Subtype.ext h⟩
    rw [zero, mkQ_apply, Quotient.mk_eq_zero]
    change a • v ∈ S ↔ (a : ZMod n) = 0
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact zsmul_mem_span_pair_smul_iff_dvd pivot hu hv primitive a
  have surjective : Function.Surjective f := by
    intro z
    obtain ⟨a, repr⟩ := exists_zsmul_mkQ_of_torsion_span_pair_smul pivot hu hv primitive z.val z.property
    exact ⟨a, Subtype.ext ((f_apply a).trans repr)⟩
  exact (f.quotKerEquivOfSurjective surjective).symm.trans
    ((quotEquivOfEq _ _ kernels).trans (cast.quotKerEquivOfSurjective ZMod.intCast_surjective))

end

end Submodule
