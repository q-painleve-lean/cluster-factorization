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
public import ClusterFactorization.LinearAlgebra.Span.Pair

/-! # Torsion after quotienting by two split directions -/

public section

namespace Submodule

section

variable {M : Type*} [AddCommGroup M]
variable {u v : M} {n : ℕ}

/-- Map an integer to the corresponding multiple of the distinguished torsion class. -/
def spanPairTorsionGenerator (hn : n ≠ 0) (u v : M) :
    ℤ →ₗ[ℤ] torsion ℤ (M ⧸ span ℤ ({u, (n : ℤ) • v} : Set M)) := by
  let S := span ℤ ({u, (n : ℤ) • v} : Set M)
  have nonzero : (n : ℤ) ≠ 0 := by exact_mod_cast hn
  have v_torsion : S.mkQ v ∈ torsion ℤ (M ⧸ S) := by
    refine (mem_torsion_iff (R := ℤ) (S.mkQ v)).mpr
      ⟨⟨n, mem_nonZeroDivisors_iff_ne_zero.mpr nonzero⟩, ?_⟩
    exact (S.mkQ.map_smul (n : ℤ) v).symm.trans
      ((Quotient.mk_eq_zero S).mpr (subset_span (by simp)))
  exact (LinearMap.id : ℤ →ₗ[ℤ] ℤ).smulRight ⟨S.mkQ v, v_torsion⟩

@[simp] theorem spanPairTorsionGenerator_apply (hn : n ≠ 0) (u v : M) (a : ℤ) :
    (spanPairTorsionGenerator hn u v a).val = (span ℤ ({u, (n : ℤ) • v} : Set M)).mkQ (a • v) :=
  ((span ℤ ({u, (n : ℤ) • v} : Set M)).mkQ.map_smul a v).symm

variable [Module.IsTorsionFree ℤ M]

/-- Every torsion class in the quotient by a split pair is represented by a multiple of the
primitive second direction. -/
theorem exists_zsmul_mkQ_of_torsion_span_pair_smul (pivot : M →ₗ[ℤ] ℤ)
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

/-- The distinguished class generates the torsion of the quotient by a split pair. -/
theorem spanPairTorsionGenerator_surjective (hn : n ≠ 0) (u v : M)
    (pivot : M →ₗ[ℤ] ℤ) (hu : pivot u = 1) (hv : pivot v = 0)
    (primitive : TauCeti.IsPrimitive v) : Function.Surjective (spanPairTorsionGenerator hn u v) := by
  intro z
  obtain ⟨a, repr⟩ := exists_zsmul_mkQ_of_torsion_span_pair_smul pivot hu hv primitive z.val z.property
  exact ⟨a, Subtype.ext ((spanPairTorsionGenerator_apply hn u v a).trans repr)⟩

private theorem intCastLinearMap_surjective (n : ℕ) :
    Function.Surjective (Int.castAddHom (ZMod n)).toIntLinearMap :=
  ZMod.intCast_surjective

/-- If a linear functional takes value one on `u` and zero on a primitive `v`, the torsion
of the quotient by `u` and `n • v` is exactly the cyclic group of order `n`. -/
noncomputable def torsionQuotientSpanPairEquivZMod (hn : n ≠ 0) (u v : M)
    (pivot : M →ₗ[ℤ] ℤ) (hu : pivot u = 1) (hv : pivot v = 0)
    (primitive : TauCeti.IsPrimitive v) :
    torsion ℤ (M ⧸ span ℤ ({u, (n : ℤ) • v} : Set M)) ≃ₗ[ℤ] ZMod n := by
  let S := span ℤ ({u, (n : ℤ) • v} : Set M)
  let f := spanPairTorsionGenerator hn u v
  have f_apply := spanPairTorsionGenerator_apply hn u v
  let cast := (Int.castAddHom (ZMod n)).toIntLinearMap
  have kernels : f.ker = cast.ker := by
    ext a
    rw [LinearMap.mem_ker, LinearMap.mem_ker]
    have zero : f a = 0 ↔ S.mkQ (a • v) = 0 := by
      rw [← f_apply]
      exact ⟨congrArg Subtype.val, fun h => Subtype.ext h⟩
    rw [zero, mkQ_apply, Quotient.mk_eq_zero]
    exact (zsmul_mem_span_pair_smul_iff_dvd pivot hu hv primitive a).trans
      (ZMod.intCast_zmod_eq_zero_iff_dvd a n).symm
  exact (f.quotKerEquivOfSurjective (spanPairTorsionGenerator_surjective hn u v pivot hu hv primitive)).symm.trans
    ((quotEquivOfEq _ _ kernels).trans (cast.quotKerEquivOfSurjective (intCastLinearMap_surjective n)))

/-- The torsion equivalence sends the multiples of the chosen generator to their residue classes. -/
@[simp] theorem torsionQuotientSpanPairEquivZMod_apply_generator
    (hn : n ≠ 0) (u v : M) (pivot : M →ₗ[ℤ] ℤ) (hu : pivot u = 1) (hv : pivot v = 0)
    (primitive : TauCeti.IsPrimitive v) (a : ℤ) :
    torsionQuotientSpanPairEquivZMod hn u v pivot hu hv primitive
      (spanPairTorsionGenerator hn u v a) = (a : ZMod n) := by
  unfold torsionQuotientSpanPairEquivZMod
  dsimp only [LinearEquiv.trans_apply]
  rw [LinearMap.quotKerEquivOfSurjective_symm_apply (spanPairTorsionGenerator hn u v)
      (spanPairTorsionGenerator_surjective hn u v pivot hu hv primitive) a,
    quotEquivOfEq_mk,
    LinearMap.quotKerEquivOfSurjective_apply_mk]
  rfl

/-- An integer lift of a residue gives the corresponding representative of the inverse image. -/
@[simp] theorem torsionQuotientSpanPairEquivZMod_symm_intCast
    (hn : n ≠ 0) (u v : M) (pivot : M →ₗ[ℤ] ℤ) (hu : pivot u = 1) (hv : pivot v = 0)
    (primitive : TauCeti.IsPrimitive v) (a : ℤ) :
    ((torsionQuotientSpanPairEquivZMod hn u v pivot hu hv primitive).symm (a : ZMod n)).val =
      (span ℤ ({u, (n : ℤ) • v} : Set M)).mkQ (a • v) := by
  rw [← torsionQuotientSpanPairEquivZMod_apply_generator hn u v pivot hu hv primitive a,
    LinearEquiv.symm_apply_apply, spanPairTorsionGenerator_apply]

end

end Submodule
