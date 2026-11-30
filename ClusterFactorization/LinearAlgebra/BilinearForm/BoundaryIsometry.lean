/-
Copyright (c) 2026 The QPainleve contributors, The ClusterFactorization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors, The ClusterFactorization contributors
-/

module

public import Mathlib.Data.ZMod.Basic
public import TauCeti.LinearAlgebra.BilinearForm.Isometry

/-! # The signed boundary isometry group in the original challenge -/

public section

namespace QPainleveChallenge

open TauCeti

variable {L : Type*} [AddCommGroup L] {n : ℕ}

/-- Isometry-sign pairs acting on the cyclic family `D` by a signed shift. -/
def signedBoundaryIsometryGroup (β : LinearMap.BilinForm ℤ L) (D : ZMod n → L) :
    Subgroup (β.isometryGroup × ℤˣ) where
  carrier := {p | ∃ k : ZMod n, ∀ j, p.1.val (D j) = D (p.2 • j + k)}
  one_mem' := ⟨0, fun j ↦ by simp⟩
  mul_mem' := by
    rintro ⟨g, ε⟩ ⟨h, η⟩ ⟨k, hk⟩ ⟨l, hl⟩
    refine ⟨ε • l + k, fun j ↦ ?_⟩
    simp only [Prod.fst_mul, Prod.snd_mul, Subgroup.coe_mul, mul_apply_eq_comp]
    rw [hl, hk, smul_add, mul_smul, add_assoc]
  inv_mem' := by
    rintro ⟨g, ε⟩ ⟨k, hk⟩
    refine ⟨-(ε⁻¹ • k), fun j ↦ ?_⟩
    simp only [Prod.fst_inv, Prod.snd_inv, Subgroup.coe_inv, LinearEquiv.coe_inv]
    apply g.val.injective
    rw [LinearEquiv.apply_symm_apply, hk]
    simp [smul_add, ← mul_smul]

/-- A signed boundary isometry acts on the cyclic family by a shift and its recorded sign. -/
theorem signedBoundaryIsometryGroup.exists_shift {β : LinearMap.BilinForm ℤ L}
    {D : ZMod n → L} (g : signedBoundaryIsometryGroup β D) :
    ∃ k : ZMod n, ∀ j, g.val.1.val (D j) = D (g.val.2 • j + k) :=
  g.property

/-- An injective cyclic family determines the shift of each signed isometry. -/
theorem signedBoundaryIsometryGroup.existsUnique_shift {β : LinearMap.BilinForm ℤ L}
    {D : ZMod n → L} (injective : Function.Injective D) (g : signedBoundaryIsometryGroup β D) :
    ∃! k : ZMod n, ∀ j, g.val.1.val (D j) = D (g.val.2 • j + k) := by
  obtain ⟨k, hk⟩ := signedBoundaryIsometryGroup.exists_shift g
  refine ⟨k, hk, fun l hl => ?_⟩
  simpa only [smul_zero, zero_add] using injective ((hl 0).symm.trans (hk 0))

end QPainleveChallenge
