/-
Copyright (c) 2026 The ClusterFactorization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ClusterFactorization contributors
-/

module

public import Mathlib.LinearAlgebra.Prod

import ClusterFactorization.Data.Vector.OfFn

/-! # Splitting a functional on a finite coordinate module -/

public section

namespace LinearMap

/-- Split a finite coordinate module along a vector on which the functional is `-1`.
The inverse tabulates the retained coordinates for evaluation. -/
def splitFinKerOfMapEqNegOne {R : Type*} [Ring R] {m : ℕ}
    (f : (Fin m → R) →ₗ[R] R) (q : Fin m → R) (hq : f q = -1) :
    (f.ker × R) ≃ₗ[R] (Fin m → R) where
  toFun x := x.1.val + x.2 • q
  invFun x :=
    let pairing := f x
    let table := Vector.ofFn (x + pairing • q)
    (⟨table.get, LinearMap.mem_ker.mpr (by
      simp only [table, Vector.get_ofFn_eq, pairing, map_add, map_smul, hq, smul_eq_mul,
        mul_neg, mul_one, add_neg_cancel])⟩, -pairing)
  left_inv x := by
    have hx : f x.1.val = 0 := x.1.property
    have hf : f (x.1.val + x.2 • q) = -x.2 := by
      simp only [map_add, map_smul, hx, hq, smul_eq_mul, zero_add, mul_neg, mul_one]
    apply Prod.ext
    · apply Subtype.ext
      -- Read the tabulated correction before combining the two scalar multiples.
      change (Vector.ofFn ((x.1.val + x.2 • q) + f (x.1.val + x.2 • q) • q)).get = x.1.val
      rw [Vector.get_ofFn_eq, hf, add_assoc, ← add_smul, add_neg_cancel, zero_smul, add_zero]
    · -- The inverse's second coordinate records the negative of the functional.
      change -f (x.1.val + x.2 • q) = x.2
      rw [hf, neg_neg]
  right_inv x := by
    -- Reading the table leaves the original kernel correction unchanged.
    change (Vector.ofFn (x + f x • q)).get + (-f x) • q = x
    rw [Vector.get_ofFn_eq, add_assoc, ← add_smul, add_neg_cancel, zero_smul, add_zero]
  map_add' x y := by
    -- Evaluate addition in the kernel subtype and the scalar factor.
    change (x.1.val + y.1.val) + (x.2 + y.2) • q = (x.1.val + x.2 • q) + (y.1.val + y.2 • q)
    rw [add_smul, add_add_add_comm]
  map_smul' a x := by
    -- Scalar action on the second factor is multiplication in R.
    change a • x.1.val + (a * x.2) • q = a • (x.1.val + x.2 • q)
    rw [smul_add, mul_smul]

section

variable {R : Type*} [Ring R] {m : ℕ} (f : (Fin m → R) →ₗ[R] R)
  (q : Fin m → R) (hq : f q = -1)

@[simp] theorem splitFinKerOfMapEqNegOne_apply (x : f.ker × R) :
    f.splitFinKerOfMapEqNegOne q hq x = x.1.val + x.2 • q := by rfl

@[simp] theorem splitFinKerOfMapEqNegOne_symm_fst (x : Fin m → R) :
    ((f.splitFinKerOfMapEqNegOne q hq).symm x).1.val = x + f x • q := by
  -- The inverse stores the kernel component in a vector table.
  change (Vector.ofFn (x + f x • q)).get = _
  exact Vector.get_ofFn_eq _

@[simp] theorem splitFinKerOfMapEqNegOne_symm_snd (x : Fin m → R) :
    ((f.splitFinKerOfMapEqNegOne q hq).symm x).2 = -f x := by rfl

end

end LinearMap
