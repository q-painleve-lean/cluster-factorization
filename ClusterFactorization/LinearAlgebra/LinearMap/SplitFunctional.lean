/-
Copyright (c) 2026 The ClusterFactorization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ClusterFactorization contributors
-/

module

public import Mathlib.LinearAlgebra.Prod

import ClusterFactorization.Data.Vector.OfFn

/-! # Splitting off a scalar summand using a functional -/

public section

namespace LinearMap

/-- Split a module as the kernel of a functional and the span of a vector sent to `-1`. -/
def splitKerOfMapEqNegOne {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    (f : M →ₗ[R] R) (q : M) (hq : f q = -1) :
    (f.ker × R) ≃ₗ[R] M where
  toFun x := x.1.val + x.2 • q
  invFun x :=
    let pairing := f x
    (⟨x + pairing • q, LinearMap.mem_ker.mpr (by
      simp only [pairing, map_add, map_smul, hq, smul_eq_mul, mul_neg, mul_one, add_neg_cancel])⟩, -pairing)
  left_inv x := by
    have hx : f x.1.val = 0 := x.1.property
    have hf : f (x.1.val + x.2 • q) = -x.2 := by
      simp only [map_add, map_smul, hx, hq, smul_eq_mul, zero_add, mul_neg, mul_one]
    apply Prod.ext
    · apply Subtype.ext
      change (x.1.val + x.2 • q) + f (x.1.val + x.2 • q) • q = x.1.val
      rw [hf, add_assoc, ← add_smul, add_neg_cancel, zero_smul, add_zero]
    · -- The inverse's second coordinate records the negative of the functional.
      change -f (x.1.val + x.2 • q) = x.2
      rw [hf, neg_neg]
  right_inv x := by
    change (x + f x • q) + (-f x) • q = x
    rw [add_assoc, ← add_smul, add_neg_cancel, zero_smul, add_zero]
  map_add' x y := by
    -- Evaluate addition in the kernel subtype and the scalar factor.
    change (x.1.val + y.1.val) + (x.2 + y.2) • q = (x.1.val + x.2 • q) + (y.1.val + y.2 • q)
    rw [add_smul, add_add_add_comm]
  map_smul' a x := by
    -- Scalar action on the second factor is multiplication in R.
    change a • x.1.val + (a * x.2) • q = a • (x.1.val + x.2 • q)
    rw [smul_add, mul_smul]

section

variable {R M : Type*} [Ring R] [AddCommGroup M] [Module R M] (f : M →ₗ[R] R)
  (q : M) (hq : f q = -1)

@[simp] theorem splitKerOfMapEqNegOne_apply (x : f.ker × R) :
    f.splitKerOfMapEqNegOne q hq x = x.1.val + x.2 • q := by rfl

@[simp] theorem splitKerOfMapEqNegOne_symm_fst (x : M) :
    ((f.splitKerOfMapEqNegOne q hq).symm x).1.val = x + f x • q := by rfl

@[simp] theorem splitKerOfMapEqNegOne_symm_snd (x : M) :
    ((f.splitKerOfMapEqNegOne q hq).symm x).2 = -f x := by rfl

end

/-- Evaluate the kernel component of the inverse once in finite coordinates. -/
def splitFinKerOfMapEqNegOne {R : Type*} [Ring R] {m : ℕ}
    (f : (Fin m → R) →ₗ[R] R) (q : Fin m → R) (hq : f q = -1) :
    (f.ker × R) ≃ₗ[R] (Fin m → R) := by
  let e := f.splitKerOfMapEqNegOne q hq
  let inverse (x : Fin m → R) : f.ker × R :=
    let part := e.symm x
    let table := Vector.ofFn part.1.val
    (⟨table.get, by simpa only [table, Vector.get_ofFn_eq] using part.1.property⟩, part.2)
  have read (x : Fin m → R) : inverse x = e.symm x := by
    refine Prod.ext (Subtype.ext ?_) rfl
    exact Vector.get_ofFn_eq _
  exact { e with
    invFun := inverse
    left_inv := fun x => (read (e x)).trans (e.symm_apply_apply x)
    right_inv := fun x => (congrArg e (read x)).trans (e.apply_symm_apply x) }

section

variable {R : Type*} [Ring R] {m : ℕ} (f : (Fin m → R) →ₗ[R] R)
  (q : Fin m → R) (hq : f q = -1)

/-- Tabulation preserves the splitting in both directions. -/
theorem splitFinKerOfMapEqNegOne_eq :
    f.splitFinKerOfMapEqNegOne q hq = f.splitKerOfMapEqNegOne q hq :=
  LinearEquiv.ext fun _ => rfl

@[simp] theorem splitFinKerOfMapEqNegOne_apply (x : f.ker × R) :
    f.splitFinKerOfMapEqNegOne q hq x = x.1.val + x.2 • q := by rfl

@[simp] theorem splitFinKerOfMapEqNegOne_symm_fst (x : Fin m → R) :
    ((f.splitFinKerOfMapEqNegOne q hq).symm x).1.val = x + f x • q := by
  rw [splitFinKerOfMapEqNegOne_eq, splitKerOfMapEqNegOne_symm_fst]

@[simp] theorem splitFinKerOfMapEqNegOne_symm_snd (x : Fin m → R) :
    ((f.splitFinKerOfMapEqNegOne q hq).symm x).2 = -f x := by
  rw [splitFinKerOfMapEqNegOne_eq, splitKerOfMapEqNegOne_symm_snd]

end

end LinearMap
