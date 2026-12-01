/-
Copyright (c) 2026 The ClusterFactorization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ClusterFactorization contributors
-/

module

public import Mathlib.LinearAlgebra.Prod
public import TauCeti.LinearAlgebra.Unimodular

import ClusterFactorization.Data.Vector.OfFn

/-! # Splitting off a scalar summand using a functional -/

public section

namespace LinearMap

/-- Split a module as the kernel of a functional and the span of a vector sent to `-1`. -/
def splitKerOfMapEqNegOne {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    (f : M →ₗ[R] R) (q : M) (hq : f q = -1) :
    (f.ker × R) ≃ₗ[R] M :=
  ((LinearEquiv.refl R f.ker).prodCongr (LinearEquiv.neg R)).trans
    (LinearMap.kerProdEquivOfApplyEqOne (f := f) (v := -q) (by simp [hq]))

section

variable {R M : Type*} [Ring R] [AddCommGroup M] [Module R M] (f : M →ₗ[R] R)
  (q : M) (hq : f q = -1)

@[simp] theorem splitKerOfMapEqNegOne_apply (x : f.ker × R) :
    f.splitKerOfMapEqNegOne q hq x = x.1.val + x.2 • q := by
  simp [splitKerOfMapEqNegOne]

@[simp] theorem splitKerOfMapEqNegOne_symm_fst (x : M) :
    ((f.splitKerOfMapEqNegOne q hq).symm x).1.val = x + f x • q := by
  simp [splitKerOfMapEqNegOne, sub_eq_add_neg]

@[simp] theorem splitKerOfMapEqNegOne_symm_snd (x : M) :
    ((f.splitKerOfMapEqNegOne q hq).symm x).2 = -f x := by
  simp [splitKerOfMapEqNegOne]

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
    f.splitFinKerOfMapEqNegOne q hq x = x.1.val + x.2 • q := by
  rw [splitFinKerOfMapEqNegOne_eq, splitKerOfMapEqNegOne_apply]

@[simp] theorem splitFinKerOfMapEqNegOne_symm_fst (x : Fin m → R) :
    ((f.splitFinKerOfMapEqNegOne q hq).symm x).1.val = x + f x • q := by
  rw [splitFinKerOfMapEqNegOne_eq, splitKerOfMapEqNegOne_symm_fst]

@[simp] theorem splitFinKerOfMapEqNegOne_symm_snd (x : Fin m → R) :
    ((f.splitFinKerOfMapEqNegOne q hq).symm x).2 = -f x := by
  rw [splitFinKerOfMapEqNegOne_eq, splitKerOfMapEqNegOne_symm_snd]

end

end LinearMap
