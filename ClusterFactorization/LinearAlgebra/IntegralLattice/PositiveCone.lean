/-
Copyright (c) 2026 The ClusterFactorization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ClusterFactorization contributors
-/

module

public import Mathlib.Algebra.Group.Submonoid.Defs
public import Mathlib.LinearAlgebra.BilinearForm.Basic

/-! # The positive component and exceptional classes of an integral form -/

public section

namespace LinearMap.BilinForm

variable {M : Type*} [AddCommGroup M] [Module ℤ M]

/-- A lattice vector has positive orientation if it meets an numerically nonnegative
positive-square class positively. -/
def positiveOrientation (B : LinearMap.BilinForm ℤ M) (E : AddSubmonoid M) (x : M) : Prop :=
  ∃ A ∈ E, 0 < B A A ∧ 0 < B A x

theorem positiveOrientation_def (B : LinearMap.BilinForm ℤ M) (E : AddSubmonoid M) (x : M) :
    positiveOrientation B E x ↔ ∃ A ∈ E, 0 < B A A ∧ 0 < B A x := Iff.rfl

/-- The integral points of the positive cone component selected by the numerical monoid. -/
def positiveCone (B : LinearMap.BilinForm ℤ M) (E : AddSubmonoid M) : Set M :=
  {x | 0 < B x x ∧ positiveOrientation B E x}

@[simp] theorem mem_positiveCone (B : LinearMap.BilinForm ℤ M) (E : AddSubmonoid M) (x : M) :
    x ∈ positiveCone B E ↔ 0 < B x x ∧ positiveOrientation B E x := Iff.rfl

/-- The numerical exceptional classes lying in the numerical monoid. -/
def positiveNumericalExceptionals (B : LinearMap.BilinForm ℤ M) (K : M) (E : AddSubmonoid M) : Set M :=
  {x | B x x = -1 ∧ B K x = -1 ∧ x ∈ E}

@[simp] theorem mem_positiveNumericalExceptionals (B : LinearMap.BilinForm ℤ M) (K : M) (E : AddSubmonoid M)
    (x : M) : x ∈ positiveNumericalExceptionals B K E ↔ B x x = -1 ∧ B K x = -1 ∧ x ∈ E :=
  Iff.rfl

end LinearMap.BilinForm
