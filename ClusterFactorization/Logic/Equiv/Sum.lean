/-
Copyright (c) 2026 The ClusterFactorization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ClusterFactorization contributors
-/

module

public import Mathlib.Logic.Equiv.Sum
import Mathlib.Logic.Equiv.Basic

/-! # Restriction of a sum equivalence -/

public section

namespace Equiv

/-- An equivalence preserving the right summand induces an equivalence on it. -/
def restrictSumRight {A B C D : Type*} (e : A ⊕ B ≃ C ⊕ D)
    (right : ∀ i, (e i).isRight ↔ i.isRight) : B ≃ D :=
  Equiv.sumIsRight.symm.trans ((e.subtypeEquiv (fun i => (right i).symm)).trans Equiv.sumIsRight)

/-- Restricting to the right summand commutes with its inclusion in the sum. -/
@[simp] theorem inr_restrictSumRight_apply {A B C D : Type*} (e : A ⊕ B ≃ C ⊕ D)
    (right : ∀ i, (e i).isRight ↔ i.isRight) (i : B) :
    Sum.inr (e.restrictSumRight right i) = e (.inr i) := by
  let x : {j : C ⊕ D // j.isRight} :=
    e.subtypeEquiv (fun j => (right j).symm) (Equiv.sumIsRight.symm i)
  exact congrArg Subtype.val (Equiv.sumIsRight.symm_apply_apply x)

end Equiv
