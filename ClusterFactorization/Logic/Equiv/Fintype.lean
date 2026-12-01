/-
Copyright (c) 2026 The ClusterFactorization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ClusterFactorization contributors
-/

module

public import Mathlib.Logic.Equiv.Fintype

/-! # Computable permutations of finite types -/

public section

namespace Equiv

/-- Compute the permutation induced by an injective self-map of a finite type. -/
def permOfInjective {A : Type*} [Fintype A] [DecidableEq A] (f : A → A) (inj : Function.Injective f) : Equiv.Perm A :=
  (Function.Embedding.toEquivRange ⟨f, inj⟩).trans <|
    Equiv.subtypeUnivEquiv fun i => Finite.surjective_of_injective inj i

@[simp] theorem permOfInjective_apply {A : Type*} [Fintype A] [DecidableEq A] (f : A → A) (inj : Function.Injective f) (i : A) :
    permOfInjective f inj i = f i := by
  unfold permOfInjective
  rfl

end Equiv
