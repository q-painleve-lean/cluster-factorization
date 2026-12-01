/-
Copyright (c) 2026 The ClusterFactorization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ClusterFactorization contributors
-/

module

public import Init.Data.Vector.OfFn

/-! # Evaluation of vectors defined by a function -/

public section

/-- Reading a materialized vector gives back the generator function. -/
@[simp] theorem Vector.get_ofFn_eq {n : Nat} {α : Type u} (f : Fin n → α) :
    (Vector.ofFn f).get = f := by
  funext i
  change (Vector.ofFn f)[i.val] = f i
  exact Vector.getElem_ofFn i.isLt
