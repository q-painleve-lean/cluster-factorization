/-
Copyright (c) 2026 The ClusterFactorization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ClusterFactorization contributors
-/

module

/-! # Success under error mapping -/

public section

/-- Changing an error type does not change a successful result. -/
theorem Except.eq_ok_of_mapError_eq_ok {E : Type u} {F : Type v} {A : Type w} {value : Except E A} {f : E → F} {result : A}
    (mapped : value.mapError f = .ok result) : value = .ok result := by
  cases value with
  | error => cases mapped
  | ok v =>
    exact congrArg Except.ok (Except.ok.inj mapped)
