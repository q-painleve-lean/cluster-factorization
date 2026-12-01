/-
Copyright (c) 2026 The ClusterFactorization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ClusterFactorization contributors
-/

module

public import Mathlib.LinearAlgebra.Pi

/-! # Reindexing linear maps with finite coordinates -/

public section

namespace LinearEquiv

/-- Reindexing a finite family along a proof of equality with itself is the identity. -/
theorem piCongrLeft'_finCongr_self {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
    {n : ℕ} (h : n = n) :
    LinearEquiv.piCongrLeft' R (fun _ : Fin n => M) (finCongr h) =
      LinearEquiv.refl R (Fin n → M) := by
  rw [finCongr_refl]
  rfl

end LinearEquiv
