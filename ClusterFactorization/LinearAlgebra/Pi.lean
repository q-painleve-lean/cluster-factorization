/-
Copyright (c) 2026 The ClusterFactorization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ClusterFactorization contributors
-/

module

public import Mathlib.LinearAlgebra.Pi

import TauCeti.LinearAlgebra.Pi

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

/-- Reindexing a constant family carries a single nonzero coordinate to its new index. -/
theorem piCongrLeft'_single {R M ι κ : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
    [DecidableEq ι] [DecidableEq κ] (e : ι ≃ κ) (i : ι) (x : M) :
    piCongrLeft' R (fun _ : ι => M) e (Pi.single i x) = Pi.single (e i) x := by
  rw [← piCongrLeft_single (R := R) (fun _ : κ => M) e i x]
  funext j
  obtain ⟨j, rfl⟩ := e.surjective j
  simp only [piCongrLeft'_apply, piCongrLeft_apply_apply, Equiv.symm_apply_apply]

end LinearEquiv
