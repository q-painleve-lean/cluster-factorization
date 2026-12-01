/-
Copyright (c) 2026 The ClusterFactorization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ClusterFactorization contributors
-/

module

public import TauCeti.LinearAlgebra.FreeModule.Int

/-! # The determinant of a lattice inclusion -/

public section

namespace Submodule

/-- The determinant of an inclusion measures the cardinality of its quotient. -/
theorem natAbs_det_toMatrix_inclusion {M ι : Type*} [AddCommGroup M] [Fintype ι] [DecidableEq ι]
    {A S : Submodule ℤ M} (le : A ≤ S) (a : Module.Basis ι ℤ A) (s : Module.Basis ι ℤ S) :
    (LinearMap.toMatrix a s (Submodule.inclusion le)).det.natAbs = Nat.card (S ⧸ A.comap S.subtype) := by
  rw [← LinearMap.index_range_eq_natAbs_det_toMatrix, Submodule.range_inclusion]
  rfl

end Submodule
