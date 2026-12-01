/-
Copyright (c) 2026 The ClusterFactorization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ClusterFactorization contributors
-/

module

public import Mathlib.LinearAlgebra.Matrix.BilinearForm

/-! # Coordinate evaluations of matrix bilinear forms -/

public section

namespace Matrix

/-- The dot-product row associated to the second vector evaluates the matrix form. -/
theorem dotProductBilin_mulVec {R I : Type*} [CommSemiring R] [Fintype I] [DecidableEq I]
    (G : Matrix I I R) (q x : I → R) :
    dotProductBilin R R (G *ᵥ q) x = G.toBilin' x q := by
  rw [Matrix.toBilin'_apply', dotProduct_comm]
  rfl

end Matrix
