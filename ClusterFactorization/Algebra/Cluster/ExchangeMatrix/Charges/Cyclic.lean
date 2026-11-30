/-
Copyright (c) 2026 The QPainleve contributors, The ClusterFactorization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors, The ClusterFactorization contributors
-/

module

public import ClusterFactorization.Algebra.Cluster.ExchangeMatrix.Charges.Basic
public import ClusterFactorization.Geometry.Toric.Algebraic.Fan.CyclicOrder

/-! # Exchange matrices for residue-indexed rays and centers -/

public section

namespace QPainleveChallenge

open TauCeti

namespace Toric

variable {r : ℕ} [NeZero r] (u : ZMod r → ℤ × ℤ) {I : Type} (ρ : I → ZMod r)

/-- The original exchange matrix, with the Tau Ceti convention
`bᵢₖ = det(vₖ, vᵢ)` and the unit symmetrizer. -/
def exchangeMatrix : ExchangeMatrix (Function.Embedding.refl I) :=
  ClusterFactorization.chargeExchangeMatrix (u ∘ ρ)

omit [NeZero r] in
@[simp] theorem exchangeMatrix_apply (i j : I) :
    (exchangeMatrix u ρ).matrix i j = det (u (ρ j)) (u (ρ i)) := by
  simp only [exchangeMatrix, ClusterFactorization.chargeExchangeMatrix_matrix,
    ClusterFactorization.chargeMatrix_apply, Function.comp_apply, det_eq_rayDet]

end Toric

end QPainleveChallenge
