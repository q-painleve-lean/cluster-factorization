/-
Copyright (c) 2026 The ClusterFactorization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ClusterFactorization contributors
-/

module

public import ClusterFactorization.Algebra.Cluster.ExchangeMatrix.Charges.Mutation
public import ClusterFactorization.Geometry.Toric.Algebraic.Fan.Marked.Mutation

/-! # Exchange matrices of marked toric presentations -/

public section

namespace ClusterFactorization

/-- On every valid presentation, the exchange-matrix kernel equals the charge kernel. -/
theorem PresentationShape.chargeMatrix_ker_eq {p : PresentationShape} (rankTwo : p.HasRankTwoCharges) :
    (chargeMatrix p.charge).toLin'.ker = (chargeMap p.charge).ker := by
  obtain ⟨i, j, independent⟩ := (p.hasRankTwoCharges_iff).mp rankTwo
  exact ClusterFactorization.chargeMatrix_ker_eq p.charge i j independent

namespace PresentationShape

/-- On the certified mutated presentation, the exchange entries are mutated in Tau Ceti. -/
theorem MutationResult.exchange_eq {p : PresentationShape} {k : Fin p.labels.size}
    (r : MutationResult p k) :
    chargeMatrix (fun i => r.shape.charge (finCongr r.labels_size.symm i)) =
      TauCeti.matrixMutation (Function.Embedding.refl _) (chargeMatrix p.charge) k := by
  rw [funext r.charges_eq, chargeMatrix_mutateCharges]

end PresentationShape

end ClusterFactorization
