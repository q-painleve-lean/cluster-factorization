/-
Copyright (c) 2026 The ClusterFactorization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ClusterFactorization contributors
-/

module

public import ClusterFactorization.Algebra.Cluster.Factorization.Boundary.Admissibility
public import ClusterFactorization.Geometry.Toric.Algebraic.Lattice.Mutation.Admissibility

/-! # Validated mutation on the standard minimal lattice -/

public section

namespace ClusterFactorization.PresentationShape

/-- Restrict a mutation between general validated presentations. -/
def MutationPullback.structuralStep {source : Boundary.ValidatedPresentation}
    {k : Fin source.shape.labels.size} {r : MutationResult source.shape k} (I : MutationPullback r) :
    StructuralInput.AuxiliaryRestriction source r.shape I.equivalence
      ⟨.preserving, ⟨0, source.shape.history.base_pos⟩⟩ := by
  have rays : r.shape.fan.rays.size = source.shape.fan.rays.size :=
    (congrArg Array.size r.rays_eq).trans Array.size_map
  have dimension := congrArg₂ (fun a b : ℕ => a - 2 + b) rays r.labels_size
  exact StructuralInput.ofMarkedAuxiliary source (r.hasRankTwoCharges source.chargesRankTwo)
    I.equivalence I.pairing dimension r.n_eq r.reverseInsertions_eq r.vertices_eq I.markedBoundary_eq

/-- The checked mutation of the specified lattices is numerically admissible. -/
theorem MutationPullback.structuralStep_admissible {source : Boundary.ValidatedPresentation}
    {k : Fin source.shape.labels.size} {r : MutationResult source.shape k} (I : MutationPullback r) :
    (I.structuralStep (source := source)).input.Admissible :=
  (I.structuralStep (source := source)).admissible I.positiveCone_iff I.positiveNumericalExceptionals_iff

end ClusterFactorization.PresentationShape
