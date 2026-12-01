/-
Copyright (c) 2026 The ClusterFactorization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ClusterFactorization contributors
-/

module

public import ClusterFactorization.Algebra.Cluster.Factorization.Boundary.Synchronize

/-! # Mutation on the source of a synchronized boundary -/

public section

namespace ClusterFactorization.Boundary.AlignedSynchronization

open PresentationShape

/-- Update the synchronized residual after an actual source mutation. -/
@[expose] def mutateSource {input : StructuralInput} (sync : AlignedSynchronization input)
    {k : Fin sync.source.action.val.target.shape.labels.size}
    {r : MutationResult sync.source.action.val.target.shape k}
    (computed : sync.source.action.val.target.shape.mutate k = .ok r) :
    AlignedSynchronization input :=
  let history := History.addresses_of_heq r.n_eq r.cycle_eq r.history_eq
  sync.applySource (mutationReplayStructural sync.source.action.val.target computed)
    history.1 (fun _ => by rw [history.2])

/-- In the actual mutated presentation the auxiliary residual is the old residual
followed by the inverse of the auxiliary mutation. -/
theorem mutateSource_pullback {input : StructuralInput} (sync : AlignedSynchronization input)
    (marking : input.HasIdentityMarking) {k : Fin sync.source.action.val.target.shape.labels.size}
    {r : MutationResult sync.source.action.val.target.shape k}
    (computed : sync.source.action.val.target.shape.mutate k = .ok r)
    (x : sync.target.action.val.target.shape.LatticeCoordinates) :
    let out := sync.mutateSource computed
    let shape : out.source.action.val.target.shape = r.shape := out.source.shape
    r.auxiliaryPullback.equivalence (shape ▸ out.pullback marking x : r.shape.LatticeCoordinates) =
      sync.pullback marking x :=
  let history := History.addresses_of_heq r.n_eq r.cycle_eq r.history_eq
  sync.applySource_pullback marking (mutationReplayStructural sync.source.action.val.target computed)
    history.1 (fun _ => by rw [history.2]) r.cycleSize_eq r.auxiliaryPullback.markedBoundary_eq x

end ClusterFactorization.Boundary.AlignedSynchronization
