/-
Copyright (c) 2026 The ClusterFactorization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ClusterFactorization contributors
-/

module

public import ClusterFactorization.Algebra.Cluster.Factorization.Boundary.Synchronize

/-! # Mutation on the source of a synchronized boundary -/

public section

namespace ClusterFactorization.Boundary.SynchronizedInput

open PresentationShape

variable (s : SynchronizedInput) {k : Fin s.sourceSide.target.shape.labels.size}
  {r : MutationResult s.sourceSide.target.shape k}

/-- The residual pullback after a mutation on the source. -/
def sourceMutationPullback (I : MutationPullback r) :
    s.targetSide.target.shape.LatticeCoordinates ≃ₗ[ℤ] r.shape.LatticeCoordinates :=
  s.pullback.trans I.equivalence.symm

theorem sourceMutationPullback_apply (I : MutationPullback r)
    (x : s.targetSide.target.shape.LatticeCoordinates) :
    s.sourceMutationPullback I x = I.equivalence.symm (s.pullback x) := by
  unfold sourceMutationPullback
  rfl

theorem sourceMutationPullback_pairing (I : MutationPullback r)
    (x y : s.targetSide.target.shape.LatticeCoordinates) :
    (r.shape.fan.gram r.shape.labels.size).toBilin'
      (s.sourceMutationPullback I x) (s.sourceMutationPullback I y) =
    (s.targetSide.target.shape.fan.gram s.targetSide.target.shape.labels.size).toBilin' x y := by
  rw [← I.pairing]
  simpa only [sourceMutationPullback, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]
    using s.preservesPairing x y

theorem sourceMutationPullback_boundary (I : MutationPullback r)
    (i : Fin s.targetSide.target.shape.cycle.vertices.length) :
    let t := s.targetSide.target.shape
    let j := finCongr (s.cycle_size.trans r.cycleSize_eq.symm) i
    s.sourceMutationPullback I (t.boundaryClass (t.rayOfVertex i)) =
      r.shape.boundaryClass (r.shape.rayOfVertex j) := by
  let j := finCongr s.cycle_size i
  change I.equivalence.symm
      (s.pullback (s.targetSide.target.shape.boundaryClass (s.targetSide.target.shape.rayOfVertex i))) =
    r.shape.boundaryClass (r.shape.rayOfVertex (finCongr r.cycleSize_eq.symm j))
  apply I.equivalence.injective
  rw [LinearEquiv.apply_symm_apply, s.preservesBoundary, I.markedBoundary_eq]

/-- Compose a source mutation and retain its exact residual action on the minimal lattice. -/
def mutateSource (I : MutationPullback r) :
    SynchronizedInput.WithPullback s.input r.shape s.targetSide.target.shape (s.sourceMutationPullback I) :=
  s.applySource I.equivalence (I.minimalStep ⟨s.sourceSide.target, rfl⟩) I.pairing
    r.cycleSize_eq (History.addressed_leaves_of_heq r.n_eq r.cycle_eq r.history_eq) (fun i => by
      have h := I.markedBoundary_eq (finCongr r.cycleSize_eq i)
      have back : finCongr r.cycleSize_eq.symm (finCongr r.cycleSize_eq i) = i := Fin.ext rfl
      rwa [back] at h)

/-- A successful certified source mutation contributes the corresponding replay move. -/
theorem mutateSource_advances (computed : s.sourceSide.target.shape.mutate k = .ok r) :
    s.Advances [.mutate k.val] [] (s.mutateSource r.auxiliaryPullback).synchronized := by
  unfold mutateSource
  apply s.applySource_advances
  exact replayChecked_single (Move.interpret_mutate _ _ computed)
    (r.auxiliaryPullback.minimalStep ⟨s.sourceSide.target, rfl⟩).source_eq

end ClusterFactorization.Boundary.SynchronizedInput
