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

namespace ClusterFactorization.Boundary.AlignedSynchronization

open PresentationShape

/-- Update the synchronized residual after an actual source mutation. -/
@[expose] def mutateSource {input : StructuralInput} (sync : AlignedSynchronization input)
    {k : Fin sync.source.action.val.target.shape.labels.size}
    {r : MutationResult sync.source.action.val.target.shape k}
    (computed : sync.source.action.val.target.shape.mutate k = .ok r) :
    AlignedSynchronization input := by
  let endpoint := sync.source.action.val.target
  let I := r.auxiliaryPullback
  let step := I.structuralStep (source := endpoint)
  let appended := sync.source.append step.source_eq
    (Move.interpretStructural_mutate endpoint computed) step.hasIdentityMarking I.structuralStep_admissible
  let left : ReplayedSide input.source r.shape :=
    ⟨appended.word, appended.action, appended.replayed, appended.shape.trans step.target_shape,
      appended.marking, appended.admissible⟩
  have history := History.addresses_of_heq r.n_eq r.cycle_eq r.history_eq
  refine ⟨r.shape, sync.targetShape, left, sync.target, ?_, ?_⟩
  · rw [history.1, sync.source.shape]
    exact sync.leaves
  · intro a
    rw [history.2, sync.source.shape]
    exact sync.splits a

private theorem cast_boundary {p q : PresentationShape} (same : p = q) (i : Fin p.cycle.vertices.length) :
    (same ▸ p.boundaryClass (p.rayOfVertex i) : q.LatticeCoordinates) =
      q.boundaryClass (q.rayOfVertex (finCongr (congrArg (fun a : PresentationShape => a.cycle.vertices.length) same) i)) := by
  subst q
  rfl

private theorem cast_rank_back {p q : ValidatedPresentation} (same : p = q) (x : Fin q.rank → ℤ) :
    (same ▸ (LinearEquiv.piCongrLeft' ℤ (fun _ => ℤ) (finCongr (congrArg ValidatedPresentation.rank same).symm)) x :
      Fin q.rank → ℤ) = x := by
  subst q
  rfl

set_option backward.isDefEq.respectTransparency false in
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
      sync.pullback marking x := by
  let endpoint := sync.source.action.val.target
  let target := sync.target.action.val.target
  let I := r.auxiliaryPullback
  let step := I.structuralStep (source := endpoint)
  let out := sync.mutateSource computed
  let shape : out.source.action.val.target.shape = r.shape := out.source.shape
  let cast := LinearEquiv.cast (R := ℤ) (M := fun p : PresentationShape => p.LatticeCoordinates) shape
  let A := (I.equivalence.toLinearMap.comp cast.toLinearMap).comp (out.pullback marking).toLinearMap
  let B := (sync.pullback marking).toLinearMap
  have cast_apply {p q : PresentationShape} (same : p = q) (z : p.LatticeCoordinates) :
      (LinearEquiv.cast (R := ℤ) (M := fun a : PresentationShape => a.LatticeCoordinates) same) z =
        (same ▸ z : q.LatticeCoordinates) := by
    subst q
    rfl
  have transport (z : out.source.action.val.target.shape.LatticeCoordinates) :
      cast z = (shape ▸ z : r.shape.LatticeCoordinates) := cast_apply shape z
  change I.equivalence (shape ▸ out.pullback marking x : r.shape.LatticeCoordinates) = sync.pullback marking x
  rw [← transport]
  change A x = B x
  apply LinearMap.congr_fun (target.contracted.auxiliaryMap_ext target.contraction_eq (A := A) (B := B) ?_ ?_)
  · intro y
    change I.equivalence
      (cast (out.pullback marking (target.contracted.embedding y))) =
      sync.pullback marking (target.contracted.embedding y)
    rw [transport]
    have new := out.pullback_embedding marking y
    have old := sync.pullback_embedding marking y
    let g := synchronizedResidual input sync.source.action sync.target.action
    let next := synchronizedResidual input out.source.action out.target.action
    change out.pullback marking (target.contracted.embedding y) =
      step.input.target.contracted.embedding (next.pullbackEquiv y) at new
    change sync.pullback marking (target.contracted.embedding y) = endpoint.contracted.embedding (g.pullbackEquiv y) at old
    rw [new, old]
    have embed := step.embedding_apply (next.pullbackEquiv y)
    rw [Coordinates.embedding_castShape] at embed
    have update := synchronizedResidual_appendSource input sync.source.action sync.target.action step.input step.source_eq y
    have acted :
        (step.source_eq ▸ step.input.pullbackEquiv (next.pullbackEquiv y) : Fin endpoint.rank → ℤ) =
          g.pullbackEquiv y := by
      change step.input.pullbackEquiv (next.pullbackEquiv y) = _ at update
      rw [update]
      exact cast_rank_back step.source_eq (g.pullbackEquiv y)
    exact embed.trans (congrArg endpoint.contracted.embedding acted)
  · intro u
    let i := target.shape.rayOfVertex.symm u
    have ray : target.shape.rayOfVertex i = u := target.shape.rayOfVertex.apply_symm_apply u
    have old := sync.pullback_boundary marking i
    have new := out.pullback_boundary marking i
    change I.equivalence
      (cast (out.pullback marking (target.shape.boundaryClass u))) =
      sync.pullback marking (target.shape.boundaryClass u)
    rw [transport, ← ray]
    have boundary := cast_boundary shape (finCongr out.cycleSize i)
    have index : finCongr (congrArg (fun a : PresentationShape => a.cycle.vertices.length) shape)
        (finCongr out.cycleSize i) =
        finCongr r.cycleSize_eq.symm (finCongr sync.cycleSize i) := Fin.ext rfl
    rw [index] at boundary
    exact (congrArg (fun z => I.equivalence (shape ▸ z)) new).trans
      ((congrArg I.equivalence boundary).trans ((I.markedBoundary_eq (finCongr sync.cycleSize i)).trans old.symm))

end ClusterFactorization.Boundary.AlignedSynchronization
