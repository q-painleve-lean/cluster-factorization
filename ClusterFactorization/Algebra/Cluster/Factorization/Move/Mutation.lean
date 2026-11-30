/-
Copyright (c) 2026 The ClusterFactorization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ClusterFactorization contributors
-/

module

public import ClusterFactorization.Algebra.Cluster.Factorization.Input.Basic
public import ClusterFactorization.Algebra.Cluster.Factorization.Boundary.Admissibility
public import ClusterFactorization.Geometry.Toric.Algebraic.Lattice.Mutation.Admissibility

/-! # Validated mutation on the standard minimal lattice -/

public section

namespace ClusterFactorization.PresentationShape

/-- Restrict a mutation to standard minimal coordinates already checked at its source. -/
def MutationPullback.minimalStep {p : PresentationShape} {k : Fin p.labels.size}
    {r : MutationResult p k} (I : MutationPullback r)
    (source : { c : CoordinateData // c.shape = p }) : ValidInput.AuxiliaryStep I.equivalence source := by
  have hd : r.shape.fan.rays.size - 2 + r.shape.labels.size = p.fan.rays.size - 2 + p.labels.size := by
    have hrays : r.shape.fan.rays.size = p.fan.rays.size := (congrArg Array.size r.rays_eq).trans Array.size_map
    exact congrArg₂ (fun a b : ℕ => a - 2 + b) hrays r.labels_size
  exact ValidInput.ofMarkedAuxiliary I.equivalence I.pairing hd r.n_eq
    r.reverseInsertions_eq r.vertices_eq I.markedBoundary_eq source

/-- Failure to compute the standard minimal coordinates at the source. -/
inductive MutationMinimalError
  | source (error : CoordinateError)
  deriving DecidableEq, Repr

/-- Restrict a mutation to the independently computed standard minimal bases. A
successful coordinate computation at the source certifies the entire restriction. -/
def MutationPullback.validateMinimal {p : PresentationShape} {k : Fin p.labels.size}
    {r : MutationResult p k} (I : MutationPullback r) : Except MutationMinimalError ValidInput :=
  match p.coordinatesWithShape with
  | .error e => .error (.source e)
  | .ok source => .ok (I.minimalStep source).input

/-- Mutation of a presentation with standard minimal coordinates succeeds on those lattices. -/
theorem MutationPullback.validateMinimal_succeeds {p : PresentationShape} {k : Fin p.labels.size}
    {r : MutationResult p k} (I : MutationPullback r)
    {source : { c : CoordinateData // c.shape = p }} (hs : p.coordinatesWithShape = .ok source) :
    ∃ step, I.validateMinimal = .ok step := by
  unfold MutationPullback.validateMinimal
  split
  · rename_i err h
    rw [h] at hs
    cases hs
  · exact ⟨_, rfl⟩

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
