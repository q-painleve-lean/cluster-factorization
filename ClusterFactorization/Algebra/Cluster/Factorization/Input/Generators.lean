/-
Copyright (c) 2026 The ClusterFactorization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ClusterFactorization contributors
-/

module

public import ClusterFactorization.Algebra.Cluster.Factorization.Input.Structure
public import ClusterFactorization.Geometry.Toric.Algebraic.Lattice.Boundary.Coordinates.Generators

/-! # Evaluate the signed pullback in the free generators -/

public section

namespace ClusterFactorization.StructuralInput

/-- Project to the target lattice, pull back, and return the canonical free representative
in the source. The operation includes the relations and each specified contraction. -/
def generatorPullback (a : StructuralInput) :
    a.target.shape.fan.Generators a.target.shape.labels.size →ₗ[ℤ]
      a.source.shape.fan.Generators a.source.shape.labels.size :=
  a.source.contracted.embedGenerators.comp
    (a.pullbackEquiv.toLinearMap.comp a.target.contracted.projectGenerators)

theorem generatorPullback_apply (a : StructuralInput)
    (x : a.target.shape.fan.Generators a.target.shape.labels.size) :
    a.generatorPullback x = a.source.contracted.embedGenerators
      (a.pullbackEquiv (a.target.contracted.projectGenerators x)) :=
  (rfl)

/-- An operation on generator coefficients recovers the full specified lattice action. -/
@[simp] theorem projectGenerators_generatorPullback (a : StructuralInput)
    (x : a.target.shape.fan.Generators a.target.shape.labels.size) :
    a.source.contracted.projectGenerators (a.generatorPullback x) =
      a.pullbackEquiv (a.target.contracted.projectGenerators x) := by
  rw [a.generatorPullback_apply, a.source.contracted.projectGenerators_embedGenerators]

@[simp] theorem generatorPullback_embedGenerators (a : StructuralInput) (x : Fin a.target.rank → ℤ) :
    a.generatorPullback (a.target.contracted.embedGenerators x) =
      a.source.contracted.embedGenerators (a.pullbackEquiv x) := by
  rw [a.generatorPullback_apply, a.target.contracted.projectGenerators_embedGenerators]

/-- A map on free coefficients is the specified pullback exactly when it gives normalized
source representatives and induces the specified map on the contracted lattices. -/
theorem eq_generatorPullback_iff (a : StructuralInput)
    (L : a.target.shape.fan.Generators a.target.shape.labels.size →ₗ[ℤ]
      a.source.shape.fan.Generators a.source.shape.labels.size) :
    L = a.generatorPullback ↔
      (∀ x, a.source.contracted.embedGenerators (a.source.contracted.projectGenerators (L x)) = L x) ∧
      (∀ x, a.source.contracted.projectGenerators (L x) =
        a.pullbackEquiv (a.target.contracted.projectGenerators x)) := by
  constructor
  · rintro rfl
    refine ⟨fun x => ?_, a.projectGenerators_generatorPullback⟩
    rw [a.projectGenerators_generatorPullback, a.generatorPullback_apply]
  · rintro ⟨normalized, induced⟩
    apply LinearMap.ext
    intro x
    rw [a.generatorPullback_apply, ← induced x, normalized x]

/-- The identity on the contracted lattice sends a free vector to its normalized representative. -/
@[simp] theorem refl_generatorPullback (p : Boundary.ValidatedPresentation)
    (x : p.shape.fan.Generators p.shape.labels.size) :
    (StructuralInput.refl p).generatorPullback x =
      p.contracted.embedGenerators (p.contracted.projectGenerators x) := by
  refine (generatorPullback_apply (StructuralInput.refl p) x).trans ?_
  exact congrArg p.contracted.embedGenerators
    (LinearEquiv.congr_fun (refl_pullbackEquiv p) (p.contracted.projectGenerators x))

/-- Exact composition in free-generator coordinates, with the matching intermediate presentation. -/
theorem comp_generatorPullback (a b : StructuralInput) (adjacent : b.source = a.target)
    (x : b.target.shape.fan.Generators b.target.shape.labels.size) :
    (a.comp b adjacent).generatorPullback x = a.generatorPullback
      (Eq.mp (congrArg (fun p : Boundary.ValidatedPresentation =>
        p.shape.fan.Generators p.shape.labels.size) adjacent) (b.generatorPullback x)) := by
  have intermediate (y : b.source.shape.fan.Generators b.source.shape.labels.size) :
      a.target.contracted.projectGenerators
        (Eq.mp (congrArg (fun p : Boundary.ValidatedPresentation =>
          p.shape.fan.Generators p.shape.labels.size) adjacent) y) =
        (LinearEquiv.piCongrLeft' ℤ (fun _ => ℤ)
          (finCongr (congrArg Boundary.ValidatedPresentation.rank adjacent)))
          (b.source.contracted.projectGenerators y) := by
    generalize a.target = target at adjacent ⊢
    subst target
    rfl
  refine (generatorPullback_apply (a.comp b adjacent) x).trans ?_
  have action := LinearEquiv.congr_fun (a.comp_pullbackEquiv b adjacent) (b.target.contracted.projectGenerators x)
  refine (congrArg a.source.contracted.embedGenerators action).trans ?_
  rw [a.generatorPullback_apply, intermediate, b.projectGenerators_generatorPullback]
  rfl

/-- The endpoints, signed boundary marking, and action on generator coefficients determine
all the data of a structural isometry. -/
theorem ext_generatorPullback {a b : StructuralInput}
    (source : a.source = b.source) (target : a.target = b.target) (marking : HEq a.marking b.marking)
    (action : HEq a.generatorPullback b.generatorPullback) : a = b := by
  apply StructuralInput.ext source target marking
  cases a with
  | mk s t rank size m A cert =>
    cases b with
    | mk s' t' rank' size' m' A' cert' =>
      dsimp only at source target
      subst s' t'
      apply heq_of_eq
      apply LinearEquiv.ext
      intro x
      have equal := LinearMap.congr_fun (eq_of_heq action) (t.contracted.embedGenerators x)
      let a : StructuralInput := ⟨s, t, rank, size, m, A, cert⟩
      let b : StructuralInput := ⟨s, t, rank', size', m', A', cert'⟩
      have left := a.generatorPullback_embedGenerators x
      have right := b.generatorPullback_embedGenerators x
      exact Function.LeftInverse.injective s.contracted.projectGenerators_embedGenerators
        (left.symm.trans (equal.trans right))

end ClusterFactorization.StructuralInput
