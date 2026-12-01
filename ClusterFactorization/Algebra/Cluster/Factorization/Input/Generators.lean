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

/-- Check a candidate action on the free toric and exceptional coefficients. The map must
act as a signed isometry on the contracted lattices and return the normalized source
representative on every input. The result retains both endpoints, the marking and the full map. -/
def validateGeneratorPullback (source target : Boundary.ValidatedPresentation)
    (size : target.shape.n = source.shape.n) (marking : BoundaryMarking source.shape.n)
    (G : target.shape.fan.Generators target.shape.labels.size →ₗ[ℤ]
      source.shape.fan.Generators source.shape.labels.size) :
    Except Error {a : StructuralInput // a.source = source ∧ a.target = target ∧
      HEq a.marking marking ∧ HEq a.generatorPullback G} :=
  let L := (source.shape.fan.reduce source.shape.labels.size).comp
    (G.comp (target.shape.fan.expand target.shape.labels.size))
  match checked : validateAuxiliaryMove source target.shape size marking L with
  | .error err => .error err
  | .ok out =>
    let targetEq := Boundary.ValidatedPresentation.ext out.property.2
    let types := congrArg₂ (fun (t s : Boundary.ValidatedPresentation) =>
      t.shape.fan.Generators t.shape.labels.size →ₗ[ℤ] s.shape.fan.Generators s.shape.labels.size)
      targetEq out.property.1
    let recovered := cast types out.val.generatorPullback
    if same : LinearMap.toMatrix' recovered = LinearMap.toMatrix' G then
      .ok ⟨out.val, out.property.1, targetEq, (validateAuxiliaryMove_sound checked).marking_eq,
        (cast_heq types out.val.generatorPullback).symm.trans
          (heq_of_eq (LinearMap.toMatrix'.injective same))⟩
    else
      .error .generatorPullbackMismatch

/-- The generator coordinates of a structural certificate are accepted and recover that
certificate exactly. Together with the result type this characterizes successful checking. -/
@[simp] theorem validateGeneratorPullback_generatorPullback (a : StructuralInput) :
    validateGeneratorPullback a.source a.target a.sameBoundarySize a.marking a.generatorPullback =
      .ok ⟨a, rfl, rfl, HEq.rfl, HEq.rfl⟩ := by
  let r := a.source.shape.fan.reduce a.source.shape.labels.size
  let e := a.target.shape.fan.expand a.target.shape.labels.size
  let L := r.comp (a.generatorPullback.comp e)
  have exactRestriction (x : Fin a.target.rank → ℤ) :
      L (a.target.contracted.embedding x) = a.source.contracted.embedding (a.pullbackEquiv x) := by
    change r (a.generatorPullback (e (a.target.contracted.embedding x))) = _
    rw [← a.target.contracted.embedGenerators_apply, a.generatorPullback_embedGenerators]
    exact a.source.contracted.reduce_embedGenerators _
  have verified := a.validateAuxiliaryMove_eq_ok rfl a.sameBoundarySize L exactRestriction
  unfold validateGeneratorPullback
  dsimp only
  split
  · rename_i err rejected
    change validateAuxiliaryMove a.source a.target.shape a.sameBoundarySize a.marking L = .error err at rejected
    rw [verified] at rejected
    cases rejected
  · rename_i out checked
    change validateAuxiliaryMove a.source a.target.shape a.sameBoundarySize a.marking L = .ok out at checked
    have same := Except.ok.inj (checked.symm.trans verified)
    subst out
    change (if h : LinearMap.toMatrix' a.generatorPullback = LinearMap.toMatrix' a.generatorPullback then _ else _) = _
    rw [dite_eq_left rfl]

end ClusterFactorization.StructuralInput
