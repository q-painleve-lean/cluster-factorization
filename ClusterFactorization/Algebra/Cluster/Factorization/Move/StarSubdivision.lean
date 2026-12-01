/-
Copyright (c) 2026 The ClusterFactorization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ClusterFactorization contributors
-/

module

public import ClusterFactorization.Algebra.Cluster.Factorization.Input.Admissibility
public import ClusterFactorization.Geometry.Toric.Algebraic.Lattice.StarSubdivision.Coordinates

import ClusterFactorization.Geometry.Toric.Algebraic.Lattice.Boundary.Coordinates.Restriction
import ClusterFactorization.Geometry.Toric.Algebraic.Lattice.Boundary.NumericalTransport

/-! # Validated moves for star subdivision and its inverse -/

public section

namespace ClusterFactorization.PresentationShape

/-- The recomputed pullback of a star subdivision at arbitrary contracted rank. -/
structure StructuralStarStep (source : Boundary.ValidatedPresentation)
    (edge : Fin source.shape.cycle.vertices.length) where
  /-- The checked structural pullback for the star subdivision. -/
  input : StructuralInput
  source_eq : input.source = source
  target_shape : input.target.shape = source.shape.starSubdivide edge
  marking_eq : input.marking = ⟨.preserving, ⟨0, input.source.shape.history.base_pos⟩⟩
  embedding_apply : ∀ x,
    (target_shape ▸ input.target.contracted :
      Boundary.Coordinates (source.shape.starSubdivide edge) input.target.rank).embedding x =
      source.shape.starInclusion edge (source.contracted.embedding (source_eq ▸ input.pullbackEquiv x))

theorem StructuralStarStep.hasIdentityMarking {source : Boundary.ValidatedPresentation}
    {edge : Fin source.shape.cycle.vertices.length} (step : StructuralStarStep source edge) :
    step.input.HasIdentityMarking :=
  step.input.hasIdentityMarking_iff.mpr step.marking_eq

/-- Every star subdivision of a validated presentation yields its exact contracted action. -/
def starStructuralStep (source : Boundary.ValidatedPresentation)
    (edge : Fin source.shape.cycle.vertices.length) : StructuralStarStep source edge := by
  let p := source.shape
  let q := p.starSubdivide edge
  let s := source.contracted
  let J := p.starInclusion edge
  have computed := p.starCoordinates_insert edge source.contraction_eq
  exact match checked : Boundary.coordinates q with
  | .error _ => False.elim (by
    obtain ⟨t, ht, _⟩ := computed
    rw [checked] at ht
    cases ht)
  | .ok ⟨rank, t⟩ => by
    have same : rank = source.rank := by
      obtain ⟨z, hz, _⟩ := computed
      rw [checked] at hz
      exact congrArg Sigma.fst (Except.ok.inj hz)
    subst rank
    have relations : s.boundaryClasses.map (Prod.map id J) = t.boundaryClasses ∧
        s.exceptional.map (Prod.map id J) ++ [(p.cycle.vertices.length, p.starSplitting edge (0, 1))] =
          t.exceptional := by
      obtain ⟨z, hz, rest⟩ := computed
      rw [checked] at hz
      cases Except.ok.inj hz
      exact rest
    let target : Boundary.ValidatedPresentation :=
      ⟨q, source.rank, t, checked, p.starSubdivide_hasRankTwoCharges edge source.chargesRankTwo⟩
    let R := s.extendEquivalence t J (p.starProjection edge) (p.starProjection_starInclusion edge)
      (p.starInclusion_pairing edge) (p.cycle.vertices.length, p.starSplitting edge (0, 1))
      (p.starInclusion_orthogonal edge) relations.2
    have embeds (x : Fin source.rank → ℤ) : t.embedding x = J (s.embedding (R.val x)) := by
      have h := R.property (R.val x)
      rwa [LinearEquiv.symm_apply_apply] at h
    have pairing (x y : Fin source.rank → ℤ) :
        s.gram.toBilin' (R.val x) (R.val y) = t.gram.toBilin' x y := by
      rw [← s.pairing, ← p.starInclusion_pairing edge, ← embeds x, ← embeds y, t.pairing]
    let marking : BoundaryMarking p.n := ⟨.preserving, ⟨0, p.history.base_pos⟩⟩
    have boundary (i : Fin q.n) : R.val (t.boundaryAt i) = s.boundaryAt (marking.vertices i) := by
      have matched := Boundary.coordinates_boundaryClasses_matching source.contraction_eq checked
        id J rfl (by simpa only [Prod.map_id, List.map_id] using relations.1.symm) i
      change t.embedding (t.boundaryAt i) = J (s.embedding (s.boundaryAt i)) at matched
      rw [embeds] at matched
      rw [show marking.vertices i = i from BoundaryMarking.vertices_preserving_zero _ i]
      have left : Function.LeftInverse (p.starProjection edge) J := p.starProjection_starInclusion edge
      exact (Function.LeftInverse.injective s.project_embed) (left.injective matched)
    let step := StructuralInput.ofLinearEquiv source target rfl rfl marking R.val pairing boundary
    refine ⟨step, rfl, rfl, rfl, fun x => ?_⟩
    change t.embedding x = J (s.embedding (step.pullbackEquiv x))
    rw [show step.pullbackEquiv = R.val from StructuralInput.ofLinearEquiv_pullbackEquiv]
    exact embeds x

/-- When a subdivision is erased, the independently checked action is the
inverse of its forward action in the specified bases. -/
theorem StructuralStarStep.validateInverse {source : Boundary.ValidatedPresentation}
    {edge : Fin source.shape.cycle.vertices.length} (s : StructuralStarStep source edge)
    (r : UnstarResult (source.shape.starSubdivide edge)
      (source.shape.fan.starSubdivideInserted (source.shape.rayOfVertex edge)))
    (restores : r.shape = source.shape) :
    let target := s.input.target
    let L : r.shape.LatticeCoordinates →ₗ[ℤ] target.shape.LatticeCoordinates :=
      Eq.ndrec (motive := fun q => r.shape.LatticeCoordinates →ₗ[ℤ] q.LatticeCoordinates)
        r.inclusion s.target_shape.symm
    StructuralInput.validateAuxiliaryMove target r.shape
      (r.n_eq.trans (congrArg PresentationShape.n s.target_shape.symm))
      ⟨.preserving, ⟨0, target.shape.history.base_pos⟩⟩ L =
      .ok ⟨s.input.symm, rfl, (congrArg Boundary.ValidatedPresentation.shape s.source_eq).trans restores.symm⟩ := by
  let forward := s.input
  let h := (congrArg Boundary.ValidatedPresentation.shape s.source_eq).trans restores.symm
  let L : r.shape.LatticeCoordinates →ₗ[ℤ] forward.target.shape.LatticeCoordinates :=
    Eq.ndrec (motive := fun q => r.shape.LatticeCoordinates →ₗ[ℤ] q.LatticeCoordinates) r.inclusion s.target_shape.symm
  have mark := forward.symm.hasIdentityMarking_iff.mp
    (forward.symm_hasIdentityMarking s.hasIdentityMarking)
  change StructuralInput.validateAuxiliaryMove forward.target r.shape _ _ L = .ok ⟨forward.symm, rfl, h⟩
  refine (congrArg (fun m => StructuralInput.validateAuxiliaryMove forward.target r.shape _ m L) mark.symm).trans ?_
  refine forward.symm.validateAuxiliaryMove_eq_ok h _ L ?_
  intro x
  apply (LinearEquiv.cast (R := ℤ) (M := fun p : PresentationShape => p.LatticeCoordinates) s.target_shape).injective
  have cast_output {p q r : PresentationShape} (same : q = r)
      (J : p.LatticeCoordinates →ₗ[ℤ] r.LatticeCoordinates) (z : p.LatticeCoordinates) :
      (LinearEquiv.cast (R := ℤ) (M := fun p : PresentationShape => p.LatticeCoordinates) same)
        ((Eq.ndrec (motive := fun t => p.LatticeCoordinates →ₗ[ℤ] t.LatticeCoordinates) J same.symm) z) = J z := by
    subst r
    rfl
  have cast_input {p q r : PresentationShape} (same : p = q)
      (J : p.LatticeCoordinates →ₗ[ℤ] r.LatticeCoordinates) (z : q.LatticeCoordinates) :
      J (same.symm ▸ z) =
        (Eq.ndrec (motive := fun t => t.LatticeCoordinates →ₗ[ℤ] r.LatticeCoordinates) J same) z := by
    subst q
    rfl
  have cast_embedded {b : Boundary.ValidatedPresentation} {p : PresentationShape}
      (same : b = source) (hp : p = source.shape) (x : Fin b.rank → ℤ) :
      (((congrArg Boundary.ValidatedPresentation.shape same).trans hp.symm) ▸ b.contracted :
        Boundary.Coordinates p b.rank).embedding x =
      hp.symm ▸ source.contracted.embedding (same ▸ x) := by
    subst b p
    rfl
  have cast_embedding {p q : PresentationShape} {d : ℕ} (same : p = q) (c : Boundary.Coordinates p d)
      (x : Fin d → ℤ) :
      (LinearEquiv.cast (R := ℤ) (M := fun p : PresentationShape => p.LatticeCoordinates) same) (c.embedding x) =
      (same ▸ c : Boundary.Coordinates q d).embedding x := by
    subst q
    rfl
  let z := (h ▸ forward.symm.target.contracted : Boundary.Coordinates r.shape forward.source.rank).embedding x
  let old := source.contracted.embedding (s.source_eq ▸ x)
  have included : r.inclusion z = source.shape.starInclusion edge old :=
    (congrArg r.inclusion (cast_embedded s.source_eq restores x)).trans
      ((cast_input restores r.inclusion old).trans
        (LinearMap.congr_fun (r.inclusion_of_star source.shape edge restores) old))
  let t := (s.target_shape ▸ forward.target.contracted :
    Boundary.Coordinates (source.shape.starSubdivide edge) forward.target.rank)
  have inverse : (s.target_shape ▸ forward.target.contracted :
      Boundary.Coordinates (source.shape.starSubdivide edge) forward.target.rank).embedding
      (forward.symm.pullbackEquiv x) = source.shape.starInclusion edge old := by
    let lift (y : Fin forward.source.rank → ℤ) := source.shape.starInclusion edge
      (source.contracted.embedding (s.source_eq ▸ y))
    exact (congrArg t.embedding (LinearEquiv.congr_fun forward.symm_pullbackEquiv x)).trans
      ((s.embedding_apply (forward.pullbackEquiv.symm x)).trans
        (congrArg lift (forward.pullbackEquiv.apply_symm_apply x)))
  exact (cast_output s.target_shape r.inclusion z).trans
    (included.trans (inverse.symm.trans (cast_embedding s.target_shape _ _).symm))

/-- Subdivision identifies the numerical monoids on the two specified lattices. -/
theorem StructuralStarStep.admissible {source : Boundary.ValidatedPresentation}
    {edge : Fin source.shape.cycle.vertices.length} (s : StructuralStarStep source edge) :
    s.input.Admissible := by
  obtain ⟨input, source_eq, target_shape, _, embeds⟩ := s
  subst source
  apply input.admissible_of_numericalMonoid
  intro x
  rw [input.target.contracted.mem_numericalMonoid_iff_embedding,
    input.source.contracted.mem_numericalMonoid_iff_embedding]
  have cast {p q : PresentationShape} {d : ℕ} (same : p = q) (c : Boundary.Coordinates p d)
      (x : Fin d → ℤ) :
      c.embedding x ∈ p.numericalMonoid ↔
        (same ▸ c : Boundary.Coordinates q d).embedding x ∈ q.numericalMonoid := by
    subst q
    rfl
  refine (cast target_shape input.target.contracted x).trans ?_
  let p := input.source.shape
  let y := input.source.contracted.embedding (input.pullbackEquiv x)
  have relation : (target_shape ▸ input.target.contracted :
      Boundary.Coordinates (p.starSubdivide edge) input.target.rank).embedding x = p.starInclusion edge y := embeds x
  rw [relation]
  change p.starInclusion edge y ∈ (p.starSubdivide edge).numericalMonoid ↔ y ∈ p.numericalMonoid
  constructor
  · intro mem
    rw [← p.starProjection_numericalMonoid edge]
    exact ⟨_, mem, p.starProjection_starInclusion edge y⟩
  · intro mem
    exact p.starInclusion_numericalMonoid_le edge ⟨_, mem, rfl⟩

end ClusterFactorization.PresentationShape
