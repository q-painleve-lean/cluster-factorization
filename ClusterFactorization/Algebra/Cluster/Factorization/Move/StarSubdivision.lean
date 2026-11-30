/-
Copyright (c) 2026 The ClusterFactorization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ClusterFactorization contributors
-/

module

public import ClusterFactorization.Algebra.Cluster.Factorization.Input.Basic
public import ClusterFactorization.Geometry.Toric.Algebraic.Lattice.StarSubdivision.Coordinates

import ClusterFactorization.Geometry.Toric.Algebraic.Lattice.Boundary.Coordinates.Restriction

/-! # Validated moves for star subdivision and its inverse -/

public section

namespace ClusterFactorization.PresentationShape

/-- Check the pullback from the coarser minimal lattice to the original one. -/
@[expose] def UnstarResult.validatePullback {p : PresentationShape} {q : Fin p.fan.rays.size}
    (r : UnstarResult p q) : Except InputError ValidInput :=
  ValidInput.validatePreservingStep p r.shape r.n_eq r.inclusion


/-- A star subdivision of a checked presentation, with its restriction to the standard lattice. -/
structure StarStep (source : CoordinateData) (edge : Fin source.shape.cycle.vertices.length) where
  input : ValidInput
  source_eq : input.source = source
  target_shape : input.target.shape = source.shape.starSubdivide edge
  marking_eq : input.marking = ⟨.preserving, ⟨0, input.source.shape.history.base_pos⟩⟩
  embedding_apply : ∀ x,
    (target_shape ▸ input.target.contracted : Boundary.Coordinates (source.shape.starSubdivide edge) 10).embedding
      x = source.shape.starInclusion edge (source.contracted.embedding (input.pullbackEquiv x))

private def starMinimalOfCoordinates (source : CoordinateData) (edge : Fin source.shape.cycle.vertices.length)
    (target : { c : CoordinateData // c.shape = source.shape.starSubdivide edge })
    (related : let p := source.shape
      let s := source.contracted
      let t : Boundary.Coordinates (p.starSubdivide edge) 10 := target.property ▸ target.val.contracted
      s.boundaryClasses.map (Prod.map id (p.starInclusion edge)) = t.boundaryClasses ∧
        s.exceptional.map (Prod.map id (p.starInclusion edge)) ++ [(p.cycle.vertices.length, p.starSplitting edge (0, 1))] =
          t.exceptional) : StarStep source edge := by
  let p := source.shape
  let s := source.contracted
  let t : Boundary.Coordinates (p.starSubdivide edge) 10 := target.property ▸ target.val.contracted
  let R := s.extendEquivalence t (p.starInclusion edge) (p.starProjection edge)
    (p.starProjection_starInclusion edge) (p.starInclusion_pairing edge)
    (p.cycle.vertices.length, p.starSplitting edge (0, 1)) (p.starInclusion_orthogonal edge) related.2
  let L := R.val
  have hn : target.val.shape.n = source.shape.n := by rw [target.property]; rfl
  let marking : BoundaryMarking source.shape.n := ⟨.preserving, ⟨0, source.shape.history.base_pos⟩⟩
  have hPairing (x y : Fin 10 → ℤ) :
      source.contracted.gram.toBilin' (L x) (L y) = target.val.contracted.gram.toBilin' x y := by
    rw [← target.val.contracted.gram_castShape target.property]
    change s.gram.toBilin' (R.val x) (R.val y) = t.gram.toBilin' x y
    rw [← s.pairing, ← p.starInclusion_pairing edge, ← R.property (R.val x), ← R.property (R.val y),
      LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply, t.pairing]
  have hBoundary (j : Fin target.val.shape.n) :
      L (target.val.boundary j) = source.boundary (marking.vertices (finCongr hn j)) := by
    have he : R.val.symm (source.boundary (finCongr hn j)) = target.val.boundary j := by
      apply (Function.LeftInverse.injective t.project_embed)
      rw [R.property]
      exact (source.boundaryEmbedding_of_inclusion target.val rfl target.property hn
        (p.starInclusion edge) related.1 j).symm
    have h := congrArg R.val he
    rw [LinearEquiv.apply_symm_apply] at h
    simpa only [marking, BoundaryMarking.vertices_preserving_zero] using h.symm
  let step := ValidInput.ofLinearEquiv source target.val hn marking L hPairing hBoundary
  have hs : step.source = source := ValidInput.ofLinearEquiv_source
  have ht : step.target = target.val := ValidInput.ofLinearEquiv_target
  have hL : step.pullbackEquiv = L := ValidInput.ofLinearEquiv_pullbackEquiv
  refine ⟨step, hs, (congrArg CoordinateData.shape ht).trans target.property, ?_, fun x => ?_⟩
  · have zero_marking (a b : CoordinateData) (same : a = b) :
        HEq (⟨.preserving, ⟨0, a.shape.history.base_pos⟩⟩ : BoundaryMarking a.shape.n)
          (⟨.preserving, ⟨0, b.shape.history.base_pos⟩⟩ : BoundaryMarking b.shape.n) := by
      subst b
      rfl
    exact eq_of_heq (ValidInput.ofLinearEquiv_marking.trans (zero_marking source step.source hs.symm))
  · rw [CoordinateData.contracted_cast_of_eq ht target.property, hL]
    have hEmbed := R.property (R.val x)
    rw [LinearEquiv.symm_apply_apply] at hEmbed
    exact hEmbed

/-- Subdivide a presentation with standard coordinates and transport its minimal pullback. -/
def starStep (source : CoordinateData) (edge : Fin source.shape.cycle.vertices.length) : StarStep source edge := by
  let p := source.shape
  have transported := p.starCoordinates_transport edge ⟨source, rfl⟩
  exact match ht : (p.starSubdivide edge).coordinatesWithShape with
  | .error _ => False.elim (by
      obtain ⟨_, success, _⟩ := transported
      rw [ht] at success
      cases success)
  | .ok target => starMinimalOfCoordinates source edge target (by
      obtain ⟨out, success, relation⟩ := transported
      rw [ht] at success
      exact (Except.ok.inj success).symm ▸ relation)

/-- Compute the pullback of a star subdivision in the two standard minimal bases. -/
def validateStar (p : PresentationShape) (edge : Fin p.cycle.vertices.length) : Except InputError ValidInput :=
  match p.coordinatesWithShape with
  | .error e => .error (.source e)
  | .ok source => .ok (starStep source.val (source.property.symm ▸ edge)).input

/-- A star subdivision of a presentation with standard coordinates always has a minimal pullback. -/
theorem validateStar_succeeds (p : PresentationShape) (edge : Fin p.cycle.vertices.length)
    {source : { c : CoordinateData // c.shape = p }} (hs : p.coordinatesWithShape = .ok source) :
    ∃ step, p.validateStar edge = .ok step := by
  unfold validateStar
  split
  · rename_i err h
    rw [h] at hs
    cases hs
  · exact ⟨_, rfl⟩

/-- The general inverse-star checker computes the inverse of the certified forward action
when erasing the most recent subdivision. -/
theorem UnstarResult.validatePullback_of_star (source : CoordinateData)
    (edge : Fin source.shape.cycle.vertices.length)
    (r : UnstarResult (source.shape.starSubdivide edge)
      (source.shape.fan.starSubdivideInserted (source.shape.rayOfVertex edge))) (restores : r.shape = source.shape) :
    r.validatePullback = .ok (starStep source edge).input.symm := by
  let p := source.shape
  let q := p.starSubdivide edge
  let step := starStep source edge
  let forward := step.input
  let inverse := forward.symm
  have hn : inverse.source = forward.target := forward.symm_source
  have ht : inverse.target = source := forward.symm_target.trans step.source_eq
  have hq : inverse.source.shape = q := (congrArg CoordinateData.shape hn).trans step.target_shape
  have hp : inverse.target.shape = r.shape := (congrArg CoordinateData.shape ht).trans restores.symm
  unfold validatePullback
  apply inverse.validatePreservingStep_eq_ok hq hp r.n_eq
    (forward.symm_marking_of_preserving_zero step.marking_eq)
  intro z
  rw [CoordinateData.contracted_cast_of_eq hn step.target_shape, ValidInput.symm_pullbackEquiv]
  rw [step.embedding_apply, LinearEquiv.apply_symm_apply]
  rw [CoordinateData.contracted_cast_of_eq ht restores.symm]
  have compat (t : PresentationShape) (h : t = p)
      (L : t.LatticeCoordinates →ₗ[ℤ] q.LatticeCoordinates) :
      L ((h.symm ▸ source.contracted : Boundary.Coordinates t 10).embedding z) =
        (Eq.ndrec (motive := fun s : PresentationShape => s.LatticeCoordinates →ₗ[ℤ] q.LatticeCoordinates)
          L h) (source.contracted.embedding z) := by
    subst t
    rfl
  rw [compat r.shape restores, r.inclusion_of_star p edge restores]

end ClusterFactorization.PresentationShape
