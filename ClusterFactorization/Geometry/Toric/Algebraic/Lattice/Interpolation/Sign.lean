/-
Copyright (c) 2026 The ClusterFactorization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ClusterFactorization contributors
-/

module

public import ClusterFactorization.Geometry.Toric.Algebraic.Lattice.Interpolation.Plane
public import ClusterFactorization.Geometry.Toric.Algebraic.Lattice.Interpolation.NumericalMonoid
public import ClusterFactorization.Geometry.Toric.Algebraic.Lattice.Boundary.Coordinates.Presentation
public import ClusterFactorization.Geometry.Toric.Algebraic.Lattice.Boundary.PositiveCone

import ClusterFactorization.Geometry.Toric.Algebraic.Lattice.Boundary.NumericalTransport
import ClusterFactorization.Geometry.Toric.Algebraic.Lattice.Interpolation.ExceptionalCount
import Mathlib.Tactic.Abel

/-! # The sign of a numerical class from its plane degree -/

public section

namespace ClusterFactorization.Descent

/-- The total transform of the line is a nonnegative sum of boundary and interior marks. -/
theorem planeLine_mem_numericalMonoid (p : PresentationShape) (path : Fan.StarPath planeFan p.fan) :
    planePathClass p path 1 (fun _ => 0) (fun _ => 0) ∈ p.numericalMonoid := by
  rw [planePathClass_line_eq_pullback, ← plane_toricBoundary_eq_line p.labels.size planeFan.first]
  exact path.pullback_toricBoundary_mem p.labels.size _ (p.toricBoundary_mem_numericalMonoid) _

/-- The line pairs nonnegatively with every class in the numerical monoid. -/
theorem planeDegree_nonnegative_on_numericalMonoid (p : PresentationShape) (path : Fan.StarPath planeFan p.fan)
    {x : p.LatticeCoordinates} (mem : x ∈ p.numericalMonoid) : 0 ≤ planeDegree p path x := by
  have nonneg := p.numericalMonoid_le_nonneg (planeDegree p path) (by
    intro j
    cases j with
    | inl u => rw [p.latticeMark_boundary]; exact planeDegree_boundary_nonneg p path u
    | inr i => rw [p.latticeMark_exceptional, planeDegree_exceptional])
    (by
      intro y hy
      rw [planeDegree_apply, planePathClass_line_eq_pullback,
        ← plane_toricBoundary_eq_line p.labels.size planeFan.first]
      have symm := Matrix.isSymm_toBilin'_iff_isSymm.mpr (p.fan.gram_isSymm p.labels.size)
      rw [symm.eq]
      let L := (p.fan.gram p.labels.size).toBilin' y
      let S := (AddSubmonoid.nonneg ℤ).comap L.toAddMonoidHom
      have toric (u : Fin p.fan.rays.size) : p.fan.toricBoundary p.labels.size u ∈ S := by
        change 0 ≤ L (p.fan.toricBoundary p.labels.size u)
        rw [p.toricBoundary_eq_boundary_add_exceptional, map_add, map_sum]
        apply add_nonneg
        · simpa only [p.latticeMark_boundary] using hy (.inl u)
        · apply Finset.sum_nonneg
          intro i _
          simpa only [p.latticeMark_exceptional] using hy (.inr i)
      exact path.pullback_toricBoundary_mem p.labels.size S toric planeFan.first)
  exact nonneg mem

/-- Every class of nonnegative degree having equal self-intersection and canonical
intersection belongs to the numerical monoid. -/
theorem planePath_mem_numericalMonoid_of_square_eq_canonical (p : PresentationShape) (path : Fan.StarPath planeFan p.fan)
    (d : ℤ) (corners : Fin path.edges.length → ℤ) (labels : Fin p.labels.size → ℤ)
    (nonnegative : 0 ≤ d) (numerical : let x := planePathClass p path d corners labels
      let B := (p.fan.gram p.labels.size).toBilin'
      B x x = B p.canonicalClass x) :
    planePathClass p path d corners labels ∈ p.numericalMonoid := by
  have count := planePath_interpolation_count p path d corners labels numerical
  let deg := d.toNat
  have cast : (deg : ℤ) = d := Int.toNat_of_nonneg nonnegative
  rw [← cast]
  unfold planePathClass
  apply interpolation_mem_numericalMonoid p _ deg labels
  exact planePath_interpolation_budget p path deg corners labels (by rw [cast]; exact count)

/-- The side of nonnegative plane degree belongs to the numerical monoid for a class with equal
self-intersection and canonical intersection, including numerical exceptional classes. -/
theorem planePath_numerical_side (p : PresentationShape) (path : Fan.StarPath planeFan p.fan)
    (d : ℤ) (corners : Fin path.edges.length → ℤ) (labels : Fin p.labels.size → ℤ)
    (numerical : let x := planePathClass p path d corners labels
      let B := (p.fan.gram p.labels.size).toBilin'
      B x x = B p.canonicalClass x) :
    let x := planePathClass p path d corners labels
    (0 ≤ d ∧ x ∈ p.numericalMonoid) ∨
      (0 ≤ -3 - d ∧ p.canonicalClass - x ∈ p.numericalMonoid) := by
  have count := planePath_interpolation_count p path d corners labels numerical
  rcases interpolation_count_degree_sign (Sum.elim corners labels) d count with hd | hd
  · exact Or.inl ⟨hd, planePath_mem_numericalMonoid_of_square_eq_canonical p path
      d corners labels hd numerical⟩
  · right
    refine ⟨hd, ?_⟩
    let x := planePathClass p path d corners labels
    let B := (p.fan.gram p.labels.size).toBilin'
    have symmetric := Matrix.isSymm_toBilin'_iff_isSymm.mpr (p.fan.gram_isSymm p.labels.size)
    have complement : B (p.canonicalClass - x) (p.canonicalClass - x) =
        B p.canonicalClass (p.canonicalClass - x) := by
      simp only [map_sub, LinearMap.sub_apply]
      rw [symmetric.eq x p.canonicalClass, show B x x = B p.canonicalClass x from numerical]
      abel
    have coordinates : p.canonicalClass - x =
        planePathClass p path (-3 - d) (fun i => -1 - corners i) (fun i => -1 - labels i) := by
      dsimp only [x]
      rw [canonicalClass_planePath p path, planePathClass_sub]
    change p.canonicalClass - x ∈ _
    rw [coordinates]
    rw [coordinates] at complement
    exact planePath_mem_numericalMonoid_of_square_eq_canonical p path _ _ _ hd complement

/-- On a plane refinement, membership in the numerical monoid for an equal-square-and-canonical-degree
class is exactly its nonnegative plane-degree side. -/
theorem mem_numericalMonoid_iff_planeDegree_nonneg (p : PresentationShape) (path : Fan.StarPath planeFan p.fan)
    (x : p.LatticeCoordinates)
    (numerical : let B := (p.fan.gram p.labels.size).toBilin'
      B x x = B p.canonicalClass x) :
    x ∈ p.numericalMonoid ↔ 0 ≤ planeDegree p path x := by
  refine ⟨planeDegree_nonnegative_on_numericalMonoid p path, ?_⟩
  obtain ⟨d, corners, labels, rfl⟩ := exists_planePathClass p path x
  rw [planeDegree_class]
  exact fun hd => planePath_mem_numericalMonoid_of_square_eq_canonical p path d corners labels hd numerical

/-- The total transform of the plane line lies in the numerical positive component. -/
theorem planeLine_mem_positiveCone (p : PresentationShape) (path : Fan.StarPath planeFan p.fan) :
    planePathClass p path 1 (fun _ => 0) (fun _ => 0) ∈
      LinearMap.BilinForm.positiveCone (p.fan.gram p.labels.size).toBilin' p.numericalMonoid := by
  let A := planePathClass p path 1 (fun _ => 0) (fun _ => 0)
  have square : 0 < (p.fan.gram p.labels.size).toBilin' A A := by
    change 0 < (p.fan.gram p.labels.size).toBilin'
      (planePathClass p path 1 (fun _ => 0) (fun _ => 0))
      (planePathClass p path 1 (fun _ => 0) (fun _ => 0))
    rw [planePathClass_pairing]
    simp
  rw [LinearMap.BilinForm.mem_positiveCone, LinearMap.BilinForm.positiveOrientation_def]
  exact ⟨square, A, planeLine_mem_numericalMonoid p path, square, square⟩

/-- A class in the chosen positive component has strictly positive degree in any plane basis. -/
theorem planeDegree_pos_of_mem_positiveCone (p : PresentationShape) (path : Fan.StarPath planeFan p.fan)
    (x : p.LatticeCoordinates) (hx : x ∈ LinearMap.BilinForm.positiveCone
      (p.fan.gram p.labels.size).toBilin' p.numericalMonoid) :
    0 < planeDegree p path x := by
  let A := planePathClass p path 1 (fun _ => 0) (fun _ => 0)
  let B := (p.fan.gram p.labels.size).toBilin'
  have ⟨square, orientation⟩ := (LinearMap.BilinForm.mem_positiveCone _ _ _).mp hx
  have ⟨A_square, _⟩ :=
    (LinearMap.BilinForm.mem_positiveCone _ _ _).mp (planeLine_mem_positiveCone p path)
  have nonnegative (y : p.LatticeCoordinates) (hy : y ∈ p.numericalMonoid) : 0 ≤ B A y := by
    rw [← planeDegree_apply p path y]
    exact planeDegree_nonnegative_on_numericalMonoid p path hy
  rw [planeDegree_apply]
  exact (p.positiveOrientation_iff_pairing A x (planeLine_mem_numericalMonoid p path)
    A_square nonnegative square.le).mp orientation

end ClusterFactorization.Descent

namespace ClusterFactorization.PresentationShape

open Descent

private abbrev PlaneDegreeCriterion (p : PresentationShape)
    (degree : p.LatticeCoordinates →ₗ[ℤ] ℤ) : Prop :=
  ∀ (x : p.LatticeCoordinates),
    let B := (p.fan.gram p.labels.size).toBilin'
    B x x = B p.canonicalClass x →
      (x ∈ p.numericalMonoid ↔ 0 ≤ degree x) ∧
        (x ∈ p.numericalMonoid ∨ p.canonicalClass - x ∈ p.numericalMonoid)

private theorem planeDegree_commonPlaneDegree (p : PresentationShape) (path : Fan.StarPath planeFan p.fan) :
    PlaneDegreeCriterion p (planeDegree p path) := by
  intro x _ same
  refine ⟨mem_numericalMonoid_iff_planeDegree_nonneg p path x same, ?_⟩
  obtain ⟨d, corners, labels, rfl⟩ := exists_planePathClass p path x
  rcases planePath_numerical_side p path d corners labels same with positive | negative
  · exact Or.inl positive.2
  · exact Or.inr negative.2

private theorem commonPlaneDegree_of_frame (p : PresentationShape) {f : Fan} (e : Fan.FrameChange f p.fan)
    (degree : (p.inFrame e).LatticeCoordinates →ₗ[ℤ] ℤ)
    (tested : PlaneDegreeCriterion (p.inFrame e) degree) :
    PlaneDegreeCriterion p (degree.comp (p.inFramePullback e).symm.toLinearMap) := by
  intro x _ same
  let q := p.inFrame e
  let L := p.inFramePullback e
  let image := L.symm x
  have numerical : (f.gram q.labels.size).toBilin' image image =
      (f.gram q.labels.size).toBilin' q.canonicalClass image := by
    rw [← p.inFramePullback_pairing e image image, ← p.inFramePullback_pairing e q.canonicalClass image]
    change (p.fan.gram p.labels.size).toBilin' (L image) (L image) =
      (p.fan.gram p.labels.size).toBilin' (L q.canonicalClass) (L image)
    rw [show L image = x from L.apply_symm_apply x]
    exact (p.inFramePullback_canonical e).symm ▸ same
  have membership (y : q.LatticeCoordinates) :
      y ∈ q.numericalMonoid ↔ L y ∈ p.numericalMonoid := by
    rw [← p.inFramePullback_numericalMonoid e]
    refine ⟨fun mem => ⟨y, mem, rfl⟩, ?_⟩
    rintro ⟨z, mem, eq⟩
    exact (L.injective eq) ▸ mem
  obtain ⟨sign, alternatives⟩ := tested image numerical
  have cancels : L image = x := L.apply_symm_apply x
  refine ⟨?_, ?_⟩
  · have eq := membership image
    rw [cancels] at eq
    exact eq.symm.trans sign
  · refine alternatives.imp (fun mem => cancels ▸ (membership image).mp mem) ?_
    intro other
    have mem := (membership (q.canonicalClass - image)).mp other
    simpa only [map_sub, cancels, show L q.canonicalClass = p.canonicalClass from p.inFramePullback_canonical e]
      using mem

private theorem commonPlaneDegree_of_star (p : PresentationShape) (i : Fin p.cycle.vertices.length)
    (degree : (p.starSubdivide i).LatticeCoordinates →ₗ[ℤ] ℤ)
    (tested : PlaneDegreeCriterion (p.starSubdivide i) degree) :
    PlaneDegreeCriterion p (degree.comp (p.starInclusion i)) := by
  intro x _ same
  let q := p.starSubdivide i
  let J := p.starInclusion i
  let P := p.starProjection i
  let image := J x
  let B := (p.fan.gram p.labels.size).toBilin'
  let Q := (q.fan.gram q.labels.size).toBilin'
  have numerical : Q image image = Q q.canonicalClass image := by
    change Q (J x) (J x) = Q q.canonicalClass (J x)
    rw [p.starInclusion_pairing i, ← p.starSplitting_canonicalClass i, p.starInclusion_apply i x,
      p.starSplitting_pairing i]
    simpa only [mul_zero, sub_zero] using same
  have projected (y : q.LatticeCoordinates) (h : y ∈ q.numericalMonoid) :
      P y ∈ p.numericalMonoid := by
    rw [← p.starProjection_numericalMonoid i]
    exact ⟨y, h, rfl⟩
  have canonicalProjection : P q.canonicalClass = p.canonicalClass := by
    change p.starProjection i q.canonicalClass = p.canonicalClass
    rw [← p.starSplitting_canonicalClass i, p.starProjection_starSplitting i]
  have cancels : P image = x := p.starProjection_starInclusion i x
  have membership : x ∈ p.numericalMonoid ↔ image ∈ q.numericalMonoid := by
    exact ⟨fun h => p.starInclusion_numericalMonoid_le i ⟨x, h, rfl⟩,
      fun h => cancels ▸ projected image h⟩
  obtain ⟨sign, alternatives⟩ := tested image numerical
  refine ⟨membership.trans sign, alternatives.imp membership.mpr ?_⟩
  intro effective
  have h := projected (q.canonicalClass - image) effective
  rw [map_sub, canonicalProjection, cancels] at h
  exact h

private def degreeAlongPath {f g : Fan} (path : Fan.StarPath f g)
    (endpoint : ∀ q : PresentationShape, q.fan = g → q.LatticeCoordinates →ₗ[ℤ] ℤ) :
    ∀ p : PresentationShape, p.fan = f → p.LatticeCoordinates →ₗ[ℤ] ℤ :=
  match path with
  | .nil _ => endpoint
  | .cons i rest => fun p same =>
    let j := p.rayOfVertex.symm (finCongr (congrArg (fun fan : Fan => fan.rays.size) same).symm i)
    let q := p.starSubdivide j
    have next : q.fan = _ := by
      subst same
      exact congrArg p.fan.starSubdivide (p.rayOfVertex.apply_symm_apply i)
    (degreeAlongPath rest endpoint q next).comp (p.starInclusion j)

private theorem degreeAlongPath_spec {f g : Fan} (path : Fan.StarPath f g)
    (endpoint : ∀ q : PresentationShape, q.fan = g → q.LatticeCoordinates →ₗ[ℤ] ℤ)
    (tested : ∀ q same, PlaneDegreeCriterion q (endpoint q same)) :
    ∀ p same, PlaneDegreeCriterion p (degreeAlongPath path endpoint p same) := by
  induction path with
  | nil => exact tested
  | @cons f g i rest ih =>
    intro p hf
    subst f
    let edge := p.rayOfVertex.symm i
    have eq : (p.starSubdivide edge).fan = p.fan.starSubdivide i :=
      congrArg p.fan.starSubdivide (p.rayOfVertex.apply_symm_apply i)
    exact commonPlaneDegree_of_star p edge (degreeAlongPath rest endpoint (p.starSubdivide edge) eq)
      (ih endpoint tested (p.starSubdivide edge) eq)

/-- Compute the plane degree of the orthogonal inclusion in a common plane refinement. -/
def commonPlaneDegree (p : PresentationShape) : p.LatticeCoordinates →ₗ[ℤ] ℤ :=
  let common := p.fan.commonRefinement planeFan
  degreeAlongPath common.leftPath (fun q same =>
    let e : Fan.FrameChange common.right q.fan := same.symm ▸ common.frame
    (planeDegree (q.inFrame e) common.rightPath).comp (q.inFramePullback e).symm.toLinearMap) p rfl

/-- The nonnegative degree side belongs to the numerical monoid. -/
theorem commonPlaneDegree_spec (p : PresentationShape)
    (x : p.LatticeCoordinates)
    (numerical : let B := (p.fan.gram p.labels.size).toBilin'
      B x x = B p.canonicalClass x) :
    (x ∈ p.numericalMonoid ↔ 0 ≤ p.commonPlaneDegree x) ∧
      (x ∈ p.numericalMonoid ∨ p.canonicalClass - x ∈ p.numericalMonoid) := by
  let common := p.fan.commonRefinement planeFan
  let endpoint (q : PresentationShape) (same : q.fan = common.left) :=
    let e : Fan.FrameChange common.right q.fan := same.symm ▸ common.frame
    (planeDegree (q.inFrame e) common.rightPath).comp (q.inFramePullback e).symm.toLinearMap
  have terminal (q : PresentationShape) (same : q.fan = common.left) :
      PlaneDegreeCriterion q (endpoint q same) := by
    let e : Fan.FrameChange common.right q.fan := same.symm ▸ common.frame
    let z := q.inFrame e
    exact commonPlaneDegree_of_frame q e (planeDegree z common.rightPath)
      (planeDegree_commonPlaneDegree z common.rightPath)
  exact degreeAlongPath_spec common.leftPath endpoint terminal p rfl x numerical

end ClusterFactorization.PresentationShape

namespace ClusterFactorization.Boundary.ValidatedPresentation

/-- The common plane degree evaluated on the orthogonal representative of the specified class. -/
def commonPlaneDegree (p : ValidatedPresentation) : (Fin p.rank → ℤ) →ₗ[ℤ] ℤ :=
  p.shape.commonPlaneDegree.comp p.contracted.embedding

/-- The common plane degree selects membership in the numerical monoid of the specified lattice. -/
theorem commonPlaneDegree_spec (p : ValidatedPresentation)
    (x : Fin p.rank → ℤ) (numerical : let B := p.contracted.gram.toBilin'
      B x x = B (-p.boundarySum) x) :
    (x ∈ p.contracted.numericalMonoid ↔ 0 ≤ p.commonPlaneDegree x) ∧
      (x ∉ p.contracted.numericalMonoid ↔ -p.boundarySum - x ∈ p.contracted.numericalMonoid) := by
  let s := p.contracted
  let e := s.embedding x
  let B := (p.shape.fan.gram p.shape.labels.size).toBilin'
  have aux : B e e = B p.shape.canonicalClass e := by
    change (p.shape.fan.gram p.shape.labels.size).toBilin' (s.embedding x) (s.embedding x) =
      (p.shape.fan.gram p.shape.labels.size).toBilin' p.shape.canonicalClass (s.embedding x)
    rw [s.pairing, s.projection_pairing, p.projection_canonicalClass]
    exact numerical
  obtain ⟨sign, alternatives⟩ := p.shape.commonPlaneDegree_spec e aux
  let membership := s.mem_numericalMonoid_iff_embedding x
  refine ⟨membership.trans sign, ?_⟩
  have one_side : x ∈ s.numericalMonoid ∨ -p.boundarySum - x ∈ s.numericalMonoid := by
    refine alternatives.imp membership.mpr ?_
    intro other
    have mem := s.projection_mem_numericalMonoid other
    change s.projection (p.shape.canonicalClass - s.embedding x) ∈ _ at mem
    rw [map_sub, s.project_embed, p.projection_canonicalClass] at mem
    exact mem
  obtain ⟨A, _, _, nonnegative_aux, positive_boundary⟩ := p.shape.exists_numericalClass_positiveSquare
  let H := s.gram.toBilin' (s.projection A)
  have nonnegative (y : Fin p.rank → ℤ) (mem : y ∈ s.numericalMonoid) : 0 ≤ H y := by
    change 0 ≤ s.gram.toBilin' (s.projection A) y
    rw [← s.projection_pairing]
    exact nonnegative_aux (s.embedding y) ((s.mem_numericalMonoid_iff_embedding y).mp mem)
  have negative : H (-p.boundarySum) < 0 := by
    change s.gram.toBilin' (s.projection A) (-p.boundarySum) < 0
    rw [map_neg, neg_lt_zero, ← s.projection_pairing]
    exact (coordinates_identities p.contraction_eq).embedding_delta.symm ▸ positive_boundary
  change x ∉ s.numericalMonoid ↔ -p.boundarySum - x ∈ s.numericalMonoid
  refine ⟨one_side.resolve_left, fun opposite mem => ?_⟩
  have current := nonnegative x mem
  have complement := nonnegative (-p.boundarySum - x) opposite
  rw [map_sub] at complement
  omega

/-- The positive numerical exceptional set is decided by the two intersection
conditions and the computed degree. -/
theorem positiveNumericalExceptionals_eq (p : ValidatedPresentation)
    :
    let B := p.contracted.gram.toBilin'
    LinearMap.BilinForm.positiveNumericalExceptionals B (-p.boundarySum) (p.contracted.numericalMonoid) =
      {x | B x x = -1 ∧ B (-p.boundarySum) x = -1 ∧ 0 ≤ p.commonPlaneDegree x} := by
  ext x
  rw [LinearMap.BilinForm.mem_positiveNumericalExceptionals]
  change (_ ∧ _ ∧ x ∈ p.contracted.numericalMonoid) ↔ (_ ∧ _ ∧ 0 ≤ p.commonPlaneDegree x)
  constructor
  · rintro ⟨square, canonical, mem⟩
    exact ⟨square, canonical, (p.commonPlaneDegree_spec x (square.trans canonical.symm)).1.mp mem⟩
  · rintro ⟨square, canonical, degree⟩
    exact ⟨square, canonical, (p.commonPlaneDegree_spec x (square.trans canonical.symm)).1.mpr degree⟩

end ClusterFactorization.Boundary.ValidatedPresentation
