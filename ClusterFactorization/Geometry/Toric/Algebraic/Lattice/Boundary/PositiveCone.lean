/-
Copyright (c) 2026 The ClusterFactorization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ClusterFactorization contributors
-/

module

public import ClusterFactorization.Geometry.Toric.Algebraic.Lattice.Boundary.NumericalMonoid
public import ClusterFactorization.Geometry.Toric.Algebraic.Lattice.Signature
public import ClusterFactorization.Geometry.Toric.Algebraic.Lattice.StarSubdivision.Incidence
public import ClusterFactorization.LinearAlgebra.IntegralLattice.PositiveCone

import ClusterFactorization.Geometry.Toric.Algebraic.Lattice.Canonical
import ClusterFactorization.Geometry.Toric.Algebraic.Lattice.Plane.Refinement

/-! # The positive component of the numerical cone -/

public section

namespace ClusterFactorization.PresentationShape

variable (p : PresentationShape)

/-- A positive-square numerical class which pairs nonnegatively with the entire monoid
and positively with the weighted boundary. -/
theorem exists_numericalClass_positiveSquare :
    ∃ A ∈ p.numericalMonoid, let B := (p.fan.gram p.labels.size).toBilin'
      0 < B A A ∧ (∀ x ∈ p.numericalMonoid, 0 ≤ B A x) ∧ 0 < B A p.weightedBoundary := by
  let B := (p.fan.gram p.labels.size).toBilin'
  let toric := p.fan.toricBoundary p.labels.size
  obtain ⟨A, mem, square, intersections, labels⟩ := p.fan.exists_toricClass_positiveSquare p.labels.size
  have symm : B.IsSymm := Matrix.isSymm_toBilin'_iff_isSymm.mpr (p.fan.gram_isSymm _)
  have contained : AddSubmonoid.closure (Set.range toric) ≤ p.numericalMonoid :=
    AddSubmonoid.closure_le.mpr (by rintro _ ⟨u, rfl⟩; exact p.toricBoundary_mem_numericalMonoid u)
  have label (i : Fin p.labels.size) : B A (p.exceptional i) = 0 := labels i
  have boundary (u : Fin p.fan.rays.size) : B A (p.boundaryClass u) = B A (toric u) := by
    rw [PresentationShape.boundaryClass, map_sub, map_sum]
    simp only [label, Finset.sum_const_zero, sub_zero, toric]
  refine ⟨A, contained mem, square, ?_, ?_⟩
  · apply p.numericalMonoid_le_nonneg (B A)
    · intro j
      cases j with
      | inl u => rw [p.latticeMark_boundary, boundary]; exact intersections u
      | inr i => rw [p.latticeMark_exceptional, label]
    · intro x nonnegative
      rw [symm.eq]
      have nonnegative_toric (u : Fin p.fan.rays.size) : 0 ≤ B x (toric u) := by
        change 0 ≤ B x (p.fan.toricBoundary p.labels.size u)
        rw [p.toricBoundary_eq_boundary_add_exceptional, map_add, map_sum]
        apply add_nonneg
        · simpa only [p.latticeMark_boundary] using nonnegative (.inl u)
        · apply Finset.sum_nonneg
          intro i _
          simpa only [p.latticeMark_exceptional] using nonnegative (.inr i)
      have bound : AddSubmonoid.closure (Set.range toric) ≤
          (AddSubmonoid.nonneg ℤ).comap (B x).toAddMonoidHom :=
        AddSubmonoid.closure_le.mpr (by rintro _ ⟨u, rfl⟩; exact nonnegative_toric u)
      exact bound mem
  · obtain ⟨u, hu⟩ : ∃ u, 0 < B A (toric u) := by
      by_contra! h
      have bound : AddSubmonoid.closure (Set.range toric) ≤
          (AddSubmonoid.nonneg ℤ).comap (-B A).toAddMonoidHom :=
        AddSubmonoid.closure_le.mpr (by
          rintro _ ⟨u, rfl⟩
          exact neg_nonneg.mpr (h u))
      exact (not_le_of_gt square) (neg_nonneg.mp (bound mem))
    let i := p.rayOfVertex.symm u
    have ray_i : p.rayOfVertex i = u := p.rayOfVertex.apply_symm_apply u
    have wt (j : Fin p.cycle.vertices.length) : 0 < (p.cycle.vertices[j].weight : ℤ) :=
      Int.natCast_pos.mpr (p.cycle.weight_pos (List.getElem_mem j.isLt))
    change 0 < B A p.weightedBoundary
    rw [PresentationShape.weightedBoundary, map_sum]
    simp only [map_smul, smul_eq_mul, boundary]
    let term (j : Fin p.cycle.vertices.length) := (p.cycle.vertices[j].weight : ℤ) * B A (toric (p.rayOfVertex j))
    change 0 < ∑ j, term j
    have pos : 0 < term i := by
      change 0 < (p.cycle.vertices[i].weight : ℤ) * B A (toric (p.rayOfVertex i))
      rw [ray_i]
      exact mul_pos (wt i) hu
    exact pos.trans_le (Finset.single_le_sum (f := term)
      (fun j _ => mul_nonneg (wt j).le (intersections _)) (Finset.mem_univ i))

/-- A positive-square class nonnegative on the numerical monoid detects its orientation. -/
theorem positiveOrientation_iff_pairing (a x : p.LatticeCoordinates)
    (a_mem : a ∈ p.numericalMonoid) (a_square : 0 < (p.fan.gram p.labels.size).toBilin' a a)
    (nonnegative : ∀ y ∈ p.numericalMonoid, 0 ≤ (p.fan.gram p.labels.size).toBilin' a y)
    (x_square : 0 ≤ (p.fan.gram p.labels.size).toBilin' x x) :
    LinearMap.BilinForm.positiveOrientation (p.fan.gram p.labels.size).toBilin' p.numericalMonoid x ↔
      0 < (p.fan.gram p.labels.size).toBilin' a x := by
  rw [LinearMap.BilinForm.positiveOrientation_def]
  constructor
  · rintro ⟨b, b_mem, b_square, b_pair⟩
    have aligned : 0 < (p.fan.gram p.labels.size).toBilin' a b := by
      apply lt_of_le_of_ne (nonnegative b b_mem)
      apply Ne.symm
      apply p.fan.gram_pair_ne_zero_of_pos_of_nonneg _ a b a_square b_square.le
      intro zero
      rw [zero, map_zero] at b_square
      exact (lt_irrefl 0) b_square
    exact (p.fan.gram_pair_pos_iff_of_pair_pos _ a b x a_square b_square x_square aligned).mpr b_pair
  · exact fun h => ⟨a, a_mem, a_square, h⟩

/-- A total-transform corner is a positive numerical exceptional class in any base fan. -/
theorem corner_mem_positiveNumericalExceptionals (p : PresentationShape) {f : Fan}
    (path : Fan.StarPath f p.fan) (i : Fin path.edges.length) :
    path.cornerExceptional p.labels.size i ∈ LinearMap.BilinForm.positiveNumericalExceptionals
      (p.fan.gram p.labels.size).toBilin' p.canonicalClass p.numericalMonoid := by
  rw [LinearMap.BilinForm.mem_positiveNumericalExceptionals]
  exact ⟨path.cornerExceptional_square p.labels.size i, p.canonicalClass_pair_corner path i,
    path.cornerExceptional_mem p.labels.size p.numericalMonoid p.toricBoundary_mem_numericalMonoid i⟩

/-- An interior label is a positive numerical exceptional class. -/
theorem label_mem_positiveNumericalExceptionals (p : PresentationShape) (i : Fin p.labels.size) :
    p.exceptional i ∈ LinearMap.BilinForm.positiveNumericalExceptionals
      (p.fan.gram p.labels.size).toBilin' p.canonicalClass p.numericalMonoid := by
  rw [LinearMap.BilinForm.mem_positiveNumericalExceptionals]
  exact ⟨p.exceptional_square i, p.canonicalClass_pair_exceptional i, p.exceptional_mem_numericalMonoid i⟩

end ClusterFactorization.PresentationShape

namespace ClusterFactorization.Boundary.Coordinates

variable {p : PresentationShape} {d : ℕ} (s : Coordinates p d)

theorem auxiliarySquare_le_projected (x : p.LatticeCoordinates) :
    (p.fan.gram p.labels.size).toBilin' x x ≤ s.gram.toBilin' (s.projection x) (s.projection x) := by
  rw [s.orthogonalCoordinates_pairing, s.orthogonalCoordinates_fst]
  exact sub_le_self _ (Finset.sum_nonneg fun _ _ => mul_self_nonneg _)

/-- Projection takes a numerical positive anchor to an anchor on the specified lattice. -/
theorem exists_numericalClass_positiveSquare :
    ∃ A ∈ s.numericalMonoid, 0 < s.gram.toBilin' A A ∧
      ∀ x ∈ s.numericalMonoid, 0 ≤ s.gram.toBilin' A x := by
  obtain ⟨a, mem, square, nonnegative, _⟩ := p.exists_numericalClass_positiveSquare
  refine ⟨s.projection a, s.projection_mem_numericalMonoid mem,
    square.trans_le (s.auxiliarySquare_le_projected a), fun x hx => ?_⟩
  rw [← s.projection_pairing]
  exact nonnegative (s.embedding x) ((s.mem_numericalMonoid_iff_embedding x).mp hx)

theorem pairing_pos_of_mem_numericalMonoid (a x : Fin d → ℤ)
    (a_square : 0 < s.gram.toBilin' a a) (x_square : 0 ≤ s.gram.toBilin' x x) (hne : x ≠ 0)
    (nonnegative : 0 ≤ s.gram.toBilin' a x) : 0 < s.gram.toBilin' a x := by
  refine lt_of_le_of_ne nonnegative (Ne.symm ?_)
  rw [← s.pairing a x]
  apply p.fan.gram_pair_ne_zero_of_pos_of_nonneg
  · rwa [s.pairing]
  · rwa [s.pairing]
  · intro zero
    exact hne (by rw [← s.project_embed x, zero, map_zero])

theorem positiveOrientation_iff_pairing (a x : Fin d → ℤ)
    (a_mem : a ∈ s.numericalMonoid) (a_square : 0 < s.gram.toBilin' a a)
    (nonnegative : ∀ y ∈ s.numericalMonoid, 0 ≤ s.gram.toBilin' a y)
    (x_square : 0 ≤ s.gram.toBilin' x x) :
    LinearMap.BilinForm.positiveOrientation s.gram.toBilin' s.numericalMonoid x ↔ 0 < s.gram.toBilin' a x := by
  rw [LinearMap.BilinForm.positiveOrientation_def]
  constructor
  · rintro ⟨b, b_mem, b_square, b_pair⟩
    have b_ne : b ≠ 0 := by
      intro zero
      rw [zero, map_zero] at b_square
      exact (lt_irrefl 0) b_square
    have aligned := s.pairing_pos_of_mem_numericalMonoid a b a_square b_square.le b_ne (nonnegative b b_mem)
    simp only [← s.pairing] at a_square b_square x_square aligned b_pair ⊢
    exact (p.fan.gram_pair_pos_iff_of_pair_pos _ _ _ _ a_square b_square x_square aligned).mpr b_pair
  · exact fun h => ⟨a, a_mem, a_square, h⟩

/-- Any positive-square vector in the chosen component detects the same orientation. -/
theorem positiveOrientation_iff_pairing_of_mem_positiveCone (a x : Fin d → ℤ)
    (member : a ∈ LinearMap.BilinForm.positiveCone s.gram.toBilin' s.numericalMonoid)
    (x_square : 0 ≤ s.gram.toBilin' x x) :
    LinearMap.BilinForm.positiveOrientation s.gram.toBilin' s.numericalMonoid x ↔ 0 < s.gram.toBilin' a x := by
  obtain ⟨a_square, a_pos⟩ := (LinearMap.BilinForm.mem_positiveCone _ _ _).mp member
  obtain ⟨h, mem, h_square, nonnegative⟩ := s.exists_numericalClass_positiveSquare
  have aligned := (s.positiveOrientation_iff_pairing h a mem h_square nonnegative a_square.le).mp a_pos
  rw [s.positiveOrientation_iff_pairing h x mem h_square nonnegative x_square]
  simp only [← s.pairing] at h_square a_square x_square aligned ⊢
  exact p.fan.gram_pair_pos_iff_of_pair_pos _ _ _ _ h_square a_square x_square aligned

end ClusterFactorization.Boundary.Coordinates

namespace ClusterFactorization.Boundary.ValidatedPresentation

/-- The selected component of the positive cone of the specified lattice. -/
abbrev positiveCone (p : ValidatedPresentation) : Set (Fin p.rank → ℤ) :=
  LinearMap.BilinForm.positiveCone p.contracted.gram.toBilin' p.contracted.numericalMonoid

/-- The positive numerical exceptional classes of the specified lattice. -/
abbrev positiveNumericalExceptionals (p : ValidatedPresentation) : Set (Fin p.rank → ℤ) :=
  LinearMap.BilinForm.positiveNumericalExceptionals p.contracted.gram.toBilin' (-p.boundarySum) p.contracted.numericalMonoid

end ClusterFactorization.Boundary.ValidatedPresentation
