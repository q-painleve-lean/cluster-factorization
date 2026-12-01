/-
Copyright (c) 2026 The ClusterFactorization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ClusterFactorization contributors
-/

module

public import ClusterFactorization.Algebra.Cluster.Factorization.Input.Admissibility
public import ClusterFactorization.Geometry.Toric.Algebraic.Lattice.Boundary.Coordinates.Synchronization

import ClusterFactorization.Geometry.Toric.Algebraic.Lattice.Boundary.ExceptionalSign
import Mathlib.Logic.Equiv.Set

/-! # Admissibility of the orthogonal extension used for boundary synchronization -/

public section

namespace ClusterFactorization

/-- Extend a structural map whose directed boundary histories have been aligned. -/
def StructuralInput.extendAlignedBoundary (input : StructuralInput)
    (marking : input.marking = ⟨.preserving, ⟨0, input.source.shape.history.base_pos⟩⟩)
    (leaves : input.target.shape.history.addressed.leaves = input.source.shape.history.addressed.leaves)
    (splits : ∀ a : Boundary.Address, a ∈ input.target.shape.history.addressed.splits.map Prod.fst ↔
      a ∈ input.source.shape.history.addressed.splits.map Prod.fst) :
    input.source.contracted.HistoryExtension input.target.contracted input.pullbackEquiv
      (input.target.shape.history.addressed.length_eq.symm.trans
        ((congrArg List.length leaves).trans input.source.shape.history.addressed.length_eq)) := by
  refine Boundary.Coordinates.extendByHistory input.source.contraction_eq input.target.contraction_eq
    input.pullbackEquiv input.sameBoundarySize _ leaves splits ?_
  intro j
  rw [input.pullbackEquiv_boundary, marking, BoundaryMarking.vertices_preserving_zero]

/-- Admissibility of an auxiliary isometry descends to its restriction to the specified lattices. -/
theorem StructuralInput.admissible_of_auxiliary (input : StructuralInput)
    (L : input.target.shape.LatticeCoordinates ≃ₗ[ℤ] input.source.shape.LatticeCoordinates)
    (restricts : ∀ x, L (input.target.contracted.embedding x) =
      input.source.contracted.embedding (input.pullbackEquiv x))
    (positive : ∀ x, x ∈ LinearMap.BilinForm.positiveCone
      (input.target.shape.fan.gram input.target.shape.labels.size).toBilin' input.target.shape.numericalMonoid ↔
      L x ∈ LinearMap.BilinForm.positiveCone
        (input.source.shape.fan.gram input.source.shape.labels.size).toBilin' input.source.shape.numericalMonoid)
    (exceptional : ∀ x, x ∈ LinearMap.BilinForm.positiveNumericalExceptionals
      (input.target.shape.fan.gram input.target.shape.labels.size).toBilin'
        input.target.shape.canonicalClass input.target.shape.numericalMonoid ↔
      L x ∈ LinearMap.BilinForm.positiveNumericalExceptionals
        (input.source.shape.fan.gram input.source.shape.labels.size).toBilin'
        input.source.shape.canonicalClass input.source.shape.numericalMonoid) :
    input.Admissible := by
  apply input.admissible_of_mem
  · intro x
    rw [input.target.mem_positiveCone_iff_embedding, input.source.mem_positiveCone_iff_embedding,
      ← restricts, positive]
  · intro x
    rw [input.target.mem_positiveNumericalExceptionals_iff_embedding,
      input.source.mem_positiveNumericalExceptionals_iff_embedding, ← restricts, exceptional]

/-- Transfer the numerical conditions through a certified restriction. -/
theorem StructuralInput.AuxiliaryRestriction.admissible {source : Boundary.ValidatedPresentation}
    {q : PresentationShape} {L : q.LatticeCoordinates ≃ₗ[ℤ] source.shape.LatticeCoordinates}
    {marking : BoundaryMarking source.shape.n}
    (step : StructuralInput.AuxiliaryRestriction source q L marking)
    (positive : ∀ x, x ∈ LinearMap.BilinForm.positiveCone (q.fan.gram q.labels.size).toBilin' q.numericalMonoid ↔
      L x ∈ LinearMap.BilinForm.positiveCone (source.shape.fan.gram source.shape.labels.size).toBilin'
        source.shape.numericalMonoid)
    (exceptional : ∀ x, x ∈ LinearMap.BilinForm.positiveNumericalExceptionals (q.fan.gram q.labels.size).toBilin'
      q.canonicalClass q.numericalMonoid ↔
      L x ∈ LinearMap.BilinForm.positiveNumericalExceptionals (source.shape.fan.gram source.shape.labels.size).toBilin'
        source.shape.canonicalClass source.shape.numericalMonoid) : step.input.Admissible := by
  rcases step with ⟨input, ⟨hs, ht, _, embedding⟩⟩
  subst source q
  exact input.admissible_of_auxiliary L embedding positive exceptional

/-- Numerical monoid preservation survives restriction to independently contracted coordinates. -/
theorem StructuralInput.AuxiliaryRestriction.admissible_of_numericalMonoid
    {source : Boundary.ValidatedPresentation} {q : PresentationShape}
    {L : q.LatticeCoordinates ≃ₗ[ℤ] source.shape.LatticeCoordinates}
    {marking : BoundaryMarking source.shape.n}
    (step : StructuralInput.AuxiliaryRestriction source q L marking)
    (numerical : ∀ x, x ∈ q.numericalMonoid ↔ L x ∈ source.shape.numericalMonoid) :
    step.input.Admissible := by
  rcases step with ⟨input, ⟨hs, ht, _, embedding⟩⟩
  subst source q
  apply input.admissible_of_numericalMonoid
  intro x
  rw [input.target.contracted.mem_numericalMonoid_iff_embedding,
    input.source.contracted.mem_numericalMonoid_iff_embedding, ← embedding]
  exact numerical _

/-- The orthogonal extension of a structural map preserves the auxiliary canonical class. -/
theorem StructuralInput.extendByExceptional_canonical (input : StructuralInput)
    (exceptionals : Fin input.target.contracted.exceptional.length ≃ Fin input.source.contracted.exceptional.length) :
    input.source.contracted.extendByExceptional input.target.contracted input.pullbackEquiv exceptionals
      input.target.shape.canonicalClass = input.source.shape.canonicalClass := by
  let g := input.pullbackEquiv
  let s := input.source.contracted
  let t := input.target.contracted
  apply s.orthogonalCoordinates.injective
  rw [s.orthogonalCoordinates_extendByExceptional, input.source.orthogonalCoordinates_canonicalClass,
    input.target.orthogonalCoordinates_canonicalClass]
  exact Prod.ext ((g.map_neg _).trans (congrArg Neg.neg input.preserves_boundarySum)) rfl

private theorem StructuralInput.Admissible.extendByExceptional_mem_cone
    {input : StructuralInput} (valid : input.Admissible)
    (exceptionals : Fin input.target.contracted.exceptional.length ≃ Fin input.source.contracted.exceptional.length) :
    let source := input.source
    let target := input.target
    let p := source.shape
    let q := target.shape
    let L := source.contracted.extendByExceptional target.contracted input.pullbackEquiv exceptionals
    let S := (p.fan.gram p.labels.size).toBilin'
    let T := (q.fan.gram q.labels.size).toBilin'
    let sourceNumerical := p.numericalMonoid
    let targetNumerical := q.numericalMonoid
    ∀ z, L z ∈ LinearMap.BilinForm.positiveCone S sourceNumerical ↔ z ∈ LinearMap.BilinForm.positiveCone T targetNumerical := by
  let source := input.source
  let target := input.target
  let p := source.shape
  let q := target.shape
  let s := source.contracted
  let t := target.contracted
  let g := input.pullbackEquiv
  let L := s.extendByExceptional t g exceptionals
  let S := (p.fan.gram p.labels.size).toBilin'
  let T := (q.fan.gram q.labels.size).toBilin'
  have pairing (x y : q.LatticeCoordinates) : S (L x) (L y) = T x y :=
    s.extendByExceptional_pairing t g exceptionals input.preserves_pairing x y
  have projection (z : q.LatticeCoordinates) : s.projection (L z) = g (t.projection z) :=
    s.projection_extendByExceptional t g exceptionals z
  dsimp only
  intro z
  rw [LinearMap.BilinForm.mem_positiveCone, LinearMap.BilinForm.mem_positiveCone, pairing]
  refine and_congr_right (fun hs => ?_)
  let x := t.projection z
  have source_nonnegative : 0 ≤ S (L z) (L z) := (pairing z z).symm ▸ hs.le
  have lhs := source.auxiliary_orientation (L z) source_nonnegative
  have rhs := target.auxiliary_orientation z hs.le
  rw [lhs, rhs, projection]
  have x_nonnegative : 0 ≤ t.gram.toBilin' x x := hs.le.trans (t.auxiliarySquare_le_projected z)
  exact (valid.preserves_positiveOrientation x x_nonnegative).symm

private theorem StructuralInput.Admissible.extendByExceptional_mem_exceptionals
    {input : StructuralInput} (valid : input.Admissible)
    (exceptionals : Fin input.target.contracted.exceptional.length ≃ Fin input.source.contracted.exceptional.length) :
    let source := input.source
    let target := input.target
    let p := source.shape
    let q := target.shape
    let L := source.contracted.extendByExceptional target.contracted input.pullbackEquiv exceptionals
    let S := (p.fan.gram p.labels.size).toBilin'
    let T := (q.fan.gram q.labels.size).toBilin'
    let sourceNumerical := p.numericalMonoid
    let targetNumerical := q.numericalMonoid
    ∀ z, L z ∈ LinearMap.BilinForm.positiveNumericalExceptionals S p.canonicalClass sourceNumerical ↔
      z ∈ LinearMap.BilinForm.positiveNumericalExceptionals T q.canonicalClass targetNumerical := by
  let source := input.source
  let target := input.target
  let p := source.shape
  let q := target.shape
  let s := source.contracted
  let t := target.contracted
  let g := input.pullbackEquiv
  let L := s.extendByExceptional t g exceptionals
  let S := (p.fan.gram p.labels.size).toBilin'
  let T := (q.fan.gram q.labels.size).toBilin'
  have pairing (x y : q.LatticeCoordinates) : S (L x) (L y) = T x y :=
    s.extendByExceptional_pairing t g exceptionals input.preserves_pairing x y
  have projection (z : q.LatticeCoordinates) : s.projection (L z) = g (t.projection z) :=
    s.projection_extendByExceptional t g exceptionals z
  dsimp only
  intro z
  have canonical : L q.canonicalClass = p.canonicalClass := input.extendByExceptional_canonical exceptionals
  have pairingZ : S p.canonicalClass (L z) = T q.canonicalClass z := by rw [← canonical, pairing]
  rw [LinearMap.BilinForm.mem_positiveNumericalExceptionals, LinearMap.BilinForm.mem_positiveNumericalExceptionals, pairing, pairingZ]
  refine and_congr_right (fun hs => and_congr_right (fun hc => ?_))
  have lhs := source.auxiliary_exceptional_sign (L z)
    ((pairing z z).trans hs) (pairingZ.trans hc)
  have rhs := target.auxiliary_exceptional_sign z hs hc
  let x := t.projection z
  let a := (t.orthogonalCoordinates z).2
  have coords : (source.contracted.orthogonalCoordinates (L z)).2 = a ∘ exceptionals.symm :=
    congrArg Prod.snd (s.orthogonalCoordinates_extendByExceptional t g exceptionals z)
  have coeff_zero : a ∘ exceptionals.symm = 0 ↔ a = 0 := by
    constructor
    · intro eq
      ext i
      have atIndex := congrFun eq (exceptionals i)
      simpa only [Function.comp_apply, Equiv.symm_apply_apply, Pi.zero_apply] using atIndex
    · intro eq
      rw [eq]
      rfl
  have minimal : input.pullbackEquiv x ∈ input.source.positiveNumericalExceptionals ↔
      x ∈ input.target.positiveNumericalExceptionals := by
    rw [← valid.image_positiveNumericalExceptionals]
    constructor
    · rintro ⟨y, mem, eq⟩
      exact input.pullbackEquiv.injective eq ▸ mem
    · exact fun mem => ⟨x, mem, rfl⟩
  dsimp only at lhs rhs
  rw [lhs, rhs, projection, coords]
  have square : s.gram.toBilin' (g x) (g x) = t.gram.toBilin' x x := input.preserves_pairing x x
  simp only [coeff_zero, LinearEquiv.map_eq_zero_iff]
  refine or_congr (and_congr Iff.rfl minimal) (or_congr Iff.rfl ?_)
  refine and_congr (not_congr coeff_zero) (and_congr (not_congr g.map_eq_zero_iff) ?_)
  have square_nonnegative : 0 ≤ s.gram.toBilin' (g x) (g x) ↔ 0 ≤ t.gram.toBilin' x x := by rw [square]
  exact (and_congr_left' square_nonnegative).trans
    (and_congr_right (fun h => (valid.preserves_positiveOrientation x h).symm))


/-- After matching the contracted nodes, the orthogonal extension of an
admissible pullback preserves the auxiliary positive cone and exceptional set. -/
theorem StructuralInput.Admissible.extendByExceptional {input : StructuralInput} (valid : input.Admissible)
    (exceptionals : Fin input.target.contracted.exceptional.length ≃ Fin input.source.contracted.exceptional.length) :
    let source := input.source
    let target := input.target
    let p := source.shape
    let q := target.shape
    let L := source.contracted.extendByExceptional target.contracted input.pullbackEquiv exceptionals
    let S := (p.fan.gram p.labels.size).toBilin'
    let T := (q.fan.gram q.labels.size).toBilin'
    let sourceNumerical := p.numericalMonoid
    let targetNumerical := q.numericalMonoid
    L '' LinearMap.BilinForm.positiveCone T targetNumerical = LinearMap.BilinForm.positiveCone S sourceNumerical ∧
      L '' LinearMap.BilinForm.positiveNumericalExceptionals T q.canonicalClass targetNumerical =
        LinearMap.BilinForm.positiveNumericalExceptionals S p.canonicalClass sourceNumerical := by
  let L := input.source.contracted.extendByExceptional input.target.contracted input.pullbackEquiv exceptionals
  refine ⟨(L.toEquiv.eq_preimage_iff_image_eq _ _).mp (Set.ext ?_),
    (L.toEquiv.eq_preimage_iff_image_eq _ _).mp (Set.ext ?_)⟩
  · exact fun z => (valid.extendByExceptional_mem_cone exceptionals z).symm
  · exact fun z => (valid.extendByExceptional_mem_exceptionals exceptionals z).symm

end ClusterFactorization
