/-
Copyright (c) 2026 The ClusterFactorization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ClusterFactorization contributors
-/

module

public import ClusterFactorization.Algebra.Cluster.Factorization.Input.Structure
public import ClusterFactorization.Geometry.Toric.Algebraic.Lattice.Boundary.PositiveCone
import ClusterFactorization.Geometry.Toric.Algebraic.Lattice.Boundary.ExceptionalSign
import Mathlib.Logic.Equiv.Set

/-! # Mathematical admissibility of a structurally certified pullback -/

public section

namespace ClusterFactorization

/-- Admissibility preserves the integral points in the positive cone component
and the positive numerical exceptional classes. -/
def StructuralInput.Admissible (input : StructuralInput) : Prop :=
  input.pullbackEquiv '' input.target.positiveCone = input.source.positiveCone ∧
    input.pullbackEquiv '' input.target.positiveNumericalExceptionals = input.source.positiveNumericalExceptionals

theorem StructuralInput.admissible_iff (input : StructuralInput) :
    input.Admissible ↔ input.pullbackEquiv '' input.target.positiveCone = input.source.positiveCone ∧
      input.pullbackEquiv '' input.target.positiveNumericalExceptionals = input.source.positiveNumericalExceptionals :=
  Iff.rfl

theorem StructuralInput.Admissible.image_positiveCone {input : StructuralInput} (h : input.Admissible) :
    input.pullbackEquiv '' input.target.positiveCone = input.source.positiveCone :=
  ((input.admissible_iff).mp h).1

theorem StructuralInput.Admissible.image_positiveNumericalExceptionals {input : StructuralInput}
    (h : input.Admissible) :
    input.pullbackEquiv '' input.target.positiveNumericalExceptionals = input.source.positiveNumericalExceptionals :=
  ((input.admissible_iff).mp h).2

/-- The identity on a validated presentation is admissible. -/
theorem StructuralInput.admissible_refl (p : Boundary.ValidatedPresentation) :
    (StructuralInput.refl p).Admissible := by
  rw [StructuralInput.admissible_iff]
  rw [StructuralInput.refl_pullbackEquiv]
  exact ⟨Set.image_id _, Set.image_id _⟩

/-- Pointwise preservation of the two numerical conditions gives admissibility. -/
theorem StructuralInput.admissible_of_mem (input : StructuralInput)
    (cone : ∀ x, x ∈ input.target.positiveCone ↔ input.pullbackEquiv x ∈ input.source.positiveCone)
    (exceptional : ∀ x, x ∈ input.target.positiveNumericalExceptionals ↔
      input.pullbackEquiv x ∈ input.source.positiveNumericalExceptionals) : input.Admissible := by
  apply (input.admissible_iff).mpr
  exact ⟨(input.pullbackEquiv.toEquiv.eq_preimage_iff_image_eq _ _).mp (Set.ext cone),
    (input.pullbackEquiv.toEquiv.eq_preimage_iff_image_eq _ _).mp (Set.ext exceptional)⟩

/-- A structural pullback that identifies the two numerical monoids is admissible. -/
theorem StructuralInput.admissible_of_numericalMonoid (input : StructuralInput)
    (numerical : ∀ x, x ∈ input.target.contracted.numericalMonoid ↔
      input.pullbackEquiv x ∈ input.source.contracted.numericalMonoid) : input.Admissible := by
  let g := input.pullbackEquiv
  apply input.admissible_of_mem
  · intro x
    simp only [Boundary.ValidatedPresentation.positiveCone, LinearMap.BilinForm.mem_positiveCone,
      LinearMap.BilinForm.positiveOrientation_def]
    rw [input.preserves_pairing]
    refine and_congr_right (fun _ => ?_)
    constructor
    · rintro ⟨a, mem, square, pair⟩
      exact ⟨g a, (numerical a).mp mem, by rwa [input.preserves_pairing], by rwa [input.preserves_pairing]⟩
    · rintro ⟨b, mem, square, pair⟩
      let a := g.symm b
      have back : g a = b := g.apply_symm_apply b
      refine ⟨a, (numerical a).mpr (back.symm ▸ mem), ?_, ?_⟩
      · rw [← input.preserves_pairing, back]
        exact square
      · rw [← input.preserves_pairing, back]
        exact pair
  · intro x
    simp only [Boundary.ValidatedPresentation.positiveNumericalExceptionals,
      LinearMap.BilinForm.mem_positiveNumericalExceptionals]
    have canonical : g (-input.target.boundarySum) = -input.source.boundarySum := by
      rw [map_neg, input.preserves_boundarySum]
    rw [← canonical, input.preserves_pairing, input.preserves_pairing, numerical]

/-- Preservation of the positive cone also preserves the orientation of its
nonnegative-square boundary classes. -/
theorem StructuralInput.Admissible.preserves_positiveOrientation {input : StructuralInput}
    (admissible : input.Admissible) (x : Fin input.target.rank → ℤ)
    (square : 0 ≤ input.target.contracted.gram.toBilin' x x) :
    LinearMap.BilinForm.positiveOrientation input.target.contracted.gram.toBilin'
      (input.target.contracted.numericalMonoid) x ↔
    LinearMap.BilinForm.positiveOrientation input.source.contracted.gram.toBilin'
      (input.source.contracted.numericalMonoid) (input.pullbackEquiv x) := by
  let source := input.source
  let target := input.target
  let s := source.contracted
  let t := target.contracted
  let g := input.pullbackEquiv
  obtain ⟨a, amem, asquare, _⟩ := t.exists_numericalClass_positiveSquare
  have acone : a ∈ LinearMap.BilinForm.positiveCone t.gram.toBilin' (t.numericalMonoid) := by
    rw [LinearMap.BilinForm.mem_positiveCone, LinearMap.BilinForm.positiveOrientation_def]
    exact ⟨asquare, a, amem, asquare, asquare⟩
  have gcone : g a ∈ source.positiveCone := by
    change input.pullbackEquiv a ∈ input.source.positiveCone
    rw [← admissible.image_positiveCone]
    exact ⟨a, acone, rfl⟩
  have gsquare : 0 ≤ s.gram.toBilin' (g x) (g x) := by
    change 0 ≤ input.source.contracted.gram.toBilin' (input.pullbackEquiv x) (input.pullbackEquiv x)
    rwa [input.preserves_pairing]
  rw [t.positiveOrientation_iff_pairing_of_mem_positiveCone a x acone square,
    s.positiveOrientation_iff_pairing_of_mem_positiveCone (g a) (g x) gcone gsquare]
  change 0 < input.target.contracted.gram.toBilin' a x ↔
    0 < input.source.contracted.gram.toBilin' (input.pullbackEquiv a) (input.pullbackEquiv x)
  rw [input.preserves_pairing]

private theorem image_endpoint (sets : (p : Boundary.ValidatedPresentation) → Set (Fin p.rank → ℤ))
    {p q : Boundary.ValidatedPresentation} (same : p = q) :
    (LinearEquiv.piCongrLeft' ℤ (fun _ => ℤ) (finCongr (congrArg Boundary.ValidatedPresentation.rank same))) ''
      sets p = sets q := by
  subst q
  exact Set.image_id _

/-- The inverse of an admissible structural isometry is admissible. -/
theorem StructuralInput.Admissible.symm {input : StructuralInput} (h : input.Admissible) :
    input.symm.Admissible := by
  rw [StructuralInput.admissible_iff]
  -- Inversion interchanges the endpoints, which index the two numerical sets.
  change input.symm.pullbackEquiv '' input.source.positiveCone = input.target.positiveCone ∧
    input.symm.pullbackEquiv '' input.source.positiveNumericalExceptionals = input.target.positiveNumericalExceptionals
  rw [input.symm_pullbackEquiv, ← h.image_positiveCone, ← h.image_positiveNumericalExceptionals]
  exact ⟨input.pullbackEquiv.toEquiv.symm_image_image _, input.pullbackEquiv.toEquiv.symm_image_image _⟩

/-- Composing matching admissible structural isometries preserves admissibility. -/
theorem StructuralInput.Admissible.comp {first second : StructuralInput} (same : second.source = first.target)
    (a : first.Admissible) (b : second.Admissible) : (first.comp second same).Admissible := by
  rw [StructuralInput.admissible_iff]
  rw [first.comp_pullbackEquiv second same]
  have through (sets : (p : Boundary.ValidatedPresentation) → Set (Fin p.rank → ℤ))
      (firstImage : first.pullbackEquiv '' sets first.target = sets first.source)
      (secondImage : second.pullbackEquiv '' sets second.target = sets second.source) :
      (second.pullbackEquiv.trans
        ((LinearEquiv.piCongrLeft' ℤ (fun _ => ℤ) (finCongr (congrArg Boundary.ValidatedPresentation.rank same))).trans
          first.pullbackEquiv)) '' sets second.target = sets first.source := by
    let bridge := LinearEquiv.piCongrLeft' ℤ (fun _ => ℤ) (finCongr (congrArg Boundary.ValidatedPresentation.rank same))
    have coe : ⇑(second.pullbackEquiv.trans (bridge.trans first.pullbackEquiv)) =
        first.pullbackEquiv ∘ (bridge ∘ second.pullbackEquiv) := by
      funext x
      simp only [LinearEquiv.trans_apply, Function.comp_apply]
    rw [coe, Set.image_comp, Set.image_comp, secondImage, image_endpoint sets same, firstImage]
  exact ⟨through Boundary.ValidatedPresentation.positiveCone a.image_positiveCone b.image_positiveCone,
    through Boundary.ValidatedPresentation.positiveNumericalExceptionals a.image_positiveNumericalExceptionals b.image_positiveNumericalExceptionals⟩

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

end ClusterFactorization
