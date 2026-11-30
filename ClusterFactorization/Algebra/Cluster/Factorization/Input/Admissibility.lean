/-
Copyright (c) 2026 The ClusterFactorization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ClusterFactorization contributors
-/

module

public import ClusterFactorization.Algebra.Cluster.Factorization.Input.Structure
public import ClusterFactorization.Geometry.Toric.Algebraic.Lattice.Boundary.PositiveCone

/-! # Mathematical admissibility of a structurally certified pullback -/

public section

namespace ClusterFactorization

/-- Admissibility preserves the integral points in the positive cone component
and the positive numerical exceptional classes. -/
@[expose] def StructuralInput.Admissible (input : StructuralInput) : Prop :=
  input.pullbackEquiv '' input.target.positiveCone = input.source.positiveCone ∧
    input.pullbackEquiv '' input.target.positiveNumericalExceptionals = input.source.positiveNumericalExceptionals

/-- The identity on a validated presentation is admissible. -/
theorem StructuralInput.admissible_refl (p : Boundary.ValidatedPresentation) :
    (StructuralInput.refl p).Admissible := by
  change (StructuralInput.refl p).pullbackEquiv '' p.positiveCone = p.positiveCone ∧
    (StructuralInput.refl p).pullbackEquiv '' p.positiveNumericalExceptionals = p.positiveNumericalExceptionals
  rw [StructuralInput.refl_pullbackEquiv]
  exact ⟨Set.image_id _, Set.image_id _⟩

/-- Pointwise preservation of the two numerical conditions gives admissibility. -/
theorem StructuralInput.admissible_of_mem (input : StructuralInput)
    (cone : ∀ x, x ∈ input.target.positiveCone ↔ input.pullbackEquiv x ∈ input.source.positiveCone)
    (exceptional : ∀ x, x ∈ input.target.positiveNumericalExceptionals ↔
      input.pullbackEquiv x ∈ input.source.positiveNumericalExceptionals) : input.Admissible := by
  have image_eq {A : Set (Fin input.target.rank → ℤ)} {B : Set (Fin input.source.rank → ℤ)}
      (preserves : ∀ x, x ∈ A ↔ input.pullbackEquiv x ∈ B) :
      input.pullbackEquiv '' A = B := by
    change input.pullbackEquiv.toEquiv '' A = B
    ext x
    rw [Set.mem_image_equiv]
    change input.pullbackEquiv.symm x ∈ A ↔ x ∈ B
    simpa only [LinearEquiv.apply_symm_apply] using preserves (input.pullbackEquiv.symm x)
  exact ⟨image_eq cone, image_eq exceptional⟩

/-- A structural pullback that identifies the two numerical monoids is admissible. -/
theorem StructuralInput.admissible_of_numericalMonoid (input : StructuralInput)
    (numerical : ∀ x, x ∈ input.target.contracted.numericalMonoid ↔
      input.pullbackEquiv x ∈ input.source.contracted.numericalMonoid) : input.Admissible := by
  let g := input.pullbackEquiv
  let s := input.source.contracted
  let t := input.target.contracted
  apply input.admissible_of_mem
  · intro x
    change (0 < t.gram.toBilin' x x ∧ Lattice.positiveOrientation t.gram.toBilin' t.numericalMonoid x) ↔
      (0 < s.gram.toBilin' (g x) (g x) ∧ Lattice.positiveOrientation s.gram.toBilin' s.numericalMonoid (g x))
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
    change (t.gram.toBilin' x x = -1 ∧ t.gram.toBilin' (-input.target.boundarySum) x = -1 ∧
      x ∈ t.numericalMonoid) ↔
      (s.gram.toBilin' (g x) (g x) = -1 ∧ s.gram.toBilin' (-input.source.boundarySum) (g x) = -1 ∧
        g x ∈ s.numericalMonoid)
    have canonical : g (-input.target.boundarySum) = -input.source.boundarySum := by
      rw [map_neg, input.preserves_boundarySum]
    rw [← canonical, input.preserves_pairing, input.preserves_pairing, numerical]

/-- Preservation of the positive cone also preserves the orientation of its
nonnegative-square boundary classes. -/
theorem StructuralInput.Admissible.preserves_positiveOrientation {input : StructuralInput}
    (admissible : input.Admissible) (x : Fin input.target.rank → ℤ)
    (square : 0 ≤ input.target.contracted.gram.toBilin' x x) :
    Lattice.positiveOrientation input.target.contracted.gram.toBilin'
      (input.target.contracted.numericalMonoid) x ↔
    Lattice.positiveOrientation input.source.contracted.gram.toBilin'
      (input.source.contracted.numericalMonoid) (input.pullbackEquiv x) := by
  let source := input.source
  let target := input.target
  let s := source.contracted
  let t := target.contracted
  let g := input.pullbackEquiv
  obtain ⟨a, amem, asquare, _⟩ := t.exists_numericalClass_positiveSquare
  have acone : a ∈ Lattice.positiveCone t.gram.toBilin' (t.numericalMonoid) :=
    ⟨asquare, a, amem, asquare, asquare⟩
  have gcone : g a ∈ source.positiveCone := by
    change input.pullbackEquiv a ∈ input.source.positiveCone
    rw [← admissible.1]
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
  change input.symm.pullbackEquiv '' input.source.positiveCone = input.target.positiveCone ∧
    input.symm.pullbackEquiv '' input.source.positiveNumericalExceptionals = input.target.positiveNumericalExceptionals
  rw [input.symm_pullbackEquiv, ← h.1, ← h.2]
  exact ⟨input.pullbackEquiv.toEquiv.symm_image_image _, input.pullbackEquiv.toEquiv.symm_image_image _⟩

/-- Composing matching admissible structural isometries preserves admissibility. -/
theorem StructuralInput.Admissible.comp {first second : StructuralInput} (same : second.source = first.target)
    (a : first.Admissible) (b : second.Admissible) : (first.comp second same).Admissible := by
  change (first.comp second same).pullbackEquiv '' second.target.positiveCone = first.source.positiveCone ∧
    (first.comp second same).pullbackEquiv '' second.target.positiveNumericalExceptionals = first.source.positiveNumericalExceptionals
  rw [first.comp_pullbackEquiv second same]
  have through (sets : (p : Boundary.ValidatedPresentation) → Set (Fin p.rank → ℤ))
      (firstImage : first.pullbackEquiv '' sets first.target = sets first.source)
      (secondImage : second.pullbackEquiv '' sets second.target = sets second.source) :
      (second.pullbackEquiv.trans
        ((LinearEquiv.piCongrLeft' ℤ (fun _ => ℤ) (finCongr (congrArg Boundary.ValidatedPresentation.rank same))).trans
          first.pullbackEquiv)) '' sets second.target = sets first.source := by
    let bridge := LinearEquiv.piCongrLeft' ℤ (fun _ => ℤ) (finCongr (congrArg Boundary.ValidatedPresentation.rank same))
    change (first.pullbackEquiv ∘ (bridge ∘ second.pullbackEquiv)) '' sets second.target = sets first.source
    rw [Set.image_comp, Set.image_comp, secondImage, image_endpoint sets same, firstImage]
  exact ⟨through Boundary.ValidatedPresentation.positiveCone a.1 b.1,
    through Boundary.ValidatedPresentation.positiveNumericalExceptionals a.2 b.2⟩

end ClusterFactorization
