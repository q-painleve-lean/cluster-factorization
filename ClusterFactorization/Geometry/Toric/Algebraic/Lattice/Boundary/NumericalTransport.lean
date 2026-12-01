/-
Copyright (c) 2026 The ClusterFactorization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ClusterFactorization contributors
-/

module

public import ClusterFactorization.Geometry.Toric.Algebraic.Lattice.Boundary.NumericalMonoid
public import ClusterFactorization.Geometry.Toric.Algebraic.Lattice.Presentation.Frame
public import ClusterFactorization.Geometry.Toric.Algebraic.Lattice.StarSubdivision.Presentation

/-! # Numerical monoids under reframing and star subdivision -/

public section

namespace ClusterFactorization.PresentationShape

variable (p : PresentationShape)

/-- A bijective correspondence of the boundary and label generators identifies the numerical monoids. -/
theorem mem_numericalMonoid_iff_of_reindex {q : PresentationShape}
    (L : q.LatticeCoordinates ≃ₗ[ℤ] p.LatticeCoordinates)
    (pairing : ∀ x y, (p.fan.gram p.labels.size).toBilin' (L x) (L y) =
      (q.fan.gram q.labels.size).toBilin' x y)
    (rays : Fin q.fan.rays.size ≃ Fin p.fan.rays.size)
    (labels : Fin q.labels.size ≃ Fin p.labels.size)
    (boundary : ∀ i, L (q.boundaryClass i) = p.boundaryClass (rays i))
    (exceptional : ∀ i, L (q.exceptional i) = p.exceptional (labels i))
    (x : q.LatticeCoordinates) : x ∈ q.numericalMonoid ↔ L x ∈ p.numericalMonoid := by
  let indices := rays.sumCongr labels
  have relation (i : Fin q.fan.rays.size ⊕ Fin q.labels.size) :
      L (q.latticeMark i) = p.latticeMark (indices i) := by
    cases i with
    | inl i =>
      change L (q.latticeMark (.inl i)) = p.latticeMark (.inl (rays i))
      rw [q.latticeMark_boundary, p.latticeMark_boundary, boundary]
    | inr i =>
      change L (q.latticeMark (.inr i)) = p.latticeMark (.inr (labels i))
      rw [q.latticeMark_exceptional, p.latticeMark_exceptional, exceptional]
  have marks : L '' Set.range q.latticeMark = Set.range p.latticeMark := by
    rw [← Set.range_comp]
    have indexed : L ∘ q.latticeMark = p.latticeMark ∘ indices := funext relation
    rw [indexed, indices.surjective.range_comp]
  have transported := LinearMap.BilinForm.numericalMonoid_map_equiv (q.fan.gram q.labels.size).toBilin'
    (p.fan.gram p.labels.size).toBilin' L pairing marks
  rw [← q.numericalMonoid_def, ← p.numericalMonoid_def] at transported
  constructor
  · intro mem
    rw [← transported]
    exact ⟨x, mem, rfl⟩
  · intro mem
    rw [← transported] at mem
    obtain ⟨y, hy, same⟩ := mem
    have ident : y = x := L.injective same
    exact ident ▸ hy

/-- An integral frame change identifies the two numerical monoids. -/
theorem inFramePullback_numericalMonoid {f : Fan} (e : Fan.FrameChange f p.fan) :
    ((p.inFrame e).numericalMonoid).map (p.inFramePullback e).toLinearMap.toAddMonoidHom =
      p.numericalMonoid := by
  let L := p.inFramePullback e
  have preserved := p.mem_numericalMonoid_iff_of_reindex L (p.inFramePullback_pairing e) e.rays
    (finCongr (p.inFrame_labelCount e)) (p.inFramePullback_boundary e) (p.inFramePullback_exceptional e)
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact (preserved x).mp hx
  · intro hy
    refine ⟨L.symm y, (preserved _).mpr ?_, L.apply_symm_apply y⟩
    rwa [L.apply_symm_apply]

private theorem star_projection_pairing (i : Fin p.cycle.vertices.length)
    (x : (p.starSubdivide i).LatticeCoordinates) (y : p.LatticeCoordinates) :
    let q := p.starSubdivide i
    (q.fan.gram q.labels.size).toBilin' x (p.starInclusion i y) =
      (p.fan.gram p.labels.size).toBilin' (p.starProjection i x) y := by
  dsimp only
  obtain ⟨⟨z, a⟩, rfl⟩ := (p.starSplitting i).surjective x
  rw [p.starInclusion_apply, p.starSplitting_pairing, p.starProjection_starSplitting]
  simp

private theorem starInclusion_mark_mem_closure (i : Fin p.cycle.vertices.length)
    (x : p.LatticeCoordinates) (hx : x ∈ Set.range p.latticeMark) :
    p.starInclusion i x ∈ AddSubmonoid.closure (Set.range (p.starSubdivide i).latticeMark) := by
  let q := p.starSubdivide i
  let j := p.rayOfVertex i
  obtain ⟨k, rfl⟩ := hx
  cases k with
  | inl u =>
    rw [p.latticeMark_boundary, p.starInclusion_apply]
    let m := p.fan.starEndpointCoefficient j u
    have m_nonnegative : 0 ≤ m := by
      dsimp only [m]
      rw [Fan.starEndpointCoefficient]
      split_ifs <;> decide
    have decompose : p.starSplitting i (p.boundaryClass u, 0) =
        q.boundaryClass (p.fan.starSubdivideLift j u) +
          m • q.boundaryClass (p.fan.starSubdivideInserted j) := by
      rw [← p.starSplitting_old_boundary i u, ← p.starSplitting_inserted_boundary i,
        ← map_smul, ← map_add]
      congr 1
      ext <;> simp [m, j]
    rw [decompose]
    let marks := AddSubmonoid.closure (Set.range q.latticeMark)
    have mem (r : Fin q.fan.rays.size) : q.boundaryClass r ∈ marks :=
      AddSubmonoid.subset_closure ⟨.inl r, q.latticeMark_boundary r⟩
    apply marks.add_mem (mem _)
    rw [← Int.toNat_of_nonneg m_nonnegative, natCast_zsmul]
    exact marks.nsmul_mem (mem _) _
  | inr k =>
    rw [p.latticeMark_exceptional, p.starInclusion_apply, p.starSplitting_exceptional]
    exact AddSubmonoid.subset_closure ⟨.inr _, q.latticeMark_exceptional _⟩

private theorem starProjection_mark_mem_closure (i : Fin p.cycle.vertices.length)
    (x : (p.starSubdivide i).LatticeCoordinates) (hx : x ∈ Set.range (p.starSubdivide i).latticeMark) :
    p.starProjection i x ∈ AddSubmonoid.closure (Set.range p.latticeMark) := by
  let q := p.starSubdivide i
  let j := p.rayOfVertex i
  obtain ⟨k, rfl⟩ := hx
  cases k with
  | inl u =>
    rw [q.latticeMark_boundary]
    rcases p.fan.starSubdivide_eq_inserted_or_lift j u with rfl | ⟨v, rfl⟩
    · rw [← p.starSplitting_inserted_boundary i, p.starProjection_starSplitting]
      exact AddSubmonoid.zero_mem _
    · rw [← p.starSplitting_old_boundary i v, p.starProjection_starSplitting]
      exact AddSubmonoid.subset_closure ⟨.inl v, p.latticeMark_boundary _⟩
  | inr k =>
    let e := finCongr (p.starSubdivide_labelCount i)
    obtain ⟨v, rfl⟩ := e.symm.surjective k
    rw [q.latticeMark_exceptional]
    have eq : p.starSplitting i (p.exceptional v, 0) = q.exceptional (e.symm v) :=
      p.starSplitting_exceptional i v
    rw [← eq, p.starProjection_starSplitting]
    exact AddSubmonoid.subset_closure ⟨.inr v, p.latticeMark_exceptional _⟩

/-- Inclusion into the refined lattice preserves the numerical monoid. -/
theorem starInclusion_numericalMonoid_le (i : Fin p.cycle.vertices.length) :
    p.numericalMonoid.map (p.starInclusion i).toAddMonoidHom ≤
      (p.starSubdivide i).numericalMonoid := by
  let q := p.starSubdivide i
  let B := (p.fan.gram p.labels.size).toBilin'
  let C := (q.fan.gram q.labels.size).toBilin'
  have symm_B : B.IsSymm := Matrix.isSymm_toBilin'_iff_isSymm.mpr (p.fan.gram_isSymm _)
  have symm_C : C.IsSymm := Matrix.isSymm_toBilin'_iff_isSymm.mpr (q.fan.gram_isSymm _)
  rw [p.numericalMonoid_def, (p.starSubdivide i).numericalMonoid_def]
  exact LinearMap.BilinForm.numericalMonoid_map_le B C _ _ (p.starInclusion i) (p.starProjection i)
    (fun x y => by rw [symm_C.eq, star_projection_pairing, symm_B.eq])
    (p.starInclusion_mark_mem_closure i) (p.starProjection_mark_mem_closure i)

/-- The numerical monoid projects onto the original one after a star subdivision. -/
theorem starProjection_numericalMonoid (i : Fin p.cycle.vertices.length) :
    (p.starSubdivide i).numericalMonoid.map (p.starProjection i).toAddMonoidHom =
      p.numericalMonoid := by
  let q := p.starSubdivide i
  apply le_antisymm
  · rw [(p.starSubdivide i).numericalMonoid_def, p.numericalMonoid_def]
    exact LinearMap.BilinForm.numericalMonoid_map_le (q.fan.gram q.labels.size).toBilin' (p.fan.gram p.labels.size).toBilin'
      _ _ (p.starProjection i) (p.starInclusion i)
      (fun x y => (p.star_projection_pairing i x y).symm)
      (p.starProjection_mark_mem_closure i) (p.starInclusion_mark_mem_closure i)
  · intro x hx
    refine ⟨p.starInclusion i x, p.starInclusion_numericalMonoid_le i ⟨x, hx, rfl⟩, ?_⟩
    exact p.starProjection_starInclusion i x

end ClusterFactorization.PresentationShape
