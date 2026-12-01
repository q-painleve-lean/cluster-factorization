/-
Copyright (c) 2026 The ClusterFactorization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ClusterFactorization contributors
-/

module

public import ClusterFactorization.Geometry.Toric.Algebraic.Lattice.Boundary.Coordinates.Presentation
public import ClusterFactorization.LinearAlgebra.IntegralLattice.NumericalMonoid

import ClusterFactorization.Geometry.Toric.Algebraic.Lattice.Boundary.Pairing

import Mathlib.Algebra.Group.Submonoid.Membership

/-! # The numerical monoid of the boundary and interior marks -/

public section

namespace ClusterFactorization.PresentationShape

variable (p : PresentationShape)

/-- The boundary and interior classes, indexed by their marks even when their images coincide. -/
def latticeMark : Fin p.fan.rays.size ⊕ Fin p.labels.size → p.LatticeCoordinates :=
  Sum.elim p.boundaryClass p.exceptional

@[simp] theorem latticeMark_boundary (u : Fin p.fan.rays.size) :
    p.latticeMark (.inl u) = p.boundaryClass u := (rfl)

@[simp] theorem latticeMark_exceptional (i : Fin p.labels.size) :
    p.latticeMark (.inr i) = p.exceptional i := (rfl)

/-- Nonnegative sums of marks, plus classes nonnegative on all marks. -/
def numericalMonoid : AddSubmonoid p.LatticeCoordinates :=
  LinearMap.BilinForm.numericalMonoid (p.fan.gram p.labels.size).toBilin' (Set.range p.latticeMark)

theorem numericalMonoid_def :
    p.numericalMonoid = LinearMap.BilinForm.numericalMonoid (p.fan.gram p.labels.size).toBilin'
      (Set.range p.latticeMark) := by
  rfl

theorem latticeMark_mem_numericalMonoid (j : Fin p.fan.rays.size ⊕ Fin p.labels.size) :
    p.latticeMark j ∈ p.numericalMonoid :=
  LinearMap.BilinForm.mem_numericalMonoid_of_mem_closure (AddSubmonoid.subset_closure (Set.mem_range_self j))

theorem boundaryClass_mem_numericalMonoid (u : Fin p.fan.rays.size) :
    p.boundaryClass u ∈ p.numericalMonoid := (p.latticeMark_mem_numericalMonoid (.inl u))

theorem exceptional_mem_numericalMonoid (i : Fin p.labels.size) :
    p.exceptional i ∈ p.numericalMonoid := (p.latticeMark_mem_numericalMonoid (.inr i))

theorem mem_numericalMonoid_of_pairing_nonneg (x : p.LatticeCoordinates)
    (hx : ∀ j, 0 ≤ (p.fan.gram p.labels.size).toBilin' x (p.latticeMark j)) :
    x ∈ p.numericalMonoid :=
  LinearMap.BilinForm.mem_numericalMonoid_of_pairing_nonneg (by rintro _ ⟨j, rfl⟩; exact hx j)

/-- A functional nonnegative on the marks and on their dual is nonnegative on their sum. -/
theorem numericalMonoid_le_nonneg (L : p.LatticeCoordinates →ₗ[ℤ] ℤ)
    (marks : ∀ j, 0 ≤ L (p.latticeMark j))
    (dual : ∀ x, (∀ j, 0 ≤ (p.fan.gram p.labels.size).toBilin' x (p.latticeMark j)) → 0 ≤ L x) :
    p.numericalMonoid ≤ (AddSubmonoid.nonneg ℤ).comap L.toAddMonoidHom := by
  rw [p.numericalMonoid_def]
  apply LinearMap.BilinForm.numericalMonoid_le_nonneg L
  · rintro _ ⟨j, rfl⟩
    exact marks j
  · intro x member
    exact dual x (fun j => member _ (Set.mem_range_self j))

theorem toricBoundary_mem_numericalMonoid (u : Fin p.fan.rays.size) :
    p.fan.toricBoundary p.labels.size u ∈ p.numericalMonoid := by
  rw [p.toricBoundary_eq_boundary_add_exceptional]
  exact p.numericalMonoid.add_mem (p.boundaryClass_mem_numericalMonoid u)
    (p.numericalMonoid.sum_mem fun i _ => p.exceptional_mem_numericalMonoid i)

end ClusterFactorization.PresentationShape

namespace ClusterFactorization.Boundary.Coordinates

variable {p : PresentationShape} {d : ℕ} (s : Coordinates p d)

/-- The surviving strict boundary labels and the projected interior labels. -/
def latticeMark : Fin s.boundary.length ⊕ Fin p.labels.size → (Fin d → ℤ) :=
  Sum.elim (fun i => s.boundary[i].2) (fun i => s.projection (p.exceptional i))

/-- The numerical monoid is defined directly by the marks on the specified lattice. -/
def numericalMonoid : AddSubmonoid (Fin d → ℤ) :=
  LinearMap.BilinForm.numericalMonoid s.gram.toBilin' (Set.range s.latticeMark)

theorem numericalMonoid_def :
    s.numericalMonoid = LinearMap.BilinForm.numericalMonoid s.gram.toBilin' (Set.range s.latticeMark) := by
  rfl

theorem boundary_mem_numericalMonoid {entry : ℕ × (Fin d → ℤ)} (mem : entry ∈ s.boundary) :
    entry.2 ∈ s.numericalMonoid := by
  obtain ⟨i, rfl⟩ := List.mem_iff_get.mp mem
  exact LinearMap.BilinForm.mem_numericalMonoid_of_mem_closure (AddSubmonoid.subset_closure ⟨.inl i, rfl⟩)

theorem exceptional_mem_numericalMonoid {entry : ℕ × p.LatticeCoordinates} (mem : entry ∈ s.exceptional) :
    entry.2 ∈ p.numericalMonoid :=
  (s.transforms_mem _ p.boundaryClass_mem_numericalMonoid).2 entry mem

private theorem embedding_projection_exceptional_mem_numericalMonoid (i : Fin p.labels.size) :
    s.embedding (s.projection (p.exceptional i)) ∈ AddSubmonoid.closure (Set.range p.latticeMark) := by
  let M := AddSubmonoid.closure (Set.range p.latticeMark)
  let B := (p.fan.gram p.labels.size).toBilin'
  let L := B (p.exceptional i)
  have nonneg (u : Fin p.fan.rays.size) : 0 ≤ L (p.boundaryClass u) := by
    have symm : B.IsSymm := Matrix.isSymm_toBilin'_iff_isSymm.mpr (p.fan.gram_isSymm _)
    change 0 ≤ B (p.exceptional i) (p.boundaryClass u)
    rw [symm.eq, p.boundaryClass_pairing_exceptional]
    split <;> decide
  rw [s.decomposition]
  apply M.add_mem (AddSubmonoid.subset_closure ⟨.inr i, p.latticeMark_exceptional i⟩)
  apply M.list_sum_mem
  intro a ha
  obtain ⟨entry, mem, rfl⟩ := List.mem_map.mp ha
  have bound := (s.nonnegative_transforms L nonneg).2 entry mem
  change L entry.2 • entry.2 ∈ M
  rw [← Int.toNat_of_nonneg bound, natCast_zsmul]
  exact M.nsmul_mem ((s.transforms_mem M (fun u =>
    AddSubmonoid.subset_closure ⟨.inl u, p.latticeMark_boundary u⟩)).2 entry mem) _

private theorem projection_mark_mem_closure (x : p.LatticeCoordinates) (hx : x ∈ Set.range p.latticeMark) :
    s.projection x ∈ AddSubmonoid.closure (Set.range s.latticeMark) := by
  obtain ⟨i, rfl⟩ := hx
  cases i with
  | inl u =>
    rw [p.latticeMark_boundary, ← p.rayOfVertex.apply_symm_apply u]
    obtain zero | entry := s.projected_boundary (p.rayOfVertex.symm u)
    · rw [zero]
      exact AddSubmonoid.zero_mem _
    · obtain ⟨i, eq⟩ := List.mem_iff_get.mp entry
      exact AddSubmonoid.subset_closure ⟨.inl i, congrArg Prod.snd eq⟩
  | inr i =>
    rw [p.latticeMark_exceptional]
    exact AddSubmonoid.subset_closure ⟨.inr i, rfl⟩

private theorem embedding_mark_mem_closure (x : Fin d → ℤ) (hx : x ∈ Set.range s.latticeMark) :
    s.embedding x ∈ AddSubmonoid.closure (Set.range p.latticeMark) := by
  obtain ⟨i, rfl⟩ := hx
  cases i with
  | inl u =>
    let M := AddSubmonoid.closure (Set.range p.latticeMark)
    have boundary (v : Fin p.fan.rays.size) : p.boundaryClass v ∈ M :=
      AddSubmonoid.subset_closure ⟨.inl v, p.latticeMark_boundary v⟩
    exact (s.transforms_mem M boundary).1 _ (List.getElem_mem u.isLt)
  | inr i => exact s.embedding_projection_exceptional_mem_numericalMonoid i

/-- The orthogonal inclusion preserves the numerical monoid. -/
theorem numericalMonoid_map_embedding_le :
    s.numericalMonoid.map s.embedding.toAddMonoidHom ≤ p.numericalMonoid := by
  let B := (p.fan.gram p.labels.size).toBilin'
  let Q := s.gram.toBilin'
  have symm : B.IsSymm := Matrix.isSymm_toBilin'_iff_isSymm.mpr (p.fan.gram_isSymm _)
  rw [s.numericalMonoid_def, p.numericalMonoid_def]
  exact LinearMap.BilinForm.numericalMonoid_map_le Q B _ _ s.embedding s.projection
    (fun x y => by rw [symm.eq, s.projection_pairing, s.pairing_isSymm.eq])
    s.embedding_mark_mem_closure s.projection_mark_mem_closure

/-- Projection of the auxiliary numerical monoid gives exactly the monoid of the retained marks. -/
theorem numericalMonoid_map_projection :
    p.numericalMonoid.map s.projection.toAddMonoidHom = s.numericalMonoid := by
  apply le_antisymm
  · rw [p.numericalMonoid_def, s.numericalMonoid_def]
    exact LinearMap.BilinForm.numericalMonoid_map_le (p.fan.gram p.labels.size).toBilin' s.gram.toBilin' _ _
      s.projection s.embedding (fun x y => (s.projection_pairing x y).symm)
      s.projection_mark_mem_closure s.embedding_mark_mem_closure
  · intro x hx
    exact ⟨s.embedding x, s.numericalMonoid_map_embedding_le ⟨x, hx, rfl⟩, s.project_embed x⟩

theorem projection_mem_numericalMonoid {x : p.LatticeCoordinates} (h : x ∈ p.numericalMonoid) :
    s.projection x ∈ s.numericalMonoid := by
  rw [← s.numericalMonoid_map_projection]
  exact ⟨x, h, rfl⟩

theorem mem_numericalMonoid_iff_embedding (x : Fin d → ℤ) :
    x ∈ s.numericalMonoid ↔ s.embedding x ∈ p.numericalMonoid :=
  ⟨fun h => s.numericalMonoid_map_embedding_le ⟨x, h, rfl⟩,
    fun h => s.project_embed x ▸ s.projection_mem_numericalMonoid h⟩

end ClusterFactorization.Boundary.Coordinates
