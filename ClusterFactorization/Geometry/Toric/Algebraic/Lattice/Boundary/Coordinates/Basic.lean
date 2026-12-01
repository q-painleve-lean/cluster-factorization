/-
Copyright (c) 2026 The ClusterFactorization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ClusterFactorization contributors
-/

module

public import ClusterFactorization.Geometry.Toric.Algebraic.Lattice.Boundary.Basic
public import ClusterFactorization.Geometry.Toric.Algebraic.Lattice.Intersection
public import Mathlib.Algebra.Group.Submonoid.Operations

import Mathlib.Algebra.Order.Monoid.Submonoid

/-! # Coordinates of an orthogonal complement of boundary classes -/

public section

open Matrix

namespace ClusterFactorization.Boundary

/-- Data in one of the successive orthogonal complements, with maps to and from the auxiliary
lattice. The boundary list is in cyclic order. Exceptional classes are in insertion order. -/
structure Coordinates (p : PresentationShape) (d : ℕ) where
  /-- The Gram matrix in the retained lattice basis. -/
  gram : Matrix (Fin d) (Fin d) ℤ
  /-- The retained boundary classes, paired with their persistent vertex IDs. -/
  boundary : List (ℕ × (Fin d → ℤ))
  /-- The inclusion of the retained lattice in the auxiliary lattice. -/
  embedding : (Fin d → ℤ) →ₗ[ℤ] p.LatticeCoordinates
  /-- The orthogonal projection from the auxiliary lattice to the retained coordinates. -/
  projection : p.LatticeCoordinates →ₗ[ℤ] (Fin d → ℤ)
  /-- The contracted exceptional classes in auxiliary coordinates, indexed by vertex ID. -/
  exceptional : List (ℕ × p.LatticeCoordinates)
  distinct_boundary_ids : (boundary.map Prod.fst).Nodup
  projected_boundary : ∀ j : Fin p.cycle.vertices.length,
    let x := projection (p.boundaryClass (p.rayOfVertex j))
    x = 0 ∨ (p.cycle.vertices[j].id, x) ∈ boundary
  boundary_from_projection : ∀ entry ∈ boundary, ∃ j : Fin p.cycle.vertices.length,
    p.cycle.vertices[j].id = entry.1 ∧ projection (p.boundaryClass (p.rayOfVertex j)) = entry.2
  project_embed : ∀ x, projection (embedding x) = x
  pairing : ∀ x y, (p.fan.gram p.labels.size).toBilin' (embedding x) (embedding y) =
    gram.toBilin' x y
  projection_pairing : ∀ y x, (p.fan.gram p.labels.size).toBilin' y (embedding x) =
    gram.toBilin' (projection y) x
  orthogonal : ∀ entry ∈ exceptional, ∀ x,
    (p.fan.gram p.labels.size).toBilin' (embedding x) entry.2 = 0
  projection_exceptional : ∀ entry ∈ exceptional, projection entry.2 = 0
  transforms_mem : ∀ S : AddSubmonoid p.LatticeCoordinates,
    (∀ u, p.boundaryClass u ∈ S) →
      (∀ entry ∈ boundary, embedding entry.2 ∈ S) ∧
      (∀ entry ∈ exceptional, entry.2 ∈ S)
  exceptional_squares : ∀ entry ∈ exceptional,
    (p.fan.gram p.labels.size).toBilin' entry.2 entry.2 = -1
  exceptional_pairs : exceptional.Pairwise fun a b =>
    (p.fan.gram p.labels.size).toBilin' a.2 b.2 = 0
  decomposition : ∀ y, embedding (projection y) = y +
    (exceptional.map fun entry =>
      (p.fan.gram p.labels.size).toBilin' y entry.2 • entry.2).sum

/-- A linear functional nonnegative on the strict boundary is nonnegative on every total transform. -/
theorem Coordinates.nonnegative_transforms {p : PresentationShape} {d : ℕ} (s : Coordinates p d)
    (L : p.LatticeCoordinates →ₗ[ℤ] ℤ) (nonnegative : ∀ u, 0 ≤ L (p.boundaryClass u)) :
    (∀ entry ∈ s.boundary, 0 ≤ L (s.embedding entry.2)) ∧
      (∀ entry ∈ s.exceptional, 0 ≤ L entry.2) :=
  s.transforms_mem ((AddSubmonoid.nonneg ℤ).comap L.toAddMonoidHom) nonnegative

/-- The contracted intersection form inherits symmetry from the auxiliary lattice. -/
theorem Coordinates.pairing_isSymm {p : PresentationShape} {d : ℕ} (s : Coordinates p d) :
    s.gram.toBilin'.IsSymm := by
  have symm := p.fan.gram_toBilin'_isSymm p.labels.size
  exact ⟨fun x y => (s.pairing x y).symm.trans ((symm.eq _ _).trans (s.pairing y x))⟩

/-- Projection followed by embedding fixes classes orthogonal to the exceptions. -/
theorem Coordinates.embedding_project_of_orthogonal {p : PresentationShape} {d : ℕ}
    (s : Coordinates p d) (x : p.LatticeCoordinates)
    (h : ∀ a ∈ s.exceptional, (p.fan.gram p.labels.size).toBilin' x a.2 = 0) :
    s.embedding (s.projection x) = x := by
  rw [s.decomposition]
  have hz : (s.exceptional.map (fun a => (p.fan.gram p.labels.size).toBilin' x a.2 • a.2)).sum = 0 := by
    apply List.sum_eq_zero
    intro y hy
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hy
    rw [h a ha, zero_smul]
  rw [hz, add_zero]

/-- The coordinate embedding commutes with transport along presentation equality. -/
theorem Coordinates.embedding_castShape {p q : PresentationShape} {d : ℕ} (h : p = q)
    (C : Coordinates p d) (x : Fin d → ℤ) :
    (h ▸ C : Coordinates q d).embedding x = h ▸ C.embedding x := by
  cases h
  rfl

/-- Changing a shape index by equality leaves the coordinate Gram matrix unchanged. -/
theorem Coordinates.gram_castShape {p q : PresentationShape} {d : ℕ} (c : Coordinates p d) (h : p = q) :
    (h ▸ c : Coordinates q d).gram = c.gram := by cases h; rfl

/-- The current ordered boundary classes, expressed in the original auxiliary lattice. -/
def Coordinates.boundaryClasses {p : PresentationShape} {d : ℕ} (s : Coordinates p d) :
    List (ℕ × p.LatticeCoordinates) :=
  s.boundary.map (Prod.map id s.embedding)

theorem Coordinates.boundaryClasses_def {p : PresentationShape} {d : ℕ} (s : Coordinates p d) :
    s.boundaryClasses = s.boundary.map (Prod.map id s.embedding) := by
  unfold Coordinates.boundaryClasses
  rfl

theorem Coordinates.mem_boundaryClasses_iff {p : PresentationShape} {d : ℕ} (s : Coordinates p d)
    {x : ℕ × p.LatticeCoordinates} :
    x ∈ s.boundaryClasses ↔ ∃ v ∈ s.boundary, Prod.map id s.embedding v = x := by
  rw [s.boundaryClasses_def, List.mem_map]

/-- Embedding the boundary classes preserves their IDs and order. -/
@[simp] theorem Coordinates.boundaryClasses_map_fst {p : PresentationShape} {d : ℕ} (s : Coordinates p d) :
    s.boundaryClasses.map Prod.fst = s.boundary.map Prod.fst := by
  simp only [boundaryClasses_def, List.map_map, Prod.map_fst', Function.id_comp]

/-- Transport in the coordinate rank preserves the embedded classes. -/
theorem Coordinates.boundaryClasses_cast {p : PresentationShape} {a b : ℕ} (h : a = b)
    (c : Coordinates p a) : (h ▸ c : Coordinates p b).boundaryClasses = c.boundaryClasses := by cases h; rfl

end ClusterFactorization.Boundary
