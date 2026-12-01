/-
Copyright (c) 2026 The ClusterFactorization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ClusterFactorization contributors
-/

module

public import ClusterFactorization.Geometry.Toric.Algebraic.Lattice.Boundary.Coordinates.Quotient

/-! # Contracted lattice coordinates in the free toric and exceptional generators -/

public section

namespace ClusterFactorization.Boundary.Coordinates

open Matrix

variable {p : PresentationShape} {d : ℕ} (C : Coordinates p d)

/-- Quotient by the character relations, then project to the contracted lattice. -/
def projectGenerators : p.fan.Generators p.labels.size →ₗ[ℤ] (Fin d → ℤ) :=
  C.projection.comp (p.fan.reduce p.labels.size)

/-- Represent a contracted class in the free generators, using zero coefficients at the first two rays. -/
def embedGenerators : (Fin d → ℤ) →ₗ[ℤ] p.fan.Generators p.labels.size :=
  (p.fan.expand p.labels.size).comp C.embedding

theorem projectGenerators_apply (x : p.fan.Generators p.labels.size) :
    C.projectGenerators x = C.projection (p.fan.reduce p.labels.size x) :=
  (rfl)

theorem embedGenerators_apply (x : Fin d → ℤ) :
    C.embedGenerators x = p.fan.expand p.labels.size (C.embedding x) :=
  (rfl)

@[simp] theorem reduce_embedGenerators (x : Fin d → ℤ) :
    p.fan.reduce p.labels.size (C.embedGenerators x) = C.embedding x := by
  rw [C.embedGenerators_apply, Fan.reduce_expand]

@[simp] theorem projectGenerators_embedGenerators (x : Fin d → ℤ) :
    C.projectGenerators (C.embedGenerators x) = x := by
  rw [C.projectGenerators_apply, C.reduce_embedGenerators, C.project_embed]

@[simp] theorem projectGenerators_expand (x : p.LatticeCoordinates) :
    C.projectGenerators (p.fan.expand p.labels.size x) = C.projection x := by
  rw [C.projectGenerators_apply, Fan.reduce_expand]

@[simp] theorem projectGenerators_boundaryCoefficients (u : Fin p.fan.rays.size) :
    C.projectGenerators (p.boundaryCoefficients u) = C.projection (p.boundaryClass u) := by
  rw [C.projectGenerators_apply, p.boundaryClass_eq_reduce]

/-- The selected representatives carry the contracted intersection form. -/
theorem embedGenerators_pairing (x y : Fin d → ℤ) :
    (p.fan.fullGram p.labels.size).toBilin' (C.embedGenerators x) (C.embedGenerators y) =
      C.gram.toBilin' x y := by
  rw [p.fan.fullGram_toBilin'_reduce, C.reduce_embedGenerators, C.reduce_embedGenerators, C.pairing]

end ClusterFactorization.Boundary.Coordinates
