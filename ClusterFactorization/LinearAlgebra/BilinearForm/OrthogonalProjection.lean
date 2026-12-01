/-
Copyright (c) 2026 The ClusterFactorization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ClusterFactorization contributors
-/

module

public import Mathlib.LinearAlgebra.BilinearForm.Properties

import Mathlib.Tactic.Ring

/-! # Pairing identities for orthogonal projection -/

public section

namespace LinearMap.BilinForm

/-- Projection away from a vector of square minus one adds the product of its pairings. -/
theorem pairing_add_pairing_smul {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (B : LinearMap.BilinForm R M) (symmetry : B.IsSymm) (c x y : M) (square : B c c = -1) :
    B (x + B x c • c) (y + B y c • c) = B x y + B x c * B y c := by
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
    symmetry.eq c y, square]
  ring

/-- For pairwise orthogonal directions, successive pairing corrections use the same
coefficients as taking each pairing with the original vector. -/
theorem foldl_add_pairing_smul {R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
    (B : LinearMap.BilinForm R M) (directions : List M)
    (orthogonal : directions.Pairwise (fun a b => B a b = 0)) (x : M) :
    directions.foldl (fun y a => y + B y a • a) x = x + (directions.map (fun a => B x a • a)).sum := by
  induction directions generalizing x with
  | nil => simp
  | cons a rest ih =>
    obtain ⟨first, others⟩ := List.pairwise_cons.mp orthogonal
    rw [List.foldl_cons, ih others, List.map_cons, List.sum_cons]
    have unchanged : (rest.map fun b => B (x + B x a • a) b • b) = rest.map (fun b => B x b • b) := by
      apply List.map_congr_left
      intro b hb
      simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, first b hb, smul_zero, add_zero]
    rw [unchanged, add_assoc]

end LinearMap.BilinForm
