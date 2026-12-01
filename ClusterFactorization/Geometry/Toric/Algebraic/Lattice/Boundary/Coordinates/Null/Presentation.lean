/-
Copyright (c) 2026 The ClusterFactorization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ClusterFactorization contributors
-/

module

public import ClusterFactorization.Combinatorics.Graph.Cycle.Pairing
public import ClusterFactorization.Geometry.Toric.Algebraic.Lattice.Boundary.Coordinates.Identities
public import TauCeti.Algebra.Module.Primitive

import ClusterFactorization.Geometry.Toric.Algebraic.Lattice.Boundary.Pairing

/-! # Contracted coordinates for a primitive null boundary -/

public section

open Matrix

namespace ClusterFactorization.Boundary

/-- Contracted coordinates with a primitive boundary sum and the negative cycle pairing. -/
structure PrimitiveNullCoordinates where
  /-- The decorated presentation carrying the primitive null boundary. -/
  shape : PresentationShape
  /-- The rank computed by the specified contraction. -/
  rank : ℕ
  /-- The retained lattice coordinates for this presentation and rank. -/
  contracted : Coordinates shape rank
  contraction_eq : coordinates shape = .ok ⟨rank, contracted⟩
  delta_isPrimitive : TauCeti.IsPrimitive (∑ j, contracted.boundaryAt j)
  cycle_pairing : ∀ i j, contracted.gram.toBilin' (contracted.boundaryAt i) (contracted.boundaryAt j) =
    cyclePairing shape.n i j

namespace PrimitiveNullCoordinates

/-- The ordered retained classes in the contraction certificate. -/
abbrev boundary (c : PrimitiveNullCoordinates) := c.contracted.boundaryAt

/-- The sum of the retained boundary classes. -/
@[expose] def delta (c : PrimitiveNullCoordinates) : Fin c.rank → ℤ :=
  ∑ j, c.boundary j

theorem delta_eq (c : PrimitiveNullCoordinates) : c.delta = ∑ j, c.boundary j := rfl

theorem embedding_delta (c : PrimitiveNullCoordinates) :
    c.contracted.embedding c.delta = c.shape.weightedBoundary :=
  (coordinates_identities c.contraction_eq).embedding_delta

theorem delta_ne_zero (c : PrimitiveNullCoordinates) : c.delta ≠ 0 := by
  obtain ⟨f, hf⟩ := TauCeti.isPrimitive_def.mp c.delta_isPrimitive
  intro zero
  have one : f c.delta = 1 := hf
  rw [zero, map_zero] at one
  exact zero_ne_one one

theorem delta_pair_boundary (c : PrimitiveNullCoordinates) (j : Fin c.shape.n) :
    c.contracted.gram.toBilin' c.delta (c.boundary j) = 0 := by
  rw [c.delta_eq]
  simp only [map_sum, LinearMap.sum_apply, c.cycle_pairing, cyclePairing_sum_left]

theorem delta_square (c : PrimitiveNullCoordinates) :
    c.contracted.gram.toBilin' c.delta c.delta = 0 := by
  conv_lhs => arg 2; rw [c.delta_eq]
  simp only [map_sum, c.delta_pair_boundary, Finset.sum_const_zero]

theorem rank_eq_ten (c : PrimitiveNullCoordinates) : c.rank = 10 := by
  have rank := coordinates_boundary_square_add_rank c.contraction_eq
  change c.contracted.gram.toBilin' c.delta c.delta + (c.rank : ℤ) = 10 at rank
  rw [c.delta_square, zero_add] at rank
  exact_mod_cast rank

/-- The retained and contracted boundary rays are all perpendicular to the total boundary. -/
theorem weightedBoundary_pair_boundary (c : PrimitiveNullCoordinates) (u : Fin c.shape.fan.rays.size) :
    (c.shape.fan.gram c.shape.labels.size).toBilin'
      (c.shape.weightedBoundary) (c.shape.boundaryClass u) = 0 := by
  let s := c.contracted
  have symm := Matrix.isSymm_toBilin'_iff_isSymm.mpr (c.shape.fan.gram_isSymm c.shape.labels.size)
  rw [symm.eq, ← c.embedding_delta, s.projection_pairing]
  let j := c.shape.rayOfVertex.symm u
  rw [← c.shape.rayOfVertex.apply_symm_apply u]
  rcases s.projected_boundary j with hz | hm
  · change (s.gram.toBilin' (s.projection (c.shape.boundaryClass (c.shape.rayOfVertex j)))) c.delta = 0
    rw [hz, map_zero, LinearMap.zero_apply]
  · rw [show s.boundary = _ from coordinates_boundary_eq c.contraction_eq] at hm
    obtain ⟨i, _, hi⟩ := List.mem_map.mp hm
    change (s.gram.toBilin' (s.projection (c.shape.boundaryClass (c.shape.rayOfVertex j)))) c.delta = 0
    have hp : c.boundary i = s.projection (c.shape.boundaryClass (c.shape.rayOfVertex j)) :=
      congrArg Prod.snd hi
    rw [← hp]
    change s.gram.toBilin' (c.boundary i) c.delta = 0
    rw [← s.pairing, symm.eq, s.pairing]
    exact c.delta_pair_boundary i

end PrimitiveNullCoordinates
end ClusterFactorization.Boundary
