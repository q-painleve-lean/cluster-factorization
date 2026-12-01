/-
Copyright (c) 2026 The ClusterFactorization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ClusterFactorization contributors
-/

module

public import ClusterFactorization.Geometry.Toric.Algebraic.Lattice.Boundary.Coordinates.Quotient
public import Mathlib.LinearAlgebra.LinearIndependent.Basic

import Mathlib.Tactic.LinearCombination

/-! # Independence of the strict and retained boundaries -/

public section

namespace ClusterFactorization

/-- A relation among all strict boundaries would be a character vanishing on the charges. -/
theorem PresentationShape.boundaryClass_linearIndependent {p : PresentationShape}
    (rankTwo : p.HasRankTwoCharges) : LinearIndependent ℤ p.boundaryClass := by
  rw [Fintype.linearIndependent_iff]
  intro c relation
  let x := ∑ u, c u • p.boundaryCoefficients u
  have hx : x ∈ (p.fan.reduce p.labels.size).ker := by
    apply LinearMap.mem_ker.mpr
    simpa only [x, map_sum, map_smul, ← p.boundaryClass_eq_reduce] using relation
  rw [p.fan.ker_reduce] at hx
  obtain ⟨m, hm⟩ := hx
  have onRay (u : Fin p.fan.rays.size) : m.1 * p.fan.rays[u].1 + m.2 * p.fan.rays[u].2 = c u := by
    have eq := congrFun hm (.inl u)
    change m.1 * p.fan.rays[u].1 + m.2 * p.fan.rays[u].2 = x (.inl u) at eq
    simpa [x, Finset.sum_apply, Pi.single_apply, mul_ite] using eq
  have onLabel (i : Fin p.labels.size) : m.1 * (p.charge i).1 + m.2 * (p.charge i).2 = 0 := by
    have eq := congrFun hm (.inr i)
    change 0 = x (.inr i) at eq
    have zero : c p.labels[i] = 0 := by
      simpa [x, Finset.sum_apply, mul_ite] using eq.symm
    exact (onRay p.labels[i]).trans zero
  obtain ⟨i, j, independent⟩ := (p.hasRankTwoCharges_iff).mp rankTwo
  let v := p.charge i
  let w := p.charge j
  have det : v.1 * w.2 - v.2 * w.1 ≠ 0 := by
    simpa [v, w, rayDet, Matrix.det_fin_two_of, mul_comm w.1 v.2] using independent
  have a : m.1 * v.1 + m.2 * v.2 = 0 := onLabel i
  have b : m.1 * w.1 + m.2 * w.2 = 0 := onLabel j
  have first : m.1 * (v.1 * w.2 - v.2 * w.1) = 0 := by
    linear_combination w.2 * a - v.2 * b
  have second : m.2 * (v.1 * w.2 - v.2 * w.1) = 0 := by
    linear_combination v.1 * b - w.1 * a
  intro u
  rw [← onRay u, (mul_eq_zero.mp first).resolve_right det,
    (mul_eq_zero.mp second).resolve_right det, zero_mul, zero_mul, add_zero]

namespace Boundary

/-- Retained classes stay independent after quotienting by the disjoint set of inserted classes. -/
theorem Coordinates.boundaryAt_linearIndependent {p : PresentationShape} {d : ℕ}
    {s : Coordinates p d} (checked : coordinates p = .ok ⟨d, s⟩)
    (rankTwo : p.HasRankTwoCharges) : LinearIndependent ℤ s.boundaryAt := by
  let V := Fin p.cycle.vertices.length
  let f : V → p.LatticeCoordinates := p.boundaryClass ∘ p.rayOfVertex
  let retained : Set V := {j | p.cycle.vertices[j].id < p.n}
  let inserted : Set V := {j | p.n ≤ p.cycle.vertices[j].id}
  have independent : LinearIndependent ℤ f :=
    (PresentationShape.boundaryClass_linearIndependent rankTwo).comp _ p.rayOfVertex.injective
  have disjoint : Disjoint retained inserted :=
    Set.disjoint_left.mpr fun _ less ge => (Nat.not_lt_of_ge ge) less
  have spanEq : p.insertedBoundarySpan = Submodule.span ℤ (f '' inserted) := by
    unfold PresentationShape.insertedBoundarySpan
    congr 1
    ext x
    constructor
    · rintro hx
      obtain ⟨entry, hentry, rfl⟩ := List.mem_map.mp hx
      obtain ⟨mem, marked⟩ := List.mem_filter.mp hentry
      obtain ⟨j, _, rfl⟩ := List.mem_map.mp mem
      refine ⟨j, ?_, rfl⟩
      change p.n ≤ p.cycle.vertices[j].id
      simpa only [decide_eq_true_eq] using marked
    · rintro ⟨j, hj, rfl⟩
      exact List.mem_map.mpr ⟨(p.cycle.vertices[j].id, f j),
        List.mem_filter.mpr ⟨List.mem_map_of_mem (List.mem_finRange j), by simpa [inserted] using hj⟩, rfl⟩
  have projected : LinearIndependent ℤ (s.projection ∘ f ∘ (Subtype.val : retained → V)) := by
    apply (independent.comp (Subtype.val : retained → V) Subtype.val_injective).map
    rw [s.ker_projection, Coordinates.exceptionalSpan_eq checked, spanEq, Set.range_comp, Subtype.range_val]
    exact independent.disjoint_span_image disjoint
  have locate (i : Fin p.n) : ∃ j : retained, p.cycle.vertices[j.val].id = i.val := by
    have mem : (i.val, s.boundaryAt i) ∈ s.boundary := by
      rw [coordinates_boundary_eq checked]
      exact List.mem_map_of_mem (List.mem_finRange i)
    obtain ⟨j, ident, _⟩ := s.boundary_from_projection _ mem
    exact ⟨⟨j, by simp [retained, ident]⟩, ident⟩
  choose j id using locate
  have injective : Function.Injective j := by
    intro i k eq
    apply Fin.ext
    rw [← id i, ← id k, eq]
  have family : s.boundaryAt = (s.projection ∘ f ∘ (Subtype.val : retained → V)) ∘ j :=
    funext fun i => (Coordinates.boundary_projection checked (j i) i (id i)).symm
  rw [family]
  exact projected.comp j injective

end Boundary
end ClusterFactorization
