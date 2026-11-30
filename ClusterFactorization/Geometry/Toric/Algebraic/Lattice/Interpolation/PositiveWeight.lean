/-
Copyright (c) 2026 The ClusterFactorization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ClusterFactorization contributors
-/

module

public import ClusterFactorization.Geometry.Toric.Algebraic.Lattice.Interpolation.Plane
public import ClusterFactorization.Geometry.Toric.Algebraic.Lattice.Boundary.Coordinates.Basic

/-! # The positive weighted-boundary case of multiplicity nonnegativity -/

public section

namespace ClusterFactorization

namespace Descent

/-- The plane line meets the total boundary positively. A base ray contributes its
positive boundary weight and every other ray contributes nonnegatively. -/
theorem planeDegree_weightedBoundary_pos (p : PresentationShape)
    (path : Fan.StarPath planeFan p.fan) : 0 < planeDegree p path p.weightedBoundary := by
  let j := p.rayOfVertex.symm (path.rayPosition planeFan.first)
  let terms (i : Fin p.cycle.vertices.length) :=
    (p.cycle.vertices[i].weight : ℤ) * planeDegree p path (p.boundaryClass (p.rayOfVertex i))
  have hn (i : Fin p.cycle.vertices.length) : 0 ≤ terms i :=
    mul_nonneg (Int.natCast_nonneg _) (planeDegree_boundary_nonneg p path _)
  have hj : 0 < terms j := by
    have hpos := Int.natCast_pos.mpr (p.cycle.weight_pos (List.getElem_mem j.isLt))
    have he := p.rayOfVertex.apply_symm_apply (path.rayPosition planeFan.first)
    change 0 < (p.cycle.vertices[j].weight : ℤ) * planeDegree p path (p.boundaryClass (p.rayOfVertex j))
    change p.rayOfVertex j = path.rayPosition planeFan.first at he
    rw [he, planeDegree_boundary_eq_toric, planeDegree_base_ray, mul_one]
    exact hpos
  simp only [PresentationShape.weightedBoundary, map_sum, map_smul, smul_eq_mul]
  exact hj.trans_le (Finset.single_le_sum (fun i _ => hn i) (Finset.mem_univ j))

theorem BoundaryDecomposition.nonnegative_weightedBoundary (c : CoordinateData)
    {e : c.shape.LatticeCoordinates} (h : BoundaryDecomposition c.shape e) :
    0 ≤ (c.shape.fan.gram c.shape.labels.size).toBilin' c.shape.weightedBoundary e := by
  let p := c.shape
  let B := (p.fan.gram p.labels.size).toBilin'
  obtain ⟨C, b, q, rfl, pairing⟩ := h
  have hC : 0 ≤ B p.weightedBoundary C := by
    have symm := Matrix.isSymm_toBilin'_iff_isSymm.mpr (p.fan.gram_isSymm p.labels.size)
    rw [symm.eq]
    simp only [PresentationShape.weightedBoundary, map_sum, map_smul, smul_eq_mul]
    exact Finset.sum_nonneg fun j _ => mul_nonneg (Int.natCast_nonneg _) (pairing (p.rayOfVertex j))
  simp only [map_add, map_sum, map_smul, smul_eq_mul, c.weightedBoundary_pair_boundary,
    mul_zero, Finset.sum_const_zero, add_zero]
  exact add_nonneg hC (Finset.sum_nonneg fun i _ =>
    mul_nonneg (Int.natCast_nonneg _) (p.weightedBoundary_pair_exceptional i).le)

/-- An exceptional class of positive weighted intersection is on the nonnegative
degree side in the marked plane basis. -/
theorem plane_degree_nonnegative_of_positive_weight (c : CoordinateData)
    (path : Fan.StarPath planeFan c.shape.fan) (d : ℤ)
    (m : Fin path.edges.length → ℤ) (n : Fin c.shape.labels.size → ℤ)
    (sq : (c.shape.fan.gram c.shape.labels.size).toBilin'
      (planePathClass c.shape path d m n) (planePathClass c.shape path d m n) = -1)
    (canonical : (c.shape.fan.gram c.shape.labels.size).toBilin'
      c.shape.canonicalClass (planePathClass c.shape path d m n) = -1)
    (weight : 0 < (c.shape.fan.gram c.shape.labels.size).toBilin'
      c.shape.weightedBoundary (planePathClass c.shape path d m n)) :
    0 ≤ d := by
  rcases numerical_exceptional_decomposition c.shape path d m n sq canonical with h | h
  · exact h.1
  · have hn := h.2.nonnegative_weightedBoundary c
    rw [map_sub, c.weightedBoundary_pair_canonical, zero_sub] at hn
    exact False.elim ((not_le_of_gt weight) (neg_nonneg.mp hn))

/-- A positive weighted intersection gives nonnegative plane degree for any auxiliary class
of square and canonical degree minus one. -/
theorem planeDegree_nonneg_of_positive_weight (c : CoordinateData)
    (path : Fan.StarPath planeFan c.shape.fan) (e : c.shape.LatticeCoordinates)
    (sq : (c.shape.fan.gram c.shape.labels.size).toBilin' e e = -1)
    (canonical : (c.shape.fan.gram c.shape.labels.size).toBilin' c.shape.canonicalClass e = -1)
    (weight : 0 < (c.shape.fan.gram c.shape.labels.size).toBilin' c.shape.weightedBoundary e) :
    0 ≤ planeDegree c.shape path e := by
  obtain ⟨d, m, n, rfl⟩ := exists_planePathClass c.shape path e
  rw [planeDegree_class]
  exact plane_degree_nonnegative_of_positive_weight c path d m n sq canonical weight

end Descent
end ClusterFactorization
