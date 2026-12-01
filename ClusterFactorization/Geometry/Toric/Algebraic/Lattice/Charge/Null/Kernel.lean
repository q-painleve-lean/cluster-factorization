/-
Copyright (c) 2026 The ClusterFactorization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ClusterFactorization contributors
-/

module

public import ClusterFactorization.Geometry.Toric.Algebraic.Lattice.Charge.Basic
public import ClusterFactorization.Geometry.Toric.Algebraic.Lattice.Boundary.Coordinates.Null.Orthogonal
public import ClusterFactorization.Geometry.Toric.Algebraic.Lattice.Boundary.Coordinates.Presentation
public import ClusterFactorization.Geometry.Toric.Algebraic.Lattice.Fiber

/-! # The charge kernel of a primitive null boundary -/

public section

namespace ClusterFactorization.Boundary

open Matrix

/-- Each interior label contributes one generator and each contracted boundary insertion
removes one generator. -/
theorem PrimitiveNullCoordinates.labelCount_add_boundary (c : PrimitiveNullCoordinates) :
    c.shape.labels.size + c.shape.n = 12 := by
  let p := c.shape
  have rank := Boundary.coordinates_rank_eq c.contraction_eq
  change c.rank = p.n + p.labels.size - 2 at rank
  rw [c.rank_eq_ten] at rank
  change p.labels.size + p.n = 12
  omega

/-- A valid minimal boundary has a charge transverse to every ray. Otherwise pairing
the weighted boundary with the fiber of that ray would give both zero and a positive value. -/
theorem PrimitiveNullCoordinates.exists_charge_transverse (data : PrimitiveNullCoordinates) (u : Fin data.shape.fan.rays.size) :
    ∃ i : Fin data.shape.labels.size, rayDet (data.shape.charge i) data.shape.fan.rays[u] ≠ 0 := by
  let p := data.shape
  let B := (p.fan.gram p.labels.size).toBilin'
  let v := p.fan.rays[u]
  let F := p.fan.fiber p.labels.size v
  have boundary (j : Fin p.fan.rays.size) : B (p.boundaryClass j) F = B (p.fan.toricBoundary p.labels.size j) F := by
    have exceptional (i : Fin p.labels.size) : B (p.exceptional i) F = 0 :=
      p.fan.exceptional_pairing_fiber p.labels.size v i
    unfold PresentationShape.boundaryClass
    simp only [map_sub, map_sum, LinearMap.sum_apply, LinearMap.sub_apply, exceptional,
      Finset.sum_const_zero, sub_zero]
  let terms (i : Fin p.cycle.vertices.length) :=
    (p.cycle.vertices[i].weight : ℤ) * B (p.boundaryClass (p.rayOfVertex i)) F
  let axis := p.rayOfVertex.symm u
  have atAxis : p.rayOfVertex axis = u := p.rayOfVertex.apply_symm_apply u
  have pos : 0 < terms axis := by
    dsimp only [terms]
    rw [atAxis, boundary, p.fan.toricBoundary_pairing_fiber_axis, mul_one]
    exact Int.natCast_pos.mpr (p.cycle.weight_pos (List.getElem_mem axis.isLt))
  have nonneg (i : Fin p.cycle.vertices.length) : 0 ≤ terms i := by
    dsimp only [terms]
    rw [boundary]
    exact mul_nonneg (Int.natCast_nonneg _) (p.fan.toricBoundary_pairing_fiber_nonneg _ _ _)
  have weightedPos : 0 < B p.weightedBoundary F := by
    simp only [PresentationShape.weightedBoundary, map_sum, LinearMap.sum_apply,
      map_smul, LinearMap.smul_apply, smul_eq_mul]
    exact pos.trans_le (Finset.single_le_sum (fun i _ => nonneg i) (Finset.mem_univ axis))
  by_contra none
  push Not at none
  have weightedZero : B p.weightedBoundary F = 0 := by
    change B p.weightedBoundary (p.fan.fiber p.labels.size v) = 0
    rw [Fan.fiber_eq_sum, map_sum]
    apply Finset.sum_eq_zero
    intro j _
    rw [map_smul, smul_eq_mul]
    by_cases zero : rayDet p.fan.rays[j] v = 0
    · rw [zero, posPart_eq_zero.mpr le_rfl, zero_mul]
    · have empty : (Finset.univ.filter (fun i : Fin p.labels.size => p.labels[i] = j)) = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro i hi
        have label := (Finset.mem_filter.mp hi).2
        exact zero ((congrArg (fun k : Fin p.fan.rays.size => rayDet p.fan.rays[k] v) label).symm ▸ none i)
      rw [p.toricBoundary_eq_boundary_add_exceptional, map_add, data.weightedBoundary_pair_boundary,
        zero_add, map_sum, empty, Finset.sum_empty, mul_zero]
  exact (ne_of_gt weightedPos) weightedZero

/-- The charges of a valid input span two independent directions even at nontrivial index. -/
theorem PrimitiveNullCoordinates.hasRankTwoCharges (data : PrimitiveNullCoordinates) :
    data.shape.HasRankTwoCharges := by
  obtain ⟨j, _⟩ := data.exists_charge_transverse data.shape.fan.first
  obtain ⟨i, independent⟩ := data.exists_charge_transverse data.shape.labels[j]
  exact data.shape.hasRankTwoCharges_iff.mpr ⟨i, j, independent⟩

/-- A primitive null presentation uses the same structural coordinates. -/
@[expose] def PrimitiveNullCoordinates.toValidatedPresentation (data : PrimitiveNullCoordinates) : Boundary.ValidatedPresentation :=
  ⟨data.shape, data.rank, data.contracted, data.contraction_eq, data.hasRankTwoCharges⟩

theorem PrimitiveNullCoordinates.delta_mem_boundaryOrthogonal (data : PrimitiveNullCoordinates) :
    data.delta ∈ data.contracted.gram.toBilin'.orthogonal data.contracted.boundarySpan := by
  apply LinearMap.BilinForm.mem_orthogonal_iff.mpr
  have span : data.contracted.boundarySpan ≤ (data.contracted.gram.toBilin'.flip data.delta).ker := by
    rw [data.contracted.boundarySpan_def, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    apply LinearMap.mem_ker.mpr
    change data.contracted.gram.toBilin' (data.boundary i) data.delta = 0
    rw [data.contracted.pairing_isSymm.eq]
    exact data.delta_pair_boundary i
  exact fun x hx => LinearMap.mem_ker.mp (span hx)

/-- The radical boundary class corresponds to the vector of positive label weights. -/
theorem PrimitiveNullCoordinates.chargeKernelEquiv_symm_delta (data : PrimitiveNullCoordinates) (i : Fin data.shape.labels.size) :
    ((Boundary.Coordinates.chargeKernelEquiv data.contraction_eq).symm ⟨data.delta, data.delta_mem_boundaryOrthogonal⟩).val i =
      (data.shape.cycle.vertices[data.shape.rayOfVertex.symm data.shape.labels[i]].weight : ℤ) := by
  rw [Boundary.Coordinates.chargeKernelEquiv_symm_apply data.contraction_eq]
  change (data.shape.fan.gram data.shape.labels.size).toBilin'
    (data.contracted.embedding data.delta) (data.shape.exceptional i) = _
  rw [data.embedding_delta, data.shape.weightedBoundary_pair_exceptional_eq]

/-- The null vector of label weights is primitive in the integral charge kernel. -/
theorem PrimitiveNullCoordinates.chargeKernelEquiv_symm_delta_isPrimitive (data : PrimitiveNullCoordinates) :
    TauCeti.IsPrimitive ((Boundary.Coordinates.chargeKernelEquiv data.contraction_eq).symm ⟨data.delta, data.delta_mem_boundaryOrthogonal⟩) := by
  apply (Boundary.Coordinates.chargeKernelEquiv data.contraction_eq).symm.isPrimitive_iff.mpr
  exact TauCeti.IsPrimitive.of_map (g := (data.contracted.gram.toBilin'.orthogonal data.contracted.boundarySpan).subtype)
    data.delta_isPrimitive

/-- Two independent charges together with the positive null vector require at least three labels. -/
theorem PrimitiveNullCoordinates.three_le_labelCount (data : PrimitiveNullCoordinates) : 3 ≤ data.shape.labels.size := by
  let p := data.shape
  obtain ⟨i, j, det⟩ := data.shape.hasRankTwoCharges_iff.mp data.hasRankTwoCharges
  have different : i ≠ j := by
    rintro rfl
    exact det (rayDet_self _)
  by_contra! small
  have all : ({i, j} : Finset (Fin p.labels.size)) = Finset.univ := by
    apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
    rw [Finset.card_pair different, Finset.card_univ, Fintype.card_fin]
    exact Nat.le_of_lt_succ small
  let x := (Boundary.Coordinates.chargeKernelEquiv data.contraction_eq).symm ⟨data.delta, data.delta_mem_boundaryOrthogonal⟩
  have zero := LinearMap.mem_ker.mp x.property
  rw [chargeMap_apply, ← all, Finset.sum_pair different] at zero
  have relation := congrArg (fun u => rayDet u (data.shape.charge j)) zero
  simp only [rayDet_add_left, rayDet_smul_left, rayDet_self, mul_zero, add_zero] at relation
  have rhs : rayDet (0 : ℤ × ℤ) (data.shape.charge j) = 0 := by simp [rayDet, Matrix.det_fin_two_of]
  rw [rhs] at relation
  have coeffZero : x.val i = 0 := (mul_eq_zero.mp relation).resolve_right det
  have positive : 0 < x.val i := by
    change 0 < ((Boundary.Coordinates.chargeKernelEquiv data.contraction_eq).symm ⟨data.delta, data.delta_mem_boundaryOrthogonal⟩).val i
    rw [data.chargeKernelEquiv_symm_delta]
    exact Int.natCast_pos.mpr (p.cycle.weight_pos (List.getElem_mem (Fin.isLt _)))
  exact (ne_of_gt positive) coeffZero

/-- A valid rank-ten presentation has at most nine minimal boundary components. -/
theorem PrimitiveNullCoordinates.boundaryCount_le_nine (data : PrimitiveNullCoordinates) : data.shape.n ≤ 9 := by
  have count := data.labelCount_add_boundary
  have labels := data.three_le_labelCount
  omega

end ClusterFactorization.Boundary
