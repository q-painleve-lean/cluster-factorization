/-
Copyright (c) 2026 The ClusterFactorization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ClusterFactorization contributors
-/

module

public import ClusterFactorization.Geometry.Toric.Algebraic.Lattice.Charge.Hom
public import ClusterFactorization.Geometry.Toric.Algebraic.Lattice.Boundary.Coordinates.Null
public import ClusterFactorization.Geometry.Toric.Algebraic.Lattice.Fiber
public import ClusterFactorization.Geometry.Toric.Algebraic.Fan.Marked.Mutation
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal

/-! # Interior charges, boundary quotients, and the charge kernel -/

public section

namespace ClusterFactorization

open Matrix
open scoped Matrix

/-- Each interior label contributes one generator and each contracted boundary insertion
removes one generator. -/
theorem CoordinateData.labelCount_add_boundary (c : CoordinateData) :
    c.shape.labels.size + c.shape.n = 12 := by
  let p := c.shape
  have rank := Boundary.coordinates_rank c.contraction_eq
  change 10 + p.history.reverseInsertions.length = p.fan.rays.size - 2 + p.labels.size at rank
  rw [p.history.reverseInsertions_length, p.cycle_length] at rank
  have lower : p.n ≤ p.fan.rays.size := p.cycle_length ▸ p.history.minimal_le
  have rays := p.fan.smoothCycle.three_le
  change p.labels.size + p.n = 12
  omega

/-- A valid minimal boundary has a charge transverse to every ray. Otherwise pairing
the weighted boundary with the fiber of that ray would give both zero and a positive value. -/
theorem CoordinateData.exists_charge_transverse (data : CoordinateData) (u : Fin data.shape.fan.rays.size) :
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
theorem CoordinateData.exists_independent_charges (data : CoordinateData) :
    ∃ (i j : Fin data.shape.labels.size), rayDet (data.shape.charge i) (data.shape.charge j) ≠ 0 := by
  obtain ⟨j, _⟩ := data.exists_charge_transverse data.shape.fan.first
  obtain ⟨i, independent⟩ := data.exists_charge_transverse data.shape.labels[j]
  exact ⟨i, j, independent⟩

namespace PresentationShape

variable (p : PresentationShape)

private abbrev LabelCoordinates := Fin p.labels.size → ℤ

/-- On the free generators, eliminate each toric class in favor of the labels it supports. -/
private def collapseBoundary :
    p.fan.Generators p.labels.size →ₗ[ℤ] p.LabelCoordinates :=
  LinearMap.pi fun i => LinearMap.proj (.inl p.labels[i]) + LinearMap.proj (.inr i)

private def includeLabels :
    p.LabelCoordinates →ₗ[ℤ] p.fan.Generators p.labels.size :=
  LinearMap.pi (Sum.elim (fun _ => 0) LinearMap.proj)

private theorem collapseBoundary_apply (x : p.fan.Generators p.labels.size) (i : Fin p.labels.size) :
    p.collapseBoundary x i = x (.inl p.labels[i]) + x (.inr i) :=
  rfl

private theorem collapseBoundary_includeLabels (x : p.LabelCoordinates) :
    p.collapseBoundary (p.includeLabels x) = x := by
  ext i
  rw [p.collapseBoundary_apply]
  exact zero_add (x i)

private theorem includeLabels_single (i : Fin p.labels.size) :
    p.includeLabels (Pi.single i 1) = Pi.single (.inr i) 1 := by
  ext j
  cases j <;> simp [includeLabels, Pi.single_apply]

private theorem collapseBoundary_label (i : Fin p.labels.size) :
    p.collapseBoundary (Pi.single (.inr i) 1) = Pi.single i 1 := by
  rw [← p.includeLabels_single, p.collapseBoundary_includeLabels]

private theorem collapseBoundary_ray (u : Fin p.fan.rays.size) :
    p.collapseBoundary (Pi.single (.inl u) 1) =
      ∑ i with p.labels[i] = u, Pi.single i 1 := by
  ext i
  rw [p.collapseBoundary_apply]
  simp [Pi.single_apply, eq_comm]

/-- The transpose of the charge map in the coordinate dual bases, with a character evaluated
on the supporting ray of each label. -/
def chargeDual : (ℤ × ℤ) →ₗ[ℤ] (Fin p.labels.size → ℤ) :=
  p.collapseBoundary.comp (p.fan.characterRelations p.labels.size)

@[simp] theorem chargeDual_apply (m : ℤ × ℤ) (i : Fin p.labels.size) :
    p.chargeDual m i = m.1 * (p.charge i).1 + m.2 * (p.charge i).2 := by
  change p.collapseBoundary (p.fan.characterRelations p.labels.size m) i = _
  rw [p.collapseBoundary_apply]
  change m.1 * (p.charge i).1 + m.2 * (p.charge i).2 + 0 = _
  exact add_zero _

private theorem chargeDual_dot (x : p.LabelCoordinates) (m : ℤ × ℤ) :
    (LinearEquiv.piRing ℤ ℤ _ ℤ).symm x (p.chargeDual m) =
      m.1 * (chargeMap p.charge x).1 + m.2 * (chargeMap p.charge x).2 := by
  simp only [LinearEquiv.piRing_symm_apply, chargeDual_apply, chargeMap_apply, Prod.fst_sum,
    Prod.snd_sum, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro _ _
  ring

private def chargeKernelToQuotientDual :
    (chargeMap p.charge).ker ≃ₗ[ℤ] Module.Dual ℤ (p.LabelCoordinates ⧸ p.chargeDual.range) := by
  let e := (LinearEquiv.piRing ℤ ℤ (Fin p.labels.size) ℤ).symm
  let annihilator := p.chargeDual.range.dualAnnihilator
  have ker : (chargeMap p.charge).ker = annihilator.comap e.toLinearMap := by
    ext x
    rw [Submodule.mem_comap, LinearEquiv.coe_coe, Submodule.mem_dualAnnihilator, LinearMap.mem_ker]
    constructor
    · intro hx a ha
      obtain ⟨m, rfl⟩ := ha
      change (LinearEquiv.piRing ℤ ℤ _ ℤ).symm x (p.chargeDual m) = 0
      rw [p.chargeDual_dot, hx]
      simp
    · intro hx
      have eval (m : ℤ × ℤ) : _ := hx (p.chargeDual m) (LinearMap.mem_range_self _ _)
      change ∀ m, (LinearEquiv.piRing ℤ ℤ _ ℤ).symm x (p.chargeDual m) = 0 at eval
      simp only [p.chargeDual_dot] at eval
      apply Prod.ext
      · simpa using eval (1, 0)
      · simpa using eval (0, 1)
  exact (LinearEquiv.ofEq _ _ ker).trans
    ((e.ofSubmodule' annihilator).trans p.chargeDual.range.dualQuotEquivDualAnnihilator.symm)

private theorem chargeKernelToQuotientDual_mkQ (x : (chargeMap p.charge).ker) (a : p.LabelCoordinates) :
    p.chargeKernelToQuotientDual x (p.chargeDual.range.mkQ a) = ∑ i, a i * x.val i := by
  unfold chargeKernelToQuotientDual
  rw [LinearEquiv.trans_apply, LinearEquiv.trans_apply, Submodule.mkQ_apply,
    Submodule.dualQuotEquivDualAnnihilator_symm_apply_mk]
  change (((LinearEquiv.piRing ℤ ℤ _ ℤ).symm x.val : Module.Dual ℤ p.LabelCoordinates) a) = _
  exact LinearEquiv.piRing_symm_apply ℤ _ _

private def toChargeQuotient :
    p.LatticeCoordinates →ₗ[ℤ] (p.LabelCoordinates ⧸ p.chargeDual.range) :=
  p.chargeDual.range.mkQ.comp
    (p.collapseBoundary.comp (p.fan.expand p.labels.size))

private theorem toChargeQuotient_reduce (x : p.fan.Generators p.labels.size) :
    p.toChargeQuotient (p.fan.reduce p.labels.size x) =
      p.chargeDual.range.mkQ (p.collapseBoundary x) := by
  apply p.fan.map_expand_reduce _ (p.chargeDual.range.mkQ.comp p.collapseBoundary) _ x
  intro m
  change p.chargeDual.range.mkQ (p.chargeDual m) = 0
  exact (Submodule.Quotient.mk_eq_zero _).mpr (LinearMap.mem_range_self _ _)

private theorem toChargeQuotient_exceptional (i : Fin p.labels.size) :
    p.toChargeQuotient (p.exceptional i) = p.chargeDual.range.mkQ (Pi.single i 1) := by
  rw [exceptional, ← p.fan.reduce_exceptional_unit, p.toChargeQuotient_reduce, p.collapseBoundary_label]

private theorem toChargeQuotient_boundary (u : Fin p.fan.rays.size) :
    p.toChargeQuotient (p.boundaryClass u) = 0 := by
  simp only [boundaryClass, map_sub, map_sum, p.fan.toricBoundary_eq_reduce,
    p.toChargeQuotient_reduce, p.collapseBoundary_ray, p.toChargeQuotient_exceptional, sub_self]

private def fromLabelCoordinates :
    p.LabelCoordinates →ₗ[ℤ] (p.LatticeCoordinates ⧸ p.boundarySpan) :=
  p.boundarySpan.mkQ.comp (p.fan.reduce p.labels.size |>.comp p.includeLabels)

private theorem fromLabelCoordinates_collapse :
    p.fromLabelCoordinates.comp p.collapseBoundary =
      p.boundarySpan.mkQ.comp (p.fan.reduce p.labels.size) := by
  apply (Pi.basisFun ℤ (Fin p.fan.rays.size ⊕ Fin p.labels.size)).ext
  intro u
  simp only [Pi.basisFun_apply, LinearMap.comp_apply]
  cases u with
  | inr i => rw [p.collapseBoundary_label, fromLabelCoordinates, LinearMap.comp_apply,
      LinearMap.comp_apply, p.includeLabels_single]
  | inl u =>
    rw [p.collapseBoundary_ray, map_sum, ← p.fan.toricBoundary_eq_reduce,
      p.toricBoundary_eq_boundary_add_exceptional, map_add, map_sum]
    have zero : p.boundarySpan.mkQ (p.boundaryClass u) = 0 :=
      (Submodule.Quotient.mk_eq_zero _).mpr (p.boundaryClass_mem_boundarySpan u)
    rw [zero, zero_add]
    congr 1
    funext i
    simp [fromLabelCoordinates, p.includeLabels_single, p.fan.reduce_exceptional_unit, exceptional]

private theorem chargeDual_le_ker_fromLabelCoordinates :
    p.chargeDual.range ≤ p.fromLabelCoordinates.ker := by
  rintro _ ⟨m, rfl⟩
  rw [LinearMap.mem_ker]
  change (p.fromLabelCoordinates.comp p.collapseBoundary) (p.fan.characterRelations p.labels.size m) = 0
  rw [p.fromLabelCoordinates_collapse, LinearMap.comp_apply, p.fan.reduce_character, map_zero]

private theorem boundarySpan_le_ker_toChargeQuotient :
    p.boundarySpan ≤ p.toChargeQuotient.ker := by
  rw [p.boundarySpan_eq, Submodule.span_le]
  rintro _ ⟨u, rfl⟩
  exact p.toChargeQuotient_boundary u

/-- The quotient by the strict boundary classes is the cokernel of the integral dual
charge map. This holds for any decorated fan, including charges of nontrivial index. -/
def boundaryQuotientEquiv :
    (p.LatticeCoordinates ⧸ p.boundarySpan) ≃ₗ[ℤ]
      ((Fin p.labels.size → ℤ) ⧸ p.chargeDual.range) :=
  LinearEquiv.ofLinearMap
    (p.boundarySpan.liftQ p.toChargeQuotient p.boundarySpan_le_ker_toChargeQuotient)
    (p.chargeDual.range.liftQ p.fromLabelCoordinates p.chargeDual_le_ker_fromLabelCoordinates)
    (by
      apply LinearMap.ext
      intro q
      obtain ⟨x, rfl⟩ := p.chargeDual.range.mkQ_surjective q
      change p.toChargeQuotient (p.fan.reduce p.labels.size (p.includeLabels x)) = _
      rw [p.toChargeQuotient_reduce, p.collapseBoundary_includeLabels]
      rfl)
    (by
      apply LinearMap.ext
      intro q
      obtain ⟨x, rfl⟩ := p.boundarySpan.mkQ_surjective q
      change (p.fromLabelCoordinates.comp p.collapseBoundary) (p.fan.expand p.labels.size x) = _
      rw [p.fromLabelCoordinates_collapse, LinearMap.comp_apply, p.fan.reduce_expand]
      rfl)

@[simp] theorem boundaryQuotientEquiv_exceptional (i : Fin p.labels.size) :
    p.boundaryQuotientEquiv (p.boundarySpan.mkQ (p.exceptional i)) =
      p.chargeDual.range.mkQ (Pi.single i 1) :=
  p.toChargeQuotient_exceptional i

end PresentationShape

/-- The minimal boundary quotient is the cokernel of the integral charge dual. -/
noncomputable def CoordinateData.boundaryQuotientEquivCharge (data : CoordinateData) :
    ((Fin 10 → ℤ) ⧸ data.boundarySpan) ≃ₗ[ℤ]
      ((Fin data.shape.labels.size → ℤ) ⧸ data.shape.chargeDual.range) :=
  data.boundaryQuotientEquiv.symm.trans data.shape.boundaryQuotientEquiv

@[simp] theorem CoordinateData.boundaryQuotientEquivCharge_exceptional (data : CoordinateData)
    (i : Fin data.shape.labels.size) :
    data.boundaryQuotientEquivCharge (data.boundarySpan.mkQ
      (data.contracted.projection (data.shape.exceptional i))) =
      data.shape.chargeDual.range.mkQ (Pi.single i 1) := by
  rw [← data.boundaryQuotientEquiv_mkQ, boundaryQuotientEquivCharge,
    LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply, data.shape.boundaryQuotientEquiv_exceptional]

private noncomputable def CoordinateData.boundaryOrthogonalToQuotientDual (data : CoordinateData) :
    data.contracted.gram.toBilin'.orthogonal data.boundarySpan ≃ₗ[ℤ]
      Module.Dual ℤ ((Fin 10 → ℤ) ⧸ data.boundarySpan) := by
  let B := data.contracted.gram.toBilin'
  letI : B.flip.IsPerfPair := data.contracted.gram_isPerfPair.flip
  let ann := data.boundarySpan.dualAnnihilator
  let e := B.flip.toPerfPair
  have h : B.orthogonal data.boundarySpan = ann.comap e.toLinearMap := by
    have e_eq : e.toLinearMap = B.flip := LinearMap.ext B.flip.toLinearMap_toPerfPair
    rw [e_eq]
    exact (Submodule.comap_dualAnnihilator_eq_orthogonalBilin B data.boundarySpan).symm
  exact (LinearEquiv.ofEq _ _ h).trans ((e.ofSubmodule' ann).trans data.boundarySpan.dualQuotEquivDualAnnihilator.symm)

private theorem CoordinateData.boundaryOrthogonalToQuotientDual_mkQ (data : CoordinateData)
    (y : data.contracted.gram.toBilin'.orthogonal data.boundarySpan) (a : Fin 10 → ℤ) :
    data.boundaryOrthogonalToQuotientDual y (data.boundarySpan.mkQ a) =
      data.contracted.gram.toBilin' a y := by
  unfold boundaryOrthogonalToQuotientDual
  rw [LinearEquiv.trans_apply, LinearEquiv.trans_apply, Submodule.mkQ_apply,
    Submodule.dualQuotEquivDualAnnihilator_symm_apply_mk]
  exact @LinearMap.toPerfPair_apply _ _ _ _ _ _ _ _
    data.contracted.gram.toBilin'.flip data.contracted.gram_isPerfPair.flip y a

/-- The integral charge kernel is the orthogonal complement of the minimal boundary.
The map uses the dual of the boundary quotient and the perfect intersection pairing. -/
noncomputable def CoordinateData.chargeKernelEquiv (data : CoordinateData) :
    (chargeMap data.shape.charge).ker ≃ₗ[ℤ] data.contracted.gram.toBilin'.orthogonal data.boundarySpan :=
  data.shape.chargeKernelToQuotientDual.trans
    (data.boundaryQuotientEquivCharge.dualMap.trans data.boundaryOrthogonalToQuotientDual.symm)

/-- The intersection with the interior exceptional class recovers the corresponding charge coefficient. -/
theorem CoordinateData.chargeKernelEquiv_pair_exceptional (data : CoordinateData)
    (x : (chargeMap data.shape.charge).ker) (i : Fin data.shape.labels.size) :
    (data.shape.fan.gram data.shape.labels.size).toBilin'
      (data.contracted.embedding (data.chargeKernelEquiv x).val) (data.shape.exceptional i) = x.val i := by
  have symm := Matrix.isSymm_toBilin'_iff_isSymm.mpr (data.shape.fan.gram_isSymm data.shape.labels.size)
  rw [symm.eq, data.contracted.projection_pairing, ← data.boundaryOrthogonalToQuotientDual_mkQ]
  unfold chargeKernelEquiv
  rw [LinearEquiv.trans_apply, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply,
    LinearEquiv.dualMap_apply, data.boundaryQuotientEquivCharge_exceptional,
    data.shape.chargeKernelToQuotientDual_mkQ]
  simp [Pi.single_apply]

@[simp] theorem CoordinateData.chargeKernelEquiv_symm_apply (data : CoordinateData)
    (y : data.contracted.gram.toBilin'.orthogonal data.boundarySpan) (i : Fin data.shape.labels.size) :
    (data.chargeKernelEquiv.symm y).val i = (data.shape.fan.gram data.shape.labels.size).toBilin'
      (data.contracted.embedding y.val) (data.shape.exceptional i) := by
  rw [← data.chargeKernelEquiv_pair_exceptional (data.chargeKernelEquiv.symm y),
    LinearEquiv.apply_symm_apply]

theorem CoordinateData.delta_mem_boundaryOrthogonal (data : CoordinateData) :
    data.delta ∈ data.contracted.gram.toBilin'.orthogonal data.boundarySpan := by
  apply LinearMap.BilinForm.mem_orthogonal_iff.mpr
  have span : data.boundarySpan ≤ (data.contracted.gram.toBilin'.flip data.delta).ker := by
    rw [data.boundarySpan_eq, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    apply LinearMap.mem_ker.mpr
    change data.contracted.gram.toBilin' (data.boundary i) data.delta = 0
    rw [data.contracted.pairing_isSymm.eq]
    exact data.delta_pair_boundary i
  exact fun x hx => LinearMap.mem_ker.mp (span hx)

/-- The radical boundary class corresponds to the vector of positive label weights. -/
theorem CoordinateData.chargeKernelEquiv_symm_delta (data : CoordinateData) (i : Fin data.shape.labels.size) :
    (data.chargeKernelEquiv.symm ⟨data.delta, data.delta_mem_boundaryOrthogonal⟩).val i =
      (data.shape.cycle.vertices[data.shape.rayOfVertex.symm data.shape.labels[i]].weight : ℤ) := by
  rw [data.chargeKernelEquiv_symm_apply]
  change (data.shape.fan.gram data.shape.labels.size).toBilin'
    (data.contracted.embedding data.delta) (data.shape.exceptional i) = _
  rw [data.identities.1, data.shape.weightedBoundary_pair_exceptional_eq]

/-- The null vector of label weights is primitive in the integral charge kernel. -/
theorem CoordinateData.chargeKernelEquiv_symm_delta_isPrimitive (data : CoordinateData) :
    TauCeti.IsPrimitive (data.chargeKernelEquiv.symm ⟨data.delta, data.delta_mem_boundaryOrthogonal⟩) := by
  apply data.chargeKernelEquiv.symm.isPrimitive_iff.mpr
  exact TauCeti.IsPrimitive.of_map (g := (data.contracted.gram.toBilin'.orthogonal data.boundarySpan).subtype)
    data.delta_isPrimitive

/-- Two independent charges together with the positive null vector require at least three labels. -/
theorem CoordinateData.three_le_labelCount (data : CoordinateData) : 3 ≤ data.shape.labels.size := by
  let p := data.shape
  obtain ⟨i, j, det⟩ := data.exists_independent_charges
  have different : i ≠ j := by
    rintro rfl
    exact det (rayDet_self _)
  by_contra! small
  have all : ({i, j} : Finset (Fin p.labels.size)) = Finset.univ := by
    apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
    rw [Finset.card_pair different, Finset.card_univ, Fintype.card_fin]
    exact Nat.le_of_lt_succ small
  let x := data.chargeKernelEquiv.symm ⟨data.delta, data.delta_mem_boundaryOrthogonal⟩
  have zero := LinearMap.mem_ker.mp x.property
  rw [chargeMap_apply, ← all, Finset.sum_pair different] at zero
  have relation := congrArg (fun u => rayDet u (data.shape.charge j)) zero
  simp only [rayDet_add_left, rayDet_smul_left, rayDet_self, mul_zero, add_zero] at relation
  have rhs : rayDet (0 : ℤ × ℤ) (data.shape.charge j) = 0 := by simp [rayDet, Matrix.det_fin_two_of]
  rw [rhs] at relation
  have coeffZero : x.val i = 0 := (mul_eq_zero.mp relation).resolve_right det
  have positive : 0 < x.val i := by
    change 0 < (data.chargeKernelEquiv.symm ⟨data.delta, data.delta_mem_boundaryOrthogonal⟩).val i
    rw [data.chargeKernelEquiv_symm_delta]
    exact Int.natCast_pos.mpr (p.cycle.weight_pos (List.getElem_mem (Fin.isLt _)))
  exact (ne_of_gt positive) coeffZero

/-- A valid rank-ten presentation has at most nine minimal boundary components. -/
theorem CoordinateData.boundaryCount_le_nine (data : CoordinateData) : data.shape.n ≤ 9 := by
  have count := data.labelCount_add_boundary
  have labels := data.three_le_labelCount
  omega

end ClusterFactorization
