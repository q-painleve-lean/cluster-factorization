/-
Copyright (c) 2026 The ClusterFactorization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ClusterFactorization contributors
-/

module

public import ClusterFactorization.Geometry.Toric.Algebraic.Lattice.Charge.Hom
public import ClusterFactorization.Geometry.Toric.Algebraic.Lattice.Boundary.Coordinates.Quotient
public import ClusterFactorization.Geometry.Toric.Algebraic.Lattice.Unimodular
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal

/-! # Interior charges, boundary quotients, and the charge kernel -/

public section

namespace ClusterFactorization

open Matrix
open scoped Matrix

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
noncomputable def Boundary.Coordinates.boundaryQuotientEquivCharge {p : PresentationShape} {d : ℕ} {data : Boundary.Coordinates p d}
    (checked : Boundary.coordinates p = .ok ⟨d, data⟩) :
    ((Fin d → ℤ) ⧸ data.boundarySpan) ≃ₗ[ℤ]
      ((Fin p.labels.size → ℤ) ⧸ p.chargeDual.range) :=
  (Boundary.Coordinates.boundaryQuotientEquiv checked).symm.trans p.boundaryQuotientEquiv

@[simp] theorem Boundary.Coordinates.boundaryQuotientEquivCharge_exceptional {p : PresentationShape} {d : ℕ} {data : Boundary.Coordinates p d}
    (checked : Boundary.coordinates p = .ok ⟨d, data⟩)
    (i : Fin p.labels.size) :
    Boundary.Coordinates.boundaryQuotientEquivCharge checked (data.boundarySpan.mkQ
      (data.projection (p.exceptional i))) =
      p.chargeDual.range.mkQ (Pi.single i 1) := by
  rw [← Boundary.Coordinates.boundaryQuotientEquiv_mkQ checked, boundaryQuotientEquivCharge,
    LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply, p.boundaryQuotientEquiv_exceptional]

private noncomputable def Boundary.Coordinates.boundaryOrthogonalToQuotientDual {p : PresentationShape} {d : ℕ} (data : Boundary.Coordinates p d) :
    data.gram.toBilin'.orthogonal data.boundarySpan ≃ₗ[ℤ]
      Module.Dual ℤ ((Fin d → ℤ) ⧸ data.boundarySpan) := by
  let B := data.gram.toBilin'
  letI : B.flip.IsPerfPair := data.gram_isPerfPair.flip
  let ann := data.boundarySpan.dualAnnihilator
  let e := B.flip.toPerfPair
  have h : B.orthogonal data.boundarySpan = ann.comap e.toLinearMap := by
    have e_eq : e.toLinearMap = B.flip := LinearMap.ext B.flip.toLinearMap_toPerfPair
    rw [e_eq]
    exact (Submodule.comap_dualAnnihilator_eq_orthogonalBilin B data.boundarySpan).symm
  exact (LinearEquiv.ofEq _ _ h).trans ((e.ofSubmodule' ann).trans data.boundarySpan.dualQuotEquivDualAnnihilator.symm)

private theorem Boundary.Coordinates.boundaryOrthogonalToQuotientDual_mkQ {p : PresentationShape} {d : ℕ} {data : Boundary.Coordinates p d}
    (y : data.gram.toBilin'.orthogonal data.boundarySpan) (a : Fin d → ℤ) :
    data.boundaryOrthogonalToQuotientDual y (data.boundarySpan.mkQ a) =
      data.gram.toBilin' a y := by
  unfold boundaryOrthogonalToQuotientDual
  rw [LinearEquiv.trans_apply, LinearEquiv.trans_apply, Submodule.mkQ_apply,
    Submodule.dualQuotEquivDualAnnihilator_symm_apply_mk]
  exact @LinearMap.toPerfPair_apply _ _ _ _ _ _ _ _
    data.gram.toBilin'.flip data.gram_isPerfPair.flip y a

/-- The integral charge kernel is the orthogonal complement of the minimal boundary.
The map uses the dual of the boundary quotient and the perfect intersection pairing. -/
noncomputable def Boundary.Coordinates.chargeKernelEquiv {p : PresentationShape} {d : ℕ} {data : Boundary.Coordinates p d}
    (checked : Boundary.coordinates p = .ok ⟨d, data⟩) :
    (chargeMap p.charge).ker ≃ₗ[ℤ] data.gram.toBilin'.orthogonal data.boundarySpan :=
  p.chargeKernelToQuotientDual.trans
    ((Boundary.Coordinates.boundaryQuotientEquivCharge checked).dualMap.trans data.boundaryOrthogonalToQuotientDual.symm)

/-- The intersection with the interior exceptional class recovers the corresponding charge coefficient. -/
theorem Boundary.Coordinates.chargeKernelEquiv_pair_exceptional {p : PresentationShape} {d : ℕ} {data : Boundary.Coordinates p d}
    (checked : Boundary.coordinates p = .ok ⟨d, data⟩)
    (x : (chargeMap p.charge).ker) (i : Fin p.labels.size) :
    (p.fan.gram p.labels.size).toBilin'
      (data.embedding (Boundary.Coordinates.chargeKernelEquiv checked x).val) (p.exceptional i) = x.val i := by
  have symm := Matrix.isSymm_toBilin'_iff_isSymm.mpr (p.fan.gram_isSymm p.labels.size)
  rw [symm.eq, data.projection_pairing, ← boundaryOrthogonalToQuotientDual_mkQ (data := data)]
  unfold chargeKernelEquiv
  rw [LinearEquiv.trans_apply, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply,
    LinearEquiv.dualMap_apply, Boundary.Coordinates.boundaryQuotientEquivCharge_exceptional checked,
    p.chargeKernelToQuotientDual_mkQ]
  simp [Pi.single_apply]

@[simp] theorem Boundary.Coordinates.chargeKernelEquiv_symm_apply {p : PresentationShape} {d : ℕ} {data : Boundary.Coordinates p d}
    (checked : Boundary.coordinates p = .ok ⟨d, data⟩)
    (y : data.gram.toBilin'.orthogonal data.boundarySpan) (i : Fin p.labels.size) :
    ((Boundary.Coordinates.chargeKernelEquiv checked).symm y).val i = (p.fan.gram p.labels.size).toBilin'
      (data.embedding y.val) (p.exceptional i) := by
  rw [← Boundary.Coordinates.chargeKernelEquiv_pair_exceptional checked ((Boundary.Coordinates.chargeKernelEquiv checked).symm y),
    LinearEquiv.apply_symm_apply]

end ClusterFactorization
