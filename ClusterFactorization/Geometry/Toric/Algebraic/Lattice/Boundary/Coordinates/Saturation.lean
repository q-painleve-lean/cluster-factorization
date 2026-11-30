/-
Copyright (c) 2026 The ClusterFactorization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ClusterFactorization contributors
-/

module

public import ClusterFactorization.Geometry.Toric.Algebraic.Lattice.Boundary.Coordinates.Null
public import Mathlib.Algebra.Module.Torsion.Basic

import TauCeti.Algebra.Module.Submodule.Quotient
import TauCeti.LinearAlgebra.BilinearForm.LinearIndependent

/-! # Saturation of the minimal boundary span -/

public section

namespace ClusterFactorization

/-- The determinant of the minimal boundary with its last class omitted. -/
theorem CoordinateData.boundary_castSucc_gramDet (data : CoordinateData)
    {n : ℕ} (size : data.shape.n = n + 1) :
    let entry (i : Fin n) := data.boundary (finCongr size.symm i.castSucc)
    (Matrix.of fun i j => data.contracted.gram.toBilin' (entry i) (entry j)).det =
      (-1 : ℤ) ^ n * ((n : ℤ) + 1) := by
  dsimp only
  have form : (Matrix.of fun (i j : Fin n) =>
      data.contracted.gram.toBilin' (data.boundary (finCongr size.symm i.castSucc))
        (data.boundary (finCongr size.symm j.castSucc))) =
      Matrix.of (fun i j : Fin n => Boundary.cyclePairing (n + 1) i.castSucc j.castSucc) := by
    ext i j
    rw [Matrix.of_apply, Matrix.of_apply, data.cycle_pairing, Boundary.cyclePairing_cast]
  rw [form, Boundary.det_cyclePairing_castSucc]

/-- The consecutive boundary classes retained after removing the last one are independent. -/
theorem CoordinateData.boundary_castSucc_linearIndependent (data : CoordinateData)
    {n : ℕ} (size : data.shape.n = n + 1) :
    LinearIndependent ℤ (fun i : Fin n => data.boundary (finCongr size.symm i.castSucc)) := by
  apply data.contracted.gram.toBilin'.linearIndependent_of_det_ne_zero
  rw [data.boundary_castSucc_gramDet size]
  exact mul_ne_zero (pow_ne_zero _ (by decide)) (by positivity)

/-- The integral saturation of the minimal boundary span, as the preimage of the torsion
in its quotient. -/
def CoordinateData.saturatedBoundarySpan (data : CoordinateData) : Submodule ℤ (Fin 10 → ℤ) :=
  (Submodule.torsion ℤ ((Fin 10 → ℤ) ⧸ data.boundarySpan)).comap data.boundarySpan.mkQ

theorem CoordinateData.mem_saturatedBoundarySpan (data : CoordinateData) (x : Fin 10 → ℤ) :
    x ∈ data.saturatedBoundarySpan ↔ ∃ a : ℤ, a ≠ 0 ∧ a • x ∈ data.boundarySpan := by
  rw [saturatedBoundarySpan, Submodule.mem_comap, Submodule.mem_torsion_iff]
  constructor
  · rintro ⟨a, ha⟩
    refine ⟨a.val, mem_nonZeroDivisors_iff_ne_zero.mp a.property, ?_⟩
    change (a : ℤ) • data.boundarySpan.mkQ x = 0 at ha
    rw [← map_smul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at ha
    exact ha
  · rintro ⟨a, nonzero, ha⟩
    refine ⟨⟨a, mem_nonZeroDivisors_iff_ne_zero.mpr nonzero⟩, ?_⟩
    change a • data.boundarySpan.mkQ x = 0
    rw [← map_smul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact ha

/-- The boundary saturation modulo the original span identifies with the torsion in the boundary quotient. -/
noncomputable def CoordinateData.boundarySaturationQuotientEquivTorsion (data : CoordinateData) :
    (data.saturatedBoundarySpan ⧸ data.boundarySpan.comap data.saturatedBoundarySpan.subtype) ≃ₗ[ℤ]
      Submodule.torsion ℤ ((Fin 10 → ℤ) ⧸ data.boundarySpan) := by
  let S := data.boundarySpan
  let T := Submodule.torsion ℤ ((Fin 10 → ℤ) ⧸ S)
  have hS : (⊥ : Submodule ℤ ((Fin 10 → ℤ) ⧸ S)).comap S.mkQ = S :=
    (Submodule.comap_bot _).trans (Submodule.ker_mkQ _)
  have hT : (⊥ : Submodule ℤ ((Fin 10 → ℤ) ⧸ S)).comap T.subtype = ⊥ := by simp
  have e := S.mkQ.comapSubquotientEquivOfSurjective S.mkQ_surjective ⊥ T
  rw [hS] at e
  exact e.trans (Submodule.quotEquivOfEqBot _ hT)

/-- The original minimal boundary lies in the perpendicular of the null class. -/
theorem CoordinateData.boundarySpan_le_nullOrthogonal (data : CoordinateData) :
    data.boundarySpan ≤ data.contracted.gram.toBilin'.orthogonal (Submodule.span ℤ {data.delta}) := by
  rw [data.boundarySpan_eq]
  apply Submodule.span_le.mpr
  rintro _ ⟨i, rfl⟩
  apply data.contracted.gram.toBilin'.mem_orthogonal_iff.mpr
  intro y hy
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hy
  simp only [map_smul, LinearMap.smul_apply, data.delta_pair_boundary, smul_zero]

/-- The null line is contained in the integral minimal boundary span. -/
theorem CoordinateData.nullLine_le_boundarySpan (data : CoordinateData) :
    Submodule.span ℤ {data.delta} ≤ data.boundarySpan := by
  apply Submodule.span_le.mpr
  rintro x (rfl : x = data.delta)
  rw [data.delta_eq, data.boundarySpan_eq]
  exact (Submodule.span ℤ (Set.range data.boundary)).sum_mem fun i _ =>
    Submodule.subset_span (Set.mem_range_self i)

/-- Taking saturation does not leave the perpendicular of the null class. -/
theorem CoordinateData.saturatedBoundarySpan_le_nullOrthogonal (data : CoordinateData) :
    data.saturatedBoundarySpan ≤
      data.contracted.gram.toBilin'.orthogonal (Submodule.span ℤ {data.delta}) := by
  let B := data.contracted.gram.toBilin'
  intro x hx
  obtain ⟨a, ha, hax⟩ := (data.mem_saturatedBoundarySpan x).mp hx
  apply B.mem_orthogonal_iff.mpr
  intro y hy
  have zero := (B.mem_orthogonal_iff.mp (data.boundarySpan_le_nullOrthogonal hax)) y hy
  rw [map_smul, smul_eq_mul] at zero
  exact (mul_eq_zero.mp zero).resolve_left ha

/-- The projection of the minimal boundary span to the complement of the null plane. -/
def CoordinateData.projectedBoundarySpan (data : CoordinateData) (f : Fin 10 → ℤ)
    (pair : data.contracted.gram.toBilin' data.delta f = 1) :
    Submodule ℤ (data.contracted.gram.toBilin'.orthogonal (Submodule.span ℤ (Set.range ![data.delta, f]))) :=
  let D := data.contracted.gram.toBilin'.orthogonal (Submodule.span ℤ {data.delta})
  (data.boundarySpan.comap D.subtype).map (data.projectNullOrthogonal f pair)

/-- An element of the complement lies in the projected saturation precisely
when a nonzero multiple lies in the projected integral boundary span. -/
theorem CoordinateData.mem_projectedSaturatedBoundarySpan (data : CoordinateData) (f : Fin 10 → ℤ)
    (pair : data.contracted.gram.toBilin' data.delta f = 1) :
    let D := data.contracted.gram.toBilin'.orthogonal (Submodule.span ℤ {data.delta})
    let P := data.projectNullOrthogonal f pair
    ∀ x, x ∈ (data.saturatedBoundarySpan.comap D.subtype).map P ↔
      ∃ a : ℤ, a ≠ 0 ∧ a • x ∈ data.projectedBoundarySpan f pair := by
  let D := data.contracted.gram.toBilin'.orthogonal (Submodule.span ℤ {data.delta})
  let P := data.projectNullOrthogonal f pair
  have ker_le : P.ker ≤ data.boundarySpan.comap D.subtype := by
    rw [data.ker_projectNullOrthogonal f pair]
    exact Submodule.comap_mono data.nullLine_le_boundarySpan
  change ∀ x, x ∈ (data.saturatedBoundarySpan.comap D.subtype).map P ↔
    ∃ a : ℤ, a ≠ 0 ∧ a • x ∈ data.projectedBoundarySpan f pair
  intro x
  constructor
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨a, ha, h⟩ := (data.mem_saturatedBoundarySpan y.val).mp hy
    exact ⟨a, ha, ⟨a • y, h, P.map_smul a y⟩⟩
  · rintro ⟨a, ha, hx⟩
    obtain ⟨y, rfl⟩ := data.projectNullOrthogonal_surjective f pair x
    refine ⟨y, (data.mem_saturatedBoundarySpan y.val).mpr ⟨a, ha, ?_⟩, rfl⟩
    have h : a • y ∈ ((data.boundarySpan.comap D.subtype).map P).comap P := by
      change P (a • y) ∈ data.projectedBoundarySpan f pair
      rw [map_smul]
      exact hx
    rwa [Submodule.comap_map_eq_self ker_le] at h

/-- Projection through the null line preserves the saturation subquotient of the boundary. -/
noncomputable def CoordinateData.projectedBoundarySaturationQuotientEquiv (data : CoordinateData)
    (f : Fin 10 → ℤ) (pair : data.contracted.gram.toBilin' data.delta f = 1) :
    let D := data.contracted.gram.toBilin'.orthogonal (Submodule.span ℤ {data.delta})
    let S := (data.saturatedBoundarySpan.comap D.subtype).map (data.projectNullOrthogonal f pair)
    (data.saturatedBoundarySpan ⧸ data.boundarySpan.comap data.saturatedBoundarySpan.subtype) ≃ₗ[ℤ]
      (S ⧸ (data.projectedBoundarySpan f pair).comap S.subtype) := by
  let D := data.contracted.gram.toBilin'.orthogonal (Submodule.span ℤ {data.delta})
  let P := data.projectNullOrthogonal f pair
  let M := data.boundarySpan.comap D.subtype
  let T := data.saturatedBoundarySpan.comap D.subtype
  have incl : data.boundarySpan ≤ data.saturatedBoundarySpan := by
    intro x hx
    exact (data.mem_saturatedBoundarySpan x).mpr ⟨1, one_ne_zero, by simpa only [one_smul] using hx⟩
  have kerM : P.ker ≤ M := by
    rw [data.ker_projectNullOrthogonal f pair]
    exact Submodule.comap_mono data.nullLine_le_boundarySpan
  have kerT : P.ker ≤ T := kerM.trans (Submodule.comap_mono incl)
  have original := D.subtype.mapSubquotientEquivOfInjective D.subtype_injective M T
  have mapM : M.map D.subtype = data.boundarySpan := by
    rw [show M = data.boundarySpan.comap D.subtype from rfl, Submodule.map_comap_subtype,
      inf_eq_right.mpr data.boundarySpan_le_nullOrthogonal]
  have mapT : T.map D.subtype = data.saturatedBoundarySpan := by
    rw [show T = data.saturatedBoundarySpan.comap D.subtype from rfl, Submodule.map_comap_subtype,
      inf_eq_right.mpr data.saturatedBoundarySpan_le_nullOrthogonal]
  rw [mapM, mapT] at original
  have projected := P.comapSubquotientEquivOfSurjective (data.projectNullOrthogonal_surjective f pair)
    (M.map P) (T.map P)
  rw [Submodule.comap_map_eq_self kerM, Submodule.comap_map_eq_self kerT] at projected
  exact original.trans projected

/-- A minimal boundary component, projected to the orthogonal complement of the null plane. -/
def CoordinateData.projectedBoundaryClass (data : CoordinateData) (f : Fin 10 → ℤ)
    (pair : data.contracted.gram.toBilin' data.delta f = 1) (i : Fin data.shape.n) :
    data.contracted.gram.toBilin'.orthogonal (Submodule.span ℤ (Set.range ![data.delta, f])) :=
  data.projectNullOrthogonal f pair
    ⟨data.boundary i, data.boundarySpan_le_nullOrthogonal (by
      rw [data.boundarySpan_eq]
      exact Submodule.subset_span (Set.mem_range_self i))⟩

/-- The projected components keep the original cycle pairing. -/
theorem CoordinateData.projectedBoundaryClass_pairing (data : CoordinateData) (f : Fin 10 → ℤ)
    (pair : data.contracted.gram.toBilin' data.delta f = 1) (i j : Fin data.shape.n) :
    data.contracted.gram.toBilin' (data.projectedBoundaryClass f pair i).val
      (data.projectedBoundaryClass f pair j).val = Boundary.cyclePairing data.shape.n i j := by
  unfold projectedBoundaryClass
  rw [data.projectNullOrthogonal_pairing]
  exact data.cycle_pairing i j

theorem CoordinateData.projectedBoundarySpan_eq_span (data : CoordinateData) (f : Fin 10 → ℤ)
    (pair : data.contracted.gram.toBilin' data.delta f = 1) :
    data.projectedBoundarySpan f pair = Submodule.span ℤ (Set.range (data.projectedBoundaryClass f pair)) := by
  let D := data.contracted.gram.toBilin'.orthogonal (Submodule.span ℤ {data.delta})
  let P := data.projectNullOrthogonal f pair
  let v (i : Fin data.shape.n) : D :=
    ⟨data.boundary i, data.boundarySpan_le_nullOrthogonal (by
      rw [data.boundarySpan_eq]
      exact Submodule.subset_span (Set.mem_range_self i))⟩
  have map_span : (Submodule.span ℤ (Set.range v)).map D.subtype = data.boundarySpan := by
    rw [Submodule.map_span, ← Set.range_comp, data.boundarySpan_eq]
    rfl
  have hc : data.boundarySpan.comap D.subtype = Submodule.span ℤ (Set.range v) := by
    rw [← map_span, Submodule.comap_map_eq_self (by simp [LinearMap.ker_eq_bot.mpr D.subtype_injective])]
  unfold projectedBoundarySpan
  change (data.boundarySpan.comap D.subtype).map P = _
  rw [hc, Submodule.map_span, ← Set.range_comp]
  rfl

theorem CoordinateData.sum_projectedBoundaryClass (data : CoordinateData) (f : Fin 10 → ℤ)
    (pair : data.contracted.gram.toBilin' data.delta f = 1) :
    ∑ i, data.projectedBoundaryClass f pair i = 0 := by
  let D := data.contracted.gram.toBilin'.orthogonal (Submodule.span ℤ {data.delta})
  let P := data.projectNullOrthogonal f pair
  let v (i : Fin data.shape.n) : D :=
    ⟨data.boundary i, data.boundarySpan_le_nullOrthogonal (by
      rw [data.boundarySpan_eq]
      exact Submodule.subset_span (Set.mem_range_self i))⟩
  change ∑ i, P (v i) = 0
  rw [← map_sum, ← LinearMap.mem_ker, data.ker_projectNullOrthogonal f pair]
  have value : (∑ i, v i).val = data.delta := by
    change D.subtype (∑ i, v i) = data.delta
    rw [map_sum, data.delta_eq]
    rfl
  change (∑ i, v i).val ∈ Submodule.span ℤ {data.delta}
  rw [value]
  exact Submodule.mem_span_singleton_self _

/-- All but one cyclic boundary component form a generating set in the null quotient. -/
theorem CoordinateData.projectedBoundarySpan_castSucc (data : CoordinateData) (f : Fin 10 → ℤ)
    (pair : data.contracted.gram.toBilin' data.delta f = 1)
    {n : ℕ} (size : data.shape.n = n + 1) :
    data.projectedBoundarySpan f pair = Submodule.span ℤ (Set.range (fun i : Fin n =>
      data.projectedBoundaryClass f pair (finCongr size.symm i.castSucc))) := by
  let v (i : Fin (n + 1)) := data.projectedBoundaryClass f pair (finCongr size.symm i)
  let S := Submodule.span ℤ (Set.range (fun i : Fin n => v i.castSucc))
  have zero : (∑ i, v i) = 0 := by
    change (∑ i, data.projectedBoundaryClass f pair (finCongr size.symm i)) = 0
    rw [Equiv.sum_comp, data.sum_projectedBoundaryClass]
  have last : v (Fin.last n) = -(∑ i : Fin n, v i.castSucc) := by
    rw [Fin.sum_univ_castSucc] at zero
    exact eq_neg_of_add_eq_zero_right zero
  rw [data.projectedBoundarySpan_eq_span]
  change Submodule.span ℤ (Set.range (data.projectedBoundaryClass f pair)) = S
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro y ⟨i, rfl⟩
    obtain ⟨j, rfl⟩ := (finCongr size.symm).surjective i
    refine Fin.lastCases ?_ (fun k => Submodule.subset_span (Set.mem_range_self k)) j
    change v (Fin.last n) ∈ S
    rw [last]
    exact S.neg_mem (S.sum_mem fun k _ => Submodule.subset_span (Set.mem_range_self k))
  · apply Submodule.span_mono
    rintro _ ⟨i, rfl⟩
    exact Set.mem_range_self _

/-- The Gram determinant in the cut cyclic boundary basis is the signed
determinant of the corresponding negative Cartan matrix. -/
theorem CoordinateData.projectedBoundaryClass_castSucc_gramDet (data : CoordinateData)
    (f : Fin 10 → ℤ) (pair : data.contracted.gram.toBilin' data.delta f = 1)
    {n : ℕ} (size : data.shape.n = n + 1) :
    let B := data.contracted.gram.toBilin'
    let W := B.orthogonal (Submodule.span ℤ (Set.range ![data.delta, f]))
    let v (i : Fin n) := data.projectedBoundaryClass f pair (finCongr size.symm i.castSucc)
    (Matrix.of fun i j => (B.restrict W) (v i) (v j)).det =
      (-1 : ℤ) ^ n * ((n : ℤ) + 1) := by
  dsimp only
  convert data.boundary_castSucc_gramDet size using 2
  ext i j
  rw [Matrix.of_apply, Matrix.of_apply, LinearMap.BilinForm.restrict_apply, LinearMap.domRestrict_apply,
    data.projectedBoundaryClass_pairing, data.cycle_pairing]

/-- The cut cycle gives an integral basis of the projected boundary lattice. -/
noncomputable def CoordinateData.projectedBoundaryBasis (data : CoordinateData) (f : Fin 10 → ℤ)
    (pair : data.contracted.gram.toBilin' data.delta f = 1)
    {n : ℕ} (size : data.shape.n = n + 1) :
    Module.Basis (Fin n) ℤ (data.projectedBoundarySpan f pair) := by
  let B := data.contracted.gram.toBilin'
  let W := B.orthogonal (Submodule.span ℤ (Set.range ![data.delta, f]))
  let v (i : Fin n) := data.projectedBoundaryClass f pair (finCongr size.symm i.castSucc)
  have independent : LinearIndependent ℤ v := by
    apply (B.restrict W).linearIndependent_of_det_ne_zero
    rw [show (Matrix.of fun i j => (B.restrict W) (v i) (v j)).det = _ from
      data.projectedBoundaryClass_castSucc_gramDet f pair size]
    exact mul_ne_zero (pow_ne_zero _ (by decide)) (by positivity)
  exact (Module.Basis.span independent).map
    (LinearEquiv.ofEq _ _ (data.projectedBoundarySpan_castSucc f pair size).symm)

@[simp] theorem CoordinateData.projectedBoundaryBasis_val (data : CoordinateData) (f : Fin 10 → ℤ)
    (pair : data.contracted.gram.toBilin' data.delta f = 1)
    {n : ℕ} (size : data.shape.n = n + 1) (i : Fin n) :
    (data.projectedBoundaryBasis f pair size i).val =
      data.projectedBoundaryClass f pair (finCongr size.symm i.castSucc) := by
  unfold projectedBoundaryBasis
  rw [Module.Basis.map_apply, LinearEquiv.coe_ofEq_apply, Module.Basis.coe_span_apply]

end ClusterFactorization
