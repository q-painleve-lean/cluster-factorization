/-
Copyright (c) 2026 The ClusterFactorization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ClusterFactorization contributors
-/

module

public import ClusterFactorization.Geometry.Toric.Algebraic.Lattice.Boundary.Coordinates.Null.Presentation
public import ClusterFactorization.Geometry.Toric.Algebraic.Lattice.Boundary.Pairing
public import ClusterFactorization.Geometry.Toric.Algebraic.Lattice.Unimodular
public import TauCeti.LinearAlgebra.BilinearForm.Orthogonal

import ClusterFactorization.Geometry.Toric.Algebraic.Lattice.Signature
import TauCeti.LinearAlgebra.PerfectPairing.Basis

/-! # The primitive null class of the contracted boundary -/

public section

namespace ClusterFactorization.Boundary

open Matrix LinearMap

/-- The primitive isotropic class pairs to one with an integral class. -/
theorem PrimitiveNullCoordinates.exists_delta_pairing_one (data : PrimitiveNullCoordinates) :
    ∃ f : Fin data.rank → ℤ, data.contracted.gram.toBilin' data.delta f = 1 := by
  obtain ⟨L, hL⟩ := TauCeti.isPrimitive_def.mp data.delta_isPrimitive
  obtain ⟨f, hf⟩ := data.contracted.gram_isPerfPair.bijective_right.surjective L
  exact ⟨f, (DFunLike.congr_fun hf data.delta).trans hL⟩

/-- The primitive null class is characteristic for the contracted intersection form. -/
theorem PrimitiveNullCoordinates.delta_isCharacteristic (data : PrimitiveNullCoordinates) :
    data.contracted.gram.toBilin'.IsCharacteristic data.delta := by
  let s := data.contracted
  have projected : s.projection data.shape.canonicalClass = -data.delta := by
    rw [data.delta_eq]
    exact Boundary.coordinates_projection_canonical data.contraction_eq
  apply BilinForm.isCharacteristic_neg_iff.mp
  apply BilinForm.isCharacteristic_iff.mpr
  intro x
  change (2 : ℤ) ∣ s.gram.toBilin' (-data.delta) x - s.gram.toBilin' x x
  rw [← projected, ← s.projection_pairing, ← s.pairing x x]
  exact BilinForm.isCharacteristic_iff.mp data.shape.canonicalClass_isCharacteristic (s.embedding x)

/-- Normalize a dual of the primitive null class to have square minus one.
Together with the null class it gives the unimodular rank-two block. -/
theorem PrimitiveNullCoordinates.exists_null_partner (data : PrimitiveNullCoordinates) :
    ∃ f : Fin data.rank → ℤ, data.contracted.gram.toBilin' data.delta f = 1 ∧
      data.contracted.gram.toBilin' f f = -1 := by
  let B := data.contracted.gram.toBilin'
  obtain ⟨g, hg⟩ := data.exists_delta_pairing_one
  obtain ⟨k, hk⟩ := BilinForm.isCharacteristic_iff.mp data.delta_isCharacteristic g
  have reverse : B g data.delta = 1 := (data.contracted.pairing_isSymm.eq _ _).trans hg
  let f := g + (k - 1) • data.delta
  have square : B data.delta data.delta = 0 := data.delta_square
  change B data.delta g = 1 at hg
  change B data.delta g - B g g = _ at hk
  rw [hg] at hk
  refine ⟨f, ?_, ?_⟩
  · change B data.delta (g + (k - 1) • data.delta) = 1
    rw [map_add, map_smul, hg, square, smul_zero, add_zero]
  · change B (g + (k - 1) • data.delta) (g + (k - 1) • data.delta) = -1
    simp only [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply,
      hg, reverse, square, smul_eq_mul, mul_zero, add_zero, mul_one]
    linarith

private theorem nullPair_independent (data : PrimitiveNullCoordinates) (f : Fin data.rank → ℤ)
    (pair : data.contracted.gram.toBilin' data.delta f = 1)
    (square : data.contracted.gram.toBilin' f f = -1) :
    LinearIndependent ℤ (![data.delta, f] : Fin 2 → Fin data.rank → ℤ) := by
  let B := data.contracted.gram.toBilin'
  change B data.delta f = 1 at pair
  change B f f = -1 at square
  have zero : B data.delta data.delta = 0 := data.delta_square
  have reverse : B f data.delta = 1 := (data.contracted.pairing_isSymm.eq _ _).trans pair
  apply Fintype.linearIndependent_iff.mpr
  intro c hc i
  rw [Fin.sum_univ_two] at hc
  change c 0 • data.delta + c 1 • f = 0 at hc
  have second := congrArg (B data.delta) hc
  have first := congrArg (B f) hc
  simp only [map_add, map_smul, zero, pair, reverse, square, smul_eq_mul,
    mul_zero, zero_add, mul_one, map_zero] at first second
  fin_cases i
  · change c (0 : Fin 2) = 0
    simpa [second] using first
  · exact second

/-- The two normalized null-plane generators split off as an orthogonal direct summand. -/
theorem PrimitiveNullCoordinates.nullPlane_isCompl (data : PrimitiveNullCoordinates) (f : Fin data.rank → ℤ)
    (pair : data.contracted.gram.toBilin' data.delta f = 1)
    (square : data.contracted.gram.toBilin' f f = -1) :
    let U := Submodule.span ℤ (Set.range ![data.delta, f])
    IsCompl U (data.contracted.gram.toBilin'.orthogonal U) := by
  let B := data.contracted.gram.toBilin'
  let v : Fin 2 → Fin data.rank → ℤ := ![data.delta, f]
  let U := Submodule.span ℤ (Set.range v)
  have symm : B.IsSymm := data.contracted.pairing_isSymm
  change B data.delta f = 1 at pair
  change B f f = -1 at square
  have zero : B data.delta data.delta = 0 := data.delta_square
  have reverse : B f data.delta = 1 := (symm.eq _ _).trans pair
  have independent : LinearIndependent ℤ v := nullPair_independent data f pair square
  let b : Module.Basis (Fin 2) ℤ U := Module.Basis.span independent
  have entries : (B.restrict U).toMatrix b = !![0, 1; 1, -1] := by
    ext i j
    rw [BilinForm.toMatrix_apply, BilinForm.restrict_apply, LinearMap.domRestrict_apply]
    rw [show (b i).val = v i from Module.Basis.coe_span_apply independent i,
      show (b j).val = v j from Module.Basis.coe_span_apply independent j]
    fin_cases i <;> fin_cases j <;> simp [v, zero, pair, reverse, square]
  have unit : IsUnit (LinearMap.toMatrix₂ b b (B.restrict U)).det := by
    change IsUnit ((B.restrict U).toMatrix b).det
    rw [entries, Matrix.det_fin_two_of]
    decide
  exact B.isCompl_orthogonal_of_restrict_bijective U (symm.restrict U)
    (b.isPerfPair_of_isUnit_det b _ unit).bijective_left

/-- The orthogonal complement of the split null plane has rank eight. -/
theorem PrimitiveNullCoordinates.nullPlane_orthogonal_finrank (data : PrimitiveNullCoordinates) (f : Fin data.rank → ℤ)
    (pair : data.contracted.gram.toBilin' data.delta f = 1)
    (square : data.contracted.gram.toBilin' f f = -1) :
    let U := Submodule.span ℤ (Set.range ![data.delta, f])
    Module.finrank ℤ (data.contracted.gram.toBilin'.orthogonal U) = 8 := by
  let U := Submodule.span ℤ (Set.range ![data.delta, f])
  let W := data.contracted.gram.toBilin'.orthogonal U
  let b : Module.Basis (Fin 2) ℤ U := Module.Basis.span (nullPair_independent data f pair square)
  have rankU : Module.finrank ℤ U = 2 := by simpa using Module.finrank_eq_card_basis b
  have rank := (U.prodEquivOfIsCompl W (data.nullPlane_isCompl f pair square)).finrank_eq
  rw [Module.finrank_prod, rankU, Module.finrank_fin_fun] at rank
  have ten := data.rank_eq_ten
  change Module.finrank ℤ W = 8
  omega

/-- The complement of the null plane has a perfect integral pairing. -/
theorem PrimitiveNullCoordinates.nullPlane_orthogonal_isPerfPair (data : PrimitiveNullCoordinates) (f : Fin data.rank → ℤ)
    (pair : data.contracted.gram.toBilin' data.delta f = 1)
    (square : data.contracted.gram.toBilin' f f = -1) :
    let B := data.contracted.gram.toBilin'
    let U := Submodule.span ℤ (Set.range ![data.delta, f])
    (B.restrict (B.orthogonal U)).IsPerfPair := by
  let B := data.contracted.gram.toBilin'
  let U := Submodule.span ℤ (Set.range ![data.delta, f])
  have symm : B.IsSymm := data.contracted.pairing_isSymm
  have perf : B.IsPerfPair := data.contracted.gram_isPerfPair
  have comp := data.nullPlane_isCompl f pair square
  have double := B.orthogonal_orthogonal_of_isCompl symm.isRefl perf.separatingRight U comp
  exact B.isPerfPair_restrict_of_isCompl_orthogonal symm (B.orthogonal U)
    (by rw [double]; exact comp.symm)

/-- The form on the orthogonal complement of the null class is even. -/
theorem PrimitiveNullCoordinates.two_dvd_square_of_deltaOrthogonal (data : PrimitiveNullCoordinates) (x : Fin data.rank → ℤ)
    (orthogonal : data.contracted.gram.toBilin' data.delta x = 0) :
    (2 : ℤ) ∣ data.contracted.gram.toBilin' x x := by
  have h := BilinForm.isCharacteristic_iff.mp data.delta_isCharacteristic x
  rwa [orthogonal, zero_sub, dvd_neg] at h

/-- Every nonzero vector orthogonal to the null plane has strictly negative square. -/
theorem PrimitiveNullCoordinates.nullPlane_orthogonal_neg (data : PrimitiveNullCoordinates) (f : Fin data.rank → ℤ)
    (pair : data.contracted.gram.toBilin' data.delta f = 1)
    (x : Fin data.rank → ℤ) (ne : x ≠ 0)
    (orthogonal : x ∈ data.contracted.gram.toBilin'.orthogonal
      (Submodule.span ℤ (Set.range ![data.delta, f]))) :
    data.contracted.gram.toBilin' x x < 0 := by
  let B := data.contracted.gram.toBilin'
  let C := data.contracted
  let A := (data.shape.fan.gram data.shape.labels.size).toBilin'
  have δx : B data.delta x = 0 :=
    (B.mem_orthogonal_iff.mp orthogonal) data.delta (Submodule.subset_span ⟨(0 : Fin 2), rfl⟩)
  have fx : B f x = 0 :=
    (B.mem_orthogonal_iff.mp orthogonal) f (Submodule.subset_span ⟨(1 : Fin 2), rfl⟩)
  have embedded : C.embedding data.delta ≠ 0 := by
    intro zero
    apply data.delta_ne_zero
    simpa only [C.project_embed, map_zero] using congrArg C.projection zero
  have iso : A (C.embedding data.delta) (C.embedding data.delta) = 0 :=
    (C.pairing _ _).trans data.delta_square
  obtain ⟨nonpositive, proportional⟩ := data.shape.fan.gram_isotropic_orthogonal
    data.shape.labels.size (C.embedding data.delta) (C.embedding x) embedded iso
    ((C.pairing _ _).trans δx)
  rw [C.pairing] at nonpositive proportional
  apply lt_of_le_of_ne nonpositive
  intro eq
  obtain ⟨a, b, ha, relation⟩ := proportional eq
  have equality : a • x = b • data.delta := by
    simpa only [map_smul, C.project_embed] using congrArg C.projection relation
  have fb : B f data.delta = 1 := (C.pairing_isSymm.eq _ _).trans pair
  have hb : b = 0 := by
    simpa only [map_smul, fx, fb, smul_eq_mul, mul_zero, mul_one, eq_comm] using
      congrArg (B f) equality
  apply ne
  funext i
  have value := congrFun equality i
  change a * x i = b * data.delta i at value
  rw [hb, zero_mul] at value
  exact (mul_eq_zero.mp value).resolve_left ha

/-- Remove the null component from an element orthogonal to the null class. -/
def PrimitiveNullCoordinates.projectNullOrthogonal (data : PrimitiveNullCoordinates) (f : Fin data.rank → ℤ)
    (pair : data.contracted.gram.toBilin' data.delta f = 1) :
    let B := data.contracted.gram.toBilin'
    let D := B.orthogonal (Submodule.span ℤ {data.delta})
    D →ₗ[ℤ] B.orthogonal (Submodule.span ℤ (Set.range ![data.delta, f])) := by
  let B := data.contracted.gram.toBilin'
  let D := B.orthogonal (Submodule.span ℤ {data.delta})
  let U := Submodule.span ℤ (Set.range ![data.delta, f])
  let proj := (LinearMap.id - (B f).smulRight data.delta).comp D.subtype
  refine proj.codRestrict (B.orthogonal U) (fun x => ?_)
  have δx : B data.delta x.val = 0 :=
    (B.mem_orthogonal_iff.mp x.property) _ (Submodule.mem_span_singleton_self _)
  have δδ : B data.delta data.delta = 0 := data.delta_square
  have fδ : B f data.delta = 1 := (data.contracted.pairing_isSymm.eq _ _).trans pair
  have hδ : B data.delta (proj x) = 0 := by
    change B data.delta (x.val - B f x.val • data.delta) = 0
    rw [map_sub, map_smul, δx, δδ, smul_zero, sub_zero]
  have hf : B f (proj x) = 0 := by
    change B f (x.val - B f x.val • data.delta) = 0
    simp only [map_sub, map_smul, fδ, smul_eq_mul, mul_one, sub_self]
  apply B.mem_orthogonal_iff.mpr
  intro y hy
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).mp hy
  rw [Fin.sum_univ_two] at hc
  change c 0 • data.delta + c 1 • f = y at hc
  simp only [← hc, map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply,
    hδ, hf, smul_zero, add_zero]

@[simp] theorem PrimitiveNullCoordinates.projectNullOrthogonal_coe (data : PrimitiveNullCoordinates) (f : Fin data.rank → ℤ)
    (pair : data.contracted.gram.toBilin' data.delta f = 1)
    (x : data.contracted.gram.toBilin'.orthogonal (Submodule.span ℤ {data.delta})) :
    (data.projectNullOrthogonal f pair x).val =
      x.val - data.contracted.gram.toBilin' f x.val • data.delta := by
  unfold projectNullOrthogonal
  rfl

theorem PrimitiveNullCoordinates.projectNullOrthogonal_surjective (data : PrimitiveNullCoordinates) (f : Fin data.rank → ℤ)
    (pair : data.contracted.gram.toBilin' data.delta f = 1) :
    Function.Surjective (data.projectNullOrthogonal f pair) := by
  let B := data.contracted.gram.toBilin'
  let U := Submodule.span ℤ (Set.range ![data.delta, f])
  have line_le : Submodule.span ℤ {data.delta} ≤ U := by
    apply Submodule.span_le.mpr
    rintro y (rfl : y = data.delta)
    exact Submodule.subset_span ⟨(0 : Fin 2), rfl⟩
  intro y
  refine ⟨⟨y.val, B.orthogonal_le line_le y.property⟩, Subtype.ext ?_⟩
  have fy : B f y.val = 0 :=
    (B.mem_orthogonal_iff.mp y.property) f (Submodule.subset_span ⟨(1 : Fin 2), rfl⟩)
  rw [projectNullOrthogonal_coe]
  change y.val - B f y.val • data.delta = y.val
  rw [fy, zero_smul, sub_zero]

theorem PrimitiveNullCoordinates.ker_projectNullOrthogonal (data : PrimitiveNullCoordinates) (f : Fin data.rank → ℤ)
    (pair : data.contracted.gram.toBilin' data.delta f = 1) :
    let line := Submodule.span ℤ {data.delta}
    let D := data.contracted.gram.toBilin'.orthogonal line
    (data.projectNullOrthogonal f pair).ker = line.comap D.subtype := by
  let B := data.contracted.gram.toBilin'
  have fδ : B f data.delta = 1 := (data.contracted.pairing_isSymm.eq _ _).trans pair
  dsimp only
  ext x
  rw [LinearMap.mem_ker, Submodule.mem_comap]
  change data.projectNullOrthogonal f pair x = 0 ↔ x.val ∈ Submodule.span ℤ {data.delta}
  rw [← Subtype.val_inj, ZeroMemClass.coe_zero, projectNullOrthogonal_coe, sub_eq_zero]
  refine ⟨fun eq => eq.symm ▸ Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _), ?_⟩
  intro hx
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hx
  rw [← hc]
  change c • data.delta = B f (c • data.delta) • data.delta
  rw [map_smul, fδ, smul_eq_mul, mul_one]

/-- The projection preserves the form on representatives because the removed
multiples of the null class pair trivially with the entire perpendicular. -/
theorem PrimitiveNullCoordinates.projectNullOrthogonal_pairing (data : PrimitiveNullCoordinates) (f : Fin data.rank → ℤ)
    (pair : data.contracted.gram.toBilin' data.delta f = 1)
    (x y : data.contracted.gram.toBilin'.orthogonal (Submodule.span ℤ {data.delta})) :
    let B := data.contracted.gram.toBilin'
    B (data.projectNullOrthogonal f pair x).val (data.projectNullOrthogonal f pair y).val =
      B x.val y.val := by
  let B := data.contracted.gram.toBilin'
  have hx : B x.val data.delta = 0 := (data.contracted.pairing_isSymm.eq _ _).trans
    ((B.mem_orthogonal_iff.mp x.property) _ (Submodule.mem_span_singleton_self _))
  have hy : B data.delta y.val = 0 :=
    (B.mem_orthogonal_iff.mp y.property) _ (Submodule.mem_span_singleton_self _)
  have δδ : B data.delta data.delta = 0 := data.delta_square
  dsimp only
  rw [projectNullOrthogonal_coe, projectNullOrthogonal_coe]
  change B (x.val - B f x.val • data.delta) (y.val - B f y.val • data.delta) = B x.val y.val
  simp only [map_sub, LinearMap.sub_apply, map_smul, LinearMap.smul_apply, hx, hy, δδ,
    smul_zero, sub_zero]

/-- The perpendicular modulo the null line is the integral orthogonal complement
of the null plane, with its pairing on representatives. -/
noncomputable def PrimitiveNullCoordinates.nullOrthogonalQuotientEquiv (data : PrimitiveNullCoordinates) (f : Fin data.rank → ℤ)
    (pair : data.contracted.gram.toBilin' data.delta f = 1) :
    let B := data.contracted.gram.toBilin'
    let line := Submodule.span ℤ {data.delta}
    let D := B.orthogonal line
    (D ⧸ line.comap D.subtype) ≃ₗ[ℤ] B.orthogonal (Submodule.span ℤ (Set.range ![data.delta, f])) :=
  (Submodule.quotEquivOfEq _ _ (data.ker_projectNullOrthogonal f pair).symm).trans
    ((data.projectNullOrthogonal f pair).quotKerEquivOfSurjective
      (data.projectNullOrthogonal_surjective f pair))

@[simp] theorem PrimitiveNullCoordinates.nullOrthogonalQuotientEquiv_mk (data : PrimitiveNullCoordinates) (f : Fin data.rank → ℤ)
    (pair : data.contracted.gram.toBilin' data.delta f = 1)
    (x : data.contracted.gram.toBilin'.orthogonal (Submodule.span ℤ {data.delta})) :
    data.nullOrthogonalQuotientEquiv f pair (Submodule.Quotient.mk x) =
      data.projectNullOrthogonal f pair x := by
  rw [nullOrthogonalQuotientEquiv, LinearEquiv.trans_apply, Submodule.quotEquivOfEq_mk,
    LinearMap.quotKerEquivOfSurjective_apply_mk]

end ClusterFactorization.Boundary
