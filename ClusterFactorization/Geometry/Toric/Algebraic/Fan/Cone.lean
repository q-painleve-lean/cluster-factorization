/-
Copyright (c) 2026 The ClusterFactorization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ClusterFactorization contributors
-/

module

public import ClusterFactorization.Geometry.Toric.Algebraic.Fan.Basic
public import TauCeti.Geometry.Toric.Algebraic.Ray.Face

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import TauCeti.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# Adjacent cones of an integer ray cycle

Each pair of adjacent rays is an integral basis. Its cone in the standard
coordinate plane is therefore regular in Tau Ceti's sense.
-/

public section

namespace ClusterFactorization.Fan

open TauCeti.Toric

private def adjacentColumns (f : Fan) (j : Fin f.rays.size) : Matrix (Fin 2) (Fin 2) ℤ :=
  let u := f.rays[j]
  let v := f.rays[finRotate f.rays.size j]
  !![u.1, v.1; u.2, v.2]

private theorem isUnit_det_adjacentColumns (f : Fan) (j : Fin f.rays.size) :
    IsUnit (f.adjacentColumns j).det := by
  change IsUnit (rayDet f.rays[j] f.rays[finRotate f.rays.size j])
  rw [f.smoothCycle.det_succ j]
  exact isUnit_one

private noncomputable def adjacentBasis (f : Fan) (j : Fin f.rays.size) :
    Module.Basis (Fin 2) ℤ (Fin 2 → ℤ) :=
  (Pi.basisFun ℤ (Fin 2)).map
    ((f.adjacentColumns j).toLinearEquiv (Pi.basisFun ℤ (Fin 2)) (f.isUnit_det_adjacentColumns j))

private theorem adjacentBasis_apply (f : Fan) (j : Fin f.rays.size) (k : Fin 2) :
    f.adjacentBasis j k = fun i => f.adjacentColumns j i k := by
  rw [adjacentBasis, Module.Basis.map_apply, Matrix.toLinearEquiv_basisFun_apply,
    Pi.basisFun_apply, Matrix.mulVec_single_one]
  rfl

/-- The cone spanned by the ray at `j` and its successor, in the standard plane. -/
noncomputable def adjacentCone (f : Fan) (j : Fin f.rays.size) : PointedCone ℝ (Fin 2 → ℝ) :=
  PointedCone.hull ℝ (Set.range fun k : Fin 2 =>
    (Int.castAddHom ℝ).compLeft (Fin 2) (fun i => f.adjacentColumns j i k))

/-- The adjacent determinant check gives a regular cone over the standard integer lattice. -/
theorem isRegular_adjacentCone (f : Fan) (j : Fin f.rays.size) :
    IsRegularCone ((Int.castAddHom ℝ).compLeft (Fin 2)) (f.adjacentCone j) := by
  have h := isRegularCone_hull_image_basis (isIntegralLattice_intCast 2)
    (f.adjacentBasis j) Set.univ
  rw [Set.image_univ, ← Set.range_comp] at h
  simpa only [adjacentCone, Function.comp_def, f.adjacentBasis_apply] using h

/-- An input ray viewed in the standard real plane. -/
@[expose] noncomputable def realRay (f : Fan) (j : Fin f.rays.size) : Fin 2 → ℝ :=
  ![(f.rays[j].1 : ℝ), (f.rays[j].2 : ℝ)]

private theorem realAdjacentColumns_eq (f : Fan) (j : Fin f.rays.size) :
    (fun k : Fin 2 => (Int.castAddHom ℝ).compLeft (Fin 2) (fun i => f.adjacentColumns j i k)) =
      ![f.realRay j, f.realRay (finRotate f.rays.size j)] := by
  funext k
  fin_cases k <;> funext i <;> fin_cases i <;> rfl

theorem adjacentCone_eq_hull (f : Fan) (j : Fin f.rays.size) :
    f.adjacentCone j =
      PointedCone.hull ℝ (Set.range ![f.realRay j, f.realRay (finRotate f.rays.size j)]) := by
  rw [adjacentCone, f.realAdjacentColumns_eq j]

private theorem linearIndependent_realAdjacent (f : Fan) (j : Fin f.rays.size) :
    LinearIndependent ℝ ![f.realRay j, f.realRay (finRotate f.rays.size j)] := by
  rw [← f.realAdjacentColumns_eq j]
  simpa only [Function.comp_def, f.adjacentBasis_apply] using
    (isIntegralLattice_intCast 2).linearIndependent_basis (f.adjacentBasis j)

/-- Membership in the adjacent cone is a nonnegative combination of the two given rays. -/
theorem mem_adjacentCone_iff_exists (f : Fan) (j : Fin f.rays.size) (x : Fin 2 → ℝ) :
    x ∈ f.adjacentCone j ↔ ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧
      a • f.realRay j + b • f.realRay (finRotate f.rays.size j) = x := by
  rw [adjacentCone_eq_hull, PointedCone.hull, Submodule.mem_span_range_iff_exists_fun]
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨c 0, c 1, (c 0).property, (c 1).property, ?_⟩
    simpa only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Nonneg.coe_smul]
      using hc
  · rintro ⟨a, b, ha, hb, rfl⟩
    exact ⟨![⟨a, ha⟩, ⟨b, hb⟩], by
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
      rfl⟩

/-- The real coordinate determinant of two adjacent rays equals one. -/
theorem realDet_adjacent (f : Fan) (j : Fin f.rays.size) :
    let u := f.realRay j
    let v := f.realRay (finRotate f.rays.size j)
    u 0 * v 1 - u 1 * v 0 = 1 := by
  have h := f.smoothCycle.det_succ j
  simp only [rayDet, Matrix.det_fin_two_of] at h
  simpa [realRay, Int.cast_mul, Int.cast_sub, mul_comm] using
    congrArg (fun a : ℤ => (a : ℝ)) h

/-- The adjacent cone consists of the points on the inner sides of both oriented rays. -/
theorem mem_adjacentCone_iff (f : Fan) (j : Fin f.rays.size) (x : Fin 2 → ℝ) :
    x ∈ f.adjacentCone j ↔
      let u := f.realRay j
      let v := f.realRay (finRotate f.rays.size j)
      0 ≤ u 0 * x 1 - u 1 * x 0 ∧ 0 ≤ x 0 * v 1 - x 1 * v 0 := by
  let u := f.realRay j
  let v := f.realRay (finRotate f.rays.size j)
  have hdet : u 0 * v 1 - u 1 * v 0 = 1 := f.realDet_adjacent j
  change x ∈ f.adjacentCone j ↔ 0 ≤ u 0 * x 1 - u 1 * x 0 ∧ 0 ≤ x 0 * v 1 - x 1 * v 0
  rw [mem_adjacentCone_iff_exists]
  change (∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ a • u + b • v = x) ↔ _
  constructor
  · rintro ⟨a, b, ha, hb, rfl⟩
    change 0 ≤ u 0 * (a * u 1 + b * v 1) - u 1 * (a * u 0 + b * v 0) ∧
      0 ≤ (a * u 0 + b * v 0) * v 1 - (a * u 1 + b * v 1) * v 0
    constructor
    · convert hb using 1
      linear_combination b * hdet
    · convert ha using 1
      linear_combination a * hdet
  · rintro ⟨hb, ha⟩
    refine ⟨_, _, ha, hb, ?_⟩
    funext k
    fin_cases k
    · change (x 0 * v 1 - x 1 * v 0) * u 0 + (u 0 * x 1 - u 1 * x 0) * v 0 = x 0
      linear_combination x 0 * hdet
    · change (x 0 * v 1 - x 1 * v 0) * u 1 + (u 0 * x 1 - u 1 * x 0) * v 1 = x 1
      linear_combination x 1 * hdet

/-- Two consecutive cones meet in the ray of their shared endpoint. -/
theorem adjacentCone_inf_succ (f : Fan) (j : Fin f.rays.size) :
    f.adjacentCone j ⊓ f.adjacentCone (finRotate f.rays.size j) =
      PointedCone.hull ℝ {f.realRay (finRotate f.rays.size j)} := by
  let k := finRotate f.rays.size j
  let u := f.realRay j
  let v := f.realRay k
  have hdet : u 0 * v 1 - u 1 * v 0 = 1 := f.realDet_adjacent j
  apply le_antisymm
  · intro x hx
    obtain ⟨hxj, hxk⟩ := Submodule.mem_inf.mp hx
    obtain ⟨a, b, ha, hb, hax⟩ := (f.mem_adjacentCone_iff_exists j x).mp hxj
    have hk : 0 ≤ v 0 * x 1 - v 1 * x 0 := ((f.mem_adjacentCone_iff k x).mp hxk).1
    rw [← hax] at hk
    change 0 ≤ v 0 * (a * u 1 + b * v 1) - v 1 * (a * u 0 + b * v 0) at hk
    have hneg : v 0 * (a * u 1 + b * v 1) - v 1 * (a * u 0 + b * v 0) = -a := by
      linear_combination -a * hdet
    rw [hneg] at hk
    have hazero : a = 0 := by linarith only [ha, hk]
    exact PointedCone.mem_hull_singleton.mpr ⟨b, hb, by simpa [hazero] using hax⟩
  · intro x hx
    obtain ⟨a, ha, rfl⟩ := PointedCone.mem_hull_singleton.mp hx
    refine Submodule.mem_inf.mpr ⟨?_, ?_⟩
    · exact (f.mem_adjacentCone_iff_exists j _).mpr ⟨0, a, le_rfl, ha, by
        simp only [zero_smul, zero_add]⟩
    · exact (f.mem_adjacentCone_iff_exists k _).mpr ⟨a, 0, ha, le_rfl, by
        simp only [zero_smul, add_zero, k]⟩

/-- The intersection of consecutive cones is a face of each cone. -/
theorem adjacentCone_inf_succ_isFaceOf (f : Fan) (j : Fin f.rays.size) :
    let k := finRotate f.rays.size j
    (f.adjacentCone j ⊓ f.adjacentCone k).IsFaceOf (f.adjacentCone j) ∧
      (f.adjacentCone j ⊓ f.adjacentCone k).IsFaceOf (f.adjacentCone k) := by
  dsimp only
  rw [f.adjacentCone_inf_succ j]
  constructor
  · simpa only [Set.image_singleton, Matrix.cons_val_one, Matrix.cons_val_zero] using
      (PointedCone.isFaceOf_hull_image (f.linearIndependent_realAdjacent j)
        (f.adjacentCone_eq_hull j) ({1} : Set (Fin 2)))
  · simpa only [Set.image_singleton, Matrix.cons_val_zero] using
      (PointedCone.isFaceOf_hull_image
        (f.linearIndependent_realAdjacent (finRotate f.rays.size j))
        (f.adjacentCone_eq_hull (finRotate f.rays.size j)) ({0} : Set (Fin 2)))

/-- The input lattice vector in the standard ordered coordinates. -/
@[expose] def intRay (f : Fan) (j : Fin f.rays.size) : Fin 2 → ℤ :=
  ![f.rays[j].1, f.rays[j].2]

/-- The real image of an input lattice vector is its real ray vector. -/
theorem cast_intRay (f : Fan) (j : Fin f.rays.size) :
    ((Int.castAddHom ℝ).compLeft (Fin 2)) (f.intRay j) = f.realRay j := by
  funext k
  fin_cases k <;> rfl

private theorem adjacentBasis_zero (f : Fan) (j : Fin f.rays.size) :
    f.adjacentBasis j 0 = f.intRay j := by
  rw [f.adjacentBasis_apply]
  funext k
  fin_cases k <;> rfl

private theorem adjacentBasis_one (f : Fan) (j : Fin f.rays.size) :
    f.adjacentBasis j 1 = f.intRay (finRotate _ j) := by
  rw [f.adjacentBasis_apply]
  funext k
  fin_cases k <;> rfl

/-- The two rays of an adjacent cone, in the order of its generating pair. -/
noncomputable def adjacentRayIndex (f : Fan) (j : Fin f.rays.size) :
    ToricRay (f.adjacentCone j) ≃ Fin 2 :=
  toricRayEquivOfLinearIndependent _ (f.linearIndependent_realAdjacent j) (f.adjacentCone_eq_hull j)

/-- The input vector at each endpoint is the primitive generator of the corresponding ray. -/
theorem isPrimitiveGenerator_adjacentRay (f : Fan) (j : Fin f.rays.size) (k : Fin 2) :
    IsPrimitiveGenerator ((Int.castAddHom ℝ).compLeft (Fin 2))
      ((f.adjacentRayIndex j).symm k) (![f.intRay j, f.intRay (finRotate _ j)] k) := by
  let v : Fin 2 → (Fin 2 → ℝ) := ![f.realRay j, f.realRay (finRotate _ j)]
  let ρ := (f.adjacentRayIndex j).symm k
  have hmem : v k ∈ ρ :=
    (apply_mem_iff_toricRayEquivOfLinearIndependent v (f.linearIndependent_realAdjacent j)
      (f.adjacentCone_eq_hull j) ρ k).mpr ((f.adjacentRayIndex j).apply_symm_apply k).symm
  have hprim := (f.adjacentBasis j).isPrimitive k
  have two : ∀ k : Fin 2, k = 0 ∨ k = 1 := by decide
  rcases two k with rfl | rfl
  · rw [f.adjacentBasis_zero] at hprim
    exact isPrimitiveGenerator_iff.mpr ⟨by simpa [v, f.cast_intRay] using hmem, hprim⟩
  · rw [f.adjacentBasis_one] at hprim
    exact isPrimitiveGenerator_iff.mpr ⟨by simpa [v, f.cast_intRay] using hmem, hprim⟩

/-- A primitive generator of every ray of an adjacent cone is one of its two input vectors. -/
theorem exists_intRay_isPrimitiveGenerator (f : Fan) (j : Fin f.rays.size)
    (ρ : ToricRay (f.adjacentCone j)) : ∃ k : Fin f.rays.size,
    IsPrimitiveGenerator ((Int.castAddHom ℝ).compLeft (Fin 2)) ρ (f.intRay k) := by
  let a := f.adjacentRayIndex j ρ
  have hprim := f.isPrimitiveGenerator_adjacentRay j a
  rw [(f.adjacentRayIndex j).symm_apply_apply] at hprim
  have two : ∀ m : Fin 2, m = 0 ∨ m = 1 := by decide
  rcases two a with ha | ha
  · exact ⟨j, by simpa [ha] using hprim⟩
  · exact ⟨finRotate _ j, by simpa [ha] using hprim⟩

/-- The first input vector of each adjacent cone generates one of its rays. -/
theorem exists_adjacentRay_isPrimitiveGenerator (f : Fan) (j : Fin f.rays.size) :
    ∃ ρ : ToricRay (f.adjacentCone j),
      IsPrimitiveGenerator ((Int.castAddHom ℝ).compLeft (Fin 2)) ρ (f.intRay j) := by
  exact ⟨_, f.isPrimitiveGenerator_adjacentRay j 0⟩

end ClusterFactorization.Fan
