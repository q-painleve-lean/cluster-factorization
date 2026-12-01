/-
Copyright (c) 2026 The ClusterFactorization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ClusterFactorization contributors
-/

module

public import Mathlib.LinearAlgebra.Isomorphisms
public import Mathlib.LinearAlgebra.Prod
public import Mathlib.LinearAlgebra.Finsupp.LSum

/-! # Cokernels with a surjective finitely supported component -/

public section

noncomputable section

namespace LinearMap

open Submodule

variable {R G D I : Type*} [Ring R] [AddCommGroup G] [Module R G] [AddCommGroup D] [Module R D]

variable (left : G →ₗ[R] D) (right : G →ₗ[R] I →₀ R)
    (surj : Function.Surjective right)

private abbrev remainingRange : Submodule R D := (ker right).map left

private def quotientProjection :
    (D × (I →₀ R)) →ₗ[R] D ⧸ remainingRange left right :=
  (remainingRange left right).mkQ.comp
    (LinearMap.id.coprod (-(left.comp (LinearMap.splittingOfFinsuppSurjective right surj))))

private theorem quotientProjection_apply (x : D) (v : I →₀ R) :
    quotientProjection left right surj (x, v) =
      Submodule.Quotient.mk (x - left (LinearMap.splittingOfFinsuppSurjective right surj v)) := by
  simp [quotientProjection, LinearMap.coprod_apply, sub_eq_add_neg]

private theorem quotientProjection_ker :
    ker (quotientProjection left right surj) = range (left.prod right) := by
  let sectionMap := LinearMap.splittingOfFinsuppSurjective right surj
  have repr (v : I →₀ R) : right (sectionMap v) = v :=
    LinearMap.leftInverse_splittingOfFinsuppSurjective right surj v
  ext ⟨x, v⟩
  rw [LinearMap.mem_ker, quotientProjection_apply, Submodule.Quotient.mk_eq_zero,
    Submodule.mem_map, LinearMap.mem_range]
  change (∃ a ∈ ker right, left a = x - left (sectionMap v)) ↔
    ∃ a, (left a, right a) = (x, v)
  constructor
  · rintro ⟨a, ha, hx⟩
    refine ⟨a + sectionMap v, Prod.ext ?_ ?_⟩
    · rw [map_add, hx, sub_add_cancel]
    · change right (a + sectionMap v) = v
      rw [map_add, LinearMap.mem_ker.mp ha, repr, zero_add]
  · rintro ⟨a, ha⟩
    have hx : left a = x := congrArg Prod.fst ha
    have hv : right a = v := congrArg Prod.snd ha
    refine ⟨a - sectionMap v, LinearMap.mem_ker.mpr ?_, ?_⟩
    · rw [map_sub, hv, repr, sub_self]
    · rw [map_sub, hx]

private theorem quotientProjection_surjective :
    Function.Surjective (quotientProjection left right surj) := by
  intro y
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  exact ⟨(x, 0), by simp [quotientProjection_apply]⟩

/-- If the right component surjects onto a free module, the cokernel is the
left module modulo the image of the right component's kernel. -/
def cokerProdFinsuppEquiv :
    ((D × (I →₀ R)) ⧸ range (left.prod right)) ≃ₗ[R] D ⧸ (ker right).map left :=
  (Submodule.quotEquivOfEq _ _ (quotientProjection_ker left right surj).symm).trans
    ((quotientProjection left right surj).quotKerEquivOfSurjective
      (quotientProjection_surjective left right surj))

/-- On a representative, subtract the left component of the chosen lift
of the right coordinate. -/
@[simp] theorem cokerProdFinsuppEquiv_mk (x : D) (v : I →₀ R) :
    cokerProdFinsuppEquiv left right surj (Submodule.Quotient.mk (x, v)) =
      Submodule.Quotient.mk (x - left (LinearMap.splittingOfFinsuppSurjective right surj v)) := by
  simp [cokerProdFinsuppEquiv, quotientProjection_apply]

/-- The class of a vector supported in the left component is its class in the left quotient. -/
@[simp] theorem cokerProdFinsuppEquiv_mk_left (x : D) :
    cokerProdFinsuppEquiv left right surj (Submodule.Quotient.mk (x, 0)) = Submodule.Quotient.mk x := by
  rw [cokerProdFinsuppEquiv_mk, map_zero, map_zero, sub_zero]

/-- The inverse includes a representative as a vector supported in the left component. -/
@[simp] theorem cokerProdFinsuppEquiv_symm_mk (x : D) :
    (cokerProdFinsuppEquiv left right surj).symm (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk (x, 0) :=
  (cokerProdFinsuppEquiv left right surj).symm_apply_eq.mpr
    (cokerProdFinsuppEquiv_mk_left left right surj x).symm

end LinearMap
