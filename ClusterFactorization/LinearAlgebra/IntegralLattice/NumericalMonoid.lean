/-
Copyright (c) 2026 The ClusterFactorization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ClusterFactorization contributors
-/

module

public import Mathlib.Geometry.Convex.Cone.Dual

import Mathlib.Algebra.Group.Submonoid.Membership

/-! # The sum of a monoid of marks and their integral dual cone -/

public section

namespace ClusterFactorization.Lattice

variable {M N : Type*} [AddCommGroup M] [Module ℤ M] [AddCommGroup N] [Module ℤ N]

/-- Add the nonnegative integer combinations of the marks to their integral dual cone. -/
@[expose] def numericalMonoid (B : LinearMap.BilinForm ℤ M) (marks : Set M) : AddSubmonoid M :=
  AddSubmonoid.closure marks ⊔ (PointedCone.dual B.flip marks).toAddSubmonoid

/-- An adjoint pair transports the numerical monoids when each map sends the
opposite marks to nonnegative sums of marks. -/
theorem numericalMonoid_map_le (B : LinearMap.BilinForm ℤ M) (C : LinearMap.BilinForm ℤ N)
    (a : Set M) (b : Set N) (L : M →ₗ[ℤ] N) (R : N →ₗ[ℤ] M)
    (adjoint : ∀ x y, C (L x) y = B x (R y))
    (forward : ∀ x ∈ a, L x ∈ AddSubmonoid.closure b)
    (backward : ∀ y ∈ b, R y ∈ AddSubmonoid.closure a) :
    (numericalMonoid B a).map L.toAddMonoidHom ≤ numericalMonoid C b := by
  apply AddSubmonoid.map_le_iff_le_comap.mpr
  apply sup_le
  · apply AddSubmonoid.closure_le.mpr
    intro x hx
    exact AddSubmonoid.mem_sup_left (forward x hx)
  · intro x hx
    apply AddSubmonoid.mem_sup_right
    intro y hy
    change 0 ≤ C (L x) y
    rw [adjoint]
    have nonnegative : AddSubmonoid.closure a ≤ (AddSubmonoid.nonneg ℤ).comap (B x).toAddMonoidHom :=
      AddSubmonoid.closure_le.mpr fun z hz => hx hz
    exact nonnegative (backward y hy)

/-- An isometry identifying the marked sets identifies their numerical monoids. -/
theorem numericalMonoid_map_equiv (B : LinearMap.BilinForm ℤ M) (C : LinearMap.BilinForm ℤ N)
    {a : Set M} {b : Set N} (L : M ≃ₗ[ℤ] N)
    (pairing : ∀ x y, C (L x) (L y) = B x y) (marks : L '' a = b) :
    (numericalMonoid B a).map L.toLinearMap.toAddMonoidHom = numericalMonoid C b := by
  have forward (x : M) (mem : x ∈ a) : L x ∈ AddSubmonoid.closure b :=
    AddSubmonoid.subset_closure (marks ▸ Set.mem_image_of_mem L mem)
  have backward (y : N) (mem : y ∈ b) : L.symm y ∈ AddSubmonoid.closure a := by
    rw [← marks] at mem
    obtain ⟨x, hx, rfl⟩ := mem
    rw [LinearEquiv.symm_apply_apply]
    exact AddSubmonoid.subset_closure hx
  apply le_antisymm
  · exact numericalMonoid_map_le B C a b L.toLinearMap L.symm.toLinearMap
      (fun x y => by
        change C (L x) y = B x (L.symm y)
        rw [← pairing, L.apply_symm_apply]) forward backward
  · intro y hy
    have reverse := numericalMonoid_map_le C B b a L.symm.toLinearMap L.toLinearMap
      (fun y x => by
        change B (L.symm y) x = C y (L x)
        rw [← pairing, L.apply_symm_apply]) backward forward
    exact ⟨L.symm y, reverse ⟨y, hy, rfl⟩, L.apply_symm_apply y⟩

end ClusterFactorization.Lattice
