/-
Copyright (c) 2026 The ClusterFactorization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ClusterFactorization contributors
-/

module

public import ClusterFactorization.Geometry.Toric.Algebraic.Lattice.Boundary.Coordinates.Quotient
public import Mathlib.Algebra.Module.Torsion.Basic

import TauCeti.Algebra.Module.Submodule.Quotient

/-! # Saturation of the specified boundary span -/

public section

namespace ClusterFactorization

/-- The integral saturation of the minimal boundary span, as the preimage of the torsion
in its quotient. -/
def Boundary.Coordinates.saturatedBoundarySpan {p : PresentationShape} {d : ℕ} (data : Boundary.Coordinates p d) : Submodule ℤ (Fin d → ℤ) :=
  (Submodule.torsion ℤ ((Fin d → ℤ) ⧸ data.boundarySpan)).comap data.boundarySpan.mkQ

theorem Boundary.Coordinates.mem_saturatedBoundarySpan {p : PresentationShape} {d : ℕ} (data : Boundary.Coordinates p d) (x : Fin d → ℤ) :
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
noncomputable def Boundary.Coordinates.boundarySaturationQuotientEquivTorsion {p : PresentationShape} {d : ℕ} (data : Boundary.Coordinates p d) :
    (data.saturatedBoundarySpan ⧸ data.boundarySpan.comap data.saturatedBoundarySpan.subtype) ≃ₗ[ℤ]
      Submodule.torsion ℤ ((Fin d → ℤ) ⧸ data.boundarySpan) := by
  let S := data.boundarySpan
  let T := Submodule.torsion ℤ ((Fin d → ℤ) ⧸ S)
  have hS : (⊥ : Submodule ℤ ((Fin d → ℤ) ⧸ S)).comap S.mkQ = S :=
    (Submodule.comap_bot _).trans (Submodule.ker_mkQ _)
  have hT : (⊥ : Submodule ℤ ((Fin d → ℤ) ⧸ S)).comap T.subtype = ⊥ := by simp
  have e := S.mkQ.comapSubquotientEquivOfSurjective S.mkQ_surjective ⊥ T
  rw [hS] at e
  exact e.trans (Submodule.quotEquivOfEqBot _ hT)

end ClusterFactorization
