/-
Copyright (c) 2026 The ClusterFactorization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ClusterFactorization contributors
-/

module

public import ClusterFactorization.LinearAlgebra.FreeModule.Int.Coordinates
public import Mathlib.LinearAlgebra.Matrix.BilinearForm
import ClusterFactorization.LinearAlgebra.LinearMap.SplitFunctional
import ClusterFactorization.LinearAlgebra.Matrix.BilinearForm

/-!
# Removing a negative unit from integer Gram coordinates

A class of square `-1` gives an explicitly split integer pairing row. Its
orthogonal coordinates are computed by the existing extended Euclidean map.
-/

public section

open Matrix

namespace Matrix

/-- Compute the old coordinates from coordinates on the orthogonal complement and the exceptional
coefficient. The inverse computes both projections. -/
def contractionCoordinates {m : ℕ} (G : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ)
    (q : Fin (m + 1) → ℤ) (hq : G.toBilin' q q = -1) :
    ((Fin m → ℤ) × ℤ) ≃ₗ[ℤ] (Fin (m + 1) → ℤ) :=
  let table := Vector.ofFn (G *ᵥ q)
  let row := table.get
  have hrow : dotProductBilin ℤ ℤ row q = -1 := by
    simpa only [row, table, Vector.get_ofFn_eq, Matrix.dotProductBilin_mulVec] using hq
  let e := ClusterFactorization.Lattice.kernelCoordinates row ⟨q, by
    change dotProductBilin ℤ ℤ row q ≠ 0
    rw [hrow]
    decide⟩
  (e.symm.prodCongr (LinearEquiv.refl ℤ ℤ)).trans
    ((dotProductBilin ℤ ℤ row).splitFinKerOfMapEqNegOne q hrow)

/-- The exceptional coordinate is minus the pairing with the contracted class. -/
theorem contractionCoordinates_exceptional {m : ℕ}
    (G : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ) (q x : Fin (m + 1) → ℤ)
    (hq : G.toBilin' q q = -1) :
    ((contractionCoordinates G q hq).symm x).2 = -G.toBilin' x q := by
  unfold contractionCoordinates
  simp only [LinearEquiv.trans_symm, LinearEquiv.trans_apply, LinearEquiv.prodCongr_symm,
    LinearEquiv.prodCongr_apply, LinearEquiv.refl_symm, LinearEquiv.refl_apply,
    LinearMap.splitFinKerOfMapEqNegOne_symm_snd, Vector.get_ofFn_eq, Matrix.dotProductBilin_mulVec]

/-- Setting the exceptional coordinate to zero projects orthogonally off the contracted class. -/
theorem contractionCoordinates_project {m : ℕ}
    (G : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ) (q x : Fin (m + 1) → ℤ)
    (hq : G.toBilin' q q = -1) :
    (contractionCoordinates G q hq) (((contractionCoordinates G q hq).symm x).1, 0) =
      x + G.toBilin' x q • q := by
  unfold contractionCoordinates
  simp only [LinearEquiv.trans_symm, LinearEquiv.trans_apply, LinearEquiv.prodCongr_symm,
    LinearEquiv.prodCongr_apply, LinearEquiv.symm_symm, LinearEquiv.refl_apply,
    LinearEquiv.symm_apply_apply, LinearMap.splitFinKerOfMapEqNegOne_apply,
    LinearMap.splitFinKerOfMapEqNegOne_symm_fst, zero_smul, add_zero, Vector.get_ofFn_eq,
    Matrix.dotProductBilin_mulVec]

/-- The old vector with no exceptional coefficient is perpendicular to the contracted class. -/
theorem contractionCoordinates_orthogonal {m : ℕ}
    (G : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ) (q : Fin (m + 1) → ℤ)
    (hq : G.toBilin' q q = -1) (x : Fin m → ℤ) :
    G.toBilin' (contractionCoordinates G q hq (x, 0)) q = 0 := by
  have h := contractionCoordinates_exceptional G q
    (contractionCoordinates G q hq (x, 0)) hq
  rw [LinearEquiv.symm_apply_apply] at h
  exact neg_eq_zero.mp h.symm

/-- The removed summand maps to the multiples of the exceptional vector. -/
@[simp] theorem contractionCoordinates_vertical {m : ℕ}
    (G : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ) (q : Fin (m + 1) → ℤ)
    (hq : G.toBilin' q q = -1) (t : ℤ) :
    contractionCoordinates G q hq (0, t) = t • q := by
  unfold contractionCoordinates
  simp

/-- The contracted vector is the unit vector in the removed coordinate. -/
theorem contractionCoordinates_symm_center {m : ℕ}
    (G : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ) (q : Fin (m + 1) → ℤ)
    (hq : G.toBilin' q q = -1) :
    (contractionCoordinates G q hq).symm q = (0, 1) := by
  apply (contractionCoordinates G q hq).injective
  rw [LinearEquiv.apply_symm_apply, contractionCoordinates_vertical, one_smul]

/-- The computed splitting is orthogonal, with a negative unit on the removed coordinate. -/
theorem contractionCoordinates_pairing {m : ℕ}
    (G : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ) (hG : G.IsSymm)
    (q : Fin (m + 1) → ℤ) (hq : G.toBilin' q q = -1) (x y : (Fin m → ℤ) × ℤ) :
    let e := contractionCoordinates G q hq
    G.toBilin' (e x) (e y) =
      G.toBilin' (e (x.1, 0)) (e (y.1, 0)) - x.2 * y.2 := by
  let e := contractionCoordinates G q hq
  change G.toBilin' (e x) (e y) = _
  have hexpand (z : (Fin m → ℤ) × ℤ) : e z = e (z.1, 0) + z.2 • q := by
    have h : z = (z.1, 0) + (0, z.2) := by simp
    conv_lhs => rw [h]
    rw [map_add, contractionCoordinates_vertical]
  have horth (z : Fin m → ℤ) : G.toBilin' (e (z, 0)) q = 0 :=
    contractionCoordinates_orthogonal G q hq z
  have hsymm := Matrix.isSymm_toBilin'_iff_isSymm.mpr hG
  have horth' (z : Fin m → ℤ) : G.toBilin' q (e (z, 0)) = 0 :=
    (hsymm.eq _ _).trans (horth z)
  conv_lhs => arg 1; rw [hexpand x]
  conv_lhs => arg 2; rw [hexpand y]
  simp only [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
    hq, horth, horth']
  ring

/-- Pairing against a retained coordinate only sees the retained part of the other vector. -/
theorem contractionCoordinates_project_pairing {m : ℕ}
    (G : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ) (hG : G.IsSymm)
    (q : Fin (m + 1) → ℤ) (hq : G.toBilin' q q = -1) (y : Fin (m + 1) → ℤ)
    (x : Fin m → ℤ) :
    let e := contractionCoordinates G q hq
    G.toBilin' y (e (x, 0)) = G.toBilin' (e ((e.symm y).1, 0)) (e (x, 0)) := by
  simpa only [LinearEquiv.apply_symm_apply, mul_zero, sub_zero] using
    contractionCoordinates_pairing G hG q hq ((contractionCoordinates G q hq).symm y) (x, 0)

end Matrix
