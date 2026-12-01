/-
Copyright (c) 2026 The ClusterFactorization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ClusterFactorization contributors
-/

module

public import ClusterFactorization.LinearAlgebra.FreeModule.Int.Coordinates
public import Mathlib.LinearAlgebra.Matrix.BilinearForm

/-!
# Removing a negative unit from integer Gram coordinates

A class of square `-1` gives an explicitly split integer pairing row. Its
orthogonal coordinates are computed by the existing extended Euclidean map.
-/

public section

open Matrix

namespace ClusterFactorization.Lattice

private def splitRow {m : ℕ}
    (f : (Fin m → ℤ) →ₗ[ℤ] ℤ) (q : Fin m → ℤ) (hq : f q = -1) :
    (f.ker × ℤ) ≃ₗ[ℤ] (Fin m → ℤ) where
  toFun x := x.1.val + x.2 • q
  invFun x :=
    let pairing := f x
    let table := Vector.ofFn (x + pairing • q)
    (⟨table.get, LinearMap.mem_ker.mpr (by
      simp only [table, Vector.get_ofFn_eq, pairing, map_add, map_smul, hq, smul_eq_mul,
        mul_neg, mul_one, add_neg_cancel])⟩, -pairing)
  left_inv x := by
    have hx : f x.1.val = 0 := x.1.property
    have hf : f (x.1.val + x.2 • q) = -x.2 := by
      simp only [map_add, map_smul, hx, hq, smul_eq_mul, zero_add, mul_neg, mul_one]
    apply Prod.ext
    · apply Subtype.ext
      change (Vector.ofFn ((x.1.val + x.2 • q) + f (x.1.val + x.2 • q) • q)).get = x.1.val
      rw [Vector.get_ofFn_eq, hf, add_assoc, ← add_smul, add_neg_cancel, zero_smul, add_zero]
    · change -f (x.1.val + x.2 • q) = x.2
      rw [hf, neg_neg]
  right_inv x := by
    change (Vector.ofFn (x + f x • q)).get + (-f x) • q = x
    rw [Vector.get_ofFn_eq, add_assoc, ← add_smul, add_neg_cancel, zero_smul, add_zero]
  map_add' x y := by
    change (x.1.val + y.1.val) + (x.2 + y.2) • q = (x.1.val + x.2 • q) + (y.1.val + y.2 • q)
    rw [add_smul, add_add_add_comm]
  map_smul' a x := by
    change a • x.1.val + (a * x.2) • q = a • (x.1.val + x.2 • q)
    rw [smul_add, mul_smul]

private theorem pairing_row {m : ℕ} (G : Matrix (Fin m) (Fin m) ℤ)
    (q x : Fin m → ℤ) :
    dotProductBilin ℤ ℤ (G *ᵥ q) x = G.toBilin' x q := by
  rw [Matrix.toBilin'_apply', dotProduct_comm]
  rfl

/-- Compute the old coordinates from coordinates on the orthogonal complement and the exceptional
coefficient. The inverse computes both projections. -/
def contractionCoordinates {m : ℕ} (G : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ)
    (q : Fin (m + 1) → ℤ) (hq : G.toBilin' q q = -1) :
    ((Fin m → ℤ) × ℤ) ≃ₗ[ℤ] (Fin (m + 1) → ℤ) :=
  let table := Vector.ofFn (G *ᵥ q)
  let row := table.get
  have hrow : dotProductBilin ℤ ℤ row q = -1 := by simpa only [row, table, Vector.get_ofFn_eq, pairing_row] using hq
  let e := kernelCoordinates row ⟨q, by
    change dotProductBilin ℤ ℤ row q ≠ 0
    rw [hrow]
    decide⟩
  (e.symm.prodCongr (LinearEquiv.refl ℤ ℤ)).trans
    (splitRow (dotProductBilin ℤ ℤ row) q hrow)

/-- The exceptional coordinate is minus the pairing with the contracted class. -/
theorem contractionCoordinates_exceptional {m : ℕ}
    (G : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ) (q x : Fin (m + 1) → ℤ)
    (hq : G.toBilin' q q = -1) :
    ((contractionCoordinates G q hq).symm x).2 = -G.toBilin' x q := by
  change -dotProductBilin ℤ ℤ ((Vector.ofFn (G *ᵥ q)).get) x = _
  rw [Vector.get_ofFn_eq, pairing_row]

/-- Setting the exceptional coordinate to zero projects orthogonally off the contracted class. -/
theorem contractionCoordinates_project {m : ℕ}
    (G : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ) (q x : Fin (m + 1) → ℤ)
    (hq : G.toBilin' q q = -1) :
    (contractionCoordinates G q hq) (((contractionCoordinates G q hq).symm x).1, 0) =
      x + G.toBilin' x q • q := by
  let table := Vector.ofFn (G *ᵥ q)
  let row := table.get
  let f := dotProductBilin ℤ ℤ row
  have hrow : f q = -1 := by simpa only [f, row, table, Vector.get_ofFn_eq, pairing_row] using hq
  let e := kernelCoordinates row ⟨q, by
    change f q ≠ 0
    rw [hrow]
    decide⟩
  let projected : f.ker := ⟨(Vector.ofFn (x + f x • q)).get, LinearMap.mem_ker.mpr (by
    simp only [Vector.get_ofFn_eq, map_add, map_smul, hrow, smul_eq_mul, mul_neg, mul_one, add_neg_cancel])⟩
  change (e.symm (e projected)).val + (0 : ℤ) • q = _
  rw [e.symm_apply_apply, zero_smul, add_zero]
  change (Vector.ofFn (x + f x • q)).get = _
  rw [Vector.get_ofFn_eq]
  rw [show f x = G.toBilin' x q from
    by simp only [f, row, table, Vector.get_ofFn_eq, pairing_row]]

/-- The old vector with no exceptional coefficient is perpendicular to the contracted class. -/
theorem contractionCoordinates_orthogonal {m : ℕ}
    (G : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ) (q : Fin (m + 1) → ℤ)
    (hq : G.toBilin' q q = -1) (x : Fin m → ℤ) :
    G.toBilin' (contractionCoordinates G q hq (x, 0)) q = 0 := by
  have h := contractionCoordinates_exceptional G q
    (contractionCoordinates G q hq (x, 0)) hq
  rw [LinearEquiv.symm_apply_apply] at h
  exact neg_eq_zero.mp h.symm

private theorem contractionCoordinates_vertical {m : ℕ}
    (G : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ) (q : Fin (m + 1) → ℤ)
    (hq : G.toBilin' q q = -1) (t : ℤ) :
    contractionCoordinates G q hq (0, t) = t • q := by
  unfold contractionCoordinates
  simp [splitRow]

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

/-- Projection away from a vector of square minus one adds the product of its pairings. -/
theorem pairing_add_pairing_smul {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (B : LinearMap.BilinForm R M) (symmetry : B.IsSymm) (c x y : M) (square : B c c = -1) :
    B (x + B x c • c) (y + B y c • c) = B x y + B x c * B y c := by
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
    symmetry.eq c y, square]
  ring

/-- For pairwise orthogonal directions, successive pairing corrections use the same
coefficients as taking each pairing with the original vector. -/
theorem foldl_add_pairing_smul {R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
    (B : LinearMap.BilinForm R M) (directions : List M)
    (orthogonal : directions.Pairwise (fun a b => B a b = 0)) (x : M) :
    directions.foldl (fun y a => y + B y a • a) x = x + (directions.map (fun a => B x a • a)).sum := by
  induction directions generalizing x with
  | nil => simp
  | cons a rest ih =>
    obtain ⟨first, others⟩ := List.pairwise_cons.mp orthogonal
    rw [List.foldl_cons, ih others, List.map_cons, List.sum_cons]
    have unchanged : (rest.map fun b => B (x + B x a • a) b • b) = rest.map (fun b => B x b • b) := by
      apply List.map_congr_left
      intro b hb
      simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, first b hb, smul_zero, add_zero]
    rw [unchanged, add_assoc]

end ClusterFactorization.Lattice
