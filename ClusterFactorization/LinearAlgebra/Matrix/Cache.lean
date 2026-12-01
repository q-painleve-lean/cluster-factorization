/-
Copyright (c) 2026 The ClusterFactorization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ClusterFactorization contributors
-/

module

public import ClusterFactorization.Data.Vector.OfFn
public import Mathlib.LinearAlgebra.Matrix.Array
public import Mathlib.LinearAlgebra.Matrix.ToLin

/-! # Materializing finite matrices and linear maps -/

public section

/-- A materialized matrix, storing its entries in row-major order. Keeping the array in a
structure prevents a matrix-valued function from recomputing it at each application. -/
structure Matrix.Cached (m n : ℕ) (α : Type*) where
  /-- The flattened entries of the matrix in row-major order. -/
  entries : Array α
  size : entries.size = m * n

/-- Read entries from the materialized array. -/
def Matrix.Cached.toMatrix {m n : ℕ} {α : Type*} (A : Matrix.Cached m n α) :
    Matrix (Fin m) (Fin n) α :=
  Matrix.ofArray A.entries A.size

/-- Evaluate the entries into a materialized array. -/
@[noinline] def Matrix.cache {m n : ℕ} {α : Type*} (A : Matrix (Fin m) (Fin n) α) :
    Matrix.Cached m n α :=
  ⟨A.toArray, A.size_toArray⟩

@[simp] theorem Matrix.cache_eq {m n : ℕ} {α : Type*} (A : Matrix (Fin m) (Fin n) α) :
    A.cache.toMatrix = A := by
  unfold Matrix.cache Matrix.Cached.toMatrix
  exact A.ofArray_toArray

/-- Materialize the image of each basis vector once, keeping it as a column. -/
@[noinline] def LinearMap.cachedMatrix {R : Type*} [CommSemiring R] {m n : ℕ} (f : (Fin n → R) →ₗ[R] Fin m → R) :
    Matrix.Cached m n R :=
  let columns := Vector.ofFn fun j => Vector.ofFn (f (Pi.single j 1))
  Matrix.cache (Matrix.of fun i j => (columns.get j).get i)

@[simp] theorem LinearMap.cachedMatrix_eq {R : Type*} [CommSemiring R] {m n : ℕ} (f : (Fin n → R) →ₗ[R] Fin m → R) :
    f.cachedMatrix.toMatrix = f.toMatrix' := by
  unfold LinearMap.cachedMatrix
  dsimp only
  rw [Matrix.cache_eq]
  ext i j
  simp only [Matrix.of_apply, Vector.get_ofFn_eq, LinearMap.toMatrix'_apply]

/-- Cache the matrix of a linear map upon its first application. -/
def LinearMap.cache {R : Type*} [CommSemiring R] {m n : ℕ} (f : (Fin n → R) →ₗ[R] Fin m → R) :
    (Fin n → R) →ₗ[R] Fin m → R :=
  let entries := Thunk.mk fun _ => f.cachedMatrix
  let map := fun _ : Unit => entries.get.toMatrix.toLin'
  { toFun := fun x => map () x
    map_add' := fun x y => (map ()).map_add x y
    map_smul' := fun a x => (map ()).map_smul a x }

@[simp] theorem LinearMap.cache_eq {R : Type*} [CommSemiring R] {m n : ℕ} (f : (Fin n → R) →ₗ[R] Fin m → R) :
    f.cache = f := by
  apply LinearMap.ext
  intro x
  -- On application the thunk yields the linear map reconstructed from the stored matrix.
  change f.cachedMatrix.toMatrix.toLin' x = f x
  rw [LinearMap.cachedMatrix_eq, Matrix.toLin'_toMatrix']

/-- Cache a coordinate linear map using the supplied orderings of its indices. -/
def LinearMap.cacheReindexed {R : Type*} [CommSemiring R] {ι κ : Type*} {m n : ℕ} (source : ι ≃ Fin n) (target : κ ≃ Fin m)
    (f : (ι → R) →ₗ[R] κ → R) : (ι → R) →ₗ[R] κ → R :=
  let e := LinearEquiv.piCongrLeft' R (fun _ : ι => R) source
  let g := LinearEquiv.piCongrLeft' R (fun _ : κ => R) target
  let tabulated := LinearMap.cache (g.toLinearMap.comp (f.comp e.symm.toLinearMap))
  g.symm.toLinearMap.comp (tabulated.comp e.toLinearMap)

@[simp] theorem LinearMap.cacheReindexed_eq {R : Type*} [CommSemiring R] {ι κ : Type*} {m n : ℕ}
    (source : ι ≃ Fin n) (target : κ ≃ Fin m) (f : (ι → R) →ₗ[R] κ → R) :
    f.cacheReindexed source target = f := by
  ext x i
  simp only [LinearMap.cacheReindexed, LinearMap.cache_eq, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.symm_apply_apply]

/-- Cache both directions of a coordinate equivalence in the supplied index orderings. -/
def LinearEquiv.cacheReindexed {R : Type*} [CommSemiring R] {ι κ : Type*} {m n : ℕ} (e : (ι → R) ≃ₗ[R] (κ → R))
    (source : ι ≃ Fin n) (target : κ ≃ Fin m) : (ι → R) ≃ₗ[R] (κ → R) :=
  LinearEquiv.ofLinearMap (e.toLinearMap.cacheReindexed source target)
    (e.symm.toLinearMap.cacheReindexed target source)
    (by simp only [LinearMap.cacheReindexed_eq, e.comp_symm])
    (by simp only [LinearMap.cacheReindexed_eq, e.symm_comp])

@[simp] theorem LinearEquiv.cacheReindexed_eq {R : Type*} [CommSemiring R] {ι κ : Type*} {m n : ℕ}
    (e : (ι → R) ≃ₗ[R] (κ → R)) (source : ι ≃ Fin n) (target : κ ≃ Fin m) :
    e.cacheReindexed source target = e := by
  ext x i
  simp only [LinearEquiv.cacheReindexed, LinearEquiv.coe_ofLinearMap, LinearMap.cacheReindexed_eq,
    LinearEquiv.coe_coe]
