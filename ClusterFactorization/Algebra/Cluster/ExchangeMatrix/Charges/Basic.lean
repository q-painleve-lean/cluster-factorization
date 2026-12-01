/-
Copyright (c) 2026 The ClusterFactorization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ClusterFactorization contributors
-/

module

public import ClusterFactorization.LinearAlgebra.IntegralLattice.Plane.Determinant
public import ClusterFactorization.Algebra.Cluster.ExchangeMatrix.Charges.Hom
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import TauCeti.Algebra.Cluster.ExchangeMatrix.Basic

import Mathlib.LinearAlgebra.Matrix.Nondegenerate
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! # Exchange matrices of integer charges

The determinant matrix uses Tau Ceti's transpose convention. Its kernel
agrees with the kernel of the charge map when two charges are independent.
-/

public section

namespace ClusterFactorization

open Matrix
open scoped Matrix

/-- Exchange entries in Tau Ceti's convention. -/
def chargeMatrix {I : Type*} (charges : I → ℤ × ℤ) : Matrix I I ℤ :=
  fun i j => rayDet (charges j) (charges i)

@[simp] theorem chargeMatrix_apply {I : Type*} (charges : I → ℤ × ℤ) (i j : I) :
    chargeMatrix charges i j = rayDet (charges j) (charges i) := by unfold chargeMatrix; rfl

/-- Reindexing the charges selects the corresponding rows and columns. -/
theorem chargeMatrix_comp {I J : Type*} (charges : I → ℤ × ℤ) (f : J → I) :
    chargeMatrix (charges ∘ f) = (chargeMatrix charges).submatrix f f := by
  ext i j
  simp only [chargeMatrix_apply, Function.comp_apply, Matrix.submatrix_apply]

/-- The charge determinant matrix with its unit skew-symmetrizer. -/
def chargeExchangeMatrix {I : Type*} (charges : I → ℤ × ℤ) :
    TauCeti.ExchangeMatrix (Function.Embedding.refl I) where
  matrix := chargeMatrix charges
  symmetrizer := fun _ => 1
  isSkewSymmetrizer := ⟨fun _ => Int.zero_lt_one, fun i j => by
    simpa only [Matrix.submatrix_apply, Function.Embedding.refl_apply, id_eq, one_mul, chargeMatrix] using
      rayDet_flip (charges j) (charges i)⟩

@[simp] theorem chargeExchangeMatrix_matrix {I : Type*} (charges : I → ℤ × ℤ) :
    (chargeExchangeMatrix charges).matrix = chargeMatrix charges :=
  (rfl)

/-- The matrix product with the existing charge exchange matrix evaluates the determinant
with the aggregate charge. -/
theorem chargeMatrix_mulVec_apply {I : Type*} [Fintype I] [DecidableEq I] (charges : I → ℤ × ℤ)
    (x : I → ℤ) (i : I) : (chargeMatrix charges *ᵥ x) i = rayDet (chargeMap charges x) (charges i) := by
  rw [chargeMap_apply]
  simp only [Matrix.mulVec, dotProduct, chargeMatrix_apply, rayDet, Matrix.det_fin_two_of, Prod.fst_sum,
    Prod.snd_sum, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- As soon as two charges are independent, the exchange-matrix kernel is exactly the
kernel of the charge homomorphism. This applies to charges spanning a proper sublattice. -/
theorem chargeMatrix_ker_eq {I : Type*} [Fintype I] [DecidableEq I] (charges : I → ℤ × ℤ)
    (i j : I) (independent : rayDet (charges i) (charges j) ≠ 0) :
    (chargeMatrix charges).toLin'.ker = (chargeMap charges).ker := by
  ext x
  simp only [LinearMap.mem_ker, Matrix.toLin'_apply]
  constructor
  · intro hx
    let w := chargeMap charges x
    let u := charges i
    let v := charges j
    have hu : rayDet w u = 0 := (chargeMatrix_mulVec_apply charges x i).symm.trans (congrFun hx i)
    have hv : rayDet w v = 0 := (chargeMatrix_mulVec_apply charges x j).symm.trans (congrFun hx j)
    let A : Matrix (Fin 2) (Fin 2) ℤ := !![u.2, -u.1; v.2, -v.1]
    have det : A.det = rayDet u v := by
      simp [A, rayDet, Matrix.det_fin_two_of]
      ring
    have mulVec : A *ᵥ ![w.1, w.2] = 0 := by
      funext a
      fin_cases a
      · simpa [A, Matrix.mulVec, dotProduct, Fin.sum_univ_two, rayDet, Matrix.det_fin_two_of,
          sub_eq_add_neg, mul_comm] using hu
      · simpa [A, Matrix.mulVec, dotProduct, Fin.sum_univ_two, rayDet, Matrix.det_fin_two_of,
          sub_eq_add_neg, mul_comm] using hv
    have zero := A.eq_zero_of_mulVec_eq_zero (det ▸ independent) mulVec
    exact Prod.ext (congrFun zero 0) (congrFun zero 1)
  · intro hx
    funext k
    rw [chargeMatrix_mulVec_apply charges x k, hx]
    simp [rayDet, Matrix.det_fin_two_of]

end ClusterFactorization
