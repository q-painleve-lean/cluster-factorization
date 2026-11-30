/-
Copyright (c) 2026 The ClusterFactorization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ClusterFactorization contributors
-/

module

public import ClusterFactorization.Algebra.Cluster.ExchangeMatrix.Charges.Basic
public import ClusterFactorization.Geometry.Toric.Algebraic.Fan.Mutation
public import TauCeti.Algebra.Cluster.ExchangeMatrix.Factorization

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! # Exchange matrix mutation from changes of integer charges -/

public section

namespace ClusterFactorization

private theorem chargeMatrix_mutateCharges_finite {I : Type*} [DecidableEq I] [Fintype I]
    (charges : I → ℤ × ℤ) (k : I) :
    chargeMatrix (mutateCharges charges k) =
      TauCeti.matrixMutation (Function.Embedding.refl I) (chargeMatrix charges) k := by
  let exchange := chargeExchangeMatrix charges
  let B := chargeMatrix charges
  let row := Function.Embedding.refl I
  let C (v : I → ℤ × ℤ) : Matrix (Fin 2) I ℤ := Matrix.of fun i j => ![(v j).1, (v j).2] i
  let J : Matrix (Fin 2) (Fin 2) ℤ := !![0, -1; 1, 0]
  let F := TauCeti.matrixMutationRight row B k 1
  let E := TauCeti.matrixMutationLeft row B k 1
  have form (v : I → ℤ × ℤ) : chargeMatrix v = (C v).transpose * J * C v := by
    ext i j
    simp [C, J, Matrix.mul_apply, Fin.sum_univ_two, Function.swap, chargeMatrix_apply, rayDet,
      Matrix.det_fin_two_of]
    ring
  have update : C charges * F = C (mutateCharges charges k) := by
    ext i j
    change (C charges * TauCeti.matrixMutationRight row B k 1) i j = _
    rw [TauCeti.mul_matrixMutationRight_apply]
    simp only [B, chargeMatrix_apply]
    change (if j = k then -(C charges i j) else
      C charges i j + C charges i k * (1 * rayDet (charges j) (charges k))⁺) = _
    fin_cases i <;> by_cases h : j = k <;>
      simp [h, C, mutateCharges_apply, shearRay, mul_comm]
  have dual : F.transpose = E := by
    ext i j
    change TauCeti.matrixMutationRight row B k 1 j i = TauCeti.matrixMutationLeft row B k 1 i j
    simp only [TauCeti.matrixMutationRight_apply, TauCeti.matrixMutationLeft_apply, row,
      Function.Embedding.refl_apply, one_mul, neg_one_mul, B, chargeMatrix_apply]
    by_cases h : j = k
    · subst j
      rw [rayDet_flip (charges k) (charges i), neg_neg]
      simp
    · simp [h, Matrix.one_apply, eq_comm]
  change chargeMatrix (mutateCharges charges k) = TauCeti.matrixMutation row B k
  have diagonal : B k k = 0 := by
    simpa only [B, exchange, chargeExchangeMatrix_matrix, Function.Embedding.refl_apply] using exchange.matrix_row_self k
  rw [TauCeti.matrixMutation_eq_mul row B k 1 diagonal (Or.inl rfl)]
  change chargeMatrix (mutateCharges charges k) = E * chargeMatrix charges * F
  rw [form (mutateCharges charges k), ← update, Matrix.transpose_mul, dual, form charges]
  simp only [Matrix.mul_assoc]

private theorem chargeMatrix_comp {I J : Type*} (charges : I → ℤ × ℤ) (f : J → I) :
    chargeMatrix (charges ∘ f) = (chargeMatrix charges).submatrix f f := by
  ext i j
  simp only [chargeMatrix_apply, Function.comp_apply, Matrix.submatrix_apply]

/-- The change of the integer charge columns induces Tau Ceti matrix mutation. -/
theorem chargeMatrix_mutateCharges {I : Type*} [DecidableEq I]
    (charges : I → ℤ × ℤ) (k : I) :
    chargeMatrix (mutateCharges charges k) =
      TauCeti.matrixMutation (Function.Embedding.refl I) (chargeMatrix charges) k := by
  ext i j
  let labels : Finset I := {i, j, k}
  let a : labels := ⟨i, by simp [labels]⟩
  let b : labels := ⟨j, by simp [labels]⟩
  let c : labels := ⟨k, by simp [labels]⟩
  let f : labels → I := Subtype.val
  have update : mutateCharges (charges ∘ f) c = mutateCharges charges k ∘ f := by
    funext x
    have same : x = c ↔ f x = k := Subtype.ext_iff
    simp only [mutateCharges_apply, Function.comp_apply, same]
    rfl
  have eq := chargeMatrix_mutateCharges_finite (charges ∘ f) c
  rw [update] at eq
  simp only [chargeMatrix_comp] at eq
  rw [TauCeti.matrixMutation_submatrix (row := Function.Embedding.refl I) (g := f)
    Subtype.val_injective (fun _ => rfl)] at eq
  exact congrArg (fun m => m a b) eq

end ClusterFactorization
