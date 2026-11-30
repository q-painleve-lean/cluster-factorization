/-
Copyright (c) 2026 The ClusterFactorization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ClusterFactorization contributors
-/

module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Data.Int.SumSquares

/-! # Integral identities for the plane lattice with a negative diagonal summand -/

public section

namespace ClusterFactorization.Lattice

private theorem sum_sq_scaled_sub {I : Type*} [Fintype I] (a b : ℤ) (x y : I → ℤ) :
    ∑ i, (a * x i - b * y i) ^ 2 =
      a ^ 2 * (∑ i, x i ^ 2) - 2 * a * b * (∑ i, x i * y i) + b ^ 2 * ∑ i, y i ^ 2 := by
  simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

private theorem sum_sq_scaled_sub_isotropic {I : Type*} [Fintype I] (a b : ℤ) (x y : I → ℤ)
    (iso : ∑ i, x i ^ 2 = a ^ 2) :
    (∑ i, (a * y i - b * x i) ^ 2) =
      a ^ 2 * ((∑ i, y i ^ 2) - b ^ 2) + (2 * a * b) * (a * b - ∑ i, x i * y i) := by
  rw [sum_sq_scaled_sub, iso, show (∑ i, y i * x i) = ∑ i, x i * y i by simp [mul_comm]]
  ring

/-- A vector orthogonal to a nonzero isotropic vector in a form of signature
`(1, n)` has square at most zero. At equality, the two vectors are proportional. -/
theorem isotropic_orthogonal {I : Type*} [Fintype I] (a b : ℤ) (x y : I → ℤ)
    (ha : a ≠ 0) (iso : ∑ i, x i ^ 2 = a ^ 2) (orthogonal : ∑ i, x i * y i = a * b) :
    (b ^ 2 ≤ ∑ i, y i ^ 2) ∧
      ((∑ i, y i ^ 2) = b ^ 2 → ∀ i, a * y i = b * x i) := by
  have identity : ∑ i, (a * y i - b * x i) ^ 2 =
      a ^ 2 * ((∑ i, y i ^ 2) - b ^ 2) := by
    rw [sum_sq_scaled_sub, iso, show (∑ i, y i * x i) = a * b by simpa [mul_comm] using orthogonal]
    ring
  have hnonneg := Finset.sum_nonneg (s := Finset.univ)
    (fun i _ => sq_nonneg (a * y i - b * x i))
  rw [identity] at hnonneg
  refine ⟨sub_nonneg.mp (nonneg_of_mul_nonneg_right hnonneg (sq_pos_of_ne_zero ha)), ?_⟩
  intro h i
  rw [h, sub_self, mul_zero] at identity
  exact sub_eq_zero.mp ((Finset.sum_sq_eq_zero_iff _ _).mp identity i (Finset.mem_univ i))

/-- Pairing positively with a future isotropic vector puts every nonnegative-square
vector on the same side of the positive cone. -/
theorem time_pos_of_isotropic_pair_pos {I : Type*} [Fintype I] (a b : ℤ) (x y : I → ℤ)
    (ha : 0 < a) (iso : ∑ i, x i ^ 2 = a ^ 2) (square : ∑ i, y i ^ 2 ≤ b ^ 2)
    (pairing : 0 < a * b - ∑ i, x i * y i) : 0 < b := by
  have hsq : 0 ≤ ∑ i, (a * y i - b * x i) ^ 2 :=
    Finset.sum_nonneg fun i _ => sq_nonneg _
  rcases lt_trichotomy b 0 with hb | rfl | hb
  · have h₁ := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg a) (sub_nonpos.mpr square)
    have hab : 0 < 2 * a := mul_pos (by decide) ha
    have h₂ := mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hab hb) pairing
    rw [sum_sq_scaled_sub_isotropic a b x y iso] at hsq
    omega
  · have h₁ : 0 ≤ ∑ i, y i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
    have he : ∑ i, y i ^ 2 = 0 := by simp at square; omega
    have hy (i : I) := (Finset.sum_sq_eq_zero_iff _ _).mp he i (Finset.mem_univ i)
    simp [hy] at pairing
  · exact hb

/-- A future positive-square vector pairs positively with a future isotropic vector. -/
theorem pair_pos_of_time_pos {I : Type*} [Fintype I] (a b : ℤ) (x y : I → ℤ)
    (ha : 0 < a) (hb : 0 < b) (iso : ∑ i, x i ^ 2 = a ^ 2)
    (square : ∑ i, y i ^ 2 < b ^ 2) : 0 < a * b - ∑ i, x i * y i := by
  have hsq : 0 ≤ ∑ i, (a * y i - b * x i) ^ 2 :=
    Finset.sum_nonneg fun i _ => sq_nonneg _
  by_contra! h
  have h₁ := mul_neg_of_pos_of_neg (sq_pos_of_ne_zero ha.ne') (sub_neg.mpr square)
  have hab : 0 ≤ 2 * a * b := mul_nonneg (mul_nonneg (by decide) ha.le) hb.le
  have h₂ := mul_nonpos_of_nonneg_of_nonpos hab h
  rw [sum_sq_scaled_sub_isotropic a b x y iso] at hsq
  omega

/-- Coefficients of square sum at most one and sum one have a single nonzero entry. -/
theorem exists_single_of_sum_one {I : Type*} [Fintype I] [DecidableEq I] (x : I → ℤ)
    (hs : ∑ i, x i = 1) (hq : ∑ i, x i ^ 2 ≤ 1) :
    ∃ i, x i = 1 ∧ ∀ j, j ≠ i → x j = 0 := by
  obtain ⟨i, _, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero (show ∑ i, x i ≠ 0 by rw [hs]; decide)
  have one : 1 ≤ x i ^ 2 := by have := sq_pos_of_ne_zero hi; omega
  have below := Finset.single_le_sum (f := fun j => x j ^ 2) (fun j _ => sq_nonneg (x j)) (Finset.mem_univ i)
  obtain ⟨i, basis | basis⟩ := TauCeti.sum_sq_eq_one_iff.mp (le_antisymm hq (one.trans below))
  · refine ⟨i, ?_, fun j hj => ?_⟩
    · rw [basis, Pi.single_eq_same]
    · rw [basis, Pi.single_eq_of_ne hj]
  · simp [basis, Pi.single_apply] at hs

end ClusterFactorization.Lattice
