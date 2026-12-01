/-
Copyright (c) 2026 The ClusterFactorization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ClusterFactorization contributors
-/

module

public import ClusterFactorization.Geometry.Toric.Algebraic.Lattice.Boundary.Pairing

import Mathlib.Tactic.FinCases

/-! # Integral coordinates of the plane fan -/

public section

namespace ClusterFactorization

/-- Represent the degree on the third plane ray. -/
@[expose] def planeCoefficients (d : ℤ) : Fin planeFan.rays.size → ℤ := ![0, 0, d]

/-- The base degree and the signed interior multiplicities in plane coordinates. -/
@[expose] def planeClass (r : ℕ) (d : ℤ) (m : Fin r → ℤ) : planeFan.Coordinates r :=
  planeFan.reduce r (Sum.elim (planeCoefficients d) (fun i => -m i))

/-- Every base ray of the plane represents its line class. -/
theorem plane_toricBoundary_eq_line (r : ℕ) (j : Fin planeFan.rays.size) :
    planeFan.toricBoundary r j = planeClass r 1 (fun _ => 0) := by
  let m : ℤ × ℤ := ![(1, 0), (0, 1), (0, 0)] j
  have h : (Pi.single (.inl j) 1 : planeFan.Generators r) =
      Sum.elim (planeCoefficients 1) (fun _ => -(0 : ℤ)) + planeFan.characterRelations r m := by
    funext i
    cases i with
    | inl i =>
      simp only [Pi.single_apply, Sum.inl.injEq, Pi.add_apply, Sum.elim_inl]
      change (if i = j then (1 : ℤ) else 0) =
        planeCoefficients 1 i + (m.1 * planeFan.rays[i].1 + m.2 * planeFan.rays[i].2)
      change Fin 3 at j i
      fin_cases j <;> fin_cases i <;> decide
    | inr i => simp [Fan.characterRelations]
  rw [Fan.toricBoundary_eq_reduce, planeClass, h, map_add, Fan.reduce_character, add_zero]

/-- The coordinate position of the line class in the standard plane basis. -/
def planeDegreeIndex : planeFan.RemainingRay := ⟨(2 : Fin 3), by decide⟩

@[simp] theorem planeDegreeIndex_val : planeDegreeIndex.val.val = 2 :=
  (rfl)

@[simp] theorem planeClass_degree (r : ℕ) (d : ℤ) (m : Fin r → ℤ) :
    planeClass r d m (.inl planeDegreeIndex) = d := by
  have first : planeCoefficients d planeFan.first = 0 := by rfl
  have second : planeCoefficients d planeFan.second = 0 := by rfl
  have third : planeCoefficients d planeDegreeIndex.val = d := by rfl
  rw [planeClass, Fan.reduce_ray_apply]
  simp only [Sum.elim_inl, first, second, third, zero_mul, sub_zero]

@[simp] theorem planeClass_label (r : ℕ) (d : ℤ) (m : Fin r → ℤ) (i : Fin r) :
    planeClass r d m (.inr i) = -m i := by
  rw [planeClass, Fan.reduce_label_apply, Sum.elim_inr]

@[simp] theorem planeClass_coordinates (r : ℕ) (x : planeFan.Coordinates r) :
    planeClass r (x (.inl planeDegreeIndex)) (fun i => -x (.inr i)) = x := by
  unfold planeClass
  conv_rhs => rw [← planeFan.reduce_expand r x]
  congr 1
  funext k
  cases k with
  | inl j =>
    change planeCoefficients (x (.inl planeDegreeIndex)) j =
      if hj : 2 ≤ j.val then x (.inl ⟨j, hj⟩) else 0
    change Fin 3 at j
    fin_cases j <;> simp [planeCoefficients, planeDegreeIndex]
  | inr i =>
    change -(-x (.inr i)) = x (.inr i)
    exact neg_neg _

/-- On the plane, the canonical coefficients reduce to degree minus three and unit
interior exceptional coefficients. -/
theorem planeCanonical_eq_reduce (r : ℕ) :
    planeFan.reduce r (Sum.elim (fun _ => -1) (fun _ => 1)) =
      planeClass r (-3) (fun _ => -1) := by
  change _ = planeFan.reduce r (Sum.elim (planeCoefficients (-3)) (fun _ => 1))
  have eq : Sum.elim (fun _ => -1) (fun _ => 1) =
      Sum.elim (planeCoefficients (-3)) (fun _ => 1) +
        planeFan.characterRelations r (-1, -1) := by
    funext k
    cases k with
    | inl i =>
      change (-1 : ℤ) = planeCoefficients (-3) i +
        ((-1) * planeFan.rays[i].1 + (-1) * planeFan.rays[i].2)
      change Fin 3 at i
      fin_cases i <;> decide
    | inr i => rfl
  rw [eq, map_add, planeFan.reduce_character, add_zero]

theorem planeClass_pairing (r : ℕ) (d e : ℤ) (m n : Fin r → ℤ) :
    (planeFan.gram r).toBilin' (planeClass r d m) (planeClass r e n) =
      d * e - ∑ i, m i * n i := by
  simp only [planeClass, ← planeFan.fullGram_toBilin'_reduce, Matrix.toBilin'_apply']
  simp only [dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
    Fan.fullGram_mulVec_toric, Fan.fullGram_mulVec_exceptional, neg_neg,
    neg_mul, Finset.sum_neg_distrib, sub_eq_add_neg]
  congr 1
  change (∑ k : Fin 3, planeCoefficients d k *
    (planeCoefficients e ((finRotate 3).symm k) +
     planeCoefficients e (finRotate 3 k) + -(planeFan.wallCoefficient k * planeCoefficients e k))) = _
  rw [Fin.sum_univ_three]
  have wall : planeFan.wallCoefficient (2 : Fin 3) = -1 := by decide
  have prev : (finRotate 3).symm (2 : Fin 3) = 1 := by decide
  have next : finRotate 3 (2 : Fin 3) = 0 := by decide
  simp [planeCoefficients, wall, prev, next]

theorem planeClass_sub (r : ℕ) (d e : ℤ) (m n : Fin r → ℤ) :
    planeClass r d m - planeClass r e n =
      planeClass r (d - e) (fun i => m i - n i) := by
  simp only [planeClass, ← map_sub]
  congr 1
  funext k
  cases k with
  | inl i =>
    change planeCoefficients d i - planeCoefficients e i = planeCoefficients (d - e) i
    change Fin 3 at i
    fin_cases i <;> simp [planeCoefficients]
  | inr i => simp [sub_eq_add_neg, add_comm]

theorem planeClass_smul (r : ℕ) (s d : ℤ) (m : Fin r → ℤ) :
    s • planeClass r d m = planeClass r (s * d) (fun i => s * m i) := by
  simp only [planeClass, ← map_smul]
  congr 1
  funext k
  cases k with
  | inl i =>
    change s * planeCoefficients d i = planeCoefficients (s * d) i
    change Fin 3 at i
    fin_cases i <;> simp [planeCoefficients]
  | inr i =>
    change s * (-m i) = -(s * m i)
    exact mul_neg _ _

end ClusterFactorization
