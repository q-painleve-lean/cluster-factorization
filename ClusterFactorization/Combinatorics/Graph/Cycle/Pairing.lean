/-
Copyright (c) 2026 The ClusterFactorization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ClusterFactorization contributors
-/

module

public import Mathlib.LinearAlgebra.Matrix.Cartan.Basic
public import ClusterFactorization.Logic.Equiv.Fin.Rotate

import TauCeti.LinearAlgebra.Matrix.Cartan.Classical

/-! # The integral intersection form of a directed boundary cycle -/

public section

namespace ClusterFactorization.Boundary

/-- Entry of the negative Laplacian of the directed boundary cycle. A loop contributes
at both ends, and the two edges of a two-vertex cycle contribute separately. -/
@[expose] def cyclePairing (n : ℕ) (i j : Fin n) : ℤ :=
  (if j = (finRotate n).symm i then 1 else 0) +
  (if j = finRotate n i then 1 else 0) -
  (if j = i then 2 else 0)

/-- Every column of the negative cycle Laplacian has zero sum. -/
theorem cyclePairing_sum_left {n : ℕ} (j : Fin n) :
    ∑ i, cyclePairing n i j = 0 := by
  simp only [cyclePairing, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have hsum (e : Fin n ≃ Fin n) :
      (∑ i : Fin n, if j = e i then (1 : ℤ) else 0) = 1 := by
    have heq (i : Fin n) : j = e i ↔ i = e.symm j :=
      eq_comm.trans (Equiv.eq_symm_apply e).symm
    simp [heq]
  rw [hsum, hsum]
  simp

/-- The off-diagonal entries and zero column sums determine the cycle Laplacian. -/
theorem cyclePairing_eq_of_offDiagonal {n : ℕ} (B : Fin n → Fin n → ℤ)
    (off : ∀ i j, i ≠ j → B i j = cyclePairing n i j)
    (sum : ∀ j, ∑ i, B i j = 0) :
    ∀ i j, B i j = cyclePairing n i j := by
  intro i j
  by_cases same : i = j
  · subst j
    have zero : ∑ k, (B k i - cyclePairing n k i) = 0 := by
      rw [Finset.sum_sub_distrib, sum, cyclePairing_sum_left, sub_zero]
    rw [Finset.sum_eq_single i (fun k _ diff => sub_eq_zero.mpr (off k i diff)) (by simp)] at zero
    exact sub_eq_zero.mp zero
  · exact off i j same

/-- A change of the size index preserves the cycle intersection form. -/
theorem cyclePairing_cast {a b : ℕ} (h : a = b) (i j : Fin a) :
    cyclePairing b (finCongr h i) (finCongr h j) = cyclePairing a i j := by cases h; rfl

/-- At distinct vertices the negative Laplacian counts the two possible directed edges. -/
theorem cyclePairing_ne {n : ℕ} {i j : Fin n} (different : i ≠ j) :
    cyclePairing n i j =
      (if i = finRotate n j then 1 else 0) + (if j = finRotate n i then 1 else 0) := by
  rw [cyclePairing, ite_eq_right different.symm, sub_zero]
  exact congrArg (· + _) (if_congr ((Equiv.eq_symm_apply _).trans eq_comm) rfl rfl)

/-- The inserted vertex meets precisely the endpoints of the split edge, with
both incidences counted when the edge was a loop. -/
theorem cyclePairing_subdivide_inserted {n : ℕ} (edge i : Fin n) :
    cyclePairing (n + 1) (edge.succ.succAbove i) edge.succ =
      (if i = edge then 1 else 0) + (if i = finRotate n edge then 1 else 0) := by
  rw [cyclePairing_ne (Fin.succAbove_ne _ _), Fin.rotate_inserted_succ]
  have incoming : edge.succ = finRotate (n + 1) (edge.succ.succAbove i) ↔ i = edge := by
    refine ⟨fun h => ?_, fun h => h ▸ (Fin.rotate_succAbove_self edge).symm⟩
    exact Fin.succAbove_right_inj.mp ((finRotate (n + 1)).injective
      (h.symm.trans (Fin.rotate_succAbove_self edge).symm))
  simp only [Fin.succAbove_right_inj, incoming, add_comm]

private theorem rotate_lift_eq {n : ℕ} (edge i j : Fin n) :
    edge.succ.succAbove j = finRotate (n + 1) (edge.succ.succAbove i) ↔
      i ≠ edge ∧ j = finRotate n i := by
  by_cases same : i = edge
  · subst i
    rw [Fin.rotate_succAbove_self]
    simp only [Fin.succAbove_ne, ne_eq, not_true_eq_false, false_and]
  · rw [Fin.rotate_succAbove_of_ne same, Fin.succAbove_right_inj]
    simp only [same, ne_eq, not_false_eq_true, true_and]

/-- Contracting the inserted vertex restores off-diagonal intersection counts.
This identity also handles the two edges of a two-component boundary. -/
theorem cyclePairing_subdivide_lift_ne {n : ℕ} (edge : Fin n) {i j : Fin n}
    (different : i ≠ j) :
    cyclePairing (n + 1) (edge.succ.succAbove i) (edge.succ.succAbove j) +
        cyclePairing (n + 1) (edge.succ.succAbove i) edge.succ *
          cyclePairing (n + 1) (edge.succ.succAbove j) edge.succ =
      cyclePairing n i j := by
  rw [cyclePairing_ne different, cyclePairing_ne (fun h => different (Fin.succAbove_right_inj.mp h)),
    cyclePairing_subdivide_inserted, cyclePairing_subdivide_inserted]
  simp only [rotate_lift_eq]
  by_cases hi : i = edge
  · subst i
    by_cases hj : j = finRotate n edge
    · have apart : edge ≠ finRotate n edge := by simpa only [← hj] using different
      simp [-finRotate_apply, hj, apart, apart.symm]
    · simp [-finRotate_apply, different.symm, hj]
  · by_cases hj : j = edge
    · subst j
      by_cases hh : i = finRotate n edge
      · have apart : edge ≠ finRotate n edge := by simpa only [← hh] using different.symm
        simp [-finRotate_apply, hh, apart, apart.symm, add_comm]
      · simp [-finRotate_apply, different, hh]
    · by_cases hh : i = finRotate n edge
      · have apart : finRotate n edge ≠ edge := by simpa only [← hh] using hi
        have other : j ≠ finRotate n edge := by simpa only [← hh] using different.symm
        simp [-finRotate_apply, apart, Ne.symm hj, hj, hh, other]
      · simp [-finRotate_apply, hi, hj, hh]

/-- Deleting the last vertex changes the negative cycle Laplacian to the negative A-type
Cartan matrix. This also covers the double edge of the cycle on two vertices. -/
theorem cyclePairing_castSucc_eq_neg_cartan {n : ℕ} (i j : Fin n) :
    cyclePairing (n + 1) i.castSucc j.castSucc = -CartanMatrix.A n i j := by
  have next (a b : Fin n) :
      a.castSucc = finRotate (n + 1) b.castSucc ↔ a.val = b.val + 1 := by
    rw [Fin.ext_iff, coe_finRotate_of_ne_last (Fin.castSucc_ne_last b)]
    rfl
  have prev : j.castSucc = (finRotate (n + 1)).symm i.castSucc ↔ j.val + 1 = i.val := by
    rw [Equiv.eq_symm_apply, eq_comm (a := finRotate (n + 1) j.castSucc), next, eq_comm]
  simp only [cyclePairing, prev, next, Fin.castSucc_inj, CartanMatrix.A, Matrix.of_apply]
  simp only [Fin.ext_iff]
  split_ifs <;> omega

/-- The determinant of the form on the retained boundary classes. -/
theorem det_cyclePairing_castSucc (n : ℕ) :
    (Matrix.of fun i j : Fin n => cyclePairing (n + 1) i.castSucc j.castSucc).det =
      (-1 : ℤ) ^ n * ((n : ℤ) + 1) := by
  have eq : (Matrix.of fun i j : Fin n => cyclePairing (n + 1) i.castSucc j.castSucc) = -CartanMatrix.A n := by
    ext i j
    exact cyclePairing_castSucc_eq_neg_cartan i j
  rw [eq, Matrix.det_neg, Fintype.card_fin, CartanMatrix.A_det]

end ClusterFactorization.Boundary
