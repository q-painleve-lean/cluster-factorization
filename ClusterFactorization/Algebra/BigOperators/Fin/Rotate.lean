/-
Copyright (c) 2026 The ClusterFactorization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ClusterFactorization contributors
-/

module

public import ClusterFactorization.Logic.Equiv.Fin.Rotate
public import Mathlib.Order.Interval.Finset.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! # Partial sums under cyclic successor -/

public section

namespace Fin

/-- A balanced partial sum increases by the current term, including at the cyclic wrap. -/
theorem sum_Iio_finRotate {n : ℕ} {M : Type*} [AddCommMonoid M]
    (c : Fin n → M) (balanced : ∑ i, c i = 0) (i : Fin n) :
    (∑ j ∈ Finset.Iio (finRotate n i), c j) = (∑ j ∈ Finset.Iio i, c j) + c i := by
  cases n with
  | zero => exact i.elim0
  | succ n =>
    by_cases last : i = Fin.last n
    · subst i
      rw [finRotate_last]
      have start : Finset.Iio (0 : Fin n.succ) = ∅ := by ext j; simp
      rw [start, Finset.sum_empty]
      have split : (Finset.univ : Finset (Fin n.succ)) = insert (Fin.last n) (Finset.Iio (Fin.last n)) := by
        ext j
        simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_Iio, true_iff]
        exact eq_or_lt_of_le (Fin.le_last j)
      rw [split, Finset.sum_insert (by simp), add_comm] at balanced
      exact balanced.symm
    · have split : Finset.Iio (finRotate n.succ i) = insert i (Finset.Iio i) := by
        ext j
        simp only [Finset.mem_insert, Finset.mem_Iio]
        change j.val < (finRotate n.succ i).val ↔ j = i ∨ j.val < i.val
        rw [coe_finRotate_of_ne_last last, ← Fin.val_inj]
        omega
      rw [split, Finset.sum_insert (by simp), add_comm]

end Fin
