/-
Copyright (c) 2026 The ClusterFactorization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ClusterFactorization contributors
-/

module

public import Mathlib.Data.Multiset.Sort
public import Mathlib.Algebra.BigOperators.Group.List.Basic

import Mathlib.Data.Multiset.MapFold

/-! # Sums of the largest multiset entries -/

public section

namespace Multiset

/-- Sum the largest `k` terms of a finite multiset. Missing terms contribute zero. -/
def largestSum {A : Type*} [LinearOrder A] [AddCommMonoid A] (s : Multiset A) (k : ℕ) : A :=
  ((s.sort (· ≥ ·)).take k).sum

@[simp] theorem largestSum_zero {A : Type*} [LinearOrder A] [AddCommMonoid A] (s : Multiset A) : largestSum s 0 = 0 := by
  unfold largestSum
  rfl

@[simp] theorem largestSum_empty {A : Type*} [LinearOrder A] [AddCommMonoid A] (k : ℕ) : largestSum (0 : Multiset A) k = 0 := by
  simp [largestSum]

/-- Removing one occurrence of a maximum removes the head of the descending sort. -/
theorem sort_descending_eq_cons_erase_of_max {A : Type*} [LinearOrder A] {s : Multiset A} {a : A} (h : a ∈ s)
    (maximum : ∀ b ∈ s, b ≤ a) : s.sort (· ≥ ·) = a :: (s.erase a).sort (· ≥ ·) := by
  have order : ∀ b ∈ s.erase a, a ≥ b := fun b hb => maximum b (Multiset.mem_of_mem_erase hb)
  exact (congrArg (fun v : Multiset A => v.sort (· ≥ ·)) (Multiset.cons_erase h)).symm.trans
    (Multiset.sort_cons a (s.erase a) (· ≥ ·) order)

theorem largestSum_succ_of_max {A : Type*} [LinearOrder A] [AddCommMonoid A] {s : Multiset A} {a : A} (h : a ∈ s)
    (maximum : ∀ b ∈ s, b ≤ a) (k : ℕ) :
    largestSum s (k + 1) = a + largestSum (s.erase a) k := by
  simp only [largestSum, sort_descending_eq_cons_erase_of_max h maximum, List.take_succ_cons, List.sum_cons]

end Multiset
