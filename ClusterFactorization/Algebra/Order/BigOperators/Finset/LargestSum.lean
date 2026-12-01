/-
Copyright (c) 2026 The ClusterFactorization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ClusterFactorization contributors
-/

module

public import ClusterFactorization.Algebra.Order.BigOperators.Multiset.LargestSum
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Data.Finset.Max
import Mathlib.Data.Multiset.MapFold

/-! # Finite selections of the largest values -/

public section

namespace Finset

/-- Some subset of the given size realizes the largest terms with their repetitions. -/
theorem exists_topSelection {I A : Type*} [DecidableEq I] [LinearOrder A] [AddCommMonoid A]
    (J : Finset I) (m : I → A) (k : ℕ) :
    ∃ U ⊆ J, U.card = min k J.card ∧ (∑ i ∈ U, m i) = Multiset.largestSum (J.val.map m) k ∧
      ∀ i ∈ U, ∀ j ∈ J, j ∉ U → m j ≤ m i := by
  induction k generalizing J with
  | zero =>
    exact ⟨∅, Finset.empty_subset _, by simp, by simp, by simp⟩
  | succ k ih =>
    rcases J.eq_empty_or_nonempty with rfl | hJ
    · exact ⟨∅, le_rfl, by simp, by simp, by simp⟩
    obtain ⟨i, hi, hmax⟩ := J.exists_max_image m hJ
    obtain ⟨U, hU, hcard, hsum, hOrder⟩ := ih (J.erase i)
    have hiU : i ∉ U := fun h => (Finset.mem_erase.mp (hU h)).1 rfl
    have hiM : m i ∈ J.val.map m := Multiset.mem_map.mpr ⟨i, Finset.mem_def.mp hi, rfl⟩
    have hmaxM : ∀ x ∈ J.val.map m, x ≤ m i := by
      intro x hx
      obtain ⟨j, hj, rfl⟩ := Multiset.mem_map.mp hx
      exact hmax j (Finset.mem_def.mpr hj)
    have herase : (J.erase i).val.map m = (J.val.map m).erase (m i) := by
      rw [Finset.erase_val]
      exact Multiset.map_erase_of_mem m J.val (Finset.mem_def.mp hi)
    refine ⟨insert i U, Finset.insert_subset hi (hU.trans (Finset.erase_subset i J)), ?_, ?_, ?_⟩
    · rw [Finset.card_insert_of_notMem hiU, hcard]
      change Nat.succ (min k (J.erase i).card) = min (Nat.succ k) (J.card)
      rw [← Nat.succ_min_succ]
      exact congrArg (min (k + 1)) (Finset.card_erase_add_one hi)
    · rw [Finset.sum_insert hiU, hsum, herase, Multiset.largestSum_succ_of_max hiM hmaxM]
    · intro x hx j hj no
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact hmax j hj
      · apply hOrder x hx j
        · exact Finset.mem_erase.mpr ⟨fun eq => no (eq ▸ Finset.mem_insert_self i U), hj⟩
        · exact fun h => no (Finset.mem_insert_of_mem h)

/-- A cut separating the top terms. Its correction uses `k` even when the
selection has fewer entries, since that case uses the cut zero. -/
theorem exists_topSelection_cut {I : Type*} [DecidableEq I] (J : Finset I) (m : I → ℤ) (k : ℕ) (b : ℤ)
    (hb : 0 ≤ b) (nonneg : ∀ i ∈ J, 0 ≤ m i) (low : ∀ i ∈ J, 2 * m i ≤ b) :
    ∃ U ⊆ J, ∃ t : ℤ, 0 ≤ t ∧ 2 * t ≤ b ∧
      (∑ i ∈ U, m i) = Multiset.largestSum (J.val.map m) k ∧ (U.card : ℤ) * t = (k : ℤ) * t ∧
      (∀ i ∈ U, t ≤ m i) ∧ ∀ i ∈ J, i ∉ U → m i ≤ t := by
  obtain ⟨U, hU, card, sum, order⟩ := exists_topSelection J m k
  by_cases shortage : J.card < k
  · have all : U = J := Finset.eq_of_subset_of_card_le hU (by rw [card, min_eq_right shortage.le])
    refine ⟨U, hU, 0, le_rfl, by simpa using hb, sum, by simp, fun i hi => nonneg i (hU hi), ?_⟩
    intro i hi outside
    exact False.elim (outside (all ▸ hi))
  have full : U.card = k := card.trans (min_eq_left (Nat.le_of_not_gt shortage))
  refine ⟨U, hU, ?_⟩
  rcases U.eq_empty_or_nonempty with h | h
  · refine ⟨b / 2, by omega, by omega, sum, by rw [full], ?_, ?_⟩
    · simp [h]
    · intro i hi _
      have := low i hi
      omega
  · obtain ⟨i, hi, hmin⟩ := U.exists_min_image m h
    exact ⟨m i, nonneg i (hU hi), low i (hU hi), sum, by rw [full], hmin, fun j hj hjU => order i hi j hj hjU⟩

end Finset
