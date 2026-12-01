/-
Copyright (c) 2026 The ClusterFactorization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ClusterFactorization contributors
-/

module

public import Mathlib.Data.List.FinRange
public import Mathlib.Logic.Equiv.Fin.Basic

import Mathlib.Data.List.InsertIdx

/-! # Finite index lists under casts and insertion -/

public section

namespace List

/-- Enumerate both summands in order, starting with the left summand. -/
def finRangeSum (a b : ℕ) : List (Fin a ⊕ Fin b) :=
  (List.finRange (a + b)).map finSumFinEquiv.symm

theorem mem_finRangeSum {a b : ℕ} (i : Fin a ⊕ Fin b) : i ∈ finRangeSum a b :=
  List.mem_map.mpr ⟨finSumFinEquiv i, List.mem_finRange _, finSumFinEquiv.symm_apply_apply i⟩

/-- Transporting a complete list of positions along equality preserves their order. -/
theorem map_finRange_finCongr {a b : ℕ} (h : a = b) :
    (List.finRange a).map (finCongr h) = List.finRange b := by
  cases h
  exact List.map_id _

/-- Insert a distinguished position into the list of all other positions. -/
theorem finRange_insert_succAbove {n : ℕ} (k : Fin (n + 1)) :
    List.finRange (n + 1) = ((List.finRange n).map k.succAbove).insertIdx k.val k := by
  apply List.ext_getElem
  · rw [List.length_insertIdx_of_le_length (by simpa using Nat.le_of_lt_succ k.isLt), List.length_map,
      List.length_finRange, List.length_finRange]
  · intro i hi hnew
    have hi' : i < n + 1 := by simpa using hi
    rcases lt_trichotomy i k.val with h | rfl | h
    · rw [List.getElem_insertIdx_of_lt h, List.getElem_map, List.getElem_finRange, List.getElem_finRange]
      have h' (j : Fin n) (hval : j.val = i) : j.castSucc < k := by
        apply Fin.lt_def.mpr
        change j.val < k.val
        rw [hval]
        exact h
      rw [Fin.succAbove_of_castSucc_lt _ _ (h' _ rfl)]
      exact Fin.ext rfl
    · rw [List.getElem_insertIdx_self, List.getElem_finRange]
      exact Fin.ext rfl
    · rw [List.getElem_insertIdx_of_gt h, List.getElem_map, List.getElem_finRange, List.getElem_finRange]
      rw [Fin.succAbove_of_le_castSucc _ _ (Fin.le_def.mpr (by change k.val ≤ i - 1; omega))]
      apply Fin.ext
      change i = i - 1 + 1
      omega

end List
