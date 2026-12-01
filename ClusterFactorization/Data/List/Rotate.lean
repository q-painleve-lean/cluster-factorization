/-
Copyright (c) 2026 The ClusterFactorization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ClusterFactorization contributors
-/

module

public import Mathlib.Data.List.Rotate

/-! # Filtering a list after changing its origin -/

public section

namespace List

/-- Moving a retained vertex to the front commutes with erasing the other vertices. -/
theorem filter_rotate_idxOf {A : Type*} [BEq A] [LawfulBEq A]
    (l : List A) (a : A) (keep : A → Bool) (kept : keep a = true) :
    (l.rotate (l.idxOf a)).filter keep = (l.filter keep).rotate ((l.filter keep).idxOf a) := by
  by_cases absent : a ∉ l
  · have absent' : a ∉ l.filter keep := fun h => absent (List.mem_filter.mp h).1
    rw [List.idxOf_eq_length absent, List.idxOf_eq_length absent', List.rotate_length, List.rotate_length]
  have mem : a ∈ l := not_not.mp absent
  let k := l.idxOf a
  let lead := l.take k
  let suffix := l.drop (k + 1)
  have bound : k < l.length := List.idxOf_lt_length_iff.mpr mem
  have dropped : l.drop k = a :: suffix := by
    rw [List.drop_eq_getElem_cons bound, List.getElem_idxOf bound]
  have no : a ∉ lead := fun h => (Nat.lt_irrefl k) ((List.mem_take_iff_idxOf_lt mem).mp h)
  have rotated : l.rotate k = (a :: suffix) ++ lead := by
    rw [List.rotate_eq_drop_append_take bound.le, dropped]
  have filtered : l.filter keep = lead.filter keep ++ a :: suffix.filter keep := by
    have split : lead ++ l.drop k = l := List.take_append_drop k l
    rw [← split, List.filter_append, dropped, List.filter_cons, kept]
    rfl
  have index : (l.filter keep).idxOf a = (lead.filter keep).length := by
    have absent : a ∉ lead.filter keep := fun h => no (List.mem_filter.mp h).1
    rw [filtered, List.idxOf_append_of_notMem absent, List.idxOf_cons_self, Nat.add_zero]
  rw [rotated, List.filter_append, List.filter_cons, kept, index, filtered, List.rotate_append_length_eq]
  rfl

end List
