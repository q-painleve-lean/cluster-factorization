/-
Copyright (c) 2026 The ClusterFactorization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ClusterFactorization contributors
-/

module

public import Mathlib.Data.List.InsertIdx

/-! # Finding and filtering an indexed insertion -/

public section

namespace List

/-- An inserted element that fails the predicate disappears under filtering. -/
theorem filter_insertIdx_of_false {A : Type*} (test : A → Bool) (x : A)
    (no : test x = false) (values : List A) (i : ℕ) :
    (values.insertIdx i x).filter test = values.filter test := by
  induction i generalizing values with
  | zero => simp [no]
  | succ i ih =>
    cases values with
    | nil => simp
    | cons y values =>
      rw [List.insertIdx_succ_cons, List.filter_cons, ih, List.filter_cons]

/-- Insert at a valid position by splitting the list at that position. -/
theorem insertIdx_eq_take_cons_drop {A : Type*} (l : List A) (a : A) (n : ℕ) (bound : n ≤ l.length) :
    l.insertIdx n a = l.take n ++ a :: l.drop n := by
  have split := List.modifyTailIdx_add (List.cons a) 0 (l.take n) (l.drop n)
  rw [Nat.add_zero, List.length_take_of_le bound, List.take_append_drop] at split
  exact split

/-- The inserted entry is found if it matches and the preceding entries do not. -/
theorem find?_insertIdx_of_no_match_before {A : Type*} (l : List A) (k : ℕ) (x : A)
    (predicate : A → Bool) (hk : k ≤ l.length) (hx : predicate x = true)
    (before : ∀ y ∈ l.take k, predicate y = false) :
    (l.insertIdx k x).find? predicate = some x := by
  have none : (l.take k).find? predicate = none := List.find?_eq_none.mpr fun y hy => by
    rw [before y hy]
    decide
  rw [List.insertIdx_eq_take_cons_drop l x k hk, List.find?_append, none]
  simp [hx]

end List
