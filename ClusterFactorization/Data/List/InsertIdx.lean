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
  induction n generalizing l with
  | zero => rfl
  | succ n ih =>
    cases l with
    | nil => simp at bound
    | cons h t =>
      simp only [List.length_cons, Nat.succ_le_succ_iff] at bound
      simp only [List.insertIdx_succ_cons, List.take_succ_cons, List.drop_succ_cons, ih t bound, List.cons_append]

/-- If the inserted entry is the only one satisfying the predicate, `find?` recovers it. -/
theorem find?_insertIdx_of_unique {A : Type*} (l : List A) (k : ℕ) (x : A)
    (predicate : A → Bool) (hk : k ≤ l.length) (hx : predicate x = true)
    (old : ∀ y ∈ l, predicate y = false) :
    (l.insertIdx k x).find? predicate = some x := by
  induction k generalizing l with
  | zero => simp [hx]
  | succ k ih =>
    cases l with
    | nil => simp at hk
    | cons head rest =>
      have hh := old head (List.mem_cons_self ..)
      have hrest : k ≤ rest.length := Nat.le_of_succ_le_succ hk
      have found := ih rest hrest (fun y hy => old y (List.mem_cons_of_mem _ hy))
      simp [hh, found]

end List
