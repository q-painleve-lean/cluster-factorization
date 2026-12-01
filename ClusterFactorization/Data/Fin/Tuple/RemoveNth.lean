/-
Copyright (c) 2026 The ClusterFactorization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ClusterFactorization contributors
-/

module

public import Mathlib.Data.Fin.Tuple.Basic

/-! # Transport of finite tuple deletion -/

public section

namespace Fin

/-- Removing a nonzero position commutes with transporting the length and keeping the head. -/
theorem removeNth_succ_finCongr {α : Type*} {n N : ℕ} (h : n + 1 = N)
    (c : Fin N) (m : Fin (N + 1) → α) :
    let H := congrArg Nat.succ h
    (finCongr H.symm c.succ).removeNth (m ∘ finCongr H) =
      Fin.cons (m 0) ((finCongr h.symm c).removeNth ((fun i => m i.succ) ∘ finCongr h)) := by
  cases h
  change m ∘ c.succ.succAbove = Fin.cons (m 0) (c.removeNth (fun i => m i.succ))
  conv_lhs => rw [← Fin.cons_self_tail m]
  exact Fin.cons_comp_succ_succAbove (m 0) (fun i => m i.succ) c

/-- Removing a position commutes with transporting the remaining length. -/
theorem removeNth_finCongr {α : Type*} {m n N : ℕ} (e : m = n) (h : n + 1 = N)
    (i : Fin N) (a : Fin N → α) :
    let H := (congrArg Nat.succ e).trans h
    (finCongr H.symm i).removeNth (a ∘ finCongr H) =
      ((finCongr h.symm i).removeNth (a ∘ finCongr h)) ∘ finCongr e := by
  cases e
  rfl

end Fin
