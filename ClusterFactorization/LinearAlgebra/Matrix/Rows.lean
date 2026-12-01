/-
Copyright (c) 2026 The ClusterFactorization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ClusterFactorization contributors
-/

module

public import Mathlib.Data.Matrix.Basic

/-! # Finite matrices represented as arrays of rows -/

public section

namespace Matrix

/-- Serialize a finite matrix in row order. -/
def toRows {m n : ℕ} {R : Type*} (A : Matrix (Fin m) (Fin n) R) : Array (Array R) :=
  Array.ofFn fun i : Fin m => Array.ofFn fun j : Fin n => A i j

/-- Read a finite matrix, checking each supplied row length. -/
def ofRows? {m n : ℕ} {R : Type*} (rows : Array (Array R)) :
    Option (Matrix (Fin m) (Fin n) R) :=
  if hrows : rows.size = m then
    let row := fun i : Fin m => rows[i.val]'(hrows.symm ▸ i.isLt)
    if hcols : ∀ i, (row i).size = n then
      some fun i j => (row i)[j.val]'((hcols i).symm ▸ j.isLt)
    else
      none
  else
    none

/-- A successful read preserves every supplied row and entry. -/
theorem toRows_ofRows? {m n : ℕ} {R : Type*} {rows : Array (Array R)} {A : Matrix (Fin m) (Fin n) R}
    (checked : ofRows? rows = some A) : toRows A = rows := by
  unfold ofRows? at checked
  split at checked
  · rename_i hrows
    dsimp only at checked
    split at checked
    · rename_i hcols
      cases checked
      apply Array.ext (Array.size_ofFn.trans hrows.symm)
      intro i hi hr
      let row : Fin m := ⟨i, hrows ▸ hr⟩
      have count : rows[i].size = n := hcols row
      simp only [Array.getElem_ofFn]
      apply Array.ext (by rw [Array.size_ofFn, count])
      intro j hj hw
      simp only [Array.getElem_ofFn]
    · cases checked
  · cases checked

/-- Reading a serialized matrix recovers its entries. -/
@[simp] theorem ofRows?_toRows {m n : ℕ} {R : Type*} (A : Matrix (Fin m) (Fin n) R) :
    ofRows? (toRows A) = some A := by
  unfold ofRows? toRows
  rw [dite_eq_left Array.size_ofFn]
  dsimp only
  split
  · apply congrArg some
    ext i j
    simp only [Array.getElem_ofFn]
  · rename_i absent
    exact (absent (fun _ => by simp only [Array.getElem_ofFn, Array.size_ofFn])).elim

end Matrix
