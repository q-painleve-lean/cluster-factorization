/-
Copyright (c) 2026 The ClusterFactorization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ClusterFactorization contributors
-/

module

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Symmetric

import Mathlib.Tactic.Ring

/-! # Parity of a symmetric three by three determinant -/

public section

namespace Matrix

/-- A symmetric three by three matrix with even diagonal has even determinant. -/
theorem two_dvd_det_fin_three_of_even_diagonal {R : Type*} [CommRing R] {G : Matrix (Fin 3) (Fin 3) R} (symm : G.IsSymm)
    (diag : ∀ i, (2 : R) ∣ G i i) : (2 : R) ∣ G.det := by
  obtain ⟨a, ha⟩ := diag 0
  obtain ⟨b, hb⟩ := diag 1
  obtain ⟨c, hc⟩ := diag 2
  refine ⟨4 * a * b * c - a * (G 1 2) ^ 2 - b * (G 0 2) ^ 2 -
    c * (G 0 1) ^ 2 + G 0 1 * G 0 2 * G 1 2, ?_⟩
  rw [Matrix.det_fin_three, ha, hb, hc, symm.apply 0 1, symm.apply 0 2, symm.apply 1 2]
  ring

end Matrix
