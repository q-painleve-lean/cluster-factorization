/-
Copyright (c) 2026 The ClusterFactorization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ClusterFactorization contributors
-/

module

public import Mathlib.Logic.Equiv.Set

/-! # Transporting sets through an equivalence -/

public section

namespace Equiv

/-- Pointwise preservation of membership identifies the image under an equivalence. -/
theorem image_eq_of_mem_iff {A B : Type*} (e : A ≃ B) {s : Set A} {t : Set B}
    (mem : ∀ x, x ∈ s ↔ e x ∈ t) : e '' s = t :=
  ((e.preimage_eq_iff_eq_image t s).mp (Set.ext fun x => (mem x).symm)).symm

end Equiv
