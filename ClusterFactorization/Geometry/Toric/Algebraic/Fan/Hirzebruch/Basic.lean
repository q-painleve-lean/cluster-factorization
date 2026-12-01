/-
Copyright (c) 2026 The ClusterFactorization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ClusterFactorization contributors
-/

module

public import ClusterFactorization.Geometry.Toric.Algebraic.Fan.Basic

import Mathlib.Tactic.FinCases

/-! # The reference Hirzebruch fan -/

public section

namespace ClusterFactorization.Descent

/-- The ordered rays of the Hirzebruch fan, starting at the negative section. -/
@[expose] def hirzebruchFan (k : ℕ) : Fan :=
  ⟨#[(1, 0), (0, 1), (-1, 0), ((k : ℤ), -1)], by
    constructor
    · change 3 ≤ 4
      decide
    · intro i
      change Fin 4 at i
      fin_cases i
      · change Int.gcd 1 0 = 1
        decide
      · change Int.gcd 0 1 = 1
        decide
      · change Int.gcd (-1) 0 = 1
        decide
      · change Int.gcd (k : ℤ) (-1) = 1
        simp
    · change List.Nodup ([(1, 0), (0, 1), (-1, 0), ((k : ℤ), -1)] : List (ℤ × ℤ))
      simp [List.nodup_cons, Prod.mk.injEq]
    · intro i
      change Fin 4 at i
      fin_cases i
      · change rayDet (1, 0) (0, 1) = 1
        decide
      · change rayDet (0, 1) (-1, 0) = 1
        decide
      · change rayDet (-1, 0) ((k : ℤ), -1) = 1
        simp [rayDet, Matrix.det_fin_two_of]
      · change rayDet ((k : ℤ), -1) (1, 0) = 1
        simp [rayDet, Matrix.det_fin_two_of]
    · let crossing (i : Fin 4) := (#[0, 1, 0, -1] : Array ℤ)[i.val] < 0 ∧
          0 ≤ (#[0, 1, 0, -1] : Array ℤ)[(finRotate 4 i).val]
      change (Finset.univ.filter crossing).card = 1
      decide⟩

/-- The index of the reference fiber ray in the standard Hirzebruch fan. -/
abbrev hirzebruchFiberRay (k : ℕ) : Fin (hirzebruchFan k).rays.size :=
  ⟨3, by change 3 < 4; decide⟩

/-- The index of the negative section ray in the standard Hirzebruch fan. -/
abbrev hirzebruchSectionRay (k : ℕ) : Fin (hirzebruchFan k).rays.size :=
  ⟨0, by change 0 < 4; decide⟩

/-- The section opposite the negative section in the reference ray order. -/
abbrev hirzebruchPositiveSectionRay (k : ℕ) : Fin (hirzebruchFan k).rays.size :=
  (2 : Fin 4)

end ClusterFactorization.Descent
