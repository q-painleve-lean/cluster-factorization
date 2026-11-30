/-
Copyright (c) 2026 The ClusterFactorization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ClusterFactorization contributors
-/

module

public import ClusterFactorization.Geometry.Toric.Algebraic.Lattice.Presentation.Contraction

/-! # The original four-vertex and one-component inputs -/

public section

namespace QPainleveChallenge.Toric

private theorem blowupBoundary_coefficients {r : ℕ} {I : Type} (ρ : I → ZMod r) :
    blowupBoundary ρ = fun j => Sum.elim (Pi.single j 1) (fun i => if ρ i = j then -1 else 0) := by
  funext j t
  cases t <;> simp only [blowupBoundary_inl, blowupBoundary_inr, Sum.elim_inl, Sum.elim_inr]

namespace FourVertex

/-- The rays, counterclockwise from `(1,0)`. -/
def rays (j : ZMod 8) : ℤ × ℤ :=
  (![(1, 0), (1, 1), (0, 1), (-1, 1), (-1, 0), (-1, -1), (0, -1), (1, -1)] :
    Fin 8 → ℤ × ℤ) (show Fin 8 from j)

/-- The centers lie on the diagonal rays `(1,1)`, `(-1,1)`, `(-1,-1)`, `(1,-1)`. -/
def center (i : Fin 4) : ZMod 8 := (![1, 3, 5, 7] : Fin 4 → ZMod 8) i

theorem isSmoothCompleteFan : IsSmoothCompleteFan rays :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

theorem isContraction : IsContraction rays center [] :=
  ⟨List.nodup_nil, by decide +kernel, by simp [contractedClasses_eq, contract_nil]⟩

theorem isTargetPair : IsTargetPair rays center [] := by
  refine ⟨?_, ?_, ⟨Sum.elim 0 (Pi.single 0 1), ?_⟩⟩ <;>
    simp only [form₀_apply, delta_eq_sum, finalBoundary_eq, contract_nil,
      remaining_eq_filter, blowupBoundary_coefficients] <;> decide +kernel

end FourVertex

namespace OneComponent

/-- The rays of `ℙ²`, counterclockwise from `(1,0)`. -/
def rays (j : ZMod 3) : ℤ × ℤ :=
  (![(1, 0), (0, 1), (-1, -1)] : Fin 3 → ℤ × ℤ) (show Fin 3 from j)

/-- Two centers on the ray `(1,0)`, three on `(0,1)` and six on `(-1,-1)`. -/
def center (i : Fin 11) : ZMod 3 := (![0, 0, 1, 1, 1, 2, 2, 2, 2, 2, 2] : Fin 11 → ZMod 3) i

/-- Contract the line of the ray `(1,0)`, then that of `(0,1)`. -/
def contraction : List (ZMod 3) := [0, 1]

theorem isSmoothCompleteFan : IsSmoothCompleteFan rays :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

theorem isContraction : IsContraction rays center contraction := by
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  simp only [contraction, contractedClasses_eq, contract_cons, contractStep_apply, contract_nil,
    blowupBoundary_coefficients, form₀_apply]
  decide +kernel

private theorem remaining_contraction : remaining contraction = [2] := by
  rw [remaining_eq_filter]
  decide +kernel

theorem isTargetPair : IsTargetPair rays center contraction := by
  have retained : remaining ([0, 1] : List (ZMod 3)) = [2] := remaining_contraction
  refine ⟨?_, ?_, ⟨Sum.elim 0 (Pi.single 5 1), ?_⟩⟩ <;>
    simp only [delta_eq_sum, contraction, retained, List.map_singleton, List.sum_singleton,
      List.mem_singleton, forall_eq, finalBoundary_eq, contract_cons, contract_nil,
      contractStep_apply, blowupBoundary_coefficients, form₀_apply] <;> decide +kernel

end OneComponent

end QPainleveChallenge.Toric
