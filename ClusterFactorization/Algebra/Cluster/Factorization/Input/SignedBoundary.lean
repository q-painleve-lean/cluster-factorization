/-
Copyright (c) 2026 The ClusterFactorization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ClusterFactorization contributors
-/

module

public import ClusterFactorization.LinearAlgebra.BilinearForm.BoundaryIsometry
public import ClusterFactorization.Geometry.Toric.Algebraic.Lattice.Boundary.Coordinates.Validation
public import ClusterFactorization.Algebra.Cluster.Factorization.Input.Basic

/-! # Transport an original signed isometry to the factorizer's input -/

public section

namespace QPainleveChallenge.Toric

open ClusterFactorization Matrix

private def markingOfShift {m n : ℕ} [NeZero n] (size : m = n) (ε : ℤˣ) (k : ZMod n) :
    BoundaryMarking m :=
  ⟨if ε = 1 then .preserving else .reversing, ⟨k.val, size.symm ▸ k.val_lt⟩⟩

private theorem finEquiv_natCast {n : ℕ} [NeZero n] (i : Fin n) :
    ZMod.finEquiv n i = (i.val : ZMod n) := by
  apply ZMod.val_injective n
  rw [ZMod.val_natCast_of_lt i.isLt]
  cases n with
  | zero => exact i.elim0
  | succ n => rfl

private theorem markingOfShift_sign {m n : ℕ} [NeZero n] (size : m = n) (ε : ℤˣ) (k : ZMod n) :
    (markingOfShift size ε k).orientation.sign = (ε : ℤ) := by
  rcases Int.units_eq_one_or ε with rfl | rfl
  · simp [markingOfShift]
  · norm_num [markingOfShift]

private theorem markingOfShift_vertices {m n : ℕ} [NeZero n] (size : m = n) (ε : ℤˣ)
    (k : ZMod n) (i : Fin m) :
    ((markingOfShift size ε k).vertices i).val = (ε • (i.val : ZMod n) + k).val := by
  subst m
  let shift : Fin n := ⟨k.val, k.val_lt⟩
  have value : ZMod.finEquiv n shift = k :=
    (finEquiv_natCast shift).trans (ZMod.natCast_zmod_val k)
  suffices (ZMod.finEquiv n ((markingOfShift rfl ε k).vertices i)) =
      ε • ZMod.finEquiv n i + k by
    rw [finEquiv_natCast, finEquiv_natCast] at this
    have e := congrArg ZMod.val this
    rw [ZMod.val_natCast_of_lt ((markingOfShift rfl ε k).vertices i).isLt] at e
    exact e
  rcases Int.units_eq_one_or ε with rfl | rfl
  · change ZMod.finEquiv n ((⟨.preserving, shift⟩ : BoundaryMarking n).vertices i) = _
    rw [BoundaryMarking.vertices_preserving, map_add, value, one_smul]
  · have marked : markingOfShift rfl (-1) k = ⟨.reversing, shift⟩ := by
      norm_num [markingOfShift, shift]
    rw [marked, BoundaryMarking.vertices_reversing, map_add, map_neg, value, Units.smul_def]
    simp

variable {r : ℕ} [NeZero r] {u : ZMod r → ℤ × ℤ}
variable {I : Type} [Fintype I] [DecidableEq I] {ρ : I → ZMod r} {c : List (ZMod r)}

/-- In the validated basis, the original signed isometry is a self-input for the
factorizer with the same integer action, direction, and cyclic shift. -/
theorem exists_validInput_of_signedBoundaryIsometry
    (hu : IsSmoothCompleteFan u) (hc : IsContraction u ρ c) (data : CoordinateData)
    (size : data.shape.n = (remaining c).length)
    (F : pic u ρ hu c ≃ₗ[ℤ] (Fin 10 → ℤ))
    (pairing : ∀ x y, picForm u ρ hu c x y = data.contracted.gram.toBilin' (F x) (F y))
    (boundaries : ∀ j : Fin data.shape.n,
      F (boundary u ρ hu hc (j.val : ZMod (remaining c).length)) = data.boundary j)
    (g : signedBoundaryIsometryGroup (picForm u ρ hu c) (boundary u ρ hu hc)) :
    ∃ (shift : ZMod (remaining c).length) (input : ValidInput),
      (∀ j, g.val.1.val (boundary u ρ hu hc j) = boundary u ρ hu hc (g.val.2 • j + shift)) ∧
      input.source = data ∧ input.target = data ∧
      input.pullbackEquiv = LinearEquiv.autCongr F g.val.1.val ∧
      input.marking.orientation.sign = (g.val.2 : ℤ) ∧
      input.marking.shift.val = shift.val := by
  let inst : NeZero (remaining c).length := ⟨hc.remaining_pos.ne'⟩
  obtain ⟨shift, boundaryAction⟩ := signedBoundaryIsometryGroup.exists_shift g
  let mark := markingOfShift size g.val.2 shift
  let L := LinearEquiv.autCongr F g.val.1.val
  have applyL (x : Fin 10 → ℤ) : L x = F (g.val.1.val (F.symm x)) :=
    LinearEquiv.autCongr_apply_apply ..
  have gIso := LinearMap.BilinForm.mem_isometryGroup_iff.mp g.val.1.property
  have iso (x y : Fin 10 → ℤ) :
      data.contracted.gram.toBilin' (L x) (L y) = data.contracted.gram.toBilin' x y := by
    rw [applyL, applyL, ← pairing, gIso, pairing,
      F.apply_symm_apply, F.apply_symm_apply]
  have moved (j : Fin data.shape.n) :
      L (data.boundary j) = data.boundary (mark.vertices (finCongr rfl j)) := by
    rw [← boundaries, ← boundaries]
    rw [applyL, F.symm_apply_apply, boundaryAction]
    congr 2
    change _ = (((markingOfShift size g.val.2 shift).vertices j).val : ZMod (remaining c).length)
    rw [markingOfShift_vertices, ZMod.natCast_zmod_val]
  let input := ValidInput.ofLinearEquiv data data rfl mark L iso moved
  have markEq : HEq input.marking mark := ValidInput.ofLinearEquiv_marking
  have source : input.source = data := ValidInput.ofLinearEquiv_source
  obtain ⟨direction, shiftEq⟩ := BoundaryMarking.fields_eq_of_heq
    (congrArg (fun c : CoordinateData => c.shape.n) source) markEq
  refine ⟨shift, input, boundaryAction, source, ValidInput.ofLinearEquiv_target,
    ValidInput.ofLinearEquiv_pullbackEquiv, ?_, shiftEq⟩
  rw [direction]
  exact markingOfShift_sign size _ _

end QPainleveChallenge.Toric
