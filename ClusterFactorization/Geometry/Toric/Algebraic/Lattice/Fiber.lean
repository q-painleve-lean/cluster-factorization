/-
Copyright (c) 2026 The ClusterFactorization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ClusterFactorization contributors
-/

module

public import ClusterFactorization.Geometry.Toric.Algebraic.Fan.StarSubdivision.Shear
public import ClusterFactorization.Geometry.Toric.Algebraic.Lattice.Frame
public import ClusterFactorization.Geometry.Toric.Algebraic.Lattice.StarSubdivision.Incidence

import Mathlib.Tactic.Ring

/-! # Fiber classes and total transforms -/

public section

namespace ClusterFactorization.Fan

private def fiberCoefficients (f : Fan) (r : ℕ) (v : ℤ × ℤ) (positive : Bool) :
    f.Generators r :=
  Sum.elim (fun i => if positive then (rayDet f.rays[i] v)⁺ else (rayDet f.rays[i] v)⁻)
    (fun _ => 0)

/-- Fiber class associated to the direction of a ray. -/
def fiber (f : Fan) (r : ℕ) (v : ℤ × ℤ) : f.Coordinates r :=
  f.reduce r (fiberCoefficients f r v true)

private theorem fiberCoefficients_sub (f : Fan) (r : ℕ) (v : ℤ × ℤ) :
    fiberCoefficients f r v true - fiberCoefficients f r v false =
      f.characterRelations r (v.2, -v.1) := by
  funext i
  cases i with
  | inl j =>
    change (rayDet f.rays[j] v)⁺ - (rayDet f.rays[j] v)⁻ =
      v.2 * f.rays[j].1 + (-v.1) * f.rays[j].2
    rw [posPart_sub_negPart]
    simp only [rayDet, Matrix.det_fin_two_of]
    ring
  | inr i =>
    change (0 : ℤ) - 0 = 0
    simp

private theorem fiber_eq_negative (f : Fan) (r : ℕ) (v : ℤ × ℤ) :
    f.fiber r v = f.reduce r (fiberCoefficients f r v false) := by
  apply sub_eq_zero.mp
  change f.reduce r (fiberCoefficients f r v true) - f.reduce r (fiberCoefficients f r v false) = 0
  rw [← map_sub, f.fiberCoefficients_sub, f.reduce_character]

/-- Reversing the shear axis gives the same fiber class. -/
theorem fiber_neg (f : Fan) (r : ℕ) (v : ℤ × ℤ) : f.fiber r (-v) = f.fiber r v := by
  conv_rhs => rw [f.fiber_eq_negative r v]
  change f.reduce r (fiberCoefficients f r (-v) true) = f.reduce r (fiberCoefficients f r v false)
  congr 1
  funext i
  cases i with
  | inl j =>
    change (rayDet f.rays[j] (-v))⁺ = (rayDet f.rays[j] v)⁻
    have h : rayDet f.rays[j] (-v) = -rayDet f.rays[j] v := by
      simp [rayDet, Matrix.det_fin_two_of, sub_eq_add_neg, add_comm]
    rw [h, posPart_neg]
  | inr j => rfl

/-- The positive half-plane expression for the fiber class on the toric generators. -/
theorem fiber_eq_sum (f : Fan) (r : ℕ) (v : ℤ × ℤ) : f.fiber r v =
    ∑ j : Fin f.rays.size, (rayDet f.rays[j] v)⁺ • f.toricBoundary r j := by
  simp only [toricBoundary_eq_reduce, ← map_smul, ← map_sum]
  unfold fiber
  congr 1
  funext i
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  cases i with
  | inl i =>
    simp [fiberCoefficients, Pi.single_apply, Sum.inl.injEq, mul_ite]
  | inr i =>
    simp [fiberCoefficients]

/-- The intersection of a toric boundary ray with the fiber is the second difference
of the positive-part coefficients along the cycle. -/
theorem toricBoundary_pairing_fiber (f : Fan) (r : ℕ) (v : ℤ × ℤ) (i : Fin f.rays.size) :
    let coef (j : Fin f.rays.size) := (rayDet f.rays[j] v)⁺
    (f.gram r).toBilin' (f.toricBoundary r i) (f.fiber r v) =
      coef ((finRotate _).symm i) + coef (finRotate _ i) - f.wallCoefficient i * coef i := by
  have pair (j : Fin f.rays.size) :
      (f.gram r).toBilin' (f.toricBoundary r i) (f.toricBoundary r j) = f.fullGram r (.inl i) (.inl j) := by
    rw [f.toricBoundary_eq_reduce, f.toricBoundary_eq_reduce, ← f.fullGram_toBilin'_reduce,
      Matrix.toBilin'_single]
  rw [f.fiber_eq_sum, map_sum]
  simp only [map_smul, pair, Fan.fullGram, smul_eq_mul, mul_sub, mul_add, mul_ite, mul_one, mul_zero,
    Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  ring

/-- Interior exceptional generators are orthogonal to the toric fiber. -/
theorem exceptional_pairing_fiber (f : Fan) (r : ℕ) (v : ℤ × ℤ) (i : Fin r) :
    (f.gram r).toBilin' (Pi.single (.inr i) 1) (f.fiber r v) = 0 := by
  have pair (j : Fin f.rays.size) :
      (f.gram r).toBilin' (Pi.single (.inr i) 1) (f.toricBoundary r j) = 0 := by
    rw [← f.reduce_exceptional_unit r i, f.toricBoundary_eq_reduce, ← f.fullGram_toBilin'_reduce,
      Matrix.toBilin'_single]
    rfl
  rw [f.fiber_eq_sum, map_sum]
  simp only [map_smul, pair, smul_zero, Finset.sum_const_zero]

/-- The positive-part fiber expression pairs nonnegatively with each toric ray class. -/
theorem toricBoundary_pairing_fiber_nonneg (f : Fan) (r : ℕ) (v : ℤ × ℤ) (i : Fin f.rays.size) :
    0 ≤ (f.gram r).toBilin' (f.toricBoundary r i) (f.fiber r v) := by
  rw [f.toricBoundary_pairing_fiber]
  let a := rayDet f.rays[(finRotate _).symm i] v
  let b := rayDet f.rays[finRotate _ i] v
  let c := rayDet f.rays[i] v
  change 0 ≤ a⁺ + b⁺ - f.wallCoefficient i * c⁺
  have relation : a + b = f.wallCoefficient i * c := by
    have h := congrArg (fun u => rayDet u v) (f.wall i)
    rwa [rayDet_add_left, rayDet_smul_left] at h
  by_cases nonpos : c ≤ 0
  · rw [posPart_eq_zero.mpr nonpos, mul_zero, sub_zero]
    exact add_nonneg (posPart_nonneg _) (posPart_nonneg _)
  · rw [posPart_eq_self.mpr (le_of_lt (lt_of_not_ge nonpos)), ← relation, sub_nonneg]
    exact add_le_add (le_posPart _) (le_posPart _)

/-- The ray on the fiber axis has intersection one with that fiber. -/
theorem toricBoundary_pairing_fiber_axis (f : Fan) (r : ℕ) (i : Fin f.rays.size) :
    (f.gram r).toBilin' (f.toricBoundary r i) (f.fiber r f.rays[i]) = 1 := by
  have prev : rayDet f.rays[(finRotate _).symm i] f.rays[i] = 1 := by
    simpa only [Equiv.apply_symm_apply] using f.smoothCycle.det_succ ((finRotate f.rays.size).symm i)
  have next : rayDet f.rays[finRotate _ i] f.rays[i] = -1 :=
    (rayDet_flip _ _).trans (congrArg Neg.neg (f.smoothCycle.det_succ i))
  simp only [f.toricBoundary_pairing_fiber, prev, next, rayDet_self]
  simp

/-- The fiber of a marked ray is transported by the oriented frame change. -/
theorem FrameChange.coordinates_fiber {f g : Fan} (frame : FrameChange f g) (r : ℕ)
    (i : Fin f.rays.size) :
    frame.coordinates r (f.fiber r f.rays[i]) = g.fiber r g.rays[frame.rays i] := by
  let term (j : Fin g.rays.size) := (rayDet g.rays[j] g.rays[frame.rays i])⁺ • g.toricBoundary r j
  rw [f.fiber_eq_sum, g.fiber_eq_sum, map_sum]
  change _ = ∑ j, term j
  rw [← Equiv.sum_comp frame.rays term]
  simp only [term, map_smul, frame.det_eq, frame.coordinates_toricBoundary]

/-- Total transform preserves the fiber class when the star is transported by the shear. -/
theorem starPullback_fiber (f g : Fan) (v : ℤ × ℤ)
    (h : g.rays = f.rays.map (shearRay v)) (r : ℕ) (j : Fin f.rays.size) :
    f.starPullback j r (f.fiber r v) = (f.starSubdivide j).fiber r v := by
  let a := fiberCoefficients f r v true
  have hcoeff : f.starGeneratorEquiv j r (a, 0) =
      fiberCoefficients (f.starSubdivide j) r v true := by
    funext i
    cases i with
    | inl q =>
      rcases f.starSubdivide_eq_inserted_or_lift j q with hq | ⟨l, hq⟩
      · subst q
        rw [f.starGeneratorEquiv_inserted]
        change (rayDet f.rays[j] v)⁺ + (rayDet f.rays[finRotate _ j] v)⁺ + 0 =
          (rayDet (f.starSubdivide j).rays[f.starSubdivideInserted j] v)⁺
        rw [add_zero, f.starSubdivide_get_inserted,
          shear_fiber_coefficient_add v _ _ (f.shear_adjacent_det g v h j)]
      · subst q
        rw [f.starGeneratorEquiv_lift]
        change (rayDet f.rays[l] v)⁺ =
          (rayDet (f.starSubdivide j).rays[f.starSubdivideLift j l] v)⁺
        rw [f.starSubdivide_get_lift]
    | inr i =>
      rw [f.starGeneratorEquiv_label]
      rfl
  rw [starPullback_apply]
  have he : f.starCoordinatesEquiv j r (f.fiber r v, 0) =
      (f.starSubdivide j).reduce r (f.starGeneratorEquiv j r (a, 0)) :=
    f.starCoordinatesEquiv_reduce j r (a, 0)
  rw [he, hcoeff]
  rfl

/-- Fiber classes are compatible with the full refinement that is transported by the shear. -/
theorem StarPath.pullback_fiber {f g : Fan} (path : StarPath f g) (base : Fan) (v : ℤ × ℤ)
    (h : base.rays = f.rays.map (shearRay v)) (r : ℕ) :
    path.pullback r (f.fiber r v) = g.fiber r v := by
  induction path generalizing base with
  | nil f => rw [pullback_apply, coordinates_nil]
  | @cons f g j tail ih =>
    let j' : Fin base.rays.size := finCongr (by rw [h, Array.size_map]) j
    rw [pullback_cons, f.starPullback_fiber base v h r j]
    exact ih (base.starSubdivide j') (f.starSubdivide_shear_rays base v h j)

end ClusterFactorization.Fan
