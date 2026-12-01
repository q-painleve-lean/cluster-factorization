/-
Copyright (c) 2026 The ClusterFactorization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ClusterFactorization contributors
-/

module

public import ClusterFactorization.Geometry.Toric.Algebraic.Fan.Complete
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
  rw [f.fiber_eq_sum, map_sum]
  simp only [map_smul, f.toricBoundary_pairing_toricBoundary, Fan.fullGram, smul_eq_mul, mul_sub, mul_add, mul_ite, mul_one, mul_zero,
    Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  ring

/-- Interior exceptional generators are orthogonal to the toric fiber. -/
theorem exceptional_pairing_fiber (f : Fan) (r : ℕ) (v : ℤ × ℤ) (i : Fin r) :
    (f.gram r).toBilin' (Pi.single (.inr i) 1) (f.fiber r v) = 0 := by
  have pair (j : Fin f.rays.size) :
      (f.gram r).toBilin' (Pi.single (.inr i) 1) (f.toricBoundary r j) = 0 :=
    ((f.gram_toBilin'_isSymm r).eq _ _).trans (f.toricBoundary_pairing_exceptional r j i)
  rw [f.fiber_eq_sum, map_sum]
  simp only [map_smul, pair, smul_zero, Finset.sum_const_zero]

/-- The fiber is orthogonal to the interior exceptional generators. -/
theorem fiber_pairing_exceptional (f : Fan) (r : ℕ) (v : ℤ × ℤ) (i : Fin r) :
    (f.gram r).toBilin' (f.fiber r v) (Pi.single (.inr i) 1) = 0 :=
  ((f.gram_toBilin'_isSymm r).eq _ _).trans (f.exceptional_pairing_fiber r v i)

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

/-- The two rays of an adjacent cone cannot lie strictly on opposite sides
of an axis when both rays of that axis are already in the fan. -/
theorem rayDet_adjacent_same_halfPlane (f : Fan) (v : ℤ × ℤ)
    (pos neg : Fin f.rays.size) (hp : f.rays[pos] = v) (hn : f.rays[neg] = -v)
    (i : Fin f.rays.size) :
    let a := rayDet f.rays[i] v
    let b := rayDet f.rays[finRotate _ i] v
    (0 ≤ a ∧ 0 ≤ b) ∨ (a ≤ 0 ∧ b ≤ 0) := by
  dsimp only
  have one : ¬ (0 < rayDet f.rays[i] v ∧ rayDet f.rays[finRotate _ i] v < 0) := by
    rintro ⟨left, right⟩
    exact f.no_ray_strictly_between i pos (hp.symm ▸ left) (by
      rw [hp, rayDet_flip v]
      omega)
  have other : ¬ (rayDet f.rays[i] v < 0 ∧ 0 < rayDet f.rays[finRotate _ i] v) := by
    rintro ⟨left, right⟩
    apply f.no_ray_strictly_between i neg
    · rw [hn, ← neg_one_zsmul v, rayDet_smul_right, neg_one_mul]
      exact neg_pos.mpr left
    · rw [hn, ← neg_one_zsmul v, rayDet_smul_left, neg_one_mul, rayDet_flip v, neg_neg]
      exact right
  omega

private theorem eq_or_eq_neg_of_det_eq_zero (f : Fan) (i j : Fin f.rays.size)
    (zero : rayDet f.rays[i] f.rays[j] = 0) :
    f.rays[i] = f.rays[j] ∨ f.rays[i] = -f.rays[j] := by
  let u := f.rays[i]
  let v := f.rays[j]
  let a := f.rays[(finRotate _).symm j]
  let e := rayDet a u
  have det : rayDet a v = 1 := by
    simpa only [a, v, Equiv.apply_symm_apply] using f.smoothCycle.det_succ ((finRotate f.rays.size).symm j)
  have eq : u = e • v := by
    have coordinates := determinant_coordinates a v u det
    change rayDet u v = 0 at zero
    rw [zero, zero_smul, zero_add] at coordinates
    exact coordinates.symm
  have unit : IsUnit e := by
    apply IsUnit.of_mul_eq_one (rayDet v f.rays[finRotate _ i])
    have adjacent := f.smoothCycle.det_succ i
    change rayDet u f.rays[finRotate _ i] = 1 at adjacent
    rwa [eq, rayDet_smul_left] at adjacent
  rcases Int.isUnit_iff.mp unit with one | neg
  · exact Or.inl (eq.trans (by rw [one, one_smul]))
  · exact Or.inr (eq.trans (by rw [neg, neg_one_zsmul]))

/-- With both axis rays present, the fiber meets each of them once and every
other toric generator zero times. -/
theorem toricBoundary_pairing_fiber_eq (f : Fan) (r : ℕ) (v : ℤ × ℤ)
    (pos neg : Fin f.rays.size) (hp : f.rays[pos] = v) (hn : f.rays[neg] = -v)
    (i : Fin f.rays.size) :
    (f.gram r).toBilin' (f.toricBoundary r i) (f.fiber r v) =
      (if i = pos then 1 else 0) + (if i = neg then 1 else 0) := by
  have vne : v ≠ 0 := by
    intro eq
    have h := f.smoothCycle.det_succ pos
    rw [hp, eq] at h
    simp [rayDet, Matrix.det_fin_two_of] at h
  have distinct : pos ≠ neg := by
    intro same
    have eq := hp.symm.trans ((congrArg (fun u : Fin f.rays.size => f.rays[u.val]'u.isLt) same).trans hn)
    apply vne
    apply Prod.ext
    · have h := congrArg Prod.fst eq
      change v.1 = -v.1 at h
      change v.1 = 0
      omega
    · have h := congrArg Prod.snd eq
      change v.2 = -v.2 at h
      change v.2 = 0
      omega
  by_cases left_axis : i = pos
  · subst i
    rw [ite_eq_left rfl, ite_eq_right distinct, add_zero, ← hp, f.toricBoundary_pairing_fiber_axis]
  by_cases right_axis : i = neg
  · subst i
    rw [ite_eq_left rfl, ite_eq_right left_axis, zero_add, ← f.fiber_neg r v, ← hn,
      f.toricBoundary_pairing_fiber_axis]
  rw [ite_eq_right left_axis, ite_eq_right right_axis, add_zero, f.toricBoundary_pairing_fiber]
  let a := rayDet f.rays[(finRotate _).symm i] v
  let b := rayDet f.rays[finRotate _ i] v
  let c := rayDet f.rays[i] v
  change a⁺ + b⁺ - f.wallCoefficient i * c⁺ = 0
  have c_ne : c ≠ 0 := by
    intro zero
    change rayDet f.rays[i] v = 0 at zero
    rw [← hp] at zero
    rcases eq_or_eq_neg_of_det_eq_zero f i pos zero with same | same
    · exact left_axis (f.ray_index_injective same)
    · rw [hp, ← hn] at same
      exact right_axis (f.ray_index_injective same)
  have prev := f.rayDet_adjacent_same_halfPlane v pos neg hp hn ((finRotate f.rays.size).symm i)
  simp only [Equiv.apply_symm_apply] at prev
  have next := f.rayDet_adjacent_same_halfPlane v pos neg hp hn i
  change (0 ≤ a ∧ 0 ≤ c) ∨ (a ≤ 0 ∧ c ≤ 0) at prev
  change (0 ≤ c ∧ 0 ≤ b) ∨ (c ≤ 0 ∧ b ≤ 0) at next
  have relation : a + b = f.wallCoefficient i * c := by
    have equality := congrArg (fun u => rayDet u v) (f.wall i)
    rwa [rayDet_add_left, rayDet_smul_left] at equality
  rcases lt_or_gt_of_ne c_ne with negative | positive
  · rw [posPart_eq_zero.mpr (show a ≤ 0 by omega), posPart_eq_zero.mpr (show b ≤ 0 by omega),
      posPart_eq_zero.mpr negative.le, mul_zero, add_zero, sub_zero]
  · rw [posPart_eq_self.mpr (show 0 ≤ a by omega), posPart_eq_self.mpr (show 0 ≤ b by omega),
      posPart_eq_self.mpr positive.le, relation, sub_self]

/-- The fiber has square zero when the fan contains both rays along its axis. -/
theorem fiber_square_eq_zero_of_opposite_rays (f : Fan) (r : ℕ) (v : ℤ × ℤ)
    (pos neg : Fin f.rays.size) (hp : f.rays[pos] = v) (hn : f.rays[neg] = -v) :
    (f.gram r).toBilin' (f.fiber r v) (f.fiber r v) = 0 := by
  conv_lhs => arg 1; rw [f.fiber_eq_sum r v]
  simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply,
    f.toricBoundary_pairing_fiber_eq r v pos neg hp hn]
  apply Finset.sum_eq_zero
  intro i _
  by_cases left : i = pos
  · rw [left, hp, rayDet_self, posPart_zero, zero_smul]
  by_cases right : i = neg
  · rw [right, hn, ← neg_one_zsmul v, rayDet_smul_left, rayDet_self, mul_zero, posPart_zero, zero_smul]
  · rw [ite_eq_right left, ite_eq_right right, zero_add, smul_zero]

/-- The fiber of a marked ray is transported by the oriented frame change. -/
theorem FrameChange.coordinates_fiber {f g : Fan} (frame : FrameChange f g) (r : ℕ)
    (i : Fin f.rays.size) :
    frame.coordinates r (f.fiber r f.rays[i]) = g.fiber r g.rays[frame.rays i] := by
  let term (j : Fin g.rays.size) := (rayDet g.rays[j] g.rays[frame.rays i])⁺ • g.toricBoundary r j
  rw [f.fiber_eq_sum, g.fiber_eq_sum, map_sum]
  change _ = ∑ j, term j
  rw [← Equiv.sum_comp frame.rays term]
  simp only [term, map_smul, frame.det_eq, frame.coordinates_toricBoundary]

/-- Total transform preserves the fiber class at an edge whose determinant is preserved by shear. -/
theorem starPullback_fiber_of_adjacent_det_eq (f : Fan) (v : ℤ × ℤ) (r : ℕ) (j : Fin f.rays.size)
    (det : rayDet (shearRay v f.rays[j]) (shearRay v f.rays[finRotate _ j]) =
      rayDet f.rays[j] f.rays[finRotate _ j]) :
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
          shear_fiber_coefficient_add v _ _ det]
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
    rw [pullback_cons, f.starPullback_fiber_of_adjacent_det_eq v r j (f.shear_adjacent_det base v h j)]
    exact ih (base.starSubdivide j') (f.starSubdivide_shear_rays base v h j)

end ClusterFactorization.Fan
