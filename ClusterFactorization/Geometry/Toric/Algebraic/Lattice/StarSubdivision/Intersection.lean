/-
Copyright (c) 2026 The ClusterFactorization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ClusterFactorization contributors
-/

module

public import ClusterFactorization.Geometry.Toric.Algebraic.Lattice.Intersection
public import ClusterFactorization.Geometry.Toric.Algebraic.Lattice.StarSubdivision.Basic
import Mathlib.LinearAlgebra.Basis.Prod

/-!
# The intersection form after star subdivision

Only the two old endpoints meet the new class. Their strict transforms lose
one from each of their mutual intersection entries, including self-pairings.
-/

public section

namespace ClusterFactorization.Fan

private theorem wallCoefficient_star_inserted (f : Fan) (j : Fin f.rays.size) :
    (f.starSubdivide j).wallCoefficient (f.starSubdivideInserted j) = 1 := by
  simp only [wallCoefficient, f.starSubdivide_pred_inserted j, f.starSubdivide_succ_inserted j,
    f.starSubdivide_get_lift]
  exact f.smoothCycle.det_succ j

private theorem wallCoefficient_star_lift (f : Fan) (j k : Fin f.rays.size) :
    (f.starSubdivide j).wallCoefficient (f.starSubdivideLift j k) =
      f.wallCoefficient k + f.starEndpointCoefficient j k := by
  have hnext := f.finRotate_ne_self j
  by_cases hk : k = j
  · subst k
    simp only [wallCoefficient, f.starSubdivide_pred_lift j j (Ne.symm hnext),
      f.starSubdivide_succ_edge j, f.starSubdivide_get_lift, f.starSubdivide_get_inserted j,
      rayDet_add_right, starEndpointCoefficient, ite_true, ite_eq_right (Ne.symm hnext), add_zero]
    have h := f.smoothCycle.det_succ ((finRotate _).symm j)
    simp only [Equiv.apply_symm_apply] at h
    rw [h, add_comm]
  by_cases hk' : k = finRotate _ j
  · subst k
    simp only [wallCoefficient, f.starSubdivide_pred_edge j, f.starSubdivide_succ_lift j _ hnext,
      f.starSubdivide_get_lift, f.starSubdivide_get_inserted j, rayDet_add_left,
      starEndpointCoefficient, ite_eq_right hnext, ite_true, zero_add, Equiv.symm_apply_apply,
      f.smoothCycle.det_succ]
  simp only [wallCoefficient, f.starSubdivide_pred_lift j k hk', f.starSubdivide_succ_lift j k hk,
    f.starSubdivide_get_lift, starEndpointCoefficient, ite_eq_right hk, ite_eq_right hk', add_zero]

private theorem fullGram_star_inserted_inserted (f : Fan) (j : Fin f.rays.size) (r : ℕ) :
    (f.starSubdivide j).fullGram r (.inl (f.starSubdivideInserted j))
      (.inl (f.starSubdivideInserted j)) = -1 := by
  simp only [fullGram, f.starSubdivide_pred_inserted j, f.starSubdivide_succ_inserted j,
    wallCoefficient_star_inserted, ite_eq_right (Ne.symm (f.starSubdivideLift_ne_inserted j _)),
    ite_true, add_zero, zero_sub]

private theorem fullGram_star_inserted_lift (f : Fan) (j k : Fin f.rays.size) (r : ℕ) :
    (f.starSubdivide j).fullGram r (.inl (f.starSubdivideInserted j))
      (.inl (f.starSubdivideLift j k)) = f.starEndpointCoefficient j k := by
  simp only [fullGram, f.starSubdivide_pred_inserted j, f.starSubdivide_succ_inserted j,
    (f.starSubdivideLift_injective j).eq_iff, ite_eq_right (f.starSubdivideLift_ne_inserted j k),
    sub_zero, starEndpointCoefficient]

private theorem fullGram_star_lift_lift (f : Fan) (j k l : Fin f.rays.size) (r : ℕ) :
    (f.starSubdivide j).fullGram r (.inl (f.starSubdivideLift j k))
      (.inl (f.starSubdivideLift j l)) =
      f.fullGram r (.inl k) (.inl l) - f.starEndpointCoefficient j k * f.starEndpointCoefficient j l := by
  have hnext := f.finRotate_ne_self j
  simp only [fullGram, (f.starSubdivideLift_injective j).eq_iff, wallCoefficient_star_lift]
  by_cases hk : k = j
  · subst k
    simp only [f.starSubdivide_pred_lift j j (Ne.symm hnext), f.starSubdivide_succ_edge j,
      (f.starSubdivideLift_injective j).eq_iff, ite_eq_right (f.starSubdivideLift_ne_inserted j l),
      starEndpointCoefficient, ite_true, ite_eq_right (Ne.symm hnext), add_zero, one_mul]
    by_cases hl : l = j
    · subst l
      simp only [ite_true, ite_eq_right (Ne.symm hnext), add_zero]
      ring
    · simp only [ite_eq_right hl, sub_zero, zero_add]
      ring
  by_cases hk' : k = finRotate _ j
  · subst k
    simp only [f.starSubdivide_pred_edge j, f.starSubdivide_succ_lift j _ hnext,
      (f.starSubdivideLift_injective j).eq_iff, ite_eq_right (f.starSubdivideLift_ne_inserted j l),
      starEndpointCoefficient, ite_eq_right hnext, ite_true, zero_add, one_mul, Equiv.symm_apply_apply]
    by_cases hl : l = finRotate _ j
    · subst l
      simp only [ite_true, ite_eq_right hnext, zero_add]
      ring
    · simp only [ite_eq_right hl, sub_zero, add_zero]
      ring
  simp only [f.starSubdivide_pred_lift j k hk', f.starSubdivide_succ_lift j k hk,
    (f.starSubdivideLift_injective j).eq_iff, starEndpointCoefficient,
    ite_eq_right hk, ite_eq_right hk', add_zero, zero_mul, sub_zero]

private theorem fullGram_star_lift_inserted (f : Fan) (j k : Fin f.rays.size) (r : ℕ) :
    (f.starSubdivide j).fullGram r (.inl (f.starSubdivideLift j k))
      (.inl (f.starSubdivideInserted j)) = f.starEndpointCoefficient j k :=
  ((f.starSubdivide j).fullGram_isSymm r).apply _ _ |>.trans (f.fullGram_star_inserted_lift j k r)

private theorem starGeneratorEquiv_pairing (f : Fan) (j : Fin f.rays.size) (r : ℕ)
    (x y : f.Generators r × ℤ) :
    ((f.starSubdivide j).fullGram r).toBilin' (f.starGeneratorEquiv j r x)
      (f.starGeneratorEquiv j r y) = (f.fullGram r).toBilin' x.1 y.1 - x.2 * y.2 := by
  let e := (f.starGeneratorEquiv j r).toLinearMap
  let fst := LinearMap.fst ℤ (f.Generators r) ℤ
  let snd := LinearMap.snd ℤ (f.Generators r) ℤ
  let b := (Pi.basisFun ℤ (Fin f.rays.size ⊕ Fin r)).prod (Module.Basis.singleton Unit ℤ)
  have hinl (i : Fin f.rays.size ⊕ Fin r) : b (.inl i) = (Pi.single i 1, 0) := by
    apply Prod.ext
    · simp only [b, Module.Basis.prod_apply_inl_fst, Pi.basisFun_apply]
    · simp only [b, Module.Basis.prod_apply_inl_snd]
  have hinr (i : Unit) : b (.inr i) = (0, 1) := by
    apply Prod.ext
    · exact Module.Basis.prod_apply_inr_fst _ _ _
    · rw [show (b (.inr i)).2 = Module.Basis.singleton Unit ℤ i from
        Module.Basis.prod_apply_inr_snd _ _ _]
      exact Module.Basis.singleton_apply _ _ _
  let multiplication : LinearMap.BilinForm ℤ ℤ := LinearMap.mul ℤ ℤ
  have hleft (g : Fan) (i : Fin g.rays.size) (l : Fin r) :
      g.fullGram r (.inl i) (.inr l) = 0 := by rfl
  have hright (g : Fan) (i : Fin g.rays.size) (l : Fin r) :
      g.fullGram r (.inr l) (.inl i) = 0 := by rfl
  have hform : (((f.starSubdivide j).fullGram r).toBilin').comp e e =
      ((f.fullGram r).toBilin').comp fst fst - multiplication.comp snd snd := by
    apply LinearMap.BilinForm.ext_basis b
    intro a c
    simp only [LinearMap.BilinForm.comp_apply, LinearMap.sub_apply]
    change ((f.starSubdivide j).fullGram r).toBilin'
        (f.starGeneratorEquiv j r (b a)) (f.starGeneratorEquiv j r (b c)) =
      (f.fullGram r).toBilin' (b a).1 (b c).1 - (b a).2 * (b c).2
    rcases a with (k | k) | k <;> rcases c with (l | l) | l
    all_goals
      simp only [hinl, hinr, starGeneratorEquiv_single_ray, starGeneratorEquiv_single_label,
        starGeneratorEquiv_exceptional, map_add, map_smul, LinearMap.add_apply,
        LinearMap.smul_apply, Matrix.toBilin'_single, fullGram_star_lift_lift,
        fullGram_star_inserted_lift, fullGram_star_lift_inserted, fullGram_star_inserted_inserted,
        hleft, hright, map_zero, LinearMap.zero_apply, smul_eq_mul, mul_zero, sub_zero,
        mul_one, zero_sub]
    all_goals first | rfl | ring
  exact congrArg (fun form : LinearMap.BilinForm ℤ (f.Generators r × ℤ) => form x y) hform

/-- In the computed coordinates the refined pairing is the old pairing orthogonally
summed with a rank-one generator of square `-1`. -/
theorem starCoordinatesEquiv_pairing (f : Fan) (j : Fin f.rays.size) (r : ℕ)
    (x y : f.Coordinates r × ℤ) :
    ((f.starSubdivide j).gram r).toBilin' (f.starCoordinatesEquiv j r x)
      (f.starCoordinatesEquiv j r y) = (f.gram r).toBilin' x.1 y.1 - x.2 * y.2 := by
  let u : f.Generators r × ℤ := (f.expand r x.1, x.2)
  let v : f.Generators r × ℤ := (f.expand r y.1, y.2)
  have h := f.starGeneratorEquiv_pairing j r u v
  rw [(f.starSubdivide j).fullGram_toBilin'_reduce, f.fullGram_toBilin'_reduce,
    ← f.starCoordinatesEquiv_reduce j r u, ← f.starCoordinatesEquiv_reduce j r v] at h
  simpa only [u, v, f.reduce_expand] using h

/-- Pullback is an isometry for the auxiliary intersection forms. -/
theorem starPullback_pairing (f : Fan) (j : Fin f.rays.size) (r : ℕ)
    (x y : f.Coordinates r) :
    ((f.starSubdivide j).gram r).toBilin' (f.starPullback j r x) (f.starPullback j r y) =
      (f.gram r).toBilin' x y := by
  simp only [starPullback_apply, starCoordinatesEquiv_pairing, mul_zero, sub_zero]

/-- The exceptional summand is the class of the inserted boundary ray. -/
theorem starCoordinatesEquiv_exceptional (f : Fan) (j : Fin f.rays.size) (r : ℕ) :
    f.starCoordinatesEquiv j r (0, 1) =
      (f.starSubdivide j).toricBoundary r (f.starSubdivideInserted j) := by
  simpa only [map_zero, starGeneratorEquiv_exceptional, toricBoundary_eq_reduce] using
    f.starCoordinatesEquiv_reduce j r (0, 1)

/-- Pulling back an old toric boundary class adds the exceptional class exactly at the endpoints. -/
theorem starPullback_toricBoundary (f : Fan) (j k : Fin f.rays.size) (r : ℕ) :
    f.starPullback j r (f.toricBoundary r k) =
      (f.starSubdivide j).toricBoundary r (f.starSubdivideLift j k) +
        ((if k = j then 1 else 0) + (if k = finRotate _ j then 1 else 0) : ℤ) •
          (f.starSubdivide j).toricBoundary r (f.starSubdivideInserted j) := by
  simpa only [starEndpointCoefficient, starGeneratorEquiv_single_ray, map_add, map_smul,
    f.starPullback_apply, toricBoundary_eq_reduce] using f.starCoordinatesEquiv_reduce j r (Pi.single (.inl k) 1, 0)

/-- The strict transform of a toric generator subtracts the new exceptional direction
with multiplicity equal to its incidence with the center. -/
theorem starCoordinatesEquiv_strictToricBoundary (f : Fan) (j k : Fin f.rays.size) (r : ℕ) :
    f.starCoordinatesEquiv j r (f.toricBoundary r k, -f.starEndpointCoefficient j k) =
      (f.starSubdivide j).toricBoundary r (f.starSubdivideLift j k) := by
  let c := f.starEndpointCoefficient j k
  have hpair : (f.toricBoundary r k, -c) = (f.toricBoundary r k, 0) +
      (-c) • ((0 : f.Coordinates r), (1 : ℤ)) := by
    apply Prod.ext <;> simp
  rw [hpair, map_add, map_smul, ← f.starPullback_apply, f.starPullback_toricBoundary,
    f.starCoordinatesEquiv_exceptional]
  change _ + c • _ + (-c) • _ = _
  rw [add_assoc, ← add_smul, add_neg_cancel, zero_smul, add_zero]

/-- The pullback preserves every existing labeled exceptional class. -/
theorem starPullback_label (f : Fan) (j : Fin f.rays.size) {r : ℕ} (k : Fin r) :
    f.starPullback j r (f.reduce r (Pi.single (.inr k) 1)) =
      (f.starSubdivide j).reduce r (Pi.single (.inr k) 1) := by
  simpa only [f.starPullback_apply, starGeneratorEquiv_single_label] using
    f.starCoordinatesEquiv_reduce j r (Pi.single (.inr k) 1, 0)

/-- Star subdivision transports free ray coefficients and leaves the label coefficients in place. -/
theorem starCoordinatesEquiv_coefficients (f : Fan) (j : Fin f.rays.size) (r : ℕ)
    (a : Fin f.rays.size → ℤ) (v : ℤ) (e : Fin r → ℤ) :
    f.starCoordinatesEquiv j r (f.reduce r (Sum.elim a e), -v) =
      (f.starSubdivide j).reduce r (Sum.elim (f.starCoefficients j a v) e) := by
  have hstar :
      f.starGeneratorEquiv j r (Sum.elim a e, -v) = Sum.elim (starCoefficients f j a v) e := by
    funext k
    cases k with
    | inl l =>
      rcases f.starSubdivide_eq_inserted_or_lift j l with rfl | ⟨l, rfl⟩
      · rw [f.starGeneratorEquiv_inserted]
        exact (starCoefficients_inserted f j a v).symm
      · rw [f.starGeneratorEquiv_lift]
        exact (starCoefficients_lift f j l a v).symm
    | inr i => exact f.starGeneratorEquiv_label j i (Sum.elim a e, -v)
  have hc := f.starCoordinatesEquiv_reduce j r (Sum.elim a e, -v)
  rw [hstar] at hc
  exact hc

end ClusterFactorization.Fan
