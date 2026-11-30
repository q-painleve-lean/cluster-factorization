/-
Copyright (c) 2026 The ClusterFactorization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ClusterFactorization contributors
-/

module

public import ClusterFactorization.Geometry.Toric.Algebraic.Fan.StarSubdivision.Shear
public import ClusterFactorization.Geometry.Toric.Algebraic.Lattice.Intersection

import Mathlib.Tactic.Ring

/-! # Wall and fiber coefficients under a fan mutation -/

public section

namespace ClusterFactorization

namespace Fan

private theorem rayScalar_injective (f : Fan) (i : Fin f.rays.size) :
    Function.Injective (fun a : ℤ => a • f.rays[i]) := by
  intro a b h
  have h' := congrArg (fun u => rayDet u f.rays[finRotate _ i]) h
  simpa only [rayDet_smul_left, f.smoothCycle.det_succ i, mul_one] using h'

private theorem axis_of_det_zero (f : Fan) (i k : Fin f.rays.size)
    (h : rayDet f.rays[i] f.rays[k] = 0) : f.rays[i] = f.rays[k] ∨ f.rays[i] = -f.rays[k] := by
  let u := f.rays[i]
  let v := f.rays[k]
  let w := f.rays[finRotate _ k]
  let a := rayDet u w
  have h' : rayDet v u = 0 := by rw [rayDet_flip v u, h, neg_zero]
  have hu : u = a • v := by
    have hs := determinant_coordinates v w u (f.smoothCycle.det_succ k)
    rw [h', zero_smul, add_zero] at hs
    exact hs.symm
  have hunit : a * rayDet v f.rays[finRotate _ i] = 1 := by
    rw [← rayDet_smul_left, ← hu]
    exact f.smoothCycle.det_succ i
  change u = v ∨ u = -v
  rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp hunit with hn | hn
  · exact Or.inl (by rw [hu, hn.1, one_smul])
  · exact Or.inr (by rw [hu, hn.1, neg_one_smul])

private theorem shear_wall_relation (f g : Fan) (v : ℤ × ℤ)
    (h : g.rays = f.rays.map (shearRay v)) (i : Fin f.rays.size) :
    let e : Fin f.rays.size ≃ Fin g.rays.size := finCongr (by rw [h, Array.size_map])
    let a := g.wallCoefficient (e i)
    let b := f.wallCoefficient i
    let u := f.rays[i]
    let prev := f.rays[(finRotate _).symm i]
    let next := f.rays[finRotate _ i]
    (a - b) • u = ((rayDet prev v)⁺ + (rayDet next v)⁺ - a * (rayDet u v)⁺) • v := by
  have hs : f.rays.size = g.rays.size := by rw [h, Array.size_map]
  let e := finCongr hs
  have hnext (j : Fin f.rays.size) : finRotate _ (e j) = e (finRotate _ j) :=
    (Fin.finCongr_rotate hs j).symm
  have hprev : (finRotate _).symm (e i) = e ((finRotate _).symm i) := by
    apply (finRotate _).injective
    rw [hnext, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  let newRay (j : Fin g.rays.size) := g.rays[j.val]'j.isLt
  have hRay (j : Fin f.rays.size) : newRay (e j) = shearRay v f.rays[j] :=
    f.shear_ray_at g v h j
  have hw : newRay ((finRotate _).symm (e i)) + newRay (finRotate _ (e i)) =
      g.wallCoefficient (e i) • newRay (e i) := g.wall (e i)
  rw [hprev, hnext, hRay, hRay, hRay] at hw
  have hx := congrArg Prod.fst hw
  have hy := congrArg Prod.snd hw
  have hx₀ := congrArg Prod.fst (f.wall i)
  have hy₀ := congrArg Prod.snd (f.wall i)
  dsimp only
  apply Prod.ext
  · simp only [shearRay, Prod.fst_add, Prod.smul_fst, smul_eq_mul] at hx hx₀ ⊢
    linear_combination hx₀ - hx
  · simp only [shearRay, Prod.snd_add, Prod.smul_snd, smul_eq_mul] at hy hy₀ ⊢
    linear_combination hy₀ - hy

/-- On the positive and negative axis rays the new wall coefficients change by
plus and minus one. The half-plane coefficients give fiber intersection one
at those rays and zero elsewhere. -/
theorem shear_wall_and_fiber (f g : Fan) (k : Fin f.rays.size)
    (h : g.rays = f.rays.map (shearRay f.rays[k])) (i : Fin f.rays.size) :
    let e : Fin f.rays.size ≃ Fin g.rays.size := finCongr (by rw [h, Array.size_map])
    let v := f.rays[k]
    let u := f.rays[i]
    let pos : ℤ := if u = v then 1 else 0
    let neg : ℤ := if u = -v then 1 else 0
    g.wallCoefficient (e i) = f.wallCoefficient i + pos - neg ∧
      (rayDet f.rays[(finRotate _).symm i] v)⁺ + (rayDet f.rays[finRotate _ i] v)⁺ -
        f.wallCoefficient i * (rayDet u v)⁺ = pos + neg := by
  let v := f.rays[k]
  let u := f.rays[i]
  let p := f.rays[(finRotate _).symm i]
  let q := f.rays[finRotate _ i]
  let e : Fin f.rays.size ≃ Fin g.rays.size := finCongr (by rw [h, Array.size_map])
  let a := g.wallCoefficient (e i)
  let b := f.wallCoefficient i
  have hw : (a - b) • u = ((rayDet p v)⁺ + (rayDet q v)⁺ - a * (rayDet u v)⁺) • v :=
    f.shear_wall_relation g v h i
  have hp : rayDet p u = 1 := by
    simpa only [Equiv.apply_symm_apply] using f.smoothCycle.det_succ ((finRotate _).symm i)
  have hq : rayDet u q = 1 := f.smoothCycle.det_succ i
  have hv : v ≠ -v := by
    intro he
    apply (show (1 : ℤ) ≠ -1 by decide)
    apply f.rayScalar_injective k
    simpa only [one_smul, neg_one_smul] using he
  have hpOne : (1 : ℤ)⁺ = 1 := by decide
  have hnOne : (-1 : ℤ)⁺ = 0 := by decide
  change a = b + (if u = v then 1 else 0) - (if u = -v then 1 else 0) ∧
    (rayDet p v)⁺ + (rayDet q v)⁺ - b * (rayDet u v)⁺ =
      (if u = v then 1 else 0) + (if u = -v then 1 else 0)
  by_cases hz : rayDet u v = 0
  · rcases f.axis_of_det_zero i k hz with ha | hb
    · change u = v at ha
      have hn : u ≠ -v := fun he => hv (ha.symm.trans he)
      have hp' : rayDet p v = 1 := by simpa only [ha] using hp
      have hq' : rayDet q v = -1 := by rw [rayDet_flip, ← ha, hq]
      rw [hp', hq', hz, posPart_zero, ha] at hw
      have he : (a - b) • v = (1 : ℤ) • v := by
        simpa only [hpOne, hnOne, add_zero, mul_zero, sub_zero] using hw
      have hdiff : a - b = 1 := f.rayScalar_injective k he
      rw [ite_eq_left ha, ite_eq_right hn, hp', hq', hz]
      exact ⟨by omega, by simp only [hpOne, hnOne, posPart_zero, mul_zero, sub_zero]⟩
    · change u = -v at hb
      have hn : u ≠ v := fun he => hv (he.symm.trans hb)
      have hneg : rayDet p (-v) = 1 := by simpa only [hb] using hp
      have hneg' : rayDet (-v) q = 1 := by simpa only [hb] using hq
      rw [← neg_one_smul ℤ v, rayDet_smul_right, neg_one_mul] at hneg
      rw [← neg_one_smul ℤ v, rayDet_smul_left, neg_one_mul] at hneg'
      have hp' : rayDet p v = -1 := by omega
      have hq' : rayDet q v = 1 := by rw [rayDet_flip]; omega
      rw [hp', hq', hz, posPart_zero, hb, smul_neg] at hw
      have he : (-(a - b)) • v = (1 : ℤ) • v := by
        simpa only [hpOne, hnOne, zero_add, mul_zero, sub_zero, neg_smul] using hw
      have hdiff : -(a - b) = 1 := f.rayScalar_injective k he
      rw [ite_eq_left hb, ite_eq_right hn, hp', hq', hz]
      exact ⟨by omega, by simp only [hpOne, hnOne, posPart_zero, mul_zero, sub_zero]⟩
  · have hdet := congrArg (fun z => rayDet z v) hw
    simp only [rayDet_smul_left, rayDet_self, mul_zero] at hdet
    have hab : a = b := sub_eq_zero.mp ((mul_eq_zero.mp hdet).resolve_right hz)
    have hcoef : (rayDet p v)⁺ + (rayDet q v)⁺ - b * (rayDet u v)⁺ = 0 := by
      have hzero : (0 : ℤ) • v = ((rayDet p v)⁺ + (rayDet q v)⁺ - b * (rayDet u v)⁺) • v := by
        simpa only [hab, sub_self, zero_smul] using hw
      exact (f.rayScalar_injective k hzero).symm
    have hn : u ≠ v := fun he => hz (he ▸ rayDet_self v)
    have hn' : u ≠ -v := by
      intro he
      apply hz
      rw [he, ← neg_one_smul ℤ v, rayDet_smul_left, rayDet_self, mul_zero]
    rw [ite_eq_right hn, ite_eq_right hn', hab, hcoef]
    simp

end Fan
end ClusterFactorization
