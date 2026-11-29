/-
Copyright (c) 2026 The ClusterFactorization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ClusterFactorization contributors
-/

module

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Decorated fans in integer coordinates

The winding check counts crossings of the nonnegative horizontal axis, read in
the direction of positive adjacent determinant. In particular, repeated turns
with all adjacent determinants equal to one are rejected.
-/

public section

namespace ClusterFactorization

/-- The matrix determinant with the two rays as columns, in the fixed orientation. -/
abbrev rayDet (u v : ℤ × ℤ) : ℤ := (!![u.1, v.1; u.2, v.2]).det

/-- The ray determinant is additive in its first ray. -/
theorem rayDet_add_left (u v w : ℤ × ℤ) :
    rayDet (u + v) w = rayDet u w + rayDet v w := by
  simp only [rayDet, Matrix.det_fin_two_of, Prod.fst_add, Prod.snd_add]
  ring

/-- The ray determinant is additive in its second ray. -/
theorem rayDet_add_right (u v w : ℤ × ℤ) :
    rayDet u (v + w) = rayDet u v + rayDet u w := by
  simp only [rayDet, Matrix.det_fin_two_of, Prod.fst_add, Prod.snd_add]
  ring

/-- The finite local conditions and the single winding condition on a ray cycle. -/
structure IsSmoothCycle (rays : Array (ℤ × ℤ)) : Prop where
  three_le : 3 ≤ rays.size
  primitive : ∀ i : Fin rays.size, (rays[i].1).gcd (rays[i].2) = 1
  distinct : rays.toList.Nodup
  det_succ : ∀ i : Fin rays.size, rayDet rays[i] rays[finRotate rays.size i] = 1
  winding : (Finset.univ.filter fun i : Fin rays.size =>
    rays[i].2 < 0 ∧ 0 ≤ rays[finRotate rays.size i].2).card = 1

/-- A validated integer presentation of the ray cycle. -/
structure Fan where
  /-- The rays in their supplied cyclic order. -/
  rays : Array (ℤ × ℤ)
  smoothCycle : IsSmoothCycle rays

namespace Fan

/-- The regularity determinant prevents a ray from succeeding itself. -/
theorem finRotate_ne_self (f : Fan) (j : Fin f.rays.size) : finRotate _ j ≠ j := by
  intro hj
  have h := f.smoothCycle.det_succ j
  simp only [hj, rayDet, Matrix.det_fin_two_of] at h
  ring_nf at h
  norm_num at h

/-- The first failed condition when validating a ray cycle. -/
inductive InputError
  | tooFewRays
  | nonprimitiveRay
  | repeatedRay
  | badAdjacentDeterminant
  | badWinding
  deriving DecidableEq, Repr

/-- Check a ray cycle by exact integer operations. -/
def validate (rays : Array (ℤ × ℤ)) : Except InputError Fan :=
  if hsize : 3 ≤ rays.size then
    if hprim : ∀ i : Fin rays.size, (rays[i].1).gcd (rays[i].2) = 1 then
      if hdistinct : rays.toList.Nodup then
        if hdet : ∀ i : Fin rays.size, rayDet rays[i] rays[finRotate rays.size i] = 1 then
          if hw : (Finset.univ.filter fun i : Fin rays.size =>
              rays[i].2 < 0 ∧ 0 ≤ rays[finRotate rays.size i].2).card = 1 then
            .ok ⟨rays, ⟨hsize, hprim, hdistinct, hdet, hw⟩⟩
          else .error .badWinding
        else .error .badAdjacentDeterminant
      else .error .repeatedRay
    else .error .nonprimitiveRay
  else .error .tooFewRays

theorem validate_complete {rays : Array (ℤ × ℤ)} (h : IsSmoothCycle rays) :
    validate rays = .ok ⟨rays, h⟩ := by
  simp only [validate, dite_eq_left h.three_le, dite_eq_left h.primitive, dite_eq_left h.distinct,
    dite_eq_left h.det_succ, dite_eq_left h.winding]

theorem validate_rays {rays : Array (ℤ × ℤ)} {f : Fan} (h : validate rays = .ok f) :
    f.rays = rays := by
  unfold validate at h
  repeat' (split at h <;> try contradiction)
  cases h
  rfl

/-- The first ray in the fixed input order. -/
@[expose] def first (f : Fan) : Fin f.rays.size := ⟨0, by have := f.smoothCycle.three_le; omega⟩

/-- The second ray in the fixed input order. -/
@[expose] def second (f : Fan) : Fin f.rays.size := ⟨1, by have := f.smoothCycle.three_le; omega⟩

theorem det_first_second (f : Fan) : rayDet f.rays[f.first] f.rays[f.second] = 1 := by
  have heq : finRotate f.rays.size f.first = f.second := by
    have h := f.smoothCycle.three_le
    apply Fin.val_injective
    rw [finRotate_apply]
    change (0 + 1 % f.rays.size) % f.rays.size = 1
    simp [Nat.mod_eq_of_lt (show 1 < f.rays.size by omega)]
  simpa only [heq] using f.smoothCycle.det_succ f.first

end Fan

end ClusterFactorization
