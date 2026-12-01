/-
Copyright (c) 2026 The ClusterFactorization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ClusterFactorization contributors
-/

module

public import ClusterFactorization.LinearAlgebra.IntegralLattice.Plane.Determinant
public import ClusterFactorization.Logic.Equiv.Fin.Rotate

/-!
# Decorated fans in integer coordinates

The winding check counts crossings of the nonnegative horizontal axis, read in
the direction of positive adjacent determinant. In particular, repeated turns
with all adjacent determinants equal to one are rejected.
-/

public section

namespace ClusterFactorization

/-- Reflect the lattice of rays across the first coordinate axis. -/
@[expose] def Fan.reflectRay (v : ℤ × ℤ) : ℤ × ℤ := (v.1, -v.2)

/-- Reflecting both columns negates the ray determinant. -/
theorem rayDet_reflectRay (u v : ℤ × ℤ) : rayDet (Fan.reflectRay u) (Fan.reflectRay v) = -rayDet u v := by
  simp [Fan.reflectRay, rayDet, Matrix.det_fin_two_of]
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

/-- The three ordered rays of the plane fan. -/
@[expose] def planeFan : Fan :=
  ⟨#[(1, 0), (0, 1), (-1, -1)], by constructor <;> decide⟩

namespace Fan

@[ext] theorem ext {f g : Fan} (h : f.rays = g.rays) : f = g := by
  cases f
  cases g
  cases h
  rfl

/-- Distinct positions of the cyclic fan have distinct ray vectors. -/
theorem ray_index_injective (f : Fan) : Function.Injective (fun i : Fin f.rays.size => f.rays[i]) := by
  intro i j h
  apply Fin.val_injective
  apply f.smoothCycle.distinct.getElem_inj.mp
  rw [Array.getElem_toList, Array.getElem_toList]
  exact h

/-- A ray in a smooth fan determines its integer scalar uniquely. -/
theorem rayScalar_injective (f : Fan) (i : Fin f.rays.size) :
    Function.Injective (fun a : ℤ => a • f.rays[i]) := by
  intro a b h
  have h' := congrArg (fun u => rayDet u f.rays[finRotate _ i]) h
  simpa only [rayDet_smul_left, f.smoothCycle.det_succ i, mul_one] using h'

/-- Transporting a ray index along equality preserves its ray vector. -/
theorem rays_cast {p q : Fan} (h : p = q) (i : Fin p.rays.size) :
    q.rays[finCongr (congrArg (fun f : Fan => f.rays.size) h) i] = p.rays[i] := by
  cases h
  rfl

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

/-- On a smooth fan, collinear rays have equal or opposite primitive generators. -/
theorem eq_or_eq_neg_of_det_eq_zero (f : Fan) (i k : Fin f.rays.size)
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

end Fan

end ClusterFactorization
