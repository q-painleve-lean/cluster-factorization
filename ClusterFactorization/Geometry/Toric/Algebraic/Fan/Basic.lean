/-
Copyright (c) 2026 The ClusterFactorization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ClusterFactorization contributors
-/

module

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import ClusterFactorization.Logic.Equiv.Fin.Rotate

import Mathlib.Tactic.LinearCombination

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

/-- The matrix determinant with the two rays as columns, in the fixed orientation. -/
abbrev rayDet (u v : ℤ × ℤ) : ℤ := (!![u.1, v.1; u.2, v.2]).det

/-- Exchanging the two ray columns reverses the determinant. -/
theorem rayDet_flip (a b : ℤ × ℤ) : rayDet a b = -rayDet b a := by
  simp only [rayDet, Matrix.det_fin_two_of]
  ring

/-- Reflecting both columns negates the ray determinant. -/
theorem rayDet_reflectRay (u v : ℤ × ℤ) : rayDet (Fan.reflectRay u) (Fan.reflectRay v) = -rayDet u v := by
  simp [Fan.reflectRay, rayDet, Matrix.det_fin_two_of]
  ring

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

theorem rayDet_smul_left (a : ℤ) (u v : ℤ × ℤ) : rayDet (a • u) v = a * rayDet u v := by
  simp only [rayDet, Matrix.det_fin_two_of, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

theorem rayDet_smul_right (a : ℤ) (u v : ℤ × ℤ) : rayDet u (a • v) = a * rayDet u v := by
  have h := rayDet_smul_left a v u
  rw [rayDet_flip (a • v) u, rayDet_flip v u, mul_neg] at h
  exact neg_injective h

theorem rayDet_self (u : ℤ × ℤ) : rayDet u u = 0 := by
  simp [rayDet, Matrix.det_fin_two_of]

/-- Adjacent determinant-one pairs give the wall relation for their shared ray. -/
theorem rayNeighbors_eq_smul (x y z : ℤ × ℤ)
    (hxy : rayDet x y = 1) (hyz : rayDet y z = 1) :
    x + z = rayDet x z • y := by
  simp only [rayDet, Matrix.det_fin_two_of] at hxy hyz ⊢
  apply Prod.ext
  · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
    linear_combination -z.1 * hxy - x.1 * hyz
  · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
    linear_combination -z.2 * hxy - x.2 * hyz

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

/-- Read the integer coordinates of a vector in a determinant-one pair of rays. -/
theorem determinant_coordinates (u v w : ℤ × ℤ) (h : rayDet u v = 1) :
    rayDet w v • u + rayDet u w • v = w := by
  simp only [rayDet, Matrix.det_fin_two_of] at h ⊢
  apply Prod.ext
  · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
    linear_combination w.1 * h
  · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
    linear_combination w.2 * h

/-- Compute a ray determinant from the coordinates in an oriented integer basis. -/
theorem rayDet_basis_coordinates (u v x y : ℤ × ℤ) (basis : rayDet u v = 1) :
    rayDet x y = rayDet x v * rayDet u y - rayDet u x * rayDet y v := by
  calc
    _ = rayDet (rayDet x v • u + rayDet u x • v) y :=
      congrArg (fun z => rayDet z y) (determinant_coordinates _ _ _ basis).symm
    _ = _ := by
      rw [rayDet_add_left, rayDet_smul_left, rayDet_smul_left, rayDet_flip v y]
      ring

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

/-- A successor-preserving map between finite cycles is determined by its first value. -/
theorem eq_cycleIndices {n m : ℕ} (e : Fin n ≃ Fin m) (first : Fin n) (hfirst : first.val = 0)
    (succ : ∀ i, e (finRotate _ i) = finRotate _ (e i)) :
    let size : n = m := by simpa only [Fintype.card_fin] using Fintype.card_congr e
    e = Fin.cycleIndices size (e first) := by
  let size : n = m := by simpa only [Fintype.card_fin] using Fintype.card_congr e
  let r := Fin.cycleIndices size (e first)
  have hs (i : Fin n) : r (finRotate _ i) = finRotate _ (r i) :=
    Fin.cycleIndices_succ size (e first) i
  change e = r
  apply Equiv.ext
  intro i
  induction i using (measure (Fin.val : Fin n → ℕ)).wf.induction with
  | h i ih =>
    by_cases hi : i.val = 0
    · have eq : i = first := Fin.ext (hi.trans hfirst.symm)
      subst i
      exact (Fin.cycleIndices_first size (e first) first hfirst).symm
    · let pred : Fin n := ⟨i.val - 1, by omega⟩
      have prev : pred.val < i.val := by dsimp [pred]; omega
      have rotate : finRotate n pred = i := by
        have := i.neZero
        apply Fin.val_injective
        rw [finRotate_apply, Fin.val_add]
        have one : (1 : Fin n).val = 1 := by
          have hn : 1 < n := by omega
          exact Nat.mod_eq_of_lt hn
        rw [one, Nat.mod_eq_of_lt]
        · dsimp [pred]
          omega
        · dsimp [pred]
          omega
      have ep := ih pred prev
      rw [← rotate, succ, hs, ep]

end Fan

end ClusterFactorization
