/-
Copyright (c) 2026 The ClusterFactorization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ClusterFactorization contributors
-/

module

public import ClusterFactorization.Fan.Basic
public import Mathlib.LinearAlgebra.Quotient.Defs

import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.Tactic.LinearCombination

/-!
# Coordinates on the auxiliary lattice

The first two rays have determinant one. The two character relations eliminate
their boundary generators, leaving the other rays followed by the interior
exceptional generators as the coordinate indices.
-/

public section

namespace ClusterFactorization

namespace Fan

/-- Indices of the toric boundary generators retained in the standard basis. -/
abbrev RemainingRay (f : Fan) := { i : Fin f.rays.size // 2 ≤ i.val }

/-- Coefficients of the toric boundary and interior exceptional generators before taking relations. -/
abbrev Generators (f : Fan) (r : ℕ) := (Fin f.rays.size ⊕ Fin r) → ℤ

/-- Coordinates after eliminating the first two toric boundary generators. -/
abbrev Coordinates (f : Fan) (r : ℕ) := (f.RemainingRay ⊕ Fin r) → ℤ

/-- Character relations, using the two standard coordinate characters of `ℤ²`. -/
@[expose] def characterRelations (f : Fan) (r : ℕ) : (ℤ × ℤ) →ₗ[ℤ] f.Generators r where
  toFun m := Sum.elim (fun i => m.1 * f.rays[i].1 + m.2 * f.rays[i].2) (fun _ => 0)
  map_add' m n := by
    funext i
    cases i <;> simp [add_mul]
    ring
  map_smul' a m := by
    funext i
    cases i <;> simp [mul_add]
    ring

/-- Eliminate the first two generators using the character relations. -/
def reduce (f : Fan) (r : ℕ) : f.Generators r →ₗ[ℤ] f.Coordinates r where
  toFun x := Sum.elim (fun i => x (.inl i.val) -
    x (.inl f.first) * rayDet f.rays[i.val] f.rays[f.second] -
    x (.inl f.second) * rayDet f.rays[f.first] f.rays[i.val]) (fun i => x (.inr i))
  map_add' x y := by
    funext i
    cases i <;> simp [add_mul]
    ring
  map_smul' a x := by
    funext i
    cases i <;> simp [mul_sub]
    ring

/-- Lift coordinates to the free group by putting zero at the eliminated indices. -/
@[expose] def expand (f : Fan) (r : ℕ) : f.Coordinates r →ₗ[ℤ] f.Generators r where
  toFun x := Sum.elim (fun i => if hi : 2 ≤ i.val then x (.inl ⟨i, hi⟩) else 0)
    (fun i => x (.inr i))
  map_add' x y := by
    funext i
    rcases i with i | i
    · by_cases hi : 2 ≤ i.val <;> simp [hi]
    · rfl
  map_smul' a x := by
    funext i
    rcases i with i | i
    · by_cases hi : 2 ≤ i.val <;> simp [hi]
    · rfl

@[simp] theorem reduce_expand (f : Fan) (r : ℕ) (x : f.Coordinates r) :
    f.reduce r (f.expand r x) = x := by
  funext i
  cases i with
  | inl j => simp [reduce, expand, j.property, first, second]
  | inr j => rfl

theorem ker_reduce (f : Fan) (r : ℕ) :
    (f.reduce r).ker = (f.characterRelations r).range := by
  ext x
  rw [LinearMap.mem_ker, LinearMap.mem_range]
  constructor
  · intro h
    let a := x (.inl f.first)
    let b := x (.inl f.second)
    refine ⟨(a * f.rays[f.second].2 - b * f.rays[f.first].2,
      f.rays[f.first].1 * b - f.rays[f.second].1 * a), ?_⟩
    funext i
    cases i with
    | inl j =>
      change (a * f.rays[f.second].2 - b * f.rays[f.first].2) * f.rays[j].1 +
        (f.rays[f.first].1 * b - f.rays[f.second].1 * a) * f.rays[j].2 = x (.inl j)
      have heq : (a * f.rays[f.second].2 - b * f.rays[f.first].2) * f.rays[j].1 +
          (f.rays[f.first].1 * b - f.rays[f.second].1 * a) * f.rays[j].2 =
          a * rayDet f.rays[j] f.rays[f.second] + b * rayDet f.rays[f.first] f.rays[j] := by
        simp only [rayDet, Matrix.det_fin_two_of]
        ring
      rw [heq]
      by_cases hj : 2 ≤ j.val
      · have hz := congrFun h (.inl ⟨j, hj⟩)
        change x (.inl j) - a * rayDet f.rays[j] f.rays[f.second] -
          b * rayDet f.rays[f.first] f.rays[j] = 0 at hz
        omega
      · have hor : j = f.first ∨ j = f.second := by
          have : j.val = 0 ∨ j.val = 1 := by omega
          exact this.imp (fun e => Fin.ext e) (fun e => Fin.ext e)
        rcases hor with rfl | rfl
        · rw [f.det_first_second]
          simp only [rayDet, Matrix.det_fin_two_of, a, mul_one]
          ring
        · rw [f.det_first_second]
          simp only [rayDet, Matrix.det_fin_two_of, b, mul_one]
          ring
    | inr j =>
      have hz := congrFun h (.inr j)
      exact hz.symm
  · rintro ⟨m, rfl⟩
    funext i
    cases i with
    | inr j => rfl
    | inl j =>
      have hdet := f.det_first_second
      simp only [rayDet, Matrix.det_fin_two_of] at hdet
      simp only [reduce, characterRelations, LinearMap.coe_mk, AddHom.coe_mk, Sum.elim_inl,
        rayDet, Matrix.det_fin_two_of, Pi.zero_apply]
      linear_combination -(m.1 * f.rays[j.val].1 + m.2 * f.rays[j.val].2) * hdet

/-- Canonical expansion after reduction differs from the input by a character relation. -/
theorem exists_character_of_expand_reduce_sub (f : Fan) (r : ℕ) (x : f.Generators r) :
    ∃ m, f.expand r (f.reduce r x) - x = f.characterRelations r m := by
  have hker : f.expand r (f.reduce r x) - x ∈ (f.reduce r).ker := by
    rw [LinearMap.mem_ker, map_sub, f.reduce_expand, sub_self]
  rw [f.ker_reduce, LinearMap.mem_range] at hker
  exact hker.imp fun _ h => h.symm

/-- Every character relation reduces to zero. -/
theorem reduce_character (f : Fan) (r : ℕ) (m : ℤ × ℤ) :
    f.reduce r (f.characterRelations r m) = 0 := by
  rw [← LinearMap.mem_ker, f.ker_reduce]
  exact LinearMap.mem_range_self _ _

/-- The free generator module modulo the two character relations. -/
abbrev AuxiliaryQuotient (f : Fan) (r : ℕ) :=
  f.Generators r ⧸ (f.characterRelations r).range

/-- The standard coordinates identify the quotient with a free integer module. -/
noncomputable def quotientEquiv (f : Fan) (r : ℕ) :
    f.AuxiliaryQuotient r ≃ₗ[ℤ] f.Coordinates r :=
  (Submodule.quotEquivOfEq _ _ (f.ker_reduce r).symm).trans
    ((f.reduce r).quotKerEquivOfSurjective fun x => ⟨f.expand r x, f.reduce_expand r x⟩)

@[simp] theorem quotientEquiv_mk (f : Fan) (r : ℕ) (x : f.Generators r) :
    f.quotientEquiv r (Submodule.Quotient.mk x) = f.reduce r x := by
  rw [quotientEquiv, LinearEquiv.trans_apply, Submodule.quotEquivOfEq_mk]
  exact (f.reduce r).quotKerEquivOfSurjective_apply_mk _ x

/-- The coordinates of a toric boundary generator. -/
def toricBoundary (f : Fan) (r : ℕ) (i : Fin f.rays.size) : f.Coordinates r :=
  f.reduce r (Pi.single (.inl i) 1)

/-- A boundary class is the reduction of its unit coefficient vector. -/
theorem toricBoundary_eq_reduce (f : Fan) (r : ℕ) (i : Fin f.rays.size) :
    f.toricBoundary r i = f.reduce r (Pi.single (.inl i) 1) := by
  rfl

end Fan

end ClusterFactorization
