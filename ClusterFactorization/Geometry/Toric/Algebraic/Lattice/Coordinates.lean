/-
Copyright (c) 2026 The ClusterFactorization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ClusterFactorization contributors
-/

module

public import ClusterFactorization.Geometry.Toric.Algebraic.Fan.Basic
public import ClusterFactorization.LinearAlgebra.Pi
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

/-- The retained ray indices, in the original ray order, with the first two omitted. -/
def remainingRayIndex (f : Fan) : f.RemainingRay ≃ Fin (f.rays.size - 2) where
  toFun i := ⟨i.val.val - 2, by have := i.val.isLt; have := i.property; omega⟩
  invFun i := ⟨⟨i.val + 2, by have := i.isLt; omega⟩, by change 2 ≤ i.val + 2; omega⟩
  left_inv i := by
    apply Subtype.ext
    apply Fin.ext
    have := i.property
    change i.val.val - 2 + 2 = i.val.val
    omega
  right_inv i := by
    apply Fin.ext
    change i.val + 2 - 2 = i.val
    omega

/-- Number the auxiliary basis by retained rays followed by interior labels. -/
def coordinateIndex (f : Fan) (r : ℕ) :
    f.RemainingRay ⊕ Fin r ≃ Fin (f.rays.size - 2 + r) :=
  (Equiv.sumCongr f.remainingRayIndex (Equiv.refl _)).trans finSumFinEquiv

/-- The inclusion of the retained generator indices. -/
@[expose] def basisIndex (f : Fan) (r : ℕ) : (f.RemainingRay ⊕ Fin r) → (Fin f.rays.size ⊕ Fin r) :=
  Sum.map Subtype.val id

@[simp] theorem basisIndex_inl (f : Fan) (r : ℕ) (i : f.RemainingRay) :
    f.basisIndex r (.inl i) = .inl i.val := by rfl

@[simp] theorem basisIndex_inr (f : Fan) (r : ℕ) (i : Fin r) :
    f.basisIndex r (.inr i) = .inr i := by rfl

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

/-- Reflecting the rays also reflects the argument of a character relation. -/
theorem reindex_characterRelations_reflect {p q : Fan} {r s : ℕ} (e : Fin p.rays.size ≃ Fin q.rays.size)
    (labels : Fin s ≃ Fin r) (rays : ∀ i : Fin p.rays.size, q.rays[e i] = reflectRay p.rays[i]) (m : ℤ × ℤ) :
    (LinearEquiv.piCongrLeft' ℤ (fun _ => ℤ) (e.symm.sumCongr labels)) (q.characterRelations s m) =
      p.characterRelations r (reflectRay m) := by
  funext j
  cases j with
  | inl j =>
    change m.1 * q.rays[e j].1 + m.2 * q.rays[e j].2 =
      m.1 * p.rays[j].1 + (-m.2) * p.rays[j].2
    rw [rays j]
    simp only [reflectRay, mul_neg, neg_mul]
  | inr _ => rfl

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

/-- Reduction commutes with transport of the fan and its ray indices. -/
theorem reduce_cast {p q : Fan} (h : p = q) (r : ℕ)
    (a : Fin p.rays.size → ℤ) (e : Fin r → ℤ) :
    (h ▸ p.reduce r (Sum.elim a e) : q.Coordinates r) =
      q.reduce r (Sum.elim (fun i => a (finCongr (congrArg (fun f : Fan => f.rays.size) h).symm i)) e) := by
  cases h
  rfl

theorem reduce_ray_apply (f : Fan) (r : ℕ) (x : f.Generators r) (i : f.RemainingRay) :
    f.reduce r x (.inl i) = x (.inl i.val) -
      x (.inl f.first) * rayDet f.rays[i.val] f.rays[f.second] -
      x (.inl f.second) * rayDet f.rays[f.first] f.rays[i.val] := by rfl

@[simp] theorem reduce_label_apply (f : Fan) (r : ℕ) (x : f.Generators r) (i : Fin r) :
    f.reduce r x (.inr i) = x (.inr i) := by
  rfl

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

/-- A coordinate unit expands to the unit at its retained generator. -/
theorem expand_single (f : Fan) (r : ℕ) (i : f.RemainingRay ⊕ Fin r) :
    f.expand r (Pi.single i 1) = Pi.single (f.basisIndex r i) 1 := by
  funext j
  rcases i with i | i <;> rcases j with j | j
  · by_cases hj : 2 ≤ j.val
    · simp [expand, Pi.single_apply, basisIndex, hj, Subtype.ext_iff]
    · have hne : i.val ≠ j := fun heq => hj (heq ▸ i.property)
      simp [expand, Pi.single_apply, basisIndex, hj, Ne.symm hne]
  · simp [expand, Pi.single_apply, basisIndex]
  · simp [expand, Pi.single_apply, basisIndex]
  · simp [expand, Pi.single_apply, basisIndex]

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

/-- A linear map that kills the character relations factors through the computed coordinates. -/
theorem map_expand_reduce {M : Type*} [AddCommGroup M] [Module ℤ M] (f : Fan) (r : ℕ)
    (L : f.Generators r →ₗ[ℤ] M) (kill : ∀ m, L (f.characterRelations r m) = 0)
    (x : f.Generators r) : L (f.expand r (f.reduce r x)) = L x := by
  obtain ⟨m, eq⟩ := f.exists_character_of_expand_reduce_sub r x
  have h := congrArg L eq
  rw [map_sub, kill, sub_eq_zero] at h
  exact h

/-- Reindex the retained free generators before reducing in the new coordinate system. -/
@[expose] def reindexCoordinates {f g : Fan} {r s : ℕ}
    (e : (Fin f.rays.size ⊕ Fin r) ≃ (Fin g.rays.size ⊕ Fin s)) :
    f.Coordinates r →ₗ[ℤ] g.Coordinates s :=
  (g.reduce s).comp ((LinearEquiv.piCongrLeft' ℤ (fun _ => ℤ) e).toLinearMap.comp (f.expand r))

theorem reindexCoordinates_single {f g : Fan} {r s : ℕ}
    (e : (Fin f.rays.size ⊕ Fin r) ≃ (Fin g.rays.size ⊕ Fin s)) (i : f.RemainingRay ⊕ Fin r) :
    reindexCoordinates e (Pi.single i 1) = g.reduce s (Pi.single (e (f.basisIndex r i)) 1) := by
  simp only [reindexCoordinates, LinearMap.comp_apply, LinearEquiv.coe_coe, expand_single,
    LinearEquiv.piCongrLeft'_single]

theorem reindexCoordinates_reduce {f g : Fan} {r s : ℕ}
    (e : (Fin f.rays.size ⊕ Fin r) ≃ (Fin g.rays.size ⊕ Fin s))
    (kill : ∀ m, g.reduce s ((LinearEquiv.piCongrLeft' ℤ (fun _ => ℤ) e)
      (f.characterRelations r m)) = 0) (x : f.Generators r) :
    reindexCoordinates e (f.reduce r x) = g.reduce s ((LinearEquiv.piCongrLeft' ℤ (fun _ => ℤ) e) x) :=
  f.map_expand_reduce r ((g.reduce s).comp (LinearEquiv.piCongrLeft' ℤ (fun _ => ℤ) e).toLinearMap) kill x

theorem reindexCoordinates_symm_apply {f g : Fan} {r s : ℕ}
    (e : (Fin f.rays.size ⊕ Fin r) ≃ (Fin g.rays.size ⊕ Fin s))
    (kill : ∀ m, f.reduce r ((LinearEquiv.piCongrLeft' ℤ (fun _ => ℤ) e.symm)
      (g.characterRelations s m)) = 0) (x : f.Coordinates r) :
    reindexCoordinates e.symm (reindexCoordinates e x) = x := by
  change reindexCoordinates e.symm
    (g.reduce s ((LinearEquiv.piCongrLeft' ℤ (fun _ => ℤ) e) (f.expand r x))) = x
  rw [reindexCoordinates_reduce e.symm kill]
  have restored : (LinearEquiv.piCongrLeft' ℤ (fun _ => ℤ) e.symm)
      ((LinearEquiv.piCongrLeft' ℤ (fun _ => ℤ) e) (f.expand r x)) = f.expand r x := by
    funext j
    change f.expand r x (e.symm (e j)) = _
    rw [Equiv.symm_apply_apply]
  rw [restored, reduce_expand]

/-- A generator permutation preserving both character spaces gives a coordinate equivalence. -/
@[expose] def reindexCoordinatesEquiv {f g : Fan} {r s : ℕ}
    (e : (Fin f.rays.size ⊕ Fin r) ≃ (Fin g.rays.size ⊕ Fin s))
    (forward : ∀ m, g.reduce s ((LinearEquiv.piCongrLeft' ℤ (fun _ => ℤ) e) (f.characterRelations r m)) = 0)
    (backward : ∀ m, f.reduce r ((LinearEquiv.piCongrLeft' ℤ (fun _ => ℤ) e.symm) (g.characterRelations s m)) = 0) :
    f.Coordinates r ≃ₗ[ℤ] g.Coordinates s where
  toLinearMap := reindexCoordinates e
  invFun := reindexCoordinates e.symm
  left_inv := reindexCoordinates_symm_apply e backward
  right_inv := by
    intro x
    exact reindexCoordinates_symm_apply e.symm (by simpa only [Equiv.symm_symm] using forward) x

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

/-- The toric coordinates of a toric boundary class do not depend on the label count. -/
theorem toricBoundary_rayCoordinate (f : Fan) (r s : ℕ) (u : Fin f.rays.size) (j : f.RemainingRay) :
    f.toricBoundary r u (.inl j) = f.toricBoundary s u (.inl j) := by
  simp [toricBoundary, reduce, Pi.single_apply]

/-- Reducing the character relations leaves an exceptional unit vector unchanged. -/
theorem reduce_exceptional_unit (f : Fan) (r : ℕ) (i : Fin r) :
    f.reduce r (Pi.single (.inr i) 1) = Pi.single (.inr i) 1 := by
  funext j
  cases j <;> simp [reduce, Pi.single_apply]

theorem castCoordinates_label (f : Fan) {m n : ℕ} (h : m = n) (i : Fin m) :
    LinearEquiv.cast (R := ℤ) (M := f.Coordinates) h (Pi.single (.inr i) 1) =
      Pi.single (.inr (finCongr h i)) 1 := by
  subst n
  rfl

theorem castCoordinates_toric (f : Fan) {m n : ℕ} (h : m = n) (j : Fin f.rays.size) :
    LinearEquiv.cast (R := ℤ) (M := f.Coordinates) h (f.toricBoundary m j) = f.toricBoundary n j := by
  subst n
  rfl

theorem castCoordinates_symm_toric (f : Fan) {r s : ℕ} (h : r = s) (u : Fin f.rays.size) :
    (LinearEquiv.cast (R := ℤ) (M := f.Coordinates) h).symm (f.toricBoundary s u) = f.toricBoundary r u :=
  (LinearEquiv.symm_apply_eq _).mpr (f.castCoordinates_toric h u).symm

theorem castCoordinates_symm_reduce (f : Fan) {r s : ℕ} (h : r = s)
    (a : Fin f.rays.size → ℤ) (b : Fin s → ℤ) :
    (LinearEquiv.cast (R := ℤ) (M := f.Coordinates) h).symm (f.reduce s (Sum.elim a b)) =
      f.reduce r (Sum.elim a (b ∘ finCongr h)) := by
  subst s
  have unchanged : b ∘ finCongr (rfl : r = r) = b := by funext i; rfl
  rw [unchanged]
  exact rfl

end Fan

end ClusterFactorization
