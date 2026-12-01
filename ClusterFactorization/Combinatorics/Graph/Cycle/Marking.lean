/-
Copyright (c) 2026 The ClusterFactorization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ClusterFactorization contributors
-/

module

public import ClusterFactorization.Combinatorics.Graph.Cycle.Pairing

import Mathlib.Tactic.Abel

/-! # Signed cyclic markings of vertices and directed edges -/

public section

namespace ClusterFactorization

/-- Orientation of the directed boundary, including for one or two vertices. -/
inductive Orientation
  | preserving
  | reversing
  deriving DecidableEq, Repr

/-- A signed cyclic boundary identification. -/
structure BoundaryMarking (n : ℕ) where
  /-- Whether the correspondence preserves or reverses the cyclic orientation. -/
  orientation : Orientation
  /-- The position of the marked origin in the resulting cyclic order. -/
  shift : Fin n
  deriving DecidableEq, Repr

/-- Equal sizes, directions and shifts identify two signed markings. -/
theorem BoundaryMarking.heq_of_fields {n m : ℕ} (size : n = m)
    {left : BoundaryMarking n} {right : BoundaryMarking m}
    (direction : left.orientation = right.orientation) (shift : left.shift.val = right.shift.val) :
    HEq left right := by
  subst m
  obtain ⟨lo, ls⟩ := left
  obtain ⟨ro, rs⟩ := right
  cases direction
  cases Fin.ext shift
  rfl

/-- Heterogeneously equal markings of equal size have the same direction and shift. -/
theorem BoundaryMarking.fields_eq_of_heq {n m : ℕ} (size : n = m)
    {left : BoundaryMarking n} {right : BoundaryMarking m} (equal : HEq left right) :
    left.orientation = right.orientation ∧ left.shift.val = right.shift.val := by
  subst m
  cases eq_of_heq equal
  exact ⟨rfl, rfl⟩

/-- Act by `j ↦ η j + shift` on marked boundary vertices. -/
@[expose] def BoundaryMarking.vertices {n : ℕ} (marking : BoundaryMarking n) : Fin n ≃ Fin n :=
  haveI := marking.shift.neZero
  match marking.orientation with
  | .preserving => Equiv.addRight marking.shift
  | .reversing => (Equiv.neg (Fin n)).trans (Equiv.addRight marking.shift)

/-- A direction-preserving boundary marking adds the shift. -/
theorem BoundaryMarking.vertices_preserving {n : ℕ} (shift i : Fin n) :
    haveI := shift.neZero
    (⟨.preserving, shift⟩ : BoundaryMarking n).vertices i = i + shift := by
  simp [BoundaryMarking.vertices]

/-- A direction-reversing boundary marking negates the index and adds the shift. -/
theorem BoundaryMarking.vertices_reversing {n : ℕ} (shift i : Fin n) :
    haveI := shift.neZero
    (⟨.reversing, shift⟩ : BoundaryMarking n).vertices i = -i + shift := by
  simp [BoundaryMarking.vertices]

/-- A reflection with zero shift negates the vertex index. -/
theorem BoundaryMarking.vertices_reversing_zero {n : ℕ} (h : 0 < n) (i : Fin n) :
    letI : NeZero n := ⟨h.ne'⟩
    (⟨.reversing, ⟨0, h⟩⟩ : BoundaryMarking n).vertices i = -i := by
  let _ : NeZero n := ⟨h.ne'⟩
  have zero : (⟨0, h⟩ : Fin n) = 0 := Fin.ext (by simp)
  rw [BoundaryMarking.vertices_reversing, zero, add_zero]

/-- The orientation-preserving marking with zero shift fixes every vertex. -/
@[simp] theorem BoundaryMarking.vertices_preserving_zero {n : ℕ} (h : 0 < n) (i : Fin n) :
    (⟨.preserving, ⟨0, h⟩⟩ : BoundaryMarking n).vertices i = i := by
  have : NeZero n := ⟨Nat.ne_of_gt h⟩
  simp [BoundaryMarking.vertices]

/-- Both signed markings preserve the boundary intersection form, including its multiple edges. -/
theorem BoundaryMarking.cyclePairing {n : ℕ} (marking : BoundaryMarking n) (i j : Fin n) :
    Boundary.cyclePairing n (marking.vertices i) (marking.vertices j) = Boundary.cyclePairing n i j := by
  obtain ⟨direction, shift⟩ := marking
  have := shift.neZero
  cases direction with
  | preserving =>
    simp only [Boundary.cyclePairing, BoundaryMarking.vertices, Equiv.coe_addRight,
      finRotate_apply, finRotate_symm_apply]
    rw [show i + shift - 1 = (i - 1) + shift by abel, show i + shift + 1 = (i + 1) + shift by abel]
    simp
  | reversing =>
    simp only [Boundary.cyclePairing, BoundaryMarking.vertices, Equiv.trans_apply, Equiv.neg_apply,
      Equiv.coe_addRight, finRotate_apply, finRotate_symm_apply]
    rw [show -i + shift - 1 = -(i + 1) + shift by abel,
      show -i + shift + 1 = -(i - 1) + shift by abel]
    simp only [add_right_cancel_iff, neg_inj]
    rw [add_comm (if j = i + 1 then (1 : ℤ) else 0) (if j = i - 1 then 1 else 0)]

/-- A directed edge is indexed by its tail. On reversing the orientation, the old head
becomes the new tail. -/
@[expose] def BoundaryMarking.edges {n : ℕ} (marking : BoundaryMarking n) : Fin n ≃ Fin n :=
  haveI := marking.shift.neZero
  match marking.orientation with
  | .preserving => marking.vertices
  | .reversing => marking.vertices.trans (Equiv.addRight (-1))

/-- Compose boundary markings corresponding to successive point maps. -/
@[expose] def BoundaryMarking.comp {n : ℕ} (first second : BoundaryMarking n) : BoundaryMarking n :=
  ⟨if first.orientation = second.orientation then .preserving else .reversing,
    first.vertices second.shift⟩

theorem BoundaryMarking.comp_vertices {n : ℕ} (first second : BoundaryMarking n)
    (i : Fin n) : (first.comp second).vertices i = first.vertices (second.vertices i) := by
  have := first.shift.neZero
  obtain ⟨a, s⟩ := first
  obtain ⟨b, t⟩ := second
  cases a <;> cases b <;> simp [BoundaryMarking.comp, BoundaryMarking.vertices,
    Equiv.trans_apply, add_assoc, add_left_comm]

/-- Invert a signed cyclic marking, retaining its orientation even on short cycles. -/
@[expose] def BoundaryMarking.symm {n : ℕ} (marking : BoundaryMarking n) : BoundaryMarking n :=
  have := marking.shift.neZero
  ⟨marking.orientation, if marking.orientation = .preserving then -marking.shift else marking.shift⟩

theorem BoundaryMarking.symm_vertices {n : ℕ} (marking : BoundaryMarking n) (i : Fin n) :
    marking.symm.vertices i = marking.vertices.symm i := by
  apply marking.vertices.injective
  rw [Equiv.apply_symm_apply]
  obtain ⟨orientation, shift⟩ := marking
  have := shift.neZero
  cases orientation <;> simp [BoundaryMarking.symm, BoundaryMarking.vertices, Equiv.trans_apply, add_assoc]

@[simp] theorem BoundaryMarking.symm_preserving {n : ℕ} (shift : Fin n) :
    haveI := shift.neZero
    (⟨.preserving, shift⟩ : BoundaryMarking n).symm = ⟨.preserving, -shift⟩ := by
  simp [BoundaryMarking.symm]

@[simp] theorem BoundaryMarking.symm_reversing {n : ℕ} (shift : Fin n) :
    (⟨.reversing, shift⟩ : BoundaryMarking n).symm = ⟨.reversing, shift⟩ := by
  simp [BoundaryMarking.symm]

theorem BoundaryMarking.comp_symm {n : ℕ} (marking : BoundaryMarking n)
    (positive : 0 < n) :
    marking.comp marking.symm = ⟨.preserving, ⟨0, positive⟩⟩ := by
  have := marking.shift.neZero
  have zero : (⟨0, positive⟩ : Fin n) = 0 := Fin.ext rfl
  rw [zero]
  obtain ⟨orientation, shift⟩ := marking
  cases orientation <;> simp [BoundaryMarking.comp, BoundaryMarking.symm, BoundaryMarking.vertices]

/-- Invert a boundary marking by correcting its direction and then rotating by the negative shift. -/
theorem BoundaryMarking.symm_eq_reflect_rotate {n : ℕ} (marking : BoundaryMarking n) (positive : 0 < n) :
    haveI := marking.shift.neZero
    (⟨marking.orientation, ⟨0, positive⟩⟩ : BoundaryMarking n).comp ⟨.preserving, -marking.shift⟩ =
      marking.symm := by
  have := marking.shift.neZero
  have zero : (⟨0, positive⟩ : Fin n) = 0 := Fin.ext rfl
  rw [zero]
  obtain ⟨orientation, shift⟩ := marking
  cases orientation <;> simp [BoundaryMarking.comp, BoundaryMarking.symm, BoundaryMarking.vertices]

/-- Compose signed boundary markings without losing orientation at small boundary sizes. -/
theorem BoundaryMarking.comp_assoc {n : ℕ} (a b c : BoundaryMarking n) :
    (a.comp b).comp c = a.comp (b.comp c) := by
  have shift := BoundaryMarking.comp_vertices a b c.shift
  obtain ⟨ao, as⟩ := a
  obtain ⟨bo, bs⟩ := b
  obtain ⟨co, cs⟩ := c
  cases ao <;> cases bo <;> cases co <;>
    simp only [BoundaryMarking.comp, reduceCtorEq, ite_true, ite_false, mk.injEq, true_and]
    <;> exact shift

/-- The integer sign used by the raw boundary-marking format. -/
def Orientation.sign : Orientation → ℤ
  | .preserving => 1
  | .reversing => -1

@[simp] theorem Orientation.sign_preserving : Orientation.preserving.sign = 1 := (rfl)

@[simp] theorem Orientation.sign_reversing : Orientation.reversing.sign = -1 := (rfl)

/-- Read the sign of a directed boundary marking. -/
def Orientation.ofSign (sign : ℤ) : Option Orientation :=
  if sign = 1 then some .preserving else if sign = -1 then some .reversing else none

@[simp] theorem Orientation.ofSign_sign (orientation : Orientation) :
    Orientation.ofSign orientation.sign = some orientation := by
  cases orientation <;> rfl

theorem Orientation.sign_of_ofSign {sign : ℤ} {orientation : Orientation}
    (h : Orientation.ofSign sign = some orientation) : orientation.sign = sign := by
  unfold ofSign at h
  split at h
  · rename_i pos
    cases h
    exact pos.symm
  · split at h
    · rename_i neg
      cases h
      exact neg.symm
    · cases h

/-- Transport a boundary marking along an equality of boundary sizes. -/
@[expose] def BoundaryMarking.transport {n m : ℕ} (h : n = m) (marking : BoundaryMarking n) :
    BoundaryMarking m := ⟨marking.orientation, finCongr h marking.shift⟩

theorem BoundaryMarking.transport_heq {n m : ℕ} (h : n = m) (marking : BoundaryMarking n) :
    HEq marking (marking.transport h) := by
  subst m
  rfl

theorem BoundaryMarking.transport_comp {n m : ℕ} (h : n = m) (a b : BoundaryMarking n) :
    (a.comp b).transport h = (a.transport h).comp (b.transport h) := by
  subst m
  rfl

theorem BoundaryMarking.transport_transport {n m l : ℕ} (h : n = m) (g : m = l)
    (a : BoundaryMarking n) : (a.transport h).transport g = a.transport (h.trans g) := by
  subst m l
  rfl

theorem BoundaryMarking.symm_transport {n m : ℕ} (h : n = m) (a : BoundaryMarking n) :
    (a.transport h).symm = a.symm.transport h := by
  subst m
  rfl

theorem BoundaryMarking.symm_comp {n : ℕ} (a b : BoundaryMarking n) :
    (a.comp b).symm = b.symm.comp a.symm := by
  have := a.shift.neZero
  obtain ⟨ao, r⟩ := a
  obtain ⟨bo, s⟩ := b
  cases ao <;> cases bo <;>
    simp [BoundaryMarking.comp, BoundaryMarking.symm, BoundaryMarking.vertices, Equiv.trans_apply,
      add_comm]

theorem BoundaryMarking.symm_symm {n : ℕ} (marking : BoundaryMarking n) :
    marking.symm.symm = marking := by
  obtain ⟨orientation, shift⟩ := marking
  have := shift.neZero
  cases orientation <;> simp [BoundaryMarking.symm]

theorem BoundaryMarking.transport_vertices {n m : ℕ} (marking : BoundaryMarking n)
    (size : n = m) (i : Fin n) :
    (marking.transport size).vertices (finCongr size i) = finCongr size (marking.vertices i) := by
  subst m
  rfl

end ClusterFactorization
