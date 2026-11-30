/-
Copyright (c) 2026 The ClusterFactorization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ClusterFactorization contributors
-/

module

public import ClusterFactorization.Geometry.Toric.Algebraic.Lattice.Boundary.Coordinates.Basic

import ClusterFactorization.Geometry.Toric.Algebraic.Lattice.Boundary.Coordinates.Restriction
import Mathlib.Tactic.Abel

/-!
# The specified minimal-lattice pullback

The columns of the submitted matrix are the images of the target basis
vectors in the source basis.
-/

public section

open Matrix

namespace ClusterFactorization

/-- Changing an error type does not change a successful result. -/
theorem except_of_mapError_ok {E F A : Type*} {value : Except E A} {f : E → F} {result : A}
    (mapped : value.mapError f = .ok result) : value = .ok result := by
  cases value with
  | error => cases mapped
  | ok v =>
    exact congrArg Except.ok (Except.ok.inj mapped)

/-- Orientation of the directed boundary, including for one or two vertices. -/
inductive Orientation
  | preserving
  | reversing
  deriving DecidableEq, Repr

/-- A signed cyclic boundary identification. -/
structure BoundaryMarking (n : ℕ) where
  orientation : Orientation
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
def BoundaryMarking.vertices {n : ℕ} (marking : BoundaryMarking n) : Fin n ≃ Fin n :=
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
def BoundaryMarking.edges {n : ℕ} (marking : BoundaryMarking n) : Fin n ≃ Fin n :=
  haveI := marking.shift.neZero
  match marking.orientation with
  | .preserving => marking.vertices
  | .reversing => marking.vertices.trans (Equiv.addRight (-1))

/-- Compose boundary markings corresponding to successive point maps. -/
def BoundaryMarking.comp {n : ℕ} (first second : BoundaryMarking n) : BoundaryMarking n :=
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
def BoundaryMarking.symm {n : ℕ} (marking : BoundaryMarking n) : BoundaryMarking n :=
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

private def BoundaryMarking.transport {n m : ℕ} (h : n = m) (marking : BoundaryMarking n) :
    BoundaryMarking m := ⟨marking.orientation, finCongr h marking.shift⟩

private theorem BoundaryMarking.transport_heq {n m : ℕ} (h : n = m) (marking : BoundaryMarking n) :
    HEq marking (marking.transport h) := by
  subst m
  rfl

private theorem BoundaryMarking.transport_comp {n m : ℕ} (h : n = m) (a b : BoundaryMarking n) :
    (a.comp b).transport h = (a.transport h).comp (b.transport h) := by
  subst m
  rfl

private theorem BoundaryMarking.transport_transport {n m l : ℕ} (h : n = m) (g : m = l)
    (a : BoundaryMarking n) : (a.transport h).transport g = a.transport (h.trans g) := by
  subst m l
  rfl

private theorem BoundaryMarking.symm_transport {n m : ℕ} (h : n = m) (a : BoundaryMarking n) :
    (a.transport h).symm = a.symm.transport h := by
  subst m
  rfl

private theorem BoundaryMarking.symm_comp {n : ℕ} (a b : BoundaryMarking n) :
    (a.comp b).symm = b.symm.comp a.symm := by
  have := a.shift.neZero
  obtain ⟨ao, r⟩ := a
  obtain ⟨bo, s⟩ := b
  cases ao <;> cases bo <;>
    simp [BoundaryMarking.comp, BoundaryMarking.symm, BoundaryMarking.vertices, Equiv.trans_apply,
      add_comm]

private theorem BoundaryMarking.symm_symm {n : ℕ} (marking : BoundaryMarking n) :
    marking.symm.symm = marking := by
  obtain ⟨orientation, shift⟩ := marking
  have := shift.neZero
  cases orientation <;> simp [BoundaryMarking.symm]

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

/-- Finite candidate input, with matrix entries indexed first by row, then by column. -/
structure RawInput where
  source : RawPresentation
  target : RawPresentation
  pullback : Array (Array ℤ)
  orientation : ℤ
  shift : ℕ
  deriving Repr

/-- A verified integral isometry with its specified action on the directed boundary. -/
structure ValidInput where
  source : CoordinateData
  target : CoordinateData
  boundary_size : target.shape.n = source.shape.n
  marking : BoundaryMarking source.shape.n
  pullback : Matrix (Fin 10) (Fin 10) ℤ
  pullbackEquiv : (Fin 10 → ℤ) ≃ₗ[ℤ] (Fin 10 → ℤ)
  pullback_eq : pullbackEquiv.toLinearMap = pullback.toLin'
  gram_eq : pullbackᵀ * source.contracted.gram * pullback = target.contracted.gram
  boundary_eq : ∀ j, pullback *ᵥ target.boundary j =
    source.boundary (marking.vertices (finCongr boundary_size j))

/-- The integer sign used by the raw boundary-marking format. -/
def Orientation.sign : Orientation → ℤ
  | .preserving => 1
  | .reversing => -1

@[simp] theorem Orientation.sign_preserving : Orientation.preserving.sign = 1 := (rfl)

@[simp] theorem Orientation.sign_reversing : Orientation.reversing.sign = -1 := (rfl)

private def matrixRows (A : Matrix (Fin 10) (Fin 10) ℤ) : Array (Array ℤ) :=
  Array.ofFn fun i : Fin 10 => Array.ofFn fun j : Fin 10 => A i j

/-- Serialize the certified endpoints, integral matrix and signed boundary marking. -/
def ValidInput.toRaw (input : ValidInput) : RawInput :=
  ⟨input.source.shape.toRaw, input.target.shape.toRaw, matrixRows input.pullback,
    input.marking.orientation.sign, input.marking.shift.val⟩

@[simp] theorem ValidInput.toRaw_source (input : ValidInput) :
    input.toRaw.source = input.source.shape.toRaw := by simp only [ValidInput.toRaw]

/-- Equality of the submitted fields gives equality of the two serializations. -/
theorem ValidInput.toRaw_congr {a b : ValidInput}
    (source : a.source.shape.toRaw = b.source.shape.toRaw)
    (target : a.target.shape.toRaw = b.target.shape.toRaw)
    (pullback : a.pullback = b.pullback)
    (orientation : a.marking.orientation = b.marking.orientation)
    (shift : a.marking.shift.val = b.marking.shift.val) : a.toRaw = b.toRaw := by
  simp only [toRaw, source, target, pullback, orientation, shift]

/-- Raw data is valid when it is the exact serialization of a certificate. -/
def RawInput.Valid (raw : RawInput) : Prop :=
  ∃ input : ValidInput, input.toRaw = raw

/-- The marking retains the directed minimal boundary numbering. -/
@[expose] def ValidInput.HasIdentityMarking (action : ValidInput) : Prop :=
  action.marking = ⟨.preserving, ⟨0, action.source.shape.history.base_pos⟩⟩

/-- The exact endpoints, directed boundary marking and integer matrix determine a checked step. -/
@[ext] theorem ValidInput.ext {a b : ValidInput}
    (source : a.source = b.source) (target : a.target = b.target)
    (marking : HEq a.marking b.marking) (pullback : a.pullback = b.pullback) : a = b := by
  cases a with
  | mk s t n m A L hL _ _ =>
    cases b with
    | mk s' t' n' m' A' L' hL' _ _ =>
      dsimp only at source target marking pullback
      subst s' t' A'
      cases marking
      have h : L = L' := LinearEquiv.toLinearMap_injective (hL.trans hL'.symm)
      subst L'
      rfl

/-- Tabulate a certified minimal-lattice equivalence in the standard coordinates. -/
def ValidInput.ofLinearEquiv (source target : CoordinateData) (hn : target.shape.n = source.shape.n)
    (marking : BoundaryMarking source.shape.n) (L : (Fin 10 → ℤ) ≃ₗ[ℤ] (Fin 10 → ℤ))
    (isometry : ∀ x y, source.contracted.gram.toBilin' (L x) (L y) = target.contracted.gram.toBilin' x y)
    (boundary : ∀ j, L (target.boundary j) = source.boundary (marking.vertices (finCongr hn j))) : ValidInput := by
  let columns := Thunk.mk fun _ => LinearMap.cachedMatrix L.toLinearMap
  let M := Matrix.of fun i j => columns.get.toMatrix i j
  let inverse := LinearMap.cache L.symm.toLinearMap
  have hL : L.toLinearMap = M.toLin' := by
    change _ = (LinearMap.cachedMatrix L.toLinearMap).toMatrix.toLin'
    rw [LinearMap.cachedMatrix_eq, Matrix.toLin'_toMatrix']
  have hInverse : inverse = L.symm.toLinearMap := LinearMap.cache_eq _
  let E : (Fin 10 → ℤ) ≃ₗ[ℤ] (Fin 10 → ℤ) := LinearEquiv.ofLinearMap M.toLin' inverse
    (by rw [← hL, hInverse]; exact L.comp_symm)
    (by rw [← hL, hInverse]; exact L.symm_comp)
  have hGram : M.transpose * source.contracted.gram * M = target.contracted.gram := by
    apply Matrix.toBilin'.injective
    rw [← Matrix.toBilin'_comp, ← hL]
    apply LinearMap.ext
    intro x
    apply LinearMap.ext
    intro y
    exact isometry x y
  exact ⟨source, target, hn, marking, M, E, rfl, hGram, fun j => by
    rw [← Matrix.toLin'_apply, ← hL]
    exact boundary j⟩

theorem ValidInput.ofLinearEquiv_source {source target : CoordinateData}
    {hn : target.shape.n = source.shape.n} {marking : BoundaryMarking source.shape.n}
    {L : (Fin 10 → ℤ) ≃ₗ[ℤ] (Fin 10 → ℤ)} {isometry boundary} :
    (ValidInput.ofLinearEquiv source target hn marking L isometry boundary).source = source := by
  unfold ofLinearEquiv
  rfl

theorem ValidInput.ofLinearEquiv_target {source target : CoordinateData}
    {hn : target.shape.n = source.shape.n} {marking : BoundaryMarking source.shape.n}
    {L : (Fin 10 → ℤ) ≃ₗ[ℤ] (Fin 10 → ℤ)} {isometry boundary} :
    (ValidInput.ofLinearEquiv source target hn marking L isometry boundary).target = target := by
  unfold ofLinearEquiv
  rfl

theorem ValidInput.ofLinearEquiv_marking {source target : CoordinateData}
    {hn : target.shape.n = source.shape.n} {marking : BoundaryMarking source.shape.n}
    {L : (Fin 10 → ℤ) ≃ₗ[ℤ] (Fin 10 → ℤ)} {isometry boundary} :
    HEq (ValidInput.ofLinearEquiv source target hn marking L isometry boundary).marking marking := by
  unfold ofLinearEquiv
  rfl

theorem ValidInput.ofLinearEquiv_pullbackEquiv {source target : CoordinateData}
    {hn : target.shape.n = source.shape.n} {marking : BoundaryMarking source.shape.n}
    {L : (Fin 10 → ℤ) ≃ₗ[ℤ] (Fin 10 → ℤ)} {isometry boundary} :
    (ValidInput.ofLinearEquiv source target hn marking L isometry boundary).pullbackEquiv = L := by
  apply LinearEquiv.toLinearMap_injective
  rw [(ValidInput.ofLinearEquiv source target hn marking L isometry boundary).pullback_eq]
  unfold ofLinearEquiv
  change (LinearMap.cachedMatrix L.toLinearMap).toMatrix.toLin' = _
  rw [LinearMap.cachedMatrix_eq, Matrix.toLin'_toMatrix']

/-- A checked boundary-preserving move together with its lift to the auxiliary lattices. -/
structure ValidInput.AuxiliaryStep {p q : PresentationShape}
    (auxiliary : q.LatticeCoordinates ≃ₗ[ℤ] p.LatticeCoordinates)
    (source : { c : CoordinateData // c.shape = p }) where
  input : ValidInput
  source_eq : input.source = source.val
  target_shape : input.target.shape = q
  marking_eq : input.HasIdentityMarking
  embedding_apply : ∀ x,
    auxiliary ((target_shape ▸ input.target.contracted : Boundary.Coordinates q 10).embedding x) =
      (source.property ▸ source.val.contracted : Boundary.Coordinates p 10).embedding (input.pullbackEquiv x)

private def ValidInput.AuxiliaryStep.ofCoordinates {p q : PresentationShape}
    (auxiliary : q.LatticeCoordinates ≃ₗ[ℤ] p.LatticeCoordinates)
    (isometry : ∀ x y, (p.fan.gram p.labels.size).toBilin' (auxiliary x) (auxiliary y) =
      (q.fan.gram q.labels.size).toBilin' x y)
    (hnShape : q.n = p.n)
    (source : { c : CoordinateData // c.shape = p })
    (target : { c : CoordinateData // c.shape = q })
    (related : let s : Boundary.Coordinates p 10 := source.property ▸ source.val.contracted
      let t : Boundary.Coordinates q 10 := target.property ▸ target.val.contracted
      t.boundaryClasses.map (Prod.map id auxiliary) = s.boundaryClasses ∧
        t.exceptional.map (Prod.map id auxiliary) = s.exceptional) : ValidInput.AuxiliaryStep auxiliary source := by
  let s : Boundary.Coordinates p 10 := source.property ▸ source.val.contracted
  let t : Boundary.Coordinates q 10 := target.property ▸ target.val.contracted
  let restriction := s.restrictEquivalence t auxiliary isometry id related.2
  let L := restriction.val
  have hn : target.val.shape.n = source.val.shape.n := by
    rw [source.property, target.property, hnShape]
  let marking : BoundaryMarking source.val.shape.n :=
    ⟨.preserving, ⟨0, source.val.shape.history.base_pos⟩⟩
  have hPairing (x y : Fin 10 → ℤ) :
      source.val.contracted.gram.toBilin' (L x) (L y) = target.val.contracted.gram.toBilin' x y := by
    rw [← source.val.contracted.gram_castShape source.property, ← target.val.contracted.gram_castShape target.property]
    exact s.restrictEquivalence_pairing t auxiliary isometry id related.2 x y
  have hBoundary (j : Fin target.val.shape.n) :
      L (target.val.boundary j) = source.val.boundary (marking.vertices (finCongr hn j)) := by
    have he : L (target.val.boundary j) = source.val.boundary (finCongr hn j) := by
      apply (Function.LeftInverse.injective s.project_embed)
      rw [restriction.property]
      exact source.val.boundaryEmbedding_transport target.val source.property target.property hn
        auxiliary related.1 j
    simpa only [marking, BoundaryMarking.vertices_preserving_zero] using he

  let step := ValidInput.ofLinearEquiv source.val target.val hn marking L hPairing hBoundary
  have hs : step.source = source.val := ValidInput.ofLinearEquiv_source
  have ht : step.target = target.val := ValidInput.ofLinearEquiv_target
  have hL : step.pullbackEquiv = L := ValidInput.ofLinearEquiv_pullbackEquiv
  refine ⟨step, hs, (congrArg CoordinateData.shape ht).trans target.property, rfl, fun x => ?_⟩
  rw [CoordinateData.contracted_cast_of_eq ht target.property, hL]
  exact (restriction.property x).symm

/-- Restrict a marked auxiliary isometry to the independently computed minimal lattices. -/
def ValidInput.ofMarkedAuxiliary {p q : PresentationShape}
    (auxiliary : q.LatticeCoordinates ≃ₗ[ℤ] p.LatticeCoordinates)
    (isometry : ∀ x y, (p.fan.gram p.labels.size).toBilin' (auxiliary x) (auxiliary y) =
      (q.fan.gram q.labels.size).toBilin' x y)
    (dimension : q.fan.rays.size - 2 + q.labels.size = p.fan.rays.size - 2 + p.labels.size)
    (size : q.n = p.n) (history : q.history.reverseInsertions = p.history.reverseInsertions)
    (vertices : q.cycle.vertices = p.cycle.vertices)
    (marked : ∀ i : Fin p.cycle.vertices.length,
      auxiliary (q.boundaryClass (q.rayOfVertex (finCongr (congrArg List.length vertices).symm i))) =
        p.boundaryClass (p.rayOfVertex i))
    (weighted : auxiliary q.weightedBoundary = p.weightedBoundary)
    (canonical : auxiliary q.canonicalClass = p.canonicalClass)
    (source : { c : CoordinateData // c.shape = p }) : ValidInput.AuxiliaryStep auxiliary source := by
  have transported := p.coordinatesWithShape_transport auxiliary isometry dimension size
    history vertices marked weighted canonical source
  exact match certificate : q.coordinatesWithShape with
  | .error _ => False.elim (by
      obtain ⟨_, success, _⟩ := transported
      rw [certificate] at success
      cases success)
  | .ok target => ValidInput.AuxiliaryStep.ofCoordinates auxiliary isometry size source target (by
      obtain ⟨out, success, relation⟩ := transported
      rw [certificate] at success
      exact (Except.ok.inj success).symm ▸ relation)

/-- The identity move on a checked presentation. -/
def ValidInput.refl (data : CoordinateData) : ValidInput := by
  let marking : BoundaryMarking data.shape.n :=
    ⟨.preserving, ⟨0, data.shape.history.base_pos⟩⟩
  refine ⟨data, data, rfl, marking, 1, LinearEquiv.refl ℤ _, ?_, ?_, ?_⟩
  · simp
  · simp
  · intro j
    rw [Matrix.one_mulVec]
    simp only [marking, BoundaryMarking.vertices_preserving_zero, finCongr_refl, Equiv.refl_apply]

@[simp] theorem ValidInput.refl_source (data : CoordinateData) :
    (ValidInput.refl data).source = data := by
  rfl

@[simp] theorem ValidInput.refl_target (data : CoordinateData) :
    (ValidInput.refl data).target = data := by
  rfl

@[simp] theorem ValidInput.refl_hasIdentityMarking (data : CoordinateData) :
    (ValidInput.refl data).HasIdentityMarking := by
  unfold HasIdentityMarking refl
  rfl

/-- Failed validation of an input presentation, matrix, or boundary identification. -/
inductive InputError
  | source (error : CoordinateError)
  | target (error : CoordinateError)
  | differentBoundarySizes
  | badOrientation
  | shiftOutOfRange
  | wrongMatrixSize
  | nonunimodular
  | nonisometric
  | boundaryMismatch
  | auxiliaryDoesNotRestrict
  deriving DecidableEq, Repr

private def readOrientation (value : ℤ) : Except InputError Orientation :=
  if value = 1 then .ok .preserving
  else if value = -1 then .ok .reversing
  else .error .badOrientation

private theorem readOrientation_serializes {value : ℤ} {orientation : Orientation}
    (checked : readOrientation value = .ok orientation) : orientation.sign = value := by
  unfold readOrientation at checked
  split at checked
  · rename_i pos
    cases checked
    exact pos.symm
  · split at checked
    · rename_i neg
      cases checked
      exact neg.symm
    · cases checked

private theorem readOrientation_sign (orientation : Orientation) :
    readOrientation orientation.sign = .ok orientation := by
  cases orientation <;> rfl

private def readMatrix (rows : Array (Array ℤ)) :
    Except InputError (Matrix (Fin 10) (Fin 10) ℤ) :=
  if hrows : rows.size = 10 then
    let row := fun i : Fin 10 => rows[i.val]'(hrows.symm ▸ i.isLt)
    if hcols : ∀ i, (row i).size = 10 then
      .ok fun i j => (row i)[j.val]'((hcols i).symm ▸ j.isLt)
    else
      .error .wrongMatrixSize
  else
    .error .wrongMatrixSize

private theorem readMatrix_serializes {rows : Array (Array ℤ)} {A : Matrix (Fin 10) (Fin 10) ℤ}
    (checked : readMatrix rows = .ok A) : matrixRows A = rows := by
  unfold readMatrix at checked
  split at checked
  · rename_i hrows
    dsimp only at checked
    split at checked
    · rename_i hcols
      cases checked
      apply Array.ext (Array.size_ofFn.trans hrows.symm)
      intro i hi hr
      let row : Fin 10 := ⟨i, hrows ▸ hr⟩
      have count : rows[i].size = 10 := hcols row
      simp only [Array.getElem_ofFn]
      apply Array.ext (by rw [Array.size_ofFn, count])
      intro j hj hw
      simp only [Array.getElem_ofFn]
    · cases checked
  · cases checked

private theorem readMatrix_rows (A : Matrix (Fin 10) (Fin 10) ℤ) :
    readMatrix (matrixRows A) = .ok A := by
  unfold readMatrix matrixRows
  rw [dite_eq_left Array.size_ofFn]
  dsimp only
  split
  · apply congrArg Except.ok
    ext i j
    simp only [Array.getElem_ofFn]
  · rename_i absent
    exact (absent (fun _ => by simp only [Array.getElem_ofFn, Array.size_ofFn])).elim

/-- Verify a supplied pullback between two coordinate certificates. -/
def ValidInput.validatePullback (source target : CoordinateData) (hn : target.shape.n = source.shape.n)
    (marking : BoundaryMarking source.shape.n) (pullback : Matrix (Fin 10) (Fin 10) ℤ) :
    Except InputError ValidInput := do
  let some ⟨e, he⟩ := Lattice.unimodularCoordinates 10 pullback | throw .nonunimodular
  if hgram : pullbackᵀ * source.contracted.gram * pullback = target.contracted.gram then
    if h : ∀ j : Fin target.shape.n, pullback *ᵥ target.boundary j =
        source.boundary (marking.vertices (finCongr hn j)) then
      return ⟨source, target, hn, marking, pullback, e, he, hgram, h⟩
    else
      throw .boundaryMismatch
  else
    throw .nonisometric

/-- Successful validation retains the submitted endpoints, signed marking and matrix. -/
theorem ValidInput.validatePullback_fields {source target : CoordinateData}
    {hn : target.shape.n = source.shape.n} {marking : BoundaryMarking source.shape.n}
    {pullback : Matrix (Fin 10) (Fin 10) ℤ} {result : ValidInput}
    (checked : validatePullback source target hn marking pullback = .ok result) :
    result.source = source ∧ result.target = target ∧ HEq result.marking marking ∧ result.pullback = pullback := by
  cases computed : Lattice.unimodularCoordinates 10 pullback with
  | none =>
    simp only [validatePullback, computed] at checked
    contradiction
  | some inverse =>
    simp only [validatePullback, computed] at checked
    split at checked
    · split at checked
      · cases checked
        exact ⟨rfl, rfl, HEq.rfl, rfl⟩
      · contradiction
    · contradiction

/-- The finite matrix checks recover an already certified pullback. -/
theorem ValidInput.validatePullback_eq_ok (input : ValidInput) :
    validatePullback input.source input.target input.boundary_size input.marking input.pullback = .ok input := by
  obtain ⟨e, he⟩ := Lattice.unimodularCoordinates_complete input.pullback (by
    rw [← input.pullback_eq]
    exact input.pullbackEquiv.surjective)
  simp only [validatePullback, he]
  rw [dite_eq_left input.gram_eq, dite_eq_left input.boundary_eq]
  exact congrArg Except.ok (ValidInput.ext rfl rfl HEq.rfl rfl)

/-- Restrict an auxiliary pullback to the two marked minimal lattices and check the result. -/
def ValidInput.restrictAuxiliary (source target : CoordinateData)
    (hn : target.shape.n = source.shape.n) (marking : BoundaryMarking source.shape.n)
    (pullback : target.shape.LatticeCoordinates →ₗ[ℤ] source.shape.LatticeCoordinates) :
    Except InputError ValidInput := do
  let s := source.shape
  let t := target.shape
  let sourceIndex := s.fan.coordinateIndex s.labels.size
  let targetIndex := t.fan.coordinateIndex t.labels.size
  let columns := Vector.ofFn fun i : Fin 10 =>
    let basisVector := Pi.single i (1 : ℤ)
    let y := Vector.ofFn (target.contracted.embedding basisVector ∘ targetIndex.symm)
    let x := Vector.ofFn (pullback (y.get ∘ targetIndex) ∘ sourceIndex.symm)
    let z := Vector.ofFn (source.contracted.projection (x.get ∘ sourceIndex))
    (x, z)
  unless ∀ i : Fin 10,
      source.contracted.embedding (columns.get i).2.get = (columns.get i).1.get ∘ sourceIndex do
    throw .auxiliaryDoesNotRestrict
  validatePullback source target hn marking (fun i j => (columns.get j).2.get i)

/-- Restriction retains the supplied marking and agrees with the auxiliary map on the embedded lattice. -/
theorem ValidInput.restrictAuxiliary_spec {source target : CoordinateData}
    {hn : target.shape.n = source.shape.n} {marking : BoundaryMarking source.shape.n}
    {lift : target.shape.LatticeCoordinates →ₗ[ℤ] source.shape.LatticeCoordinates} {result : ValidInput}
    (checked : restrictAuxiliary source target hn marking lift = .ok result) :
    result.source = source ∧ result.target = target ∧ HEq result.marking marking ∧
      ∀ x, lift (target.contracted.embedding x) = source.contracted.embedding (result.pullbackEquiv x) := by
  simp only [restrictAuxiliary, Vector.get_ofFn_eq, Function.comp_assoc,
    Equiv.symm_comp_self, Function.comp_id] at checked
  split at checked
  · rename_i lyingInMinimal
    obtain ⟨hs, ht, hm, entries⟩ := validatePullback_fields checked
    refine ⟨hs, ht, hm, ?_⟩
    have map_eq : lift.comp target.contracted.embedding =
        source.contracted.embedding.comp result.pullbackEquiv.toLinearMap := by
      apply (Pi.basisFun ℤ (Fin 10)).ext
      intro i
      let matrix : Matrix (Fin 10) (Fin 10) ℤ :=
        fun row col => source.contracted.projection (lift (target.contracted.embedding (Pi.single col 1))) row
      simp only [Pi.basisFun_apply, LinearMap.comp_apply]
      rw [result.pullback_eq, show result.pullback = matrix from entries,
        Matrix.toLin'_apply, Matrix.mulVec_single_one]
      exact (lyingInMinimal i).symm
    exact fun x => LinearMap.congr_fun map_eq x
  · contradiction

/-- Restricting a lift of a certified pullback recovers the same checked input. -/
theorem ValidInput.restrictAuxiliary_eq_ok (input : ValidInput)
    (lift : input.target.shape.LatticeCoordinates →ₗ[ℤ] input.source.shape.LatticeCoordinates)
    (action : ∀ x, lift (input.target.contracted.embedding x) =
      input.source.contracted.embedding (input.pullbackEquiv x)) :
    restrictAuxiliary input.source input.target input.boundary_size input.marking lift = .ok input := by
  have entry (i j : Fin 10) :
      (input.source.contracted.projection (lift (input.target.contracted.embedding (Pi.single j 1)))) i =
      input.pullback i j := by
    rw [action, input.source.contracted.project_embed]
    change input.pullbackEquiv.toLinearMap (Pi.single j 1) i = _
    rw [input.pullback_eq, Matrix.toLin'_apply, Matrix.mulVec_single_one, Matrix.col_apply]
  simp only [restrictAuxiliary, Vector.get_ofFn_eq]
  simp only [Function.comp_assoc, Equiv.symm_comp_self, Function.comp_id]
  have restricts : ∀ i : Fin 10, input.source.contracted.embedding
      (input.source.contracted.projection (lift (input.target.contracted.embedding (Pi.single i 1)))) =
      lift (input.target.contracted.embedding (Pi.single i 1)) := by
    intro i
    rw [action, input.source.contracted.project_embed]
  have matrix : (fun i j : Fin 10 =>
      (input.source.contracted.projection (lift (input.target.contracted.embedding (Pi.single j 1)))) i) =
      input.pullback := funext fun i => funext (entry i)
  rw [ite_eq_left restricts, matrix]
  exact input.validatePullback_eq_ok

/-- Compute the minimal action of a marked move from its auxiliary pullback. -/
def ValidInput.validateMarkedStep (p q : PresentationShape) (hn : q.n = p.n)
    (marking : BoundaryMarking p.n)
    (pullback : q.LatticeCoordinates →ₗ[ℤ] p.LatticeCoordinates) : Except InputError ValidInput := do
  let ⟨source, hs⟩ ← p.coordinatesWithShape.mapError .source
  let ⟨target, ht⟩ ← q.coordinatesWithShape.mapError .target
  have h : target.shape.n = source.shape.n := by rw [hs, ht, hn]
  let actual := marking.transport (congrArg PresentationShape.n hs).symm
  let typed : target.shape.LatticeCoordinates →ₗ[ℤ] source.shape.LatticeCoordinates :=
    hs.symm ▸ ht.symm ▸ pullback
  restrictAuxiliary source target h actual typed

/-- A successful marked-step check realizes a specified auxiliary action on the embedded lattice. -/
structure ValidInput.MarkedStepSpec (p q : PresentationShape) (marking : BoundaryMarking p.n)
    (lift : q.LatticeCoordinates →ₗ[ℤ] p.LatticeCoordinates) (result : ValidInput) : Prop where
  source_shape : result.source.shape = p
  target_shape : result.target.shape = q
  marking_eq : HEq result.marking marking
  action : ∀ x, lift ((target_shape ▸ result.target.contracted : Boundary.Coordinates q 10).embedding x) =
    (source_shape ▸ result.source.contracted : Boundary.Coordinates p 10).embedding (result.pullbackEquiv x)

/-- The marked step checker certifies the supplied presentations, marking and auxiliary action. -/
theorem ValidInput.validateMarkedStep_spec {p q : PresentationShape} {hn : q.n = p.n}
    {marking : BoundaryMarking p.n} {lift : q.LatticeCoordinates →ₗ[ℤ] p.LatticeCoordinates}
    {result : ValidInput} (checked : validateMarkedStep p q hn marking lift = .ok result) :
    MarkedStepSpec p q marking lift result := by
  have ok_eq_pure {α : Type} (a : α) : (Except.ok a : Except InputError α) = pure a := rfl
  unfold validateMarkedStep at checked
  cases hs : p.coordinatesWithShape with
  | error =>
    simp only [hs, Except.mapError] at checked
    cases checked
  | ok source =>
    cases ht : q.coordinatesWithShape with
    | error =>
      simp only [hs, ht, Except.mapError, ok_eq_pure, pure_bind] at checked
      cases checked
    | ok target =>
      simp only [hs, ht, Except.mapError, ok_eq_pure, pure_bind] at checked
      let actual := marking.transport (congrArg PresentationShape.n source.property).symm
      have checked' : restrictAuxiliary source.val target.val
          ((congrArg PresentationShape.n target.property).trans (hn.trans (congrArg PresentationShape.n source.property).symm))
          actual (source.property.symm ▸ target.property.symm ▸ lift) = .ok result := checked
      obtain ⟨hsource, htarget, hmarking, hlift⟩ := restrictAuxiliary_spec checked'
      refine ⟨(congrArg CoordinateData.shape hsource).trans source.property,
        (congrArg CoordinateData.shape htarget).trans target.property,
        hmarking.trans (marking.transport_heq _).symm, ?_⟩
      have transport (u v : PresentationShape) (hu : source.val.shape = u) (hv : target.val.shape = v)
          (L : v.LatticeCoordinates →ₗ[ℤ] u.LatticeCoordinates) (x y : Fin 10 → ℤ)
          (hL : (hu.symm ▸ hv.symm ▸ L : target.val.shape.LatticeCoordinates →ₗ[ℤ]
            source.val.shape.LatticeCoordinates) (target.val.contracted.embedding x) =
              source.val.contracted.embedding y) :
          L ((hv ▸ target.val.contracted : Boundary.Coordinates v 10).embedding x) =
            (hu ▸ source.val.contracted : Boundary.Coordinates u 10).embedding y := by
        subst u v
        exact hL
      intro x
      rw [CoordinateData.contracted_cast_of_eq hsource source.property,
        CoordinateData.contracted_cast_of_eq htarget target.property]
      exact transport p q source.property target.property lift x (result.pullbackEquiv x) (hlift x)

/-- Certify a move whose minimal boundary retains its directed numbering. -/
def ValidInput.validatePreservingStep (p q : PresentationShape) (hn : q.n = p.n)
    (pullback : q.LatticeCoordinates →ₗ[ℤ] p.LatticeCoordinates) : Except InputError ValidInput :=
  validateMarkedStep p q hn ⟨.preserving, ⟨0, p.history.base_pos⟩⟩ pullback

theorem ValidInput.validateMarkedStep_eq_ok (input : ValidInput) {p q : PresentationShape}
    (hp : input.source.shape = p) (hq : input.target.shape = q) (hn : q.n = p.n)
    {marking : BoundaryMarking p.n} (same : HEq input.marking marking)
    (lift : q.LatticeCoordinates →ₗ[ℤ] p.LatticeCoordinates)
    (action : ∀ x, lift ((hq ▸ input.target.contracted : Boundary.Coordinates q 10).embedding x) =
      (hp ▸ input.source.contracted : Boundary.Coordinates p 10).embedding (input.pullbackEquiv x)) :
    validateMarkedStep p q hn marking lift = .ok input := by
  subst p q
  unfold validateMarkedStep
  rw [input.source.coordinatesWithShape_eq, input.target.coordinatesWithShape_eq]
  have ok_eq_pure {α : Type} (a : α) : (Except.ok a : Except InputError α) = pure a := rfl
  simp only [Except.mapError, ok_eq_pure, pure_bind]
  change restrictAuxiliary input.source input.target input.boundary_size
    marking lift = .ok input
  rw [← eq_of_heq same]
  exact input.restrictAuxiliary_eq_ok lift action

/-- A checked source and a marked auxiliary reindexing suffice for the marked-step checker. -/
theorem ValidInput.validateMarkedStep_of_reindexing {q : PresentationShape}
    (source : CoordinateData) (hn : q.n = source.shape.n) (marking : BoundaryMarking source.shape.n)
    (L : q.LatticeCoordinates ≃ₗ[ℤ] source.shape.LatticeCoordinates)
    (isometry : ∀ x y, (source.shape.fan.gram source.shape.labels.size).toBilin' (L x) (L y) =
      (q.fan.gram q.labels.size).toBilin' x y)
    (rank : q.fan.rays.size - 2 + q.labels.size = source.shape.fan.rays.size - 2 + source.shape.labels.size)
    (rename : Equiv.Perm ℕ)
    (minimal : ∀ j : Fin source.shape.n, rename j.val = (marking.vertices.symm j).val)
    (history : List.Forall₂ (fun a b => rename a.insertedId = b.insertedId ∧
      ∀ i, a.expectedIntersection i = b.expectedIntersection (rename i))
      source.shape.history.reverseInsertions q.history.reverseInsertions)
    (marked : (source.shape.markedBoundaryClasses.map (Prod.map rename L.symm)).Perm q.markedBoundaryClasses)
    (weighted : L q.weightedBoundary = source.shape.weightedBoundary)
    (canonical : L q.canonicalClass = source.shape.canonicalClass) :
    ∃ result, validateMarkedStep source.shape q hn marking L.toLinearMap = .ok result ∧ result.source = source := by
  let index := (finCongr hn).trans marking.vertices
  have cycle (i j : Fin q.n) : Boundary.cyclePairing source.shape.n (index i) (index j) =
      Boundary.cyclePairing q.n i j := by
    change Boundary.cyclePairing source.shape.n (marking.vertices (finCongr hn i))
      (marking.vertices (finCongr hn j)) = _
    rw [marking.cyclePairing, Boundary.cyclePairing_cast]
  obtain ⟨⟨target, shape⟩, _, exceptional, boundary⟩ := q.coordinatesWithShape_transport_reindexed
    source L isometry rank rename index (fun j => minimal j) cycle history marked weighted canonical
  let t : Boundary.Coordinates q 10 := shape ▸ target.contracted
  have contracted : t.exceptional.map (Prod.map rename.symm L) = source.contracted.exceptional := by
    rw [← exceptional, List.map_map]
    nth_rewrite 2 [← List.map_id source.contracted.exceptional]
    apply List.map_congr_left
    intro x _
    exact Prod.ext (rename.symm_apply_apply _) (L.apply_symm_apply _)
  let restriction := source.contracted.restrictEquivalence t L isometry rename.symm contracted
  have pairing (x y : Fin 10 → ℤ) :
      source.contracted.gram.toBilin' (restriction.val x) (restriction.val y) =
        target.contracted.gram.toBilin' x y := by
    rw [← target.contracted.gram_castShape shape]
    exact source.contracted.restrictEquivalence_pairing t L isometry rename.symm contracted x y
  have size : target.shape.n = source.shape.n := (congrArg PresentationShape.n shape).trans hn
  have onBoundary (j : Fin target.shape.n) :
      restriction.val (target.boundary j) = source.boundary (marking.vertices (finCongr size j)) := by
    apply Function.LeftInverse.injective source.contracted.project_embed
    rw [restriction.property]
    exact boundary (finCongr (congrArg PresentationShape.n shape) j)
  let step := ValidInput.ofLinearEquiv source target size marking restriction.val pairing onBoundary
  refine ⟨step, step.validateMarkedStep_eq_ok rfl shape hn HEq.rfl _ ?_, rfl⟩
  intro x
  rw [ValidInput.ofLinearEquiv_pullbackEquiv]
  exact (restriction.property x).symm

/-- A certified step retaining the boundary numbering is accepted by the preserving-step checker. -/
theorem ValidInput.validatePreservingStep_eq_ok (input : ValidInput) {p q : PresentationShape}
    (hp : input.source.shape = p) (hq : input.target.shape = q) (hn : q.n = p.n)
    (marking : input.HasIdentityMarking) (lift : q.LatticeCoordinates →ₗ[ℤ] p.LatticeCoordinates)
    (action : ∀ x, lift ((hq ▸ input.target.contracted : Boundary.Coordinates q 10).embedding x) =
      (hp ▸ input.source.contracted : Boundary.Coordinates p 10).embedding (input.pullbackEquiv x)) :
    validatePreservingStep p q hn lift = .ok input := by
  apply input.validateMarkedStep_eq_ok hp hq hn _ lift action
  subst p
  exact heq_of_eq marking

/-- Validate the two shapes and the exact supplied target-to-source action. -/
def RawInput.validate (raw : RawInput) : Except InputError ValidInput := do
  let source ← (coordinates raw.source).mapError .source
  let target ← (coordinates raw.target).mapError .target
  if hn : target.shape.n = source.shape.n then
    let orientation ← readOrientation raw.orientation
    if hs : raw.shift < source.shape.n then
      let marking : BoundaryMarking source.shape.n := ⟨orientation, ⟨raw.shift, hs⟩⟩
      let pullback ← readMatrix raw.pullback
      ValidInput.validatePullback source target hn marking pullback
    else
      throw .shiftOutOfRange
  else
    throw .differentBoundarySizes

private theorem RawInput.eq_of_fields {a b : RawInput}
    (source : a.source = b.source) (target : a.target = b.target)
    (pullback : a.pullback = b.pullback) (orientation : a.orientation = b.orientation)
    (shift : a.shift = b.shift) : a = b := by
  cases a
  cases b
  simp_all

/-- Validation preserves the exact raw data, including the orientation of one- and two-vertex boundaries. -/
theorem RawInput.validate_serializes {raw : RawInput} {input : ValidInput}
    (checked : raw.validate = .ok input) : input.toRaw = raw := by
  unfold RawInput.validate at checked
  cases src : coordinates raw.source with
  | error err => simp [src, Except.mapError, bind, Except.bind] at checked
  | ok source =>
    cases tgt : coordinates raw.target with
    | error err => simp [src, tgt, Except.mapError, bind, Except.bind] at checked
    | ok target =>
      simp only [src, tgt, Except.mapError, bind, Except.bind] at checked
      split at checked
      · rename_i size
        cases on : readOrientation raw.orientation with
        | error err => simp [on] at checked
        | ok orientation =>
          simp only [on] at checked
          split at checked
          · rename_i bound
            cases entries : readMatrix raw.pullback with
            | error err => simp [entries] at checked
            | ok A =>
              simp only [entries] at checked
              obtain ⟨hs, ht, hm, hA⟩ := ValidInput.validatePullback_fields checked
              subst source
              have mark : input.marking =
                  (⟨orientation, ⟨raw.shift, bound⟩⟩ : BoundaryMarking input.source.shape.n) :=
                eq_of_heq hm
              have orientationEq := congrArg BoundaryMarking.orientation mark
              have shiftEq := congrArg (fun m : BoundaryMarking input.source.shape.n => m.shift.val) mark
              apply RawInput.eq_of_fields
              · exact coordinates_serializes src
              · exact (congrArg (PresentationShape.toRaw ∘ CoordinateData.shape) ht).trans (coordinates_serializes tgt)
              · exact (congrArg matrixRows hA).trans (readMatrix_serializes entries)
              · exact (congrArg Orientation.sign orientationEq).trans (readOrientation_serializes on)
              · exact shiftEq
          · cases checked
      · cases checked

/-- A serialized certificate is validated back to that same certificate. -/
theorem ValidInput.validate_toRaw (input : ValidInput) : input.toRaw.validate = .ok input := by
  unfold RawInput.validate
  simp only [ValidInput.toRaw, input.source.coordinates_toRaw, input.target.coordinates_toRaw,
    Except.mapError, bind, Except.bind, dite_eq_left input.boundary_size,
    readOrientation_sign, dite_eq_left input.marking.shift.isLt, readMatrix_rows]
  exact input.validatePullback_eq_ok

/-- The validator accepts precisely the raw data admitting a certificate. -/
theorem RawInput.valid_iff_validate (raw : RawInput) :
    raw.Valid ↔ ∃ input, raw.validate = .ok input := by
  constructor
  · rintro ⟨input, rfl⟩
    exact ⟨input, input.validate_toRaw⟩
  · rintro ⟨input, checked⟩
    exact ⟨input, RawInput.validate_serializes checked⟩

theorem ValidInput.det_pullback (input : ValidInput) :
    input.pullback.det = 1 ∨ input.pullback.det = -1 := by
  let standard := Pi.basisFun ℤ (Fin 10)
  have h := input.pullbackEquiv.isUnit_det standard standard
  change IsUnit input.pullbackEquiv.toLinearMap.toMatrix'.det at h
  rw [input.pullback_eq, LinearMap.toMatrix'_toLin'] at h
  exact Int.isUnit_iff.mp h

theorem ValidInput.preserves_pairing (input : ValidInput) (x y : Fin 10 → ℤ) :
    input.source.contracted.gram.toBilin' (input.pullbackEquiv x) (input.pullbackEquiv y) =
      input.target.contracted.gram.toBilin' x y := by
  change input.source.contracted.gram.toBilin' (input.pullbackEquiv.toLinearMap x)
    (input.pullbackEquiv.toLinearMap y) = _
  rw [input.pullback_eq]
  change (input.source.contracted.gram.toBilin'.comp input.pullback.toLin'
    input.pullback.toLin') x y = _
  rw [Matrix.toBilin'_comp, input.gram_eq]

private theorem vertices_finCongr {a b : ℕ} (h : a = b) (m : BoundaryMarking a) (i : Fin a) :
    (⟨m.orientation, finCongr h m.shift⟩ : BoundaryMarking b).vertices (finCongr h i) =
      finCongr h (m.vertices i) := by
  cases h
  rfl

private theorem boundary_finCongr {s t : CoordinateData} (h : s = t) (i : Fin s.shape.n) :
    s.boundary i = t.boundary (finCongr (congrArg (fun data : CoordinateData => data.shape.n) h) i) := by
  cases h
  rfl

/-- The pullback equivalence implements the given boundary marking. -/
theorem ValidInput.pullbackEquiv_boundary (input : ValidInput) (i : Fin input.target.shape.n) :
    input.pullbackEquiv (input.target.boundary i) =
      input.source.boundary (input.marking.vertices (finCongr input.boundary_size i)) := by
  change input.pullbackEquiv.toLinearMap (input.target.boundary i) = _
  rw [input.pullback_eq, Matrix.toLin'_apply]
  exact input.boundary_eq i

/-- Reverse a certified pullback and its directed boundary marking. -/
def ValidInput.symm (input : ValidInput) : ValidInput := by
  let marking := input.marking.symm.transport input.boundary_size.symm
  refine ValidInput.ofLinearEquiv input.target input.source input.boundary_size.symm marking
    input.pullbackEquiv.symm ?_ ?_
  · intro x y
    simpa only [LinearEquiv.apply_symm_apply] using
      (input.preserves_pairing (input.pullbackEquiv.symm x) (input.pullbackEquiv.symm y)).symm
  · intro j
    have moved : marking.vertices (finCongr input.boundary_size.symm j) =
        finCongr input.boundary_size.symm (input.marking.vertices.symm j) :=
      (vertices_finCongr input.boundary_size.symm input.marking.symm j).trans
        (congrArg _ (input.marking.symm_vertices j))
    rw [moved]
    apply input.pullbackEquiv.injective
    rw [LinearEquiv.apply_symm_apply, input.pullbackEquiv_boundary]
    have index : finCongr input.boundary_size (finCongr input.boundary_size.symm (input.marking.vertices.symm j)) =
        input.marking.vertices.symm j := Fin.ext rfl
    rw [index, Equiv.apply_symm_apply]

@[simp] theorem ValidInput.symm_source (input : ValidInput) : input.symm.source = input.target := by
  unfold symm
  exact ValidInput.ofLinearEquiv_source

@[simp] theorem ValidInput.symm_target (input : ValidInput) : input.symm.target = input.source := by
  unfold symm
  exact ValidInput.ofLinearEquiv_target

@[simp] theorem ValidInput.symm_pullbackEquiv (input : ValidInput) :
    input.symm.pullbackEquiv = input.pullbackEquiv.symm := by
  unfold symm
  exact ValidInput.ofLinearEquiv_pullbackEquiv

/-- Inverting the checked action inverts its independent signed marking. -/
theorem ValidInput.symm_marking (input : ValidInput) {n : ℕ} (size : input.source.shape.n = n)
    {marking : BoundaryMarking n} (given : HEq input.marking marking) :
    HEq input.symm.marking marking.symm := by
  have moved := eq_of_heq ((input.marking.transport_heq size).symm.trans given)
  have inverse := congrArg BoundaryMarking.symm moved
  rw [BoundaryMarking.symm_transport] at inverse
  change HEq (input.marking.symm.transport input.boundary_size.symm) marking.symm
  exact (input.marking.symm.transport_heq input.boundary_size.symm).symm.trans
    ((input.marking.symm.transport_heq size).trans (heq_of_eq inverse))

/-- Reversing an identity marking preserves the directed boundary numbering. -/
theorem ValidInput.symm_marking_of_preserving_zero (input : ValidInput)
    (marking : input.HasIdentityMarking) : input.symm.HasIdentityMarking := by
  unfold HasIdentityMarking at marking
  change input.marking.symm.transport input.boundary_size.symm =
    (⟨.preserving, ⟨0, input.target.shape.history.base_pos⟩⟩ : BoundaryMarking input.target.shape.n)
  rw [marking]
  apply congrArg (BoundaryMarking.mk .preserving)
  apply Fin.ext
  have := (⟨0, input.source.shape.history.base_pos⟩ : Fin input.source.shape.n).neZero
  change (-((⟨0, input.source.shape.history.base_pos⟩ : Fin input.source.shape.n))).val = 0
  exact congrArg Fin.val (neg_zero : -(0 : Fin input.source.shape.n) = 0)

/-- Compose adjacent pullbacks in source-to-target order. -/
def ValidInput.comp (first second : ValidInput) (agrees : second.source = first.target) : ValidInput := by
  let hadjacent := congrArg (fun data : CoordinateData => data.shape.n) agrees
  let mid := hadjacent.trans first.boundary_size
  let h := second.boundary_size.trans mid
  let adjusted := second.marking.transport mid
  let marking := first.marking.comp adjusted
  let equiv := second.pullbackEquiv.trans first.pullbackEquiv
  refine ValidInput.ofLinearEquiv first.source second.target h marking equiv ?_ ?_
  · intro x y
    simp only [equiv, LinearEquiv.trans_apply, first.preserves_pairing]
    rw [← agrees]
    exact second.preserves_pairing x y
  · intro j
    simp only [equiv, LinearEquiv.trans_apply, second.pullbackEquiv_boundary]
    rw [boundary_finCongr agrees, first.pullbackEquiv_boundary]
    change _ = first.source.boundary ((first.marking.comp adjusted).vertices (finCongr h j))
    rw [BoundaryMarking.comp_vertices]
    have hj : finCongr h j = finCongr mid (finCongr second.boundary_size j) := Fin.ext rfl
    rw [hj, show adjusted.vertices (finCongr mid (finCongr second.boundary_size j)) =
      finCongr mid (second.marking.vertices (finCongr second.boundary_size j)) from vertices_finCongr _ _ _]
    rfl

@[simp] theorem ValidInput.comp_source (first second : ValidInput) (h : second.source = first.target) :
    (first.comp second h).source = first.source := by
  unfold comp ofLinearEquiv
  rfl

@[simp] theorem ValidInput.comp_target (first second : ValidInput) (h : second.source = first.target) :
    (first.comp second h).target = second.target := by
  unfold comp ofLinearEquiv
  rfl

@[simp] theorem ValidInput.comp_pullbackEquiv (first second : ValidInput) (h : second.source = first.target) :
    (first.comp second h).pullbackEquiv = second.pullbackEquiv.trans first.pullbackEquiv := by
  unfold comp
  exact ValidInput.ofLinearEquiv_pullbackEquiv

/-- Retaining the directed numbering is closed under concatenation. -/
theorem ValidInput.comp_hasIdentityMarking {first second : ValidInput} (h : second.source = first.target)
    (left : first.HasIdentityMarking) (right : second.HasIdentityMarking) :
    (first.comp second h).HasIdentityMarking := by
  let mid := (congrArg (fun data : CoordinateData => data.shape.n) h).trans first.boundary_size
  change first.marking.comp (second.marking.transport mid) =
    ⟨.preserving, ⟨0, first.source.shape.history.base_pos⟩⟩
  unfold HasIdentityMarking at left right
  rw [left, right]
  simp only [BoundaryMarking.transport, BoundaryMarking.comp, ite_true, BoundaryMarking.vertices_preserving_zero]
  congr

/-- Read the marking of a composite in any common boundary numbering size. -/
theorem ValidInput.comp_marking {first second : ValidInput} (h : second.source = first.target)
    {n : ℕ} (hn : first.source.shape.n = n) {left right : BoundaryMarking n}
    (hl : HEq first.marking left) (hr : HEq second.marking right) :
    HEq (first.comp second h).marking (left.comp right) := by
  let mid := (congrArg (fun data : CoordinateData => data.shape.n) h).trans first.boundary_size
  let m := first.marking.comp (second.marking.transport mid)
  have hl' : first.marking.transport hn = left :=
    eq_of_heq ((first.marking.transport_heq hn).symm.trans hl)
  have hr' : second.marking.transport (mid.trans hn) = right :=
    eq_of_heq ((second.marking.transport_heq (mid.trans hn)).symm.trans hr)
  have together : m.transport hn = left.comp right := by
    unfold m
    rw [BoundaryMarking.transport_comp, BoundaryMarking.transport_transport, hl', hr']
  change HEq m (left.comp right)
  exact (m.transport_heq hn).trans (heq_of_eq together)

/-- Compose certified auxiliary actions while retaining their checked minimal action. -/
def ValidInput.AuxiliaryStep.comp {p q r : PresentationShape} {source : { c : CoordinateData // c.shape = p }}
    {A : q.LatticeCoordinates ≃ₗ[ℤ] p.LatticeCoordinates} {B : r.LatticeCoordinates ≃ₗ[ℤ] q.LatticeCoordinates}
    (first : ValidInput.AuxiliaryStep A source)
    (second : ValidInput.AuxiliaryStep B ⟨first.input.target, first.target_shape⟩) :
    ValidInput.AuxiliaryStep (B.trans A) source := by
  let result := first.input.comp second.input second.source_eq
  have htarget : result.target = second.input.target := ValidInput.comp_target _ _ _
  refine ⟨result, (ValidInput.comp_source _ _ _).trans first.source_eq,
    (congrArg CoordinateData.shape htarget).trans second.target_shape,
    ValidInput.comp_hasIdentityMarking second.source_eq first.marking_eq second.marking_eq, ?_⟩
  intro x
  rw [CoordinateData.contracted_cast_of_eq htarget second.target_shape, LinearEquiv.trans_apply,
    second.embedding_apply, first.embedding_apply, ValidInput.comp_pullbackEquiv]
  rfl

@[simp] theorem ValidInput.AuxiliaryStep.comp_input {p q r : PresentationShape}
    {source : { c : CoordinateData // c.shape = p }}
    {A : q.LatticeCoordinates ≃ₗ[ℤ] p.LatticeCoordinates} {B : r.LatticeCoordinates ≃ₗ[ℤ] q.LatticeCoordinates}
    (first : ValidInput.AuxiliaryStep A source)
    (second : ValidInput.AuxiliaryStep B ⟨first.input.target, first.target_shape⟩) :
    (first.comp second).input = first.input.comp second.input second.source_eq := by
  unfold ValidInput.AuxiliaryStep.comp
  rfl

/-- The standard matrix of a composite uses the same order as its two pullbacks. -/
theorem ValidInput.comp_pullback (first second : ValidInput) (h : second.source = first.target) :
    (first.comp second h).pullback = first.pullback * second.pullback := by
  apply Matrix.toLin'.injective
  rw [← (first.comp second h).pullback_eq, ValidInput.comp_pullbackEquiv, Matrix.toLin'_mul,
    ← first.pullback_eq, ← second.pullback_eq]
  rfl

/-- A checked move followed by its inverse has the identity matrix and marking. -/
theorem ValidInput.comp_symm (input : ValidInput) :
    input.comp input.symm input.symm_source = ValidInput.refl input.source := by
  apply ValidInput.ext
  · exact input.comp_source _ _
  · exact (input.comp_target _ _).trans input.symm_target
  · change HEq (input.marking.comp ((input.marking.symm.transport input.boundary_size.symm).transport
      input.boundary_size)) (ValidInput.refl input.source).marking
    have mark : (input.marking.symm.transport input.boundary_size.symm).transport input.boundary_size =
        input.marking.symm := by
      rw [BoundaryMarking.transport_transport]
      rfl
    rw [mark, input.marking.comp_symm input.source.shape.history.base_pos]
    rfl
  · apply Matrix.toLin'.injective
    rw [← (input.comp input.symm input.symm_source).pullback_eq, ValidInput.comp_pullbackEquiv,
      ValidInput.symm_pullbackEquiv]
    change (input.pullbackEquiv.symm.trans input.pullbackEquiv).toLinearMap = Matrix.toLin' 1
    rw [LinearEquiv.symm_trans_self, Matrix.toLin'_one]
    rfl

/-- The inverse of the identity is the identity on the same checked presentation. -/
@[simp] theorem ValidInput.symm_refl (data : CoordinateData) : (ValidInput.refl data).symm = ValidInput.refl data := by
  let identity := ValidInput.refl data
  apply ValidInput.ext identity.symm_source identity.symm_target
  · exact heq_of_eq (identity.symm_marking_of_preserving_zero rfl)
  · apply Matrix.toLin'.injective
    rw [← identity.symm.pullback_eq, ValidInput.symm_pullbackEquiv, ← identity.pullback_eq]
    rfl

/-- Invert a composite checked action in the reverse order. -/
theorem ValidInput.symm_comp (first second : ValidInput) (h : second.source = first.target) :
    (first.comp second h).symm = second.symm.comp first.symm
      (first.symm_source.trans (h.symm.trans second.symm_target.symm)) := by
  let reversed := first.symm_source.trans (h.symm.trans second.symm_target.symm)
  apply ValidInput.ext
  · rw [ValidInput.symm_source, ValidInput.comp_target, ValidInput.comp_source, ValidInput.symm_source]
  · rw [ValidInput.symm_target, ValidInput.comp_source, ValidInput.comp_target, ValidInput.symm_target]
  · let adjacent := congrArg (fun data : CoordinateData => data.shape.n) h
    let mid := adjacent.trans first.boundary_size
    let total := second.boundary_size.trans mid
    let back := adjacent.symm.trans second.boundary_size.symm
    change HEq (((first.marking.comp (second.marking.transport mid)).symm).transport total.symm)
      ((second.marking.symm.transport second.boundary_size.symm).comp
        ((first.marking.symm.transport first.boundary_size.symm).transport back))
    apply heq_of_eq
    simp only [BoundaryMarking.symm_comp, BoundaryMarking.symm_transport, BoundaryMarking.transport_comp,
      BoundaryMarking.transport_transport]
  · apply Matrix.toLin'.injective
    rw [← (first.comp second h).symm.pullback_eq, ← (second.symm.comp first.symm reversed).pullback_eq,
      ValidInput.symm_pullbackEquiv, ValidInput.comp_pullbackEquiv, ValidInput.comp_pullbackEquiv,
      LinearEquiv.trans_symm, ValidInput.symm_pullbackEquiv, ValidInput.symm_pullbackEquiv]

@[simp] theorem ValidInput.symm_symm (input : ValidInput) : input.symm.symm = input := by
  apply ValidInput.ext
  · simp
  · simp
  · change HEq ((input.marking.symm.transport input.boundary_size.symm).symm.transport input.boundary_size)
      input.marking
    apply heq_of_eq
    rw [BoundaryMarking.symm_transport, BoundaryMarking.symm_symm, BoundaryMarking.transport_transport]
    rfl
  · apply Matrix.toLin'.injective
    rw [← input.symm.symm.pullback_eq, ← input.pullback_eq, ValidInput.symm_pullbackEquiv,
      ValidInput.symm_pullbackEquiv, LinearEquiv.symm_symm]

/-- Composing in the opposite order gives the identity on the other endpoint. -/
theorem ValidInput.symm_comp_self (input : ValidInput) :
    input.symm.comp input input.symm_target.symm = ValidInput.refl input.target := by
  have compose (other : ValidInput) (eq : other = input) (adjacent : other.source = input.symm.target) :
      input.symm.comp other adjacent = input.symm.comp input input.symm_target.symm := by
    subst other
    rfl
  exact (compose _ input.symm_symm input.symm.symm_source).symm.trans
    (input.symm.comp_symm.trans (congrArg ValidInput.refl input.symm_source))

/-- Starting a checked composite with the identity leaves the step unchanged. -/
theorem ValidInput.refl_comp (input : ValidInput) (first : CoordinateData) (agrees : input.source = first) :
    (ValidInput.refl first).comp input (agrees.trans (ValidInput.refl_target first).symm) = input := by
  subst first
  apply ValidInput.ext
  · rfl
  · exact ValidInput.comp_target _ _ _
  · change HEq ((⟨.preserving, ⟨0, input.source.shape.history.base_pos⟩⟩ :
      BoundaryMarking input.source.shape.n).comp input.marking) input.marking
    apply heq_of_eq
    rcases input.marking with ⟨orientation, shift⟩
    cases orientation <;> simp [BoundaryMarking.comp]
  · rw [ValidInput.comp_pullback]
    exact Matrix.one_mul _

/-- Composition is associative on checked maps, including their directed boundary markings. -/
theorem ValidInput.comp_assoc (a b c : ValidInput) (ab : b.source = a.target) (bc : c.source = b.target) :
    (a.comp b ab).comp c (bc.trans (ValidInput.comp_target a b ab).symm) =
      a.comp (b.comp c bc) ((ValidInput.comp_source b c bc).trans ab) := by
  apply ValidInput.ext
  · simp
  · simp
  · let h := (congrArg (fun data : CoordinateData => data.shape.n) ab).trans a.boundary_size
    let g := (congrArg (fun data : CoordinateData => data.shape.n) bc).trans b.boundary_size
    change HEq ((a.marking.comp (b.marking.transport h)).comp (c.marking.transport (g.trans h)))
      (a.marking.comp ((b.marking.comp (c.marking.transport g)).transport h))
    apply heq_of_eq
    rw [BoundaryMarking.comp_assoc, BoundaryMarking.transport_comp, BoundaryMarking.transport_transport]
  · simp only [ValidInput.comp_pullback, Matrix.mul_assoc]

/-- A checked composite ends with the same map after appending the identity. -/
theorem ValidInput.comp_refl (input : ValidInput) :
    input.comp (ValidInput.refl input.target) (ValidInput.refl_source _) = input := by
  apply ValidInput.ext
  · rfl
  · rfl
  · change HEq (input.marking.comp ⟨.preserving, ⟨0, input.source.shape.history.base_pos⟩⟩) input.marking
    apply heq_of_eq
    obtain ⟨orientation, shift⟩ := input.marking
    have := shift.neZero
    cases orientation <;> simp [BoundaryMarking.comp, BoundaryMarking.vertices, Equiv.trans_apply]
  · rw [ValidInput.comp_pullback]
    exact Matrix.mul_one _

/-- A verified boundary permutation preserves the sum of the minimal boundary classes. -/
theorem ValidInput.preserves_delta (input : ValidInput) :
    input.pullbackEquiv input.target.delta = input.source.delta := by
  rw [input.target.delta_eq, input.source.delta_eq, map_sum]
  apply Fintype.sum_equiv ((finCongr input.boundary_size).trans input.marking.vertices)
  intro j
  change input.pullbackEquiv.toLinearMap (input.target.boundary j) = _
  rw [input.pullback_eq]
  exact input.boundary_eq j

end ClusterFactorization
