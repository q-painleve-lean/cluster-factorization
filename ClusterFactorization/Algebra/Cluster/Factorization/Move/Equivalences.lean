/-
Copyright (c) 2026 The ClusterFactorization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ClusterFactorization contributors
-/

module

public import ClusterFactorization.Algebra.Cluster.Factorization.Move.Frame
public import ClusterFactorization.Algebra.Cluster.Factorization.Boundary.Admissibility
public import ClusterFactorization.Geometry.Toric.Algebraic.Fan.Marked.Rotation
public import ClusterFactorization.Geometry.Toric.Algebraic.Lattice.Presentation.Reflection

import ClusterFactorization.Geometry.Toric.Algebraic.Lattice.Boundary.NumericalTransport
import Mathlib.Logic.Equiv.Fintype
import ClusterFactorization.Control.Except
import ClusterFactorization.Logic.Equiv.Fintype

/-! # Frame, label, and orientation changes of a decorated fan -/

public section

namespace ClusterFactorization.PresentationShape

/-- Failed finite conditions of a change of frame, label numbering, or orientation. -/
inductive EquivalenceError
  | badFrameDeterminant
  | badLabelPermutation
  | badBoundaryShift
  | badFan (error : Fan.InputError)
  | invalidPullback (error : RankTenInputError)
  | invalidStructure (error : StructuralInput.Error)
  deriving DecidableEq, Repr

/-- Transport the fan through an orientation-preserving integer frame. -/
def reframeRankTen (p : PresentationShape) (A : Matrix (Fin 2) (Fin 2) ℤ) :
    Except EquivalenceError RankTenInput :=
  if unit : A.det = 1 then
    match hf : Fan.validate (p.fan.rays.map (Fan.frameRay A)) with
    | .error error => .error (.badFan error)
    | .ok fan => do
      let source ← p.rankTenCoordinatesWithShape.mapError (.invalidPullback ∘ .source)
      let frame := p.fan.frameChangeOfMap fan A unit (Fan.validate_rays hf)
      return (p.frameRankTenStep frame source).input
  else .error .badFrameDeterminant

/-- A known unimodular image of a checked presentation replays as its certified frame step. -/
theorem reframeRankTen_eq (source : RankTenBoundaryCoordinates) (f : Fan) (A : Matrix (Fin 2) (Fin 2) ℤ)
    (unit : A.det = 1) (rays : f.rays = source.shape.fan.rays.map (Fan.frameRay A)) :
    source.shape.reframeRankTen A =
      .ok (source.shape.frameRankTenStep (source.shape.fan.frameChangeOfMap f A unit rays) ⟨source, rfl⟩).input := by
  have success : Fan.validate (source.shape.fan.rays.map (Fan.frameRay A)) = .ok f := by
    rw [← rays]
    exact Fan.validate_complete f.smoothCycle
  unfold reframeRankTen
  rw [dite_eq_left unit]
  split
  · rename_i err failed
    rw [success] at failed
    cases failed
  · rename_i fan found
    have he := Except.ok.inj (found.symm.trans success)
    subst fan
    rw [source.rankTenCoordinatesWithShape_eq]
    rfl

/-- Renumber the labels without changing the fan and marked boundary. -/
@[expose] def relabelShape (p : PresentationShape) (σ : Equiv.Perm (Fin p.labels.size)) : PresentationShape :=
  { p with labels := Array.ofFn (fun i => p.labels[σ i]) }

@[expose] def relabelIndices (p : PresentationShape) (σ : Equiv.Perm (Fin p.labels.size)) :
    Fin (p.relabelShape σ).labels.size ≃ Fin p.labels.size :=
  (finCongr (Array.size_ofFn (f := fun i => p.labels[σ i]))).trans σ

/-- Relabeling fixes the toric basis directions and permutes the exceptional ones. -/
def relabelBasis (p : PresentationShape) (σ : Equiv.Perm (Fin p.labels.size)) :=
  (Equiv.refl p.fan.RemainingRay).sumCongr (p.relabelIndices σ)

/-- The induced auxiliary pullback permutes the exceptional coordinates. -/
def relabelPullback (p : PresentationShape) (σ : Equiv.Perm (Fin p.labels.size)) :
    p.fan.Coordinates (p.relabelShape σ).labels.size ≃ₗ[ℤ] p.LatticeCoordinates :=
  LinearEquiv.piCongrLeft' ℤ (fun _ => ℤ) (p.relabelBasis σ)

/-- A relabeled coordinate is read at the inverse image of the specified basis index. -/
theorem relabelPullback_apply (p : PresentationShape) (σ : Equiv.Perm (Fin p.labels.size))
    (x : p.fan.Coordinates (p.relabelShape σ).labels.size) (j : p.fan.RemainingRay ⊕ Fin p.labels.size) :
    p.relabelPullback σ x j = x ((p.relabelBasis σ).symm j) := by rfl

theorem relabel_label (p : PresentationShape) (σ : Equiv.Perm (Fin p.labels.size))
    (i : Fin (p.relabelShape σ).labels.size) : (p.relabelShape σ).labels[i] = p.labels[p.relabelIndices σ i] :=
  Array.getElem_ofFn i.isLt

private theorem relabelPullback_single (p : PresentationShape) (σ : Equiv.Perm (Fin p.labels.size))
    (i : p.fan.RemainingRay ⊕ Fin (p.relabelShape σ).labels.size) :
    p.relabelPullback σ (Pi.single i 1) = Pi.single (p.relabelBasis σ i) 1 := by
  funext j
  simp only [relabelPullback_apply, Pi.single_apply, (p.relabelBasis σ).symm_apply_eq]

theorem relabelPullback_toric (p : PresentationShape) (σ : Equiv.Perm (Fin p.labels.size))
    (u : Fin p.fan.rays.size) : p.relabelPullback σ (p.fan.toricBoundary (p.relabelShape σ).labels.size u) =
      p.fan.toricBoundary p.labels.size u := by
  funext j
  rw [relabelPullback_apply]
  cases j with
  | inl j =>
    have index : (p.relabelBasis σ).symm (.inl j) = .inl j := rfl
    rw [index]
    exact p.fan.toricBoundary_rayCoordinate _ _ u j
  | inr j =>
    have index : (p.relabelBasis σ).symm (.inr j) = .inr ((p.relabelIndices σ).symm j) := rfl
    rw [index]
    simp [Fan.toricBoundary_eq_reduce, Fan.reduce_label_apply]

theorem relabelPullback_exceptional (p : PresentationShape) (σ : Equiv.Perm (Fin p.labels.size))
    (i : Fin (p.relabelShape σ).labels.size) :
    p.relabelPullback σ ((p.relabelShape σ).exceptional i) = p.exceptional (p.relabelIndices σ i) :=
  p.relabelPullback_single σ (.inr i)

private theorem relabelPullback_pairing (p : PresentationShape) (σ : Equiv.Perm (Fin p.labels.size))
    (x y : (p.relabelShape σ).LatticeCoordinates) :
    (p.fan.gram p.labels.size).toBilin' (p.relabelPullback σ x) (p.relabelPullback σ y) =
      (p.fan.gram (p.relabelShape σ).labels.size).toBilin' x y := by
  let A : p.fan.Coordinates (p.relabelShape σ).labels.size ≃ₗ[ℤ] p.LatticeCoordinates := p.relabelPullback σ
  have commutes : ((p.fan.gram p.labels.size).toBilin').comp A.toLinearMap A.toLinearMap =
      (p.fan.gram (p.relabelShape σ).labels.size).toBilin' := by
    apply LinearMap.BilinForm.ext_basis (Pi.basisFun ℤ (p.fan.RemainingRay ⊕ Fin (p.relabelShape σ).labels.size))
    intro i j
    simp only [Pi.basisFun_apply, LinearMap.BilinForm.comp_apply, LinearEquiv.coe_toLinearMap, A]
    rw [relabelPullback_single, relabelPullback_single, Matrix.toBilin'_single, Matrix.toBilin'_single]
    exact p.fan.gram_labelEquiv (p.relabelIndices σ) i j
  exact congrArg (fun B : LinearMap.BilinForm ℤ ((p.relabelShape σ).LatticeCoordinates) => B x y) commutes

private theorem relabelPullback_boundary (p : PresentationShape) (σ : Equiv.Perm (Fin p.labels.size))
    (u : Fin p.fan.rays.size) : p.relabelPullback σ ((p.relabelShape σ).boundaryClass u) = p.boundaryClass u := by
  let q := p.relabelShape σ
  have formula : (q.boundaryClass u : p.fan.Coordinates q.labels.size) =
      p.fan.toricBoundary q.labels.size u - ∑ i with q.labels[i] = u,
        (Pi.single (.inr i) (1 : ℤ) : p.fan.Coordinates q.labels.size) := by
    unfold boundaryClass exceptional
    rfl
  rw [formula, map_sub, map_sum, relabelPullback_toric, boundaryClass]
  congr 1
  apply Finset.sum_equiv (p.relabelIndices σ)
  · intro i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact Iff.of_eq (congrArg (fun j => j = u) (p.relabel_label σ i))
  · intro i _
    exact p.relabelPullback_exceptional σ i

theorem relabel_rayOfVertex (p : PresentationShape) (σ : Equiv.Perm (Fin p.labels.size))
    (i : Fin p.cycle.vertices.length) : (p.relabelShape σ).rayOfVertex i = p.rayOfVertex i := by
  apply Fin.ext
  have h := (p.relabelShape σ).rayOfVertex_val (show Fin (p.relabelShape σ).cycle.vertices.length from i)
  exact h.trans (p.rayOfVertex_val i).symm

/-- Renumber the labels of a checked presentation and compute its exact minimal action. -/
def relabelRankTenStep (p : PresentationShape) (σ : Equiv.Perm (Fin p.labels.size))
    (source : { c : RankTenBoundaryCoordinates // c.shape = p }) : RankTenInput.AuxiliaryStep (q := p.relabelShape σ) (p.relabelPullback σ) source := by
  have count : (p.relabelShape σ).labels.size = p.labels.size := Array.size_ofFn
  have dim := congrArg (p.fan.rays.size - 2 + ·) count
  refine RankTenInput.ofMarkedAuxiliary (p := p) (q := p.relabelShape σ) (p.relabelPullback σ) (p.relabelPullback_pairing σ) dim rfl rfl rfl ?_ source
  · intro i
    have h : (p.relabelShape σ).rayOfVertex (finCongr (congrArg List.length
      (show (p.relabelShape σ).cycle.vertices = p.cycle.vertices from rfl)).symm i) = p.rayOfVertex i :=
      p.relabel_rayOfVertex σ i
    rw [h]
    exact p.relabelPullback_boundary σ (p.rayOfVertex i)

private def decodeLabelPermutation (p : PresentationShape) (permutation : Array ℕ) :
    Except EquivalenceError (Equiv.Perm (Fin p.labels.size)) := do
  if hsize : permutation.size = p.labels.size then
    let entry (i : Fin p.labels.size) := permutation[i.val]'(hsize.symm ▸ i.isLt)
    if hbounds : ∀ i, entry i < p.labels.size then
      let labelIndex (i : Fin p.labels.size) : Fin p.labels.size := ⟨entry i, hbounds i⟩
      if inj : ∀ a b, labelIndex a = labelIndex b → a = b then
        return Equiv.permOfInjective labelIndex (by intro a b h; exact inj a b h)
      else
        throw .badLabelPermutation
    else
      throw .badLabelPermutation
  else
    throw .badLabelPermutation

/-- Renumber the labels. The submitted array gives an old label for each new label. -/
def relabelRankTen (p : PresentationShape) (permutation : Array ℕ) :
    Except EquivalenceError RankTenInput := do
  let σ ← p.decodeLabelPermutation permutation
  let source ← p.rankTenCoordinatesWithShape.mapError (.invalidPullback ∘ .source)
  return (p.relabelRankTenStep σ source).input

private theorem decodeLabelPermutation_ofFn (p : PresentationShape) (σ : Equiv.Perm (Fin p.labels.size)) :
    p.decodeLabelPermutation (Array.ofFn fun i => (σ i).val) = .ok σ := by
  let permutation := Array.ofFn fun i => (σ i).val
  have size : permutation.size = p.labels.size := Array.size_ofFn
  let entry (i : Fin p.labels.size) := permutation[i.val]'(size.symm ▸ i.isLt)
  have entry_eq (i : Fin p.labels.size) : entry i = (σ i).val := Array.getElem_ofFn _
  have bounds (i : Fin p.labels.size) : entry i < p.labels.size := entry_eq i ▸ (σ i).isLt
  let label (i : Fin p.labels.size) : Fin p.labels.size := ⟨entry i, bounds i⟩
  have label_eq (i : Fin p.labels.size) : label i = σ i := Fin.ext (entry_eq i)
  have injective : ∀ a b, label a = label b → a = b := fun a b h =>
    σ.injective ((label_eq a).symm.trans (h.trans (label_eq b)))
  have agree : Equiv.permOfInjective label (by intro a b h; exact injective a b h) = σ :=
    Equiv.ext fun i => (Equiv.permOfInjective_apply _ _ i).trans (label_eq i)
  change p.decodeLabelPermutation permutation = _
  unfold decodeLabelPermutation
  rw [dite_eq_left size, dite_eq_left (show ∀ i, entry i < p.labels.size from bounds)]
  rw [dite_eq_left (show ∀ a b, label a = label b → a = b from injective)]
  exact congrArg Except.ok agree

/-- The validator replays a known label permutation as the certified auxiliary step. -/
theorem relabelRankTen_eq (source : RankTenBoundaryCoordinates) (σ : Equiv.Perm (Fin source.shape.labels.size)) :
    source.shape.relabelRankTen (Array.ofFn fun i => (σ i).val) =
      .ok (source.shape.relabelRankTenStep σ ⟨source, rfl⟩).input := by
  unfold relabelRankTen
  simp only [decodeLabelPermutation_ofFn, bind, Except.bind, source.rankTenCoordinatesWithShape_eq,
    Except.mapError, pure, Except.pure]

private theorem markedBoundary_of_reindex {p q : PresentationShape}
    (L : q.LatticeCoordinates ≃ₗ[ℤ] p.LatticeCoordinates)
    (rename : Equiv.Perm ℕ) (e : Fin q.cycle.vertices.length ≃ Fin p.cycle.vertices.length)
    (vertices : ∀ i, q.cycle.vertices[i] = { p.cycle.vertices[e i] with id := rename p.cycle.vertices[e i].id })
    (boundary : ∀ i, L (q.boundaryClass (q.rayOfVertex i)) = p.boundaryClass (p.rayOfVertex (e i))) :
    (p.markedBoundaryClasses.map (Prod.map rename L.symm)).Perm q.markedBoundaryClasses := by
  let entries (i : Fin p.cycle.vertices.length) :=
    (rename p.cycle.vertices[i].id, L.symm (p.boundaryClass (p.rayOfVertex i)))
  have positions : ((List.finRange q.cycle.vertices.length).map e).Perm
      (List.finRange p.cycle.vertices.length) := by
    apply (List.perm_ext_iff_of_nodup ((List.nodup_finRange _).map e.injective)
      (List.nodup_finRange _)).mpr
    intro i
    simp only [List.mem_finRange, iff_true]
    exact List.mem_map.mpr ⟨e.symm i, List.mem_finRange _, e.apply_symm_apply _⟩
  have h := positions.symm.map entries
  rw [List.map_map] at h
  have targetEntries : (List.finRange q.cycle.vertices.length).map (entries ∘ e) =
      q.markedBoundaryClasses := by
    change _ = (List.finRange q.cycle.vertices.length).map _
    apply List.map_congr_left
    intro i _
    exact Prod.ext (congrArg Boundary.Vertex.id (vertices i)).symm
      ((congrArg L.symm (boundary i)).symm.trans (L.symm_apply_apply _))
  have sourceEntries : p.markedBoundaryClasses.map (Prod.map rename L.symm) =
      (List.finRange p.cycle.vertices.length).map entries := by
    rw [PresentationShape.markedBoundaryClasses, List.map_map]
    apply List.map_congr_left
    intro i _
    rfl
  rw [sourceEntries, ← targetEntries]
  exact h

private structure ReindexedPresentation (p q : PresentationShape) (marking : BoundaryMarking p.n) where
  pullback : q.LatticeCoordinates ≃ₗ[ℤ] p.LatticeCoordinates
  pairing : ∀ x y, (p.fan.gram p.labels.size).toBilin' (pullback x) (pullback y) =
    (q.fan.gram q.labels.size).toBilin' x y
  dimension : q.fan.rays.size - 2 + q.labels.size = p.fan.rays.size - 2 + p.labels.size
  rename : Equiv.Perm ℕ
  minimum : ∀ j : Fin p.n, rename j.val = (marking.vertices.symm j).val
  history : List.Forall₂ (fun a b => rename a.insertedId = b.insertedId ∧
    ∀ i, a.expectedIntersection i = b.expectedIntersection (rename i))
    p.history.reverseInsertions q.history.reverseInsertions
  boundary : (p.markedBoundaryClasses.map (Prod.map rename pullback.symm)).Perm q.markedBoundaryClasses
  numerical : ∀ x, x ∈ q.numericalMonoid ↔ pullback x ∈ p.numericalMonoid

private def reflectedReindex (p : PresentationShape) (f : Fan)
    (size : p.fan.rays.size = f.rays.size) (rays : f.rays = p.fan.reflectedRays) :
    ReindexedPresentation p (p.reflectedPresentation f size rays) ⟨.reversing, ⟨0, p.history.base_pos⟩⟩ := by
  let q := p.reflectedPresentation f size rays
  let _ := p.offset.neZero
  let _ : NeZero f.rays.size := size ▸ p.offset.neZero
  let forward := Fin.reflectIndices size
  let labels : Fin q.labels.size ≃ Fin p.labels.size := finCongr Array.size_map
  let L := p.reflectedPullbackEquiv f size rays
  have linear : L.toLinearMap = p.reflectedPullback f size rays := p.reflectedPullbackEquiv_toLinearMap f size rays
  have pairing (x y : q.LatticeCoordinates) :
      (p.fan.gram p.labels.size).toBilin' (L x) (L y) = (q.fan.gram q.labels.size).toBilin' x y := by
    -- Apply the pairing theorem to the underlying linear map of the equivalence.
    change (p.fan.gram p.labels.size).toBilin' (L.toLinearMap x) (L.toLinearMap y) = _
    rw [linear]
    exact p.reflectedPullback_pairing f size rays x y
  have label_at (i : Fin q.labels.size) : forward.symm q.labels[i] = p.labels[labels i] := by
    have count : q.labels.size = p.labels.size := Array.size_map
    have bound : i.val < p.labels.size := count ▸ i.isLt
    change forward.symm ((p.labels.map forward)[i.val]'i.isLt) = p.labels[i.val]'bound
    have h := Array.getElem_map forward (xs := p.labels) (i := i.val) i.isLt
    exact (congrArg forward.symm h).trans (forward.symm_apply_apply _)
  have toric (u : Fin q.fan.rays.size) :
      L (q.fan.toricBoundary q.labels.size u) = p.fan.toricBoundary p.labels.size (forward.symm u) := by
    -- The generator law is stated for the underlying linear map.
    change L.toLinearMap _ = _
    rw [linear]
    exact p.reflectedPullback_toric f size rays u
  have exceptional (i : Fin q.labels.size) : L (q.exceptional i) = p.exceptional (labels i) := by
    -- The generator law is stated for the underlying linear map.
    change L.toLinearMap _ = _
    rw [linear]
    exact p.reflectedPullback_exceptional f size rays i
  have boundary := map_boundaryClass_of_reindex L.toLinearMap forward.symm labels label_at toric exceptional
  let r := p.history.reflect
  have ray (i : Fin q.cycle.vertices.length) : q.rayOfVertex i = forward (p.rayOfVertex (r.indices i)) :=
    p.reflectedPresentation_rayOfVertex f size rays i
  have markedAt (i : Fin q.cycle.vertices.length) :
      L (q.boundaryClass (q.rayOfVertex i)) = p.boundaryClass (p.rayOfVertex (r.indices i)) := by
    change L.toLinearMap (q.boundaryClass (q.rayOfVertex i)) = _
    rw [boundary, ray]
    exact congrArg p.boundaryClass (forward.symm_apply_apply _)
  let rename := Boundary.History.reflectId p.n
  have marked := markedBoundary_of_reindex L rename r.indices p.history.reflect_vertices_at markedAt
  let marker : BoundaryMarking p.n := ⟨.reversing, ⟨0, p.history.base_pos⟩⟩
  have minimal (i : Fin p.n) : rename i.val = (marker.vertices.symm i).val := by
    rw [← BoundaryMarking.symm_vertices, show marker.symm = marker from BoundaryMarking.symm_reversing _]
    rw [show marker.vertices i = _ from BoundaryMarking.vertices_reversing_zero p.history.base_pos i]
    exact Boundary.History.reflectId_lt i.isLt
  have history : List.Forall₂ (fun a b => rename a.insertedId = b.insertedId ∧
      ∀ i, a.expectedIntersection i = b.expectedIntersection (rename i))
      p.history.reverseInsertions q.history.reverseInsertions := by
    change List.Forall₂ _ p.history.reverseInsertions r.history.reverseInsertions
    rw [p.history.reflect_reverseInsertions, List.forall₂_map_right_iff, List.forall₂_same]
    intro a ha
    refine ⟨Boundary.History.reflectId_ge (p.history.reverseInsertions_id_ge ha), ?_⟩
    intro i
    change (if i = a.tailId then (1 : ℤ) else 0) + (if i = a.headId then 1 else 0) =
      (if rename i = rename a.headId then 1 else 0) + (if rename i = rename a.tailId then 1 else 0)
    simp only [rename.injective.eq_iff, add_comm]
  have rank : q.fan.rays.size - 2 + q.labels.size = p.fan.rays.size - 2 + p.labels.size := by
    change f.rays.size - 2 + q.labels.size = p.fan.rays.size - 2 + p.labels.size
    rw [show q.labels.size = p.labels.size from Array.size_map, ← size]
  exact ⟨L, pairing, rank, rename, minimal, history, marked,
    p.mem_numericalMonoid_iff_of_reindex L pairing forward.symm labels boundary exceptional⟩

private theorem validateReflectedPresentation (source : RankTenBoundaryCoordinates) (f : Fan)
    (size : source.shape.fan.rays.size = f.rays.size) (rays : f.rays = source.shape.fan.reflectedRays) :
    let p := source.shape
    let q := p.reflectedPresentation f size rays
    ∃ action, RankTenInput.validateMarkedStep p q rfl ⟨.reversing, ⟨0, p.history.base_pos⟩⟩
      (p.reflectedPullback f size rays) = .ok action ∧ action.source = source := by
  let r := reflectedReindex source.shape f size rays
  change ∃ action, RankTenInput.validateMarkedStep source.shape (source.shape.reflectedPresentation f size rays)
    rfl _ (source.shape.reflectedPullback f size rays) = .ok action ∧ action.source = source
  rw [← source.shape.reflectedPullbackEquiv_toLinearMap f size rays]
  exact RankTenInput.validateMarkedStep_of_reindexing (q := source.shape.reflectedPresentation f size rays)
    source rfl _ r.pullback r.pairing r.dimension r.rename r.minimum r.history r.boundary

/-- Reverse the ray order, transport by the fixed determinant-minus-one frame, and
reflect the directed boundary history. -/
def reverseOrientationRankTen (p : PresentationShape) : Except EquivalenceError RankTenInput := do
  match hf : Fan.validate p.fan.reflectedRays with
  | .error _ => False.elim (by
    rw [Fan.validate_complete p.fan.reflectedRays_smooth] at hf
    cases hf)
  | .ok fan =>
    have size : p.fan.rays.size = fan.rays.size := Eq.symm <|
      (congrArg Array.size (Fan.validate_rays hf)).trans p.fan.reflectedRays_size
    have rays := Fan.validate_rays hf
    let q := p.reflectedPresentation fan size rays
    let pullback : q.LatticeCoordinates →ₗ[ℤ] p.LatticeCoordinates :=
      p.reflectedPullback fan size rays
    (RankTenInput.validateMarkedStep p q rfl ⟨.reversing, ⟨0, p.history.base_pos⟩⟩ pullback).mapError
      .invalidPullback

/-- Change the first ray of the array while retaining the marked boundary vertices. -/
def rotateRaysRankTen (p : PresentationShape) (shift : Fin p.fan.rays.size) :
    Except EquivalenceError RankTenInput := do
  let source ← p.rankTenCoordinatesWithShape.mapError (.invalidPullback ∘ .source)
  return (p.frameRankTenStep (p.fan.rotateRaysFrame shift) source).input

theorem rotateRaysRankTen_eq (source : RankTenBoundaryCoordinates) (shift : Fin source.shape.fan.rays.size) :
    source.shape.rotateRaysRankTen shift =
      .ok (source.shape.frameRankTenStep (source.shape.fan.rotateRaysFrame shift) ⟨source, rfl⟩).input := by
  unfold rotateRaysRankTen
  rw [source.rankTenCoordinatesWithShape_eq]
  rfl

/-- Renumber the directed boundary so that the old minimal vertex `shift` becomes zero. -/
def rotateBoundaryRankTen (p : PresentationShape) (shift : Fin p.n) :
    Except EquivalenceError RankTenInput := do
  let some rotated := p.history.rotate shift | throw .badBoundaryShift
  let q := p.rotatedPresentation rotated
  (RankTenInput.validateMarkedStep p q rfl ⟨.preserving, shift⟩ LinearMap.id).mapError .invalidPullback

private def rotatedReindex (p : PresentationShape) (shift : Fin p.n)
    (r : Boundary.History.Rotation p.history shift) :
    ReindexedPresentation p (p.rotatedPresentation r) ⟨.preserving, shift⟩ := by
  have := shift.neZero
  let q := p.rotatedPresentation r
  let marker : BoundaryMarking p.n := ⟨.preserving, shift⟩
  let rename := Boundary.History.rotateId shift
  have minimal (j : Fin p.n) : rename j.val = (marker.vertices.symm j).val := by
    have inverse : marker.vertices.symm j = j - shift := marker.vertices.symm_apply_eq.mpr (by
      rw [show marker.vertices (j - shift) = j - shift + shift from BoundaryMarking.vertices_preserving _ _]
      exact (sub_add_cancel j shift).symm)
    rw [inverse]
    change Boundary.History.rotateId shift j.val = _
    exact Boundary.History.rotateId_lt shift j.isLt
  have history : List.Forall₂ (fun a b => rename a.insertedId = b.insertedId ∧
      ∀ i, a.expectedIntersection i = b.expectedIntersection (rename i))
      p.history.reverseInsertions q.history.reverseInsertions := by
    change List.Forall₂ _ p.history.reverseInsertions r.history.reverseInsertions
    rw [r.reverseInsertions_eq, List.forall₂_map_right_iff, List.forall₂_same]
    intro a ha
    dsimp only
    refine ⟨?_, fun i => ?_⟩
    · change Boundary.History.rotateId shift a.insertedId = a.insertedId
      exact Boundary.History.rotateId_ge shift (p.history.reverseInsertions_id_ge ha)
    · simp only [Boundary.Insertion.expectedIntersection]
      change (if i = a.tailId then (1 : ℤ) else 0) + (if i = a.headId then 1 else 0) =
        (if rename i = rename a.tailId then 1 else 0) + (if rename i = rename a.headId then 1 else 0)
      simp only [rename.injective.eq_iff]
  let L : q.LatticeCoordinates ≃ₗ[ℤ] p.LatticeCoordinates := LinearEquiv.refl ℤ _
  have boundary (i : Fin q.cycle.vertices.length) :
      L (q.boundaryClass (q.rayOfVertex i)) = p.boundaryClass (p.rayOfVertex (r.indices i)) :=
    congrArg p.boundaryClass (p.rotatedPresentation_rayOfVertex r i)
  have marked := markedBoundary_of_reindex L rename r.indices r.vertices_at boundary
  have numerical : ∀ x, x ∈ q.numericalMonoid ↔ L x ∈ p.numericalMonoid := by
    intro x
    rw [p.numericalMonoid_def, q.numericalMonoid_def]
    have same : Set.range q.latticeMark = Set.range p.latticeMark := by
      congr 1
      funext i
      cases i with
      | inl i => exact (q.latticeMark_boundary i).trans (p.latticeMark_boundary i).symm
      | inr i => exact (q.latticeMark_exceptional i).trans (p.latticeMark_exceptional i).symm
    rw [same]
    rfl
  exact ⟨L, fun _ _ => rfl, rfl, rename, minimal, history, marked, numerical⟩

/-- A rotation by a valid minimal index succeeds on every checked presentation. -/
theorem rotateBoundaryRankTen_succeeds (source : RankTenBoundaryCoordinates) (shift : Fin source.shape.n) :
    ∃ action, source.shape.rotateBoundaryRankTen shift = .ok action ∧ action.source = source := by
  let p := source.shape
  obtain ⟨r, replayed⟩ := Option.isSome_iff_exists.mp (p.history.rotate_isSome shift)
  let aligned := rotatedReindex p shift r
  obtain ⟨result, checked, sourceEq⟩ := RankTenInput.validateMarkedStep_of_reindexing
    (q := p.rotatedPresentation r) source rfl _
    aligned.pullback aligned.pairing aligned.dimension aligned.rename aligned.minimum aligned.history aligned.boundary
  refine ⟨result, ?_, sourceEq⟩
  unfold rotateBoundaryRankTen
  rw [replayed]
  exact congrArg (fun out => out.mapError EquivalenceError.invalidPullback) checked

/-- The usual reflection checker accepts the reflected presentation of every valid source. -/
theorem reverseOrientationRankTen_succeeds (source : RankTenBoundaryCoordinates) :
    ∃ action, source.shape.reverseOrientationRankTen = .ok action ∧ action.source = source := by
  unfold reverseOrientationRankTen
  split
  · rename_i err h
    rw [Fan.validate_complete source.shape.fan.reflectedRays_smooth] at h
    cases h
  · rename_i f h
    have rays := Fan.validate_rays h
    have size : source.shape.fan.rays.size = f.rays.size :=
      ((congrArg Array.size rays).trans source.shape.fan.reflectedRays_size).symm
    obtain ⟨action, checked, same⟩ := validateReflectedPresentation source f size rays
    exact ⟨action, congrArg (fun out => out.mapError EquivalenceError.invalidPullback) checked, same⟩

/-- Reflection reverses the boundary at its marked origin. -/
theorem reverseOrientationRankTen_marking {p : PresentationShape} {result : RankTenInput}
    (checked : p.reverseOrientationRankTen = .ok result) :
    HEq result.marking (⟨.reversing, ⟨0, p.history.base_pos⟩⟩ : BoundaryMarking p.n) := by
  dsimp only [reverseOrientationRankTen] at checked
  split at checked
  · rename_i error failed
    rw [Fan.validate_complete p.fan.reflectedRays_smooth] at failed
    cases failed
  · exact (RankTenInput.validateMarkedStep_spec (Except.eq_ok_of_mapError_eq_ok checked)).marking_eq

/-- Reversing the boundary again undoes the checked reflection, including its lattice action. -/
theorem reverseOrientationRankTen_inverse {p : PresentationShape} {result : RankTenInput}
    (checked : p.reverseOrientationRankTen = .ok result) :
    result.target.shape.reverseOrientationRankTen = .ok result.symm := by
  unfold reverseOrientationRankTen at checked
  split at checked
  · rename_i error failed
    rw [Fan.validate_complete p.fan.reflectedRays_smooth] at failed
    cases failed
  · rename_i f valid
    have := p.offset.neZero
    let size : p.fan.rays.size = f.rays.size :=
      ((congrArg Array.size (Fan.validate_rays valid)).trans p.fan.reflectedRays_size).symm
    have rays := Fan.validate_rays valid
    let q := p.reflectedPresentation f size rays
    let marker : BoundaryMarking p.n := ⟨.reversing, ⟨0, p.history.base_pos⟩⟩
    let L := p.reflectedPullbackEquiv f size rays
    let pullback := p.reflectedPullback f size rays
    let undo := L.symm.toLinearMap
    have tested : RankTenInput.validateMarkedStep p q rfl marker pullback = .ok result :=
      Except.eq_ok_of_mapError_eq_ok checked
    let spec := RankTenInput.validateMarkedStep_spec tested
    have hp : result.symm.target.shape = p :=
      (congrArg RankTenBoundaryCoordinates.shape result.symm_target).trans spec.source_shape
    have hq : result.symm.source.shape = q :=
      (congrArg RankTenBoundaryCoordinates.shape result.symm_source).trans spec.target_shape
    have same : HEq result.symm.marking marker := by
      have h := result.symm_marking (congrArg PresentationShape.n spec.source_shape) spec.marking_eq
      simpa only [marker, BoundaryMarking.symm_reversing] using h
    have reverse : RankTenInput.validateMarkedStep q p rfl marker undo = .ok result.symm := by
      apply result.symm.validateMarkedStep_eq_ok hq hp rfl same
      intro x
      rw [RankTenBoundaryCoordinates.contracted_cast_of_eq result.symm_target spec.source_shape,
        RankTenBoundaryCoordinates.contracted_cast_of_eq result.symm_source spec.target_shape,
        RankTenInput.symm_pullbackEquiv]
      have h := spec.action (result.pullbackEquiv.symm x)
      rw [LinearEquiv.apply_symm_apply] at h
      rw [← h]
      -- The checker sees a linear map, while the inverse law is for the equivalence.
      change L.symm (p.reflectedPullback f size rays _) = _
      rw [← p.reflectedPullbackEquiv_toLinearMap f size rays]
      exact L.symm_apply_apply _
    let back := q.reflectedPresentation p.fan size.symm (p.fan.reflectedRays_twice size rays).symm
    have restore (b : PresentationShape) (shape : b = p) (count : b.n = q.n)
        (map : b.LatticeCoordinates →ₗ[ℤ] q.LatticeCoordinates) (agrees : HEq map undo) :
        RankTenInput.validateMarkedStep q b count ⟨.reversing, ⟨0, q.history.base_pos⟩⟩
          map = .ok result.symm := by
      subst b
      rw [eq_of_heq agrees]
      exact reverse
    have succeeds : Fan.validate q.fan.reflectedRays = .ok p.fan :=
      (congrArg Fan.validate (p.fan.reflectedRays_twice size rays)).trans (Fan.validate_complete p.fan.smoothCycle)
    rw [spec.target_shape]
    unfold reverseOrientationRankTen
    split
    · rename_i error failed
      rw [succeeds] at failed
      contradiction
    · rename_i b found
      have eq := Except.ok.inj (found.symm.trans succeeds)
      subst b
      exact congrArg (fun check => check.mapError EquivalenceError.invalidPullback)
        (restore back (p.reflectedPresentation_twice f size rays) rfl _ (p.reflectedPullback_twice f size rays))

/-- A boundary rotation preserves the direction and records the requested shift. -/
theorem rotateBoundaryRankTen_marking {p : PresentationShape} {shift : Fin p.n} {result : RankTenInput}
    (checked : p.rotateBoundaryRankTen shift = .ok result) :
    HEq result.marking (⟨.preserving, shift⟩ : BoundaryMarking p.n) := by
  dsimp only [rotateBoundaryRankTen] at checked
  split at checked
  · exact (RankTenInput.validateMarkedStep_spec (Except.eq_ok_of_mapError_eq_ok checked)).marking_eq
  · cases checked

/-- A checked boundary rotation is inverted by the opposite shift in the ordinary interpreter. -/
theorem rotateBoundaryRankTen_inverse {p : PresentationShape} {shift : Fin p.n} {result : RankTenInput}
    (checked : p.rotateBoundaryRankTen shift = .ok result) :
    haveI := shift.neZero
    ∃ undo : Fin result.target.shape.n, undo.val = (-shift).val ∧
      result.target.shape.rotateBoundaryRankTen undo = .ok result.symm := by
  have := shift.neZero
  unfold rotateBoundaryRankTen at checked
  cases decoded : p.history.rotate shift with
  | none =>
    rw [decoded] at checked
    contradiction
  | some r =>
    rw [decoded] at checked
    let q := p.rotatedPresentation r
    have tested : (RankTenInput.validateMarkedStep p q rfl (⟨.preserving, shift⟩ : BoundaryMarking p.n)
        LinearMap.id) = .ok result := Except.eq_ok_of_mapError_eq_ok checked
    let spec := RankTenInput.validateMarkedStep_spec tested
    let undo : Fin result.target.shape.n := finCongr (congrArg PresentationShape.n spec.target_shape).symm (-shift)
    have opposite : HEq result.symm.marking (⟨.preserving, -shift⟩ : BoundaryMarking q.n) := by
      have marking := result.symm_marking (congrArg PresentationShape.n spec.source_shape) spec.marking_eq
      rw [BoundaryMarking.symm_preserving] at marking
      exact marking
    have hs : result.symm.source.shape = q := (congrArg RankTenBoundaryCoordinates.shape result.symm_source).trans spec.target_shape
    have ht : result.symm.target.shape = p := (congrArg RankTenBoundaryCoordinates.shape result.symm_target).trans spec.source_shape
    have inverse : RankTenInput.validateMarkedStep q p rfl ⟨.preserving, -shift⟩ LinearMap.id =
        .ok result.symm := by
      apply result.symm.validateMarkedStep_eq_ok hs ht rfl opposite
      intro x
      rw [RankTenBoundaryCoordinates.contracted_cast_of_eq result.symm_target spec.source_shape,
        RankTenBoundaryCoordinates.contracted_cast_of_eq result.symm_source spec.target_shape,
        RankTenInput.symm_pullbackEquiv]
      have h := spec.action (result.pullbackEquiv.symm x)
      rw [LinearEquiv.apply_symm_apply] at h
      exact h.symm
    obtain ⟨back, replayed, restored, closed⟩ := r.rotate_neg
    have restoreShape := rotatedPresentation_inverse p r back restored closed
    have restoreOffset : q.rayOfVertex back.origin = p.offset :=
      Fin.ext (congrArg (fun shape : PresentationShape => shape.offset.val) restoreShape)
    have restoreCheck {cycle : Boundary.Cycle p.n} (history : Boundary.History p.n cycle)
        (size : cycle.vertices.length = p.fan.rays.size) (offset : Fin p.fan.rays.size)
        (same : (⟨cycle, history⟩ : Σ c : Boundary.Cycle p.n, Boundary.History p.n c) = ⟨p.cycle, p.history⟩)
        (origin : offset = p.offset) :
        RankTenInput.validateMarkedStep q ⟨p.fan, p.labels, p.n, cycle, history, size, offset⟩
          rfl ⟨.preserving, -shift⟩ LinearMap.id = .ok result.symm := by
      obtain ⟨sameCycle, sameHistory⟩ := Sigma.mk.inj_iff.mp same
      subst cycle
      have exactHistory := eq_of_heq sameHistory
      subst history offset
      exact inverse
    have reverse : q.rotateBoundaryRankTen (-shift) = .ok result.symm := by
      unfold rotateBoundaryRankTen
      rw [show q.history.rotate (-shift) = some back from replayed]
      exact congrArg (fun checked => checked.mapError EquivalenceError.invalidPullback)
        (restoreCheck back.history _ (q.rayOfVertex back.origin) restored restoreOffset)
    refine ⟨undo, rfl, ?_⟩
    have transport (shape : PresentationShape) (eq : shape = q) :
        shape.rotateBoundaryRankTen (finCongr (congrArg PresentationShape.n eq).symm (-shift)) =
          q.rotateBoundaryRankTen (-shift) := by
      subst shape
      rfl
    exact (transport result.target.shape spec.target_shape).trans reverse

/-- Check the structural action of an oriented change of frame. -/
def reframeStructural (source : Boundary.ValidatedPresentation) (A : Matrix (Fin 2) (Fin 2) ℤ) :
    Except EquivalenceError {step : StructuralInput // step.source = source} := do
  let p := source.shape
  if unit : A.det = 1 then
    match hf : Fan.validate (p.fan.rays.map (Fan.frameRay A)) with
    | .error error => throw (.badFan error)
    | .ok fan =>
      let frame := p.fan.frameChangeOfMap fan A unit (Fan.validate_rays hf)
      let step := frameStructuralStep source frame
      return ⟨step.input, step.restriction.source_eq⟩
  else
    throw .badFrameDeterminant

/-- The general frame checker recognizes a specified unimodular image. -/
theorem reframeStructural_eq (source : Boundary.ValidatedPresentation) (f : Fan)
    (A : Matrix (Fin 2) (Fin 2) ℤ) (unit : A.det = 1)
    (rays : f.rays = source.shape.fan.rays.map (Fan.frameRay A)) :
    let step := frameStructuralStep source (source.shape.fan.frameChangeOfMap f A unit rays)
    reframeStructural source A = .ok ⟨step.input, step.restriction.source_eq⟩ := by
  have accepted : Fan.validate (source.shape.fan.rays.map (Fan.frameRay A)) = .ok f := by
    rw [← rays]
    exact Fan.validate_complete f.smoothCycle
  unfold reframeStructural
  dsimp only
  rw [dite_eq_left unit]
  split
  · rename_i err checked
    rw [accepted] at checked
    cases checked
  · rename_i fan checked
    have same := Except.ok.inj (checked.symm.trans accepted)
    subst fan
    rfl

/-- Compute the specified-lattice restriction of a label permutation. -/
def relabelStructuralStep (source : Boundary.ValidatedPresentation) (σ : Equiv.Perm (Fin source.shape.labels.size)) :
    StructuralInput.AuxiliaryRestriction source (source.shape.relabelShape σ) (source.shape.relabelPullback σ)
      ⟨.preserving, ⟨0, source.shape.history.base_pos⟩⟩ := by
  let p := source.shape
  let q := p.relabelShape σ
  let labels := p.relabelIndices σ
  have transported (i : Fin q.labels.size) : q.charge i = p.charge (labels i) := by
    change p.fan.rays[q.labels[i]] = p.fan.rays[p.labels[labels i]]
    exact congrArg (fun u : Fin p.fan.rays.size => p.fan.rays[u]) (p.relabel_label σ i)
  have charges : q.HasRankTwoCharges := by
    obtain ⟨i, j, independent⟩ := source.chargesRankTwo
    refine ⟨labels.symm i, labels.symm j, ?_⟩
    rw [transported, transported, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    exact independent
  have dim := congrArg (p.fan.rays.size - 2 + ·) (show q.labels.size = p.labels.size from Array.size_ofFn)
  refine StructuralInput.ofMarkedAuxiliary source charges (p.relabelPullback σ) (p.relabelPullback_pairing σ)
    dim rfl rfl rfl ?_
  intro i
  have h : q.rayOfVertex (finCongr (congrArg List.length (show q.cycle.vertices = p.cycle.vertices from rfl)).symm i) =
      p.rayOfVertex i := p.relabel_rayOfVertex σ i
  rw [h]
  exact p.relabelPullback_boundary σ (p.rayOfVertex i)

/-- Read a label permutation from the finite serialization and apply its structural action. -/
def relabelStructural (source : Boundary.ValidatedPresentation) (permutation : Array ℕ) :
    Except EquivalenceError {step : StructuralInput // step.source = source} := do
  let σ ← source.shape.decodeLabelPermutation permutation
  let step := relabelStructuralStep source σ
  return ⟨step.input, step.restriction.source_eq⟩

theorem relabelStructural_eq (source : Boundary.ValidatedPresentation) (σ : Equiv.Perm (Fin source.shape.labels.size)) :
    let step := relabelStructuralStep source σ
    relabelStructural source (Array.ofFn fun i => (σ i).val) = .ok ⟨step.input, step.restriction.source_eq⟩ := by
  unfold relabelStructural
  simp only [decodeLabelPermutation_ofFn, bind, Except.bind, pure, Except.pure]

/-- Successful relabeling recovers the permutation and its action on the marked presentation. -/
theorem relabelStructural_spec (S : Boundary.ValidatedPresentation) (order : Array ℕ)
    (out : {a : StructuralInput // a.source = S}) (checked : PresentationShape.relabelStructural S order = .ok out) :
    ∃ (σ : Equiv.Perm (Fin S.shape.labels.size)),
      order = Array.ofFn (fun i => (σ i).val) ∧
      out = ⟨(PresentationShape.relabelStructuralStep S σ).input,
        (PresentationShape.relabelStructuralStep S σ).restriction.source_eq⟩ := by
  unfold PresentationShape.relabelStructural at checked
  cases decoded : S.shape.decodeLabelPermutation order with
  | error err => simp only [decoded, bind, Except.bind] at checked; cases checked
  | ok σ =>
    simp only [decoded, bind, Except.bind, pure, Except.pure] at checked
    refine ⟨σ, ?_, (Except.ok.inj checked).symm⟩
    unfold PresentationShape.decodeLabelPermutation at decoded
    split at decoded
    · rename_i size
      dsimp only at decoded
      split at decoded
      · rename_i bounds
        split at decoded
        · rename_i distinct
          simp only [pure, Except.pure] at decoded
          cases decoded
          apply Array.ext
          · simpa only [Array.size_ofFn] using size
          · intro i hi hj
            rw [Array.getElem_ofFn]
            let f (j : Fin S.shape.labels.size) : Fin S.shape.labels.size :=
              ⟨order[j.val]'(size.symm ▸ j.isLt), bounds j⟩
            have injective : Function.Injective f := fun a b eq => distinct a b eq
            let j : Fin S.shape.labels.size := ⟨i, size ▸ hi⟩
            exact (congrArg Fin.val (Equiv.permOfInjective_apply f injective j)).symm
        · cases decoded
      · cases decoded
    · cases decoded

/-- Check the structural action of reversing the boundary orientation. -/
def reverseOrientationStructural (source : Boundary.ValidatedPresentation) :
    Except EquivalenceError {step : StructuralInput // step.source = source} := do
  let p := source.shape
  match hf : Fan.validate p.fan.reflectedRays with
  | .error err => throw (.badFan err)
  | .ok fan =>
    have size : p.fan.rays.size = fan.rays.size := Eq.symm <|
      (congrArg Array.size (Fan.validate_rays hf)).trans p.fan.reflectedRays_size
    have rays := Fan.validate_rays hf
    let q := p.reflectedPresentation fan size rays
    let L : q.LatticeCoordinates →ₗ[ℤ] p.LatticeCoordinates :=
      p.reflectedPullback fan size rays
    let step ← (StructuralInput.validateAuxiliaryMove source q rfl
      ⟨.reversing, ⟨0, p.history.base_pos⟩⟩ L).mapError .invalidStructure
    return ⟨step.val, step.property.1⟩

/-- Successful reversal reflects the fan and restricts the induced generator reindexing. -/
theorem reverseOrientationStructural_spec (S : Boundary.ValidatedPresentation)
    (out : {a : StructuralInput // a.source = S})
    (checked : PresentationShape.reverseOrientationStructural S = .ok out) :
    ∃ (f : Fan) (size : S.shape.fan.rays.size = f.rays.size) (rays : f.rays = S.shape.fan.reflectedRays),
      out.val.RestrictsAuxiliaryMap S (S.shape.reflectedPresentation f size rays)
        ⟨.reversing, ⟨0, S.shape.history.base_pos⟩⟩ (S.shape.reflectedPullback f size rays) := by
  let p := S.shape
  have := p.offset.neZero
  unfold PresentationShape.reverseOrientationStructural at checked
  dsimp only at checked
  split at checked
  · cases checked
  · rename_i f hf
    let size : p.fan.rays.size = f.rays.size := ((congrArg Array.size (Fan.validate_rays hf)).trans p.fan.reflectedRays_size).symm
    have rays := Fan.validate_rays hf
    let q := p.reflectedPresentation f size rays
    let L := p.reflectedPullback f size rays
    change (do let res ← (StructuralInput.validateAuxiliaryMove S q rfl
                  ⟨.reversing, ⟨0, p.history.base_pos⟩⟩ L).mapError PresentationShape.EquivalenceError.invalidStructure
               pure (⟨res.val, res.property.1⟩ : {a : StructuralInput // a.source = S})) = _ at checked
    cases checkedStep : StructuralInput.validateAuxiliaryMove S q rfl
        ⟨.reversing, ⟨0, p.history.base_pos⟩⟩ L with
    | error err => simp only [checkedStep, Except.mapError, bind, Except.bind] at checked; cases checked
    | ok res =>
      simp only [checkedStep, Except.mapError, bind, Except.bind, pure, Except.pure] at checked
      cases Except.ok.inj checked
      exact ⟨f, size, rays,
        StructuralInput.validateAuxiliaryMove_sound checkedStep⟩

/-- Check rotation of the ray array while retaining the marked boundary. -/
@[expose] def rotateRaysStructural (source : Boundary.ValidatedPresentation) (shift : Fin source.shape.fan.rays.size) :
    {step : StructuralInput // step.source = source} :=
  let step := frameStructuralStep source (source.shape.fan.rotateRaysFrame shift)
  ⟨step.input, step.restriction.source_eq⟩

/-- Check the structural action of changing the boundary origin. -/
def rotateBoundaryStructural (source : Boundary.ValidatedPresentation) (shift : Fin source.shape.n) :
    Except EquivalenceError {step : StructuralInput // step.source = source} := do
  let p := source.shape
  let some rotated := p.history.rotate shift | throw .badBoundaryShift
  let step ← (StructuralInput.validateAuxiliaryMove source (p.rotatedPresentation rotated) rfl
    ⟨.preserving, shift⟩ LinearMap.id).mapError .invalidStructure
  return ⟨step.val, step.property.1⟩

/-- Successful origin rotation restricts the identity of the unchanged auxiliary lattice. -/
theorem rotateBoundaryStructural_spec (S : Boundary.ValidatedPresentation) (shift : Fin S.shape.n)
    (out : {a : StructuralInput // a.source = S})
    (checked : PresentationShape.rotateBoundaryStructural S shift = .ok out) :
    ∃ (r : S.shape.history.Rotation shift),
      out.val.RestrictsAuxiliaryMap S (S.shape.rotatedPresentation r) ⟨.preserving, shift⟩ LinearMap.id := by
  let p := S.shape
  unfold PresentationShape.rotateBoundaryStructural at checked
  cases rotated : p.history.rotate shift with
  | none => simp only [p, rotated] at checked; cases checked
  | some r =>
    simp only [p, rotated] at checked
    cases checkedStep : StructuralInput.validateAuxiliaryMove S (p.rotatedPresentation r) rfl
        ⟨.preserving, shift⟩ LinearMap.id with
    | error err => simp only [p, checkedStep, Except.mapError, bind, Except.bind] at checked; cases checked
    | ok res =>
      simp only [p, checkedStep, Except.mapError, bind, Except.bind, pure, Except.pure] at checked
      cases Except.ok.inj checked
      exact ⟨r, StructuralInput.validateAuxiliaryMove_sound checkedStep⟩

/-- Rotation succeeds on every validated presentation and retains the prescribed signed marking. -/
theorem rotateBoundaryStructural_succeeds (source : Boundary.ValidatedPresentation) (shift : Fin source.shape.n) :
    ∃ action, rotateBoundaryStructural source shift = .ok action ∧
      HEq action.val.marking (⟨.preserving, shift⟩ : BoundaryMarking source.shape.n) ∧ action.val.Admissible := by
  let p := source.shape
  obtain ⟨r, found⟩ := Option.isSome_iff_exists.mp (p.history.rotate_isSome shift)
  let aligned := rotatedReindex p shift r
  have charges : (p.rotatedPresentation r).HasRankTwoCharges := source.chargesRankTwo
  obtain ⟨step, checked⟩ := StructuralInput.validateAuxiliaryMove_of_reindexing source charges rfl _
    aligned.pullback aligned.pairing aligned.dimension aligned.rename aligned.minimum aligned.history aligned.boundary
  refine ⟨⟨step.input, step.restriction.source_eq⟩, ?_, step.restriction.marking_eq, step.admissible_of_numericalMonoid aligned.numerical⟩
  unfold rotateBoundaryStructural
  change (show Except EquivalenceError {a : StructuralInput // a.source = source} from do
    let some r := p.history.rotate shift | throw EquivalenceError.badBoundaryShift
    let step ← (StructuralInput.validateAuxiliaryMove source (p.rotatedPresentation r) rfl
      ⟨.preserving, shift⟩ LinearMap.id).mapError EquivalenceError.invalidStructure
    return ⟨step.val, step.property.1⟩) = _
  rw [found]
  have exactCheck : StructuralInput.validateAuxiliaryMove source (p.rotatedPresentation r) rfl
      ⟨.preserving, shift⟩ LinearMap.id = .ok ⟨step.input, step.restriction.source_eq, step.restriction.target_shape⟩ := checked
  simp only [exactCheck, Except.mapError, bind, Except.bind, pure, Except.pure]

/-- Reflection succeeds on every validated presentation and reverses the directed boundary. -/
theorem reverseOrientationStructural_succeeds (source : Boundary.ValidatedPresentation) :
    ∃ action, reverseOrientationStructural source = .ok action ∧
      HEq action.val.marking (⟨.reversing, ⟨0, source.shape.history.base_pos⟩⟩ :
        BoundaryMarking source.shape.n) ∧ action.val.Admissible := by
  unfold reverseOrientationStructural
  dsimp only
  split
  · rename_i err checked
    rw [Fan.validate_complete source.shape.fan.reflectedRays_smooth] at checked
    cases checked
  · rename_i fan hf
    let p := source.shape
    have rays := Fan.validate_rays hf
    let size : p.fan.rays.size = fan.rays.size :=
      ((congrArg Array.size rays).trans p.fan.reflectedRays_size).symm
    let q := p.reflectedPresentation fan size rays
    let aligned := reflectedReindex p fan size rays
    have charges := p.reflectedPresentation_hasRankTwoCharges fan size rays source.chargesRankTwo
    obtain ⟨step, checked⟩ := StructuralInput.validateAuxiliaryMove_of_reindexing source charges rfl _
      aligned.pullback aligned.pairing aligned.dimension aligned.rename aligned.minimum aligned.history aligned.boundary
    refine ⟨⟨step.input, step.restriction.source_eq⟩, ?_, step.restriction.marking_eq, step.admissible_of_numericalMonoid aligned.numerical⟩
    have exactCheck : StructuralInput.validateAuxiliaryMove source q rfl
        ⟨.reversing, ⟨0, p.history.base_pos⟩⟩ (p.reflectedPullback fan size rays) =
        .ok ⟨step.input, step.restriction.source_eq, step.restriction.target_shape⟩ := by
      rw [← p.reflectedPullbackEquiv_toLinearMap fan size rays]
      exact checked
    change (show Except EquivalenceError {a : StructuralInput // a.source = source} from do
      let step ← (StructuralInput.validateAuxiliaryMove source q rfl
        ⟨.reversing, ⟨0, p.history.base_pos⟩⟩
        (p.reflectedPullback fan size rays)).mapError EquivalenceError.invalidStructure
      return ⟨step.val, step.property.1⟩) = _
    simp only [exactCheck, Except.mapError, bind, Except.bind, pure, Except.pure]

end ClusterFactorization.PresentationShape
