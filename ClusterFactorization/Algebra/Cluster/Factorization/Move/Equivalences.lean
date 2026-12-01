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
  | invalidStructure (error : StructuralInput.Error)
  deriving DecidableEq, Repr

/-- Renumber the labels without changing the fan and marked boundary. -/
@[expose] def relabelShape (p : PresentationShape) (σ : Equiv.Perm (Fin p.labels.size)) : PresentationShape :=
  { p with labels := Array.ofFn (fun i => p.labels[σ i]) }

@[expose] def relabelIndices (p : PresentationShape) (σ : Equiv.Perm (Fin p.labels.size)) :
    Fin (p.relabelShape σ).labels.size ≃ Fin p.labels.size :=
  (finCongr (Array.size_ofFn (f := fun i => p.labels[σ i]))).trans σ

theorem relabelIndices_apply (p : PresentationShape) (σ : Equiv.Perm (Fin p.labels.size))
    (i : Fin (p.relabelShape σ).labels.size) :
    p.relabelIndices σ i = σ (finCongr Array.size_ofFn i) := rfl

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

/-- Check the structural action of an oriented change of frame. -/
def reframeStructural (source : Boundary.ValidatedPresentation) (A : Matrix (Fin 2) (Fin 2) ℤ) :
    Except EquivalenceError {step : StructuralInput // step.source = source} := do
  let p := source.shape
  if unit : A.det = 1 then
    match hf : Fan.validate (p.fan.rays.map (ClusterFactorization.frameRay A)) with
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
    (rays : f.rays = source.shape.fan.rays.map (ClusterFactorization.frameRay A)) :
    let step := frameStructuralStep source (source.shape.fan.frameChangeOfMap f A unit rays)
    reframeStructural source A = .ok ⟨step.input, step.restriction.source_eq⟩ := by
  have accepted : Fan.validate (source.shape.fan.rays.map (ClusterFactorization.frameRay A)) = .ok f := by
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
    obtain ⟨i, j, independent⟩ := p.hasRankTwoCharges_iff.mp source.chargesRankTwo
    apply q.hasRankTwoCharges_iff.mpr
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
    cases checkedStep : StructuralInput.validateAuxiliaryMove S q rfl
        ⟨.reversing, ⟨0, p.history.base_pos⟩⟩ L with
    | error err =>
      dsimp only [q, p, L] at checkedStep
      simp only [checkedStep, Except.mapError, bind, Except.bind] at checked
      cases checked
    | ok res =>
      dsimp only [q, p, L] at checkedStep
      simp only [checkedStep, Except.mapError, bind, Except.bind, pure, Except.pure] at checked
      cases Except.ok.inj checked
      exact ⟨f, size, rays,
        StructuralInput.validateAuxiliaryMove_sound checkedStep⟩

/-- Rechecking the reflected presentation recovers the inverse contracted action. -/
theorem reverseOrientationStructural_inverse {source : Boundary.ValidatedPresentation}
    {out : {a : StructuralInput // a.source = source}}
    (checked : reverseOrientationStructural source = .ok out) :
    reverseOrientationStructural out.val.target = .ok ⟨out.val.symm, rfl⟩ := by
  obtain ⟨f, size, rays, spec⟩ := reverseOrientationStructural_spec source out checked
  let p := source.shape
  let q := p.reflectedPresentation f size rays
  let marking : BoundaryMarking p.n := ⟨.reversing, ⟨0, p.history.base_pos⟩⟩
  let L := p.reflectedPullbackEquiv f size rays
  have forward : out.val.RestrictsAuxiliaryMap source q marking L.toLinearMap := by
    rw [p.reflectedPullbackEquiv_toLinearMap]
    exact spec
  have fanCheck : Fan.validate out.val.target.shape.fan.reflectedRays = .ok p.fan := by
    rw [spec.target_shape]
    -- The reflected presentation records f as its fan.
    change Fan.validate f.reflectedRays = .ok p.fan
    rw [p.fan.reflectedRays_twice size rays]
    exact Fan.validate_complete p.fan.smoothCycle
  have reverseData (t : PresentationShape) (eq : t = q) (size' : t.fan.rays.size = p.fan.rays.size)
      (rays' : p.fan.rays = t.fan.reflectedRays) :
      t.reflectedPresentation p.fan size' rays' = p ∧
      HEq (t.reflectedPullback p.fan size' rays') L.symm.toLinearMap ∧
      HEq (⟨.reversing, ⟨0, t.history.base_pos⟩⟩ : BoundaryMarking t.n) marking.symm := by
    subst t
    refine ⟨p.reflectedPresentation_twice f size rays, p.reflectedPullback_twice f size rays, ?_⟩
    rw [BoundaryMarking.symm_reversing]
    rfl
  unfold reverseOrientationStructural
  dsimp only
  split
  · rename_i err failure
    rw [fanCheck] at failure
    cases failure
  · rename_i fan success
    have same := Except.ok.inj (success.symm.trans fanCheck)
    subst fan
    let size' : out.val.target.shape.fan.rays.size = p.fan.rays.size :=
      ((congrArg Array.size (Fan.validate_rays success)).trans out.val.target.shape.fan.reflectedRays_size).symm
    let rays' := Fan.validate_rays success
    obtain ⟨restored, inverse, signed⟩ := reverseData out.val.target.shape spec.target_shape size' rays'
    have recovered := forward.validateInverse restored rfl _ signed _ inverse
    simp only [recovered, Except.mapError, bind, Except.bind, pure, Except.pure]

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

/-- Rotating back by the negative shift recovers the inverse contracted action. -/
theorem rotateBoundaryStructural_inverse {source : Boundary.ValidatedPresentation} {shift : Fin source.shape.n}
    {out : {a : StructuralInput // a.source = source}}
    (checked : rotateBoundaryStructural source shift = .ok out) :
    haveI := shift.neZero
    ∃ undo : Fin out.val.target.shape.n, undo.val = (-shift).val ∧
      rotateBoundaryStructural out.val.target undo = .ok ⟨out.val.symm, rfl⟩ := by
  have := shift.neZero
  obtain ⟨r, spec⟩ := rotateBoundaryStructural_spec source shift out checked
  let p := source.shape
  let q := p.rotatedPresentation r
  let marking : BoundaryMarking p.n := ⟨.preserving, shift⟩
  let L := LinearEquiv.refl ℤ p.LatticeCoordinates
  have forward : out.val.RestrictsAuxiliaryMap source q marking L.toLinearMap := spec
  let opposite (t : PresentationShape) (eq : t = q) : Fin t.n :=
    finCongr (congrArg PresentationShape.n eq).symm (-shift)
  have reverseData (t : PresentationShape) (eq : t = q) :
      ∃ back : t.history.Rotation (opposite t eq),
        t.history.rotate (opposite t eq) = some back ∧ t.rotatedPresentation back = p ∧
        HEq (⟨.preserving, opposite t eq⟩ : BoundaryMarking t.n) marking.symm ∧
        HEq (LinearMap.id : (t.rotatedPresentation back).LatticeCoordinates →ₗ[ℤ] t.LatticeCoordinates)
          L.symm.toLinearMap := by
    subst t
    obtain ⟨back, replayed, restored, closed⟩ := r.rotate_neg
    refine ⟨back, replayed, rotatedPresentation_inverse p r back restored closed, ?_, HEq.rfl⟩
    rw [BoundaryMarking.symm_preserving]
    rfl
  let undo := opposite out.val.target.shape spec.target_shape
  obtain ⟨back, replayed, restored, signed, inverse⟩ := reverseData out.val.target.shape spec.target_shape
  refine ⟨undo, rfl, ?_⟩
  have recovered := forward.validateInverse restored rfl _ signed _ inverse
  simp only [rotateBoundaryStructural, undo, replayed, recovered, Except.mapError, bind, Except.bind, pure, Except.pure]

/-- Rotation succeeds on every validated presentation and retains the prescribed signed marking. -/
theorem rotateBoundaryStructural_succeeds (source : Boundary.ValidatedPresentation) (shift : Fin source.shape.n) :
    ∃ action, rotateBoundaryStructural source shift = .ok action ∧
      HEq action.val.marking (⟨.preserving, shift⟩ : BoundaryMarking source.shape.n) ∧ action.val.Admissible := by
  let p := source.shape
  obtain ⟨r, found⟩ := Option.isSome_iff_exists.mp (p.history.rotate_isSome shift)
  let aligned := rotatedReindex p shift r
  have charges : (p.rotatedPresentation r).HasRankTwoCharges :=
    (p.rotatedPresentation r).hasRankTwoCharges_iff.mpr (p.hasRankTwoCharges_iff.mp source.chargesRankTwo)
  obtain ⟨step, checked⟩ := StructuralInput.validateAuxiliaryMove_of_reindexing source charges rfl _
    aligned.pullback aligned.pairing aligned.dimension aligned.rename aligned.minimum aligned.history aligned.boundary
  refine ⟨⟨step.input, step.restriction.source_eq⟩, ?_, step.restriction.marking_eq, step.admissible_of_numericalMonoid aligned.numerical⟩
  unfold rotateBoundaryStructural
  simp only [p, found]
  have exactCheck : StructuralInput.validateAuxiliaryMove source (p.rotatedPresentation r) rfl
      ⟨.preserving, shift⟩ LinearMap.id = .ok ⟨step.input, step.restriction.source_eq, step.restriction.target_shape⟩ := checked
  dsimp only [p] at exactCheck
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
    dsimp only [q, p] at exactCheck
    simp only [exactCheck, Except.mapError, bind, Except.bind, pure, Except.pure]

end ClusterFactorization.PresentationShape
