/-
Copyright (c) 2026 The ClusterFactorization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ClusterFactorization contributors
-/

module

public import ClusterFactorization.Algebra.Cluster.Factorization.Input.Basic
public import ClusterFactorization.Combinatorics.Graph.Cycle.Addresses

import ClusterFactorization.Geometry.Toric.Algebraic.Lattice.Boundary.Coordinates.Restriction

/-! # Changing the insertion order of a decorated boundary -/

public section

namespace ClusterFactorization.PresentationShape

open Boundary

/-- A failure of the finite check for changing the recorded insertion order. -/
inductive HistoryOrderError
  | invalidHistory (error : History.InputError)
  | differentLeaves
  | invalidPullback (error : InputError)
  | invalidStructure (error : StructuralInput.Error)
  deriving DecidableEq, Repr

private structure HistoryOrder (p : PresentationShape) where
  cycle : Cycle p.n
  history : History p.n cycle
  leaves : history.addressed.leaves = p.history.addressed.leaves

private theorem HistoryOrder.length_eq {p : PresentationShape} (order : HistoryOrder p) :
    order.cycle.vertices.length = p.cycle.vertices.length :=
  order.history.addressed.length_eq.symm.trans
    ((congrArg List.length order.leaves).trans p.history.addressed.length_eq)

private abbrev HistoryOrder.shape {p : PresentationShape} (order : HistoryOrder p) : PresentationShape :=
  ⟨p.fan, p.labels, p.n, order.cycle, order.history, order.length_eq.trans p.cycle_length, p.offset⟩

private theorem HistoryOrder.rayOfVertex {p : PresentationShape} (order : HistoryOrder p)
    (j : Fin order.cycle.vertices.length) :
    order.shape.rayOfVertex j = p.rayOfVertex (finCongr order.length_eq j) := by
  apply Fin.ext
  rw [PresentationShape.rayOfVertex_val, PresentationShape.rayOfVertex_val]
  rfl

private theorem HistoryOrder.minimalId {p : PresentationShape} (order : HistoryOrder p)
    (j : Fin order.cycle.vertices.length) :
    order.cycle.vertices[j].minimalId p.n = p.cycle.vertices[finCongr order.length_eq j].minimalId p.n := by
  have tags : order.cycle.vertices.map (Vertex.minimalId p.n) = p.cycle.vertices.map (Vertex.minimalId p.n) := by
    rw [← order.history.addressed_minimalIds, ← p.history.addressed_minimalIds, order.leaves]
  have hj : j.val < (order.cycle.vertices.map (Vertex.minimalId p.n)).length := by
    rw [List.length_map]
    exact j.isLt
  have atPosition := getElem_congr tags (i := j.val) (j := j.val) rfl hj
  change (order.cycle.vertices[j.val]'j.isLt).minimalId p.n =
    (p.cycle.vertices[j.val]'(order.length_eq ▸ j.isLt)).minimalId p.n
  simpa only [List.getElem_map] using atPosition

private theorem HistoryOrder.toRaw {p : PresentationShape} (order : HistoryOrder p) :
    order.shape.toRaw = { p.toRaw with nodeHistory := order.history.edgeIndices.toArray } := by
  have cycleMap : order.shape.toRaw.finalCycleMap = p.toRaw.finalCycleMap := by
    change (Array.ofFn fun j => (order.shape.rayOfVertex j).val) =
      Array.ofFn (fun j => (p.rayOfVertex j).val)
    apply Array.ext (by simp only [Array.size_ofFn]; exact order.length_eq)
    intro i hi hj
    let j : Fin order.cycle.vertices.length := ⟨i, by simpa only [Array.size_ofFn] using hi⟩
    simp only [Array.getElem_ofFn]
    exact congrArg Fin.val (order.rayOfVertex j)
  change RawPresentation.mk p.fan.rays (p.labels.map Fin.val) p.n order.history.edgeIndices.toArray
    order.shape.toRaw.finalCycleMap = _
  rw [cycleMap]
  rfl

private theorem HistoryOrder.inserted_iff {p : PresentationShape} (order : HistoryOrder p)
    (j : Fin order.cycle.vertices.length) :
    p.n ≤ order.cycle.vertices[j].id ↔ p.n ≤ p.cycle.vertices[finCongr order.length_eq j].id := by
  simp only [← Vertex.minimalId_eq_none_iff, order.minimalId]

private theorem HistoryOrder.insertedBoundarySpan {p : PresentationShape} (order : HistoryOrder p) :
    order.shape.insertedBoundarySpan = p.insertedBoundarySpan := by
  unfold PresentationShape.insertedBoundarySpan
  congr 1
  ext x
  simp only [Set.mem_ofPred_eq, List.mem_map, List.mem_filter, PresentationShape.markedBoundaryClasses,
    decide_eq_true_eq, List.mem_finRange, true_and]
  constructor
  · rintro ⟨v, ⟨⟨j, rfl⟩, inserted⟩, rfl⟩
    refine ⟨_, ⟨⟨finCongr order.length_eq j, rfl⟩, (order.inserted_iff j).mp inserted⟩, ?_⟩
    change p.boundaryClass (p.rayOfVertex (finCongr order.length_eq j)) =
      order.shape.boundaryClass (order.shape.rayOfVertex j)
    rw [order.rayOfVertex]
    rfl
  · rintro ⟨v, ⟨⟨j, rfl⟩, inserted⟩, rfl⟩
    let i := (finCongr order.length_eq).symm j
    have back : finCongr order.length_eq i = j := (finCongr order.length_eq).apply_symm_apply j
    refine ⟨_, ⟨⟨i, rfl⟩, (order.inserted_iff i).mpr ?_⟩, ?_⟩
    · show p.n ≤ p.cycle.vertices[finCongr order.length_eq i].id
      exact (congrArg (fun k : Fin p.cycle.vertices.length => p.cycle.vertices[k].id) back).symm ▸ inserted
    · change order.shape.boundaryClass (order.shape.rayOfVertex i) = p.boundaryClass (p.rayOfVertex j)
      rw [order.rayOfVertex, back]
      rfl

private def decodeHistoryOrder (p : PresentationShape) (steps : Array ℕ) :
    Except HistoryOrderError (HistoryOrder p) := do
  let ⟨cycle, history⟩ ← (History.validate p.n steps).mapError .invalidHistory
  if leaves : history.addressed.leaves = p.history.addressed.leaves then
    return ⟨cycle, history, leaves⟩
  else
    .error .differentLeaves

/-- Check and replay a new insertion order for the same marked subdivision trees. -/
def reorderHistory (p : PresentationShape) (steps : Array ℕ) : Except HistoryOrderError ValidInput := do
  let order ← p.decodeHistoryOrder steps
  (ValidInput.validatePreservingStep p order.shape rfl LinearMap.id).mapError .invalidPullback

/-- Change the insertion order using the general specified lattices. -/
def reorderHistoryStructural (source : ValidatedPresentation) (steps : Array ℕ) :
    Except HistoryOrderError {step : StructuralInput // step.source = source} := do
  let p := source.shape
  let order ← p.decodeHistoryOrder steps
  let step ← (StructuralInput.validateAuxiliaryMove source order.shape rfl
    ⟨.preserving, ⟨0, p.history.base_pos⟩⟩ LinearMap.id).mapError .invalidStructure
  return ⟨step.val, step.property.1⟩

private theorem HistoryOrder.spans {p : PresentationShape} (order : HistoryOrder p) {d e : ℕ}
    {s : Coordinates p d} {t : Coordinates order.shape e}
    (source : Boundary.coordinates p = .ok ⟨d, s⟩) (target : Boundary.coordinates order.shape = .ok ⟨e, t⟩) :
    t.exceptionalSpan.map (LinearEquiv.refl ℤ p.LatticeCoordinates).toLinearMap = s.exceptionalSpan := by
  change t.exceptionalSpan.map (LinearMap.id : p.LatticeCoordinates →ₗ[ℤ] p.LatticeCoordinates) = s.exceptionalSpan
  rw [Submodule.map_id, Coordinates.exceptionalSpan_eq target, order.insertedBoundarySpan,
    Coordinates.exceptionalSpan_eq source]

private theorem HistoryOrder.pairing {p : PresentationShape} (order : HistoryOrder p)
    (x y : order.shape.LatticeCoordinates) :
    (p.fan.gram p.labels.size).toBilin'
      ((LinearEquiv.refl ℤ p.LatticeCoordinates) x) ((LinearEquiv.refl ℤ p.LatticeCoordinates) y) =
      (order.shape.fan.gram order.shape.labels.size).toBilin' x y := by
  rfl

private def HistoryOrder.restriction {p : PresentationShape} (order : HistoryOrder p) {d e : ℕ}
    {s : Coordinates p d} {t : Coordinates order.shape e}
    (source : Boundary.coordinates p = .ok ⟨d, s⟩) (target : Boundary.coordinates order.shape = .ok ⟨e, t⟩) :=
  s.restrictEquivalenceOfSpan t (LinearEquiv.refl ℤ p.LatticeCoordinates) order.pairing
    (order.spans source target)

private theorem HistoryOrder.restriction_boundaryAt {p : PresentationShape} (order : HistoryOrder p) {d e : ℕ}
    {s : Coordinates p d} {t : Coordinates order.shape e}
    (source : Boundary.coordinates p = .ok ⟨d, s⟩) (target : Boundary.coordinates order.shape = .ok ⟨e, t⟩)
    (i : Fin p.n) : (order.restriction source target).val (t.boundaryAt i) = s.boundaryAt i := by
  have mem : (i.val, t.boundaryAt i) ∈ t.boundary := by
    rw [coordinates_boundary_eq target]
    exact List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩
  obtain ⟨j, hj, projection⟩ := t.boundary_from_projection _ mem
  have tag : order.cycle.vertices[j].minimalId p.n = some i.val :=
    (Vertex.minimalId_eq_some_iff _ _).mpr ⟨hj ▸ i.isLt, hj⟩
  have original := (order.minimalId j).symm.trans tag
  have id := ((Vertex.minimalId_eq_some_iff _ _).mp original).2
  change t.projection (order.shape.boundaryClass (order.shape.rayOfVertex j)) = t.boundaryAt i at projection
  rw [← projection]
  refine (Coordinates.restrictEquivalenceOfSpan_projection s t (LinearEquiv.refl ℤ p.LatticeCoordinates)
    order.pairing (order.spans source target) _).trans ?_
  change s.projection (order.shape.boundaryClass (order.shape.rayOfVertex j)) = _
  rw [order.rayOfVertex]
  exact Coordinates.boundary_projection source _ i id

private theorem HistoryOrder.structuralStep (source : ValidatedPresentation) (order : HistoryOrder source.shape)
    (t : Coordinates order.shape source.rank)
    (computed : Boundary.coordinates order.shape = .ok ⟨source.rank, t⟩) :
    ∃ step : StructuralInput.AuxiliaryRestriction source order.shape
        (LinearEquiv.refl ℤ source.shape.LatticeCoordinates) ⟨.preserving, ⟨0, source.shape.history.base_pos⟩⟩,
      reorderHistoryStructural source order.history.edgeIndices.toArray = .ok ⟨step.input, step.source_eq⟩ := by
  let R := order.restriction source.contraction_eq computed
  have pairing (x y : Fin source.rank → ℤ) :
      source.contracted.gram.toBilin' (R.val x) (R.val y) = t.gram.toBilin' x y := by
    rw [← source.contracted.pairing, R.property, R.property]
    exact t.pairing x y
  let marking : BoundaryMarking source.shape.n := ⟨.preserving, ⟨0, source.shape.history.base_pos⟩⟩
  have boundary (i : Fin order.shape.n) :
      R.val (t.boundaryAt i) = source.contracted.boundaryAt (marking.vertices (finCongr rfl i)) := by
    rw [BoundaryMarking.vertices_preserving_zero]
    exact order.restriction_boundaryAt source.contraction_eq computed i
  have charges : order.shape.HasRankTwoCharges := source.chargesRankTwo
  obtain ⟨step, seen⟩ := StructuralInput.validateAuxiliaryMove_ofEquiv source charges rfl marking
    (LinearEquiv.refl ℤ _) t computed R.val pairing boundary R.property
  refine ⟨step, ?_⟩
  unfold reorderHistoryStructural decodeHistoryOrder
  dsimp only
  rw [order.history.validate_edgeIndices]
  simp only [Except.mapError, bind, Except.bind, dite_eq_left order.leaves, pure, Except.pure]
  change ((StructuralInput.validateAuxiliaryMove source order.shape rfl marking LinearMap.id).mapError
    HistoryOrderError.invalidStructure).bind _ = _
  rw [show (LinearMap.id : source.shape.LatticeCoordinates →ₗ[ℤ] source.shape.LatticeCoordinates) =
    (LinearEquiv.refl ℤ _).toLinearMap from rfl, seen]
  rfl

private def HistoryOrder.step (source : CoordinateData) (order : HistoryOrder source.shape)
    (target : CoordinateData) (shape : target.shape = order.shape) :
    ValidInput.AuxiliaryStep (q := order.shape) (LinearEquiv.refl ℤ source.shape.LatticeCoordinates) ⟨source, rfl⟩ := by
  let p := source.shape
  let q := order.shape
  let t : Coordinates order.shape 10 := shape ▸ target.contracted
  have computed (z : PresentationShape) (hz : target.shape = z) :
      Boundary.coordinates z = .ok ⟨10, (hz ▸ target.contracted : Coordinates z 10)⟩ := by
    subst z
    exact target.contraction_eq
  let R := order.restriction source.contraction_eq (computed q shape)
  have hn : target.shape.n = source.shape.n :=
    (congrArg PresentationShape.n shape).trans (show order.shape.n = source.shape.n from rfl)
  let marking : BoundaryMarking source.shape.n := ⟨.preserving, ⟨0, source.shape.history.base_pos⟩⟩
  have hpair (x y : Fin 10 → ℤ) :
      source.contracted.gram.toBilin' (R.val x) (R.val y) = target.contracted.gram.toBilin' x y := by
    rw [← source.contracted.pairing, R.property, R.property]
    exact (t.pairing x y).trans (congrArg (fun A => A.toBilin' x y) (target.contracted.gram_castShape shape))
  have hboundary (i : Fin target.shape.n) :
      R.val (target.boundary i) = source.boundary (marking.vertices (finCongr hn i)) := by
    rw [BoundaryMarking.vertices_preserving_zero, ← source.boundaryAt_eq]
    have atTarget (z : PresentationShape) (hz : target.shape = z) :
        (hz ▸ target.contracted : Coordinates z 10).boundaryAt (finCongr (congrArg PresentationShape.n hz) i) =
          target.boundary i := by
      subst z
      exact target.boundaryAt_eq _
    rw [← atTarget q shape]
    exact order.restriction_boundaryAt source.contraction_eq (computed q shape) (finCongr hn i)
  let action := ValidInput.ofLinearEquiv source target hn marking R.val hpair hboundary
  have hs : action.source = source := ValidInput.ofLinearEquiv_source
  have ht : action.target = target := ValidInput.ofLinearEquiv_target
  have hm : action.HasIdentityMarking := by
    unfold ValidInput.HasIdentityMarking
    have chosen : HEq action.marking marking := ValidInput.ofLinearEquiv_marking
    exact eq_of_heq (chosen.trans (BoundaryMarking.heq_of_fields
      (congrArg (fun d : CoordinateData => d.shape.n) hs.symm) rfl rfl))
  refine ⟨action, hs, (congrArg CoordinateData.shape ht).trans shape, hm, ?_⟩
  intro x
  rw [CoordinateData.contracted_cast_of_eq ht shape, ValidInput.ofLinearEquiv_pullbackEquiv]
  exact (R.property x).symm

private theorem HistoryOrder.step_reorders (source : CoordinateData) (order : HistoryOrder source.shape)
    (target : CoordinateData) (shape : target.shape = order.shape) :
    source.shape.reorderHistory order.history.edgeIndices.toArray = .ok (order.step source target shape).input := by
  let result := order.step source target shape
  have validated : ValidInput.validatePreservingStep source.shape order.shape rfl LinearMap.id = .ok result.input := by
    apply result.input.validatePreservingStep_eq_ok (congrArg CoordinateData.shape result.source_eq)
      result.target_shape rfl result.marking_eq LinearMap.id
    intro x
    rw [CoordinateData.contracted_cast_of_eq result.source_eq rfl]
    exact result.embedding_apply x
  unfold reorderHistory decodeHistoryOrder
  rw [order.history.validate_edgeIndices]
  simp only [Except.mapError, bind, Except.bind, dite_eq_left order.leaves, pure, Except.pure]
  exact congrArg (fun check => check.mapError HistoryOrderError.invalidPullback) validated

private theorem transportHistoryRecord {n m : ℕ} (size : n = m)
    (h : Σ c : Cycle n, History n c) :
    let k : Σ c : Cycle m, History m c := size ▸ h
    k.2.edgeIndices = h.2.edgeIndices ∧ k.2.addressed.leaves = h.2.addressed.leaves := by
  subst m
  exact ⟨rfl, rfl⟩

private def HistoryOrder.toShape (p q : PresentationShape)
    (raw : { p.toRaw with nodeHistory := q.toRaw.nodeHistory } = q.toRaw)
    (leaves : q.history.addressed.leaves = p.history.addressed.leaves) :
    { order : HistoryOrder p // order.shape = q ∧ order.history.edgeIndices = q.history.edgeIndices } := by
  let size : q.n = p.n := (congrArg RawPresentation.n raw).symm
  let h : Σ c : Cycle q.n, History q.n c := ⟨q.cycle, q.history⟩
  let k : Σ c : Cycle p.n, History p.n c := size ▸ h
  have hk := transportHistoryRecord size h
  let order : HistoryOrder p := ⟨k.1, k.2, hk.2.trans leaves⟩
  have eq : order.shape = q := by
    apply PresentationShape.toRaw_injective
    rw [order.toRaw]
    exact (congrArg (fun steps => { p.toRaw with nodeHistory := steps }) (congrArg List.toArray hk.1)).trans raw
  exact ⟨order, eq, hk.1⟩

/-- Independently replay the target history and recover the restriction of the
identity on the decorated fan's auxiliary lattice. -/
theorem reorderHistoryStructural_toShape (source target : ValidatedPresentation)
    (raw : { source.shape.toRaw with nodeHistory := target.shape.toRaw.nodeHistory } = target.shape.toRaw)
    (leaves : target.shape.history.addressed.leaves = source.shape.history.addressed.leaves)
    (fan : target.shape.fan = source.shape.fan) (labels : target.shape.labels.size = source.shape.labels.size) :
    let L := Eq.ndrec (motive := fun f => target.shape.LatticeCoordinates ≃ₗ[ℤ] f.Coordinates source.shape.labels.size)
      (LinearEquiv.cast (R := ℤ) (M := target.shape.fan.Coordinates) labels) fan
    ∃ step : StructuralInput.AuxiliaryRestriction source target.shape L
        ⟨.preserving, ⟨0, source.shape.history.base_pos⟩⟩,
      reorderHistoryStructural source target.shape.toRaw.nodeHistory = .ok ⟨step.input, step.source_eq⟩ := by
  let endpoint := HistoryOrder.toShape source.shape target.shape raw leaves
  let order := endpoint.val
  have rank : target.rank = source.rank := by
    rw [source.rank_eq, target.rank_eq, ← endpoint.property.1]
  have coords (q : PresentationShape) (d : ℕ) (hq : target.shape = q) (hd : target.rank = d) :
      ∃ t : Coordinates q d, Boundary.coordinates q = .ok ⟨d, t⟩ := by
    subst q d
    exact ⟨target.contracted, target.contraction_eq⟩
  obtain ⟨t, computed⟩ := coords order.shape source.rank endpoint.property.1.symm rank
  obtain ⟨step, seen⟩ := order.structuralStep source t computed
  have mapped (q : PresentationShape) (shape : order.shape = q)
      (fan : q.fan = source.shape.fan) (labels : q.labels.size = source.shape.labels.size) :
      ∃ out : StructuralInput.AuxiliaryRestriction source q
          (Eq.ndrec (motive := fun f => q.LatticeCoordinates ≃ₗ[ℤ] f.Coordinates source.shape.labels.size)
            (LinearEquiv.cast (R := ℤ) (M := q.fan.Coordinates) labels) fan)
          ⟨.preserving, ⟨0, source.shape.history.base_pos⟩⟩, out.input = step.input := by
    subst q
    exact ⟨step, rfl⟩
  obtain ⟨out, input⟩ := mapped target.shape endpoint.property.1 fan labels
  refine ⟨out, ?_⟩
  change reorderHistoryStructural source target.shape.history.edgeIndices.toArray = _
  rw [← endpoint.property.2, seen]
  exact congrArg Except.ok (Subtype.ext input.symm)

/-- Two checked histories with the same ordered leaves and the same decorated fan
are related by the history move with identity auxiliary action. -/
def reorderHistory_toShape {p : PresentationShape} (source : {c : CoordinateData // c.shape = p})
    (target : CoordinateData)
    (raw : { p.toRaw with nodeHistory := target.shape.toRaw.nodeHistory } = target.shape.toRaw)
    (leaves : target.shape.history.addressed.leaves = p.history.addressed.leaves)
    (sameFan : target.shape.fan = p.fan) (labelCount : target.shape.labels.size = p.labels.size) :
    {step : ValidInput.AuxiliaryStep (p := p) (q := target.shape)
        (Eq.ndrec (motive := fun f => target.shape.LatticeCoordinates ≃ₗ[ℤ] f.Coordinates p.labels.size)
          (LinearEquiv.cast (R := ℤ) (M := target.shape.fan.Coordinates) labelCount) sameFan) source //
      source.val.shape.reorderHistory target.shape.toRaw.nodeHistory = .ok step.input } := by
  obtain ⟨source, sourceEq⟩ := source
  subst p
  let endpoint := HistoryOrder.toShape source.shape target.shape raw leaves
  let order := endpoint.val
  have eq : order.shape = target.shape := endpoint.property.1
  have certificate := order.step_reorders source target eq.symm
  change source.shape.reorderHistory order.history.edgeIndices.toArray = _ at certificate
  rw [endpoint.property.2] at certificate
  let castStep (q : PresentationShape)
      (h : q = order.shape) (hFan : q.fan = source.shape.fan) (hCount : q.labels.size = source.shape.labels.size) :
      {step : ValidInput.AuxiliaryStep (q := q)
          (Eq.ndrec (motive := fun f => q.LatticeCoordinates ≃ₗ[ℤ] f.Coordinates source.shape.labels.size)
            (LinearEquiv.cast (R := ℤ) (M := q.fan.Coordinates) hCount) hFan) ⟨source, rfl⟩ //
        step.input = (order.step source target eq.symm).input } := by
    subst q
    exact ⟨order.step source target eq.symm, rfl⟩
  let out := castStep target.shape eq.symm sameFan labelCount
  exact ⟨out.val, certificate.trans (congrArg Except.ok out.property.symm)⟩

end ClusterFactorization.PresentationShape
