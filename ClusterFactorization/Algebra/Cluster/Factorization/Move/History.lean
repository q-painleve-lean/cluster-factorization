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

/-- Check and replay a new insertion order for the same marked subdivision trees. -/
def reorderHistory (p : PresentationShape) (steps : Array ℕ) : Except HistoryOrderError ValidInput := do
  let ⟨cycle, history⟩ ← (History.validate p.n steps).mapError .invalidHistory
  if leaves : history.addressed.leaves = p.history.addressed.leaves then
    let order : HistoryOrder p := ⟨cycle, history, leaves⟩
    (ValidInput.validatePreservingStep p order.shape rfl LinearMap.id).mapError .invalidPullback
  else
    .error .differentLeaves

private theorem boundary_at_cast (data : CoordinateData) {q : PresentationShape} (shape : data.shape = q)
    (i : Fin data.shape.n) :
    ∃ j : Fin q.cycle.vertices.length, q.cycle.vertices[j].id = i.val ∧
      (shape ▸ data.contracted : Coordinates q 10).projection (q.boundaryClass (q.rayOfVertex j)) =
        data.boundary i := by
  subst q
  have mem : (i.val, data.boundary i) ∈ data.contracted.boundary := by
    rw [data.boundary_eq]
    exact List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩
  exact data.contracted.boundary_from_projection _ mem

private def HistoryOrder.step (source : CoordinateData) (order : HistoryOrder source.shape)
    (target : CoordinateData) (shape : target.shape = order.shape) :
    ValidInput.AuxiliaryStep (q := order.shape) (LinearEquiv.refl ℤ source.shape.LatticeCoordinates) ⟨source, rfl⟩ := by
  let p := source.shape
  let q := order.shape
  let t : Coordinates order.shape 10 := shape ▸ target.contracted
  let L : q.LatticeCoordinates ≃ₗ[ℤ] p.LatticeCoordinates := LinearEquiv.refl ℤ _
  have pairing (x y : q.LatticeCoordinates) :
      (p.fan.gram p.labels.size).toBilin' (L x) (L y) = (q.fan.gram q.labels.size).toBilin' x y := rfl
  have atTarget (z : PresentationShape) (hz : target.shape = z) :
      (hz ▸ target.contracted : Coordinates z 10).exceptionalSpan = z.insertedBoundarySpan := by
    subst z
    exact target.exceptionalSpan_eq
  have spans : t.exceptionalSpan.map L.toLinearMap = source.contracted.exceptionalSpan := by
    change t.exceptionalSpan.map (LinearMap.id : p.LatticeCoordinates →ₗ[ℤ] p.LatticeCoordinates) = _
    rw [Submodule.map_id, atTarget q shape, order.insertedBoundarySpan, source.exceptionalSpan_eq]
  let R := source.contracted.restrictEquivalenceOfSpan t L pairing spans
  have hn : target.shape.n = source.shape.n :=
    (congrArg PresentationShape.n shape).trans (show order.shape.n = source.shape.n from rfl)
  let marking : BoundaryMarking source.shape.n := ⟨.preserving, ⟨0, source.shape.history.base_pos⟩⟩
  have hpair (x y : Fin 10 → ℤ) :
      source.contracted.gram.toBilin' (R.val x) (R.val y) = target.contracted.gram.toBilin' x y := by
    rw [← source.contracted.pairing, R.property, R.property, pairing, t.pairing,
      target.contracted.gram_castShape shape]
  have hboundary (i : Fin target.shape.n) :
      R.val (target.boundary i) = source.boundary (marking.vertices (finCongr hn i)) := by
    rw [BoundaryMarking.vertices_preserving_zero]
    obtain ⟨j, hj, projection⟩ := boundary_at_cast target shape i
    change q.cycle.vertices[j].id = i.val at hj
    have small : i.val < p.n := hn ▸ i.isLt
    have tag : q.cycle.vertices[j].minimalId p.n = some i.val :=
      (Vertex.minimalId_eq_some_iff _ _).mpr ⟨hj ▸ small, hj⟩
    have original := (order.minimalId j).symm.trans tag
    have hId := ((Vertex.minimalId_eq_some_iff _ _).mp original).2
    rw [← projection, source.contracted.restrictEquivalenceOfSpan_projection t L pairing spans]
    change source.contracted.projection (q.boundaryClass (q.rayOfVertex j)) =
      source.boundary (finCongr hn i)
    rw [order.rayOfVertex]
    exact source.boundary_projection (finCongr order.length_eq j) (finCongr hn i) hId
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
  unfold reorderHistory
  rw [order.history.validate_edgeIndices]
  change (if leaves : order.history.addressed.leaves = source.shape.history.addressed.leaves then _ else _) = _
  rw [dite_eq_left order.leaves]
  exact congrArg (fun check => check.mapError HistoryOrderError.invalidPullback) validated

private theorem transportHistoryRecord {n m : ℕ} (size : n = m)
    (h : Σ c : Cycle n, History n c) :
    let k : Σ c : Cycle m, History m c := size ▸ h
    k.2.edgeIndices = h.2.edgeIndices ∧ k.2.addressed.leaves = h.2.addressed.leaves := by
  subst m
  exact ⟨rfl, rfl⟩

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
  let size : target.shape.n = source.shape.n := (congrArg RawPresentation.n raw).symm
  let h : Σ c : Cycle target.shape.n, History target.shape.n c := ⟨target.shape.cycle, target.shape.history⟩
  let k : Σ c : Cycle source.shape.n, History source.shape.n c := size ▸ h
  have hk := transportHistoryRecord size h
  let order : HistoryOrder source.shape := ⟨k.1, k.2, hk.2.trans leaves⟩
  have eq : order.shape = target.shape := by
    apply PresentationShape.toRaw_injective
    rw [order.toRaw]
    exact (congrArg (fun steps => { source.shape.toRaw with nodeHistory := steps }) (congrArg List.toArray hk.1)).trans raw
  have certificate := order.step_reorders source target eq.symm
  change source.shape.reorderHistory order.history.edgeIndices.toArray = _ at certificate
  rw [show order.history.edgeIndices = target.shape.history.edgeIndices from hk.1] at certificate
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
