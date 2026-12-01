/-
Copyright (c) 2026 The ClusterFactorization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ClusterFactorization contributors
-/

module

public import ClusterFactorization.Algebra.Cluster.Factorization.Input.Basic
public import ClusterFactorization.Combinatorics.Graph.Cycle.Addresses
public import ClusterFactorization.Geometry.Toric.Algebraic.Fan.Marked.Contraction

import ClusterFactorization.Geometry.Toric.Algebraic.Lattice.Boundary.Coordinates.Restriction

/-! # Changing the insertion order of a decorated boundary -/

public section

namespace ClusterFactorization.PresentationShape

open Boundary

/-- A failure of the finite check for changing the recorded insertion order. -/
inductive HistoryOrderError
  | invalidHistory (error : History.InputError)
  | differentLeaves
  | invalidPullback (error : RankTenInputError)
  | invalidStructure (error : StructuralInput.Error)
  deriving DecidableEq, Repr

/-- A new insertion history with the same ordered boundary addresses. -/
structure HistoryOrder (p : PresentationShape) where
  cycle : Cycle p.n
  history : History p.n cycle
  leaves : history.addressed.leaves = p.history.addressed.leaves

/-- Matching leaf addresses give equal lengths of the two cycles. -/
theorem HistoryOrder.length_eq {p : PresentationShape} (order : HistoryOrder p) :
    order.cycle.vertices.length = p.cycle.vertices.length :=
  order.history.addressed.length_eq.symm.trans
    ((congrArg List.length order.leaves).trans p.history.addressed.length_eq)

/-- Change the history while retaining the fan, labels and origin. -/
abbrev HistoryOrder.shape {p : PresentationShape} (order : HistoryOrder p) : PresentationShape :=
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

/-- Reordering insertions permutes the rays that are contracted. -/
theorem HistoryOrder.contractionRays_perm {p : PresentationShape} (order : HistoryOrder p) :
    order.shape.contractionRays.Perm p.contractionRays := by
  apply (List.perm_ext_iff_of_nodup order.shape.contractionRays_nodup p.contractionRays_nodup).mpr
  intro u
  simp only [mem_contractionRays_iff]
  let e := finCongr order.length_eq
  have named (i : Fin order.cycle.vertices.length) :
      order.shape.fan.rays[order.shape.rayOfVertex i] = p.fan.rays[p.rayOfVertex (e i)] :=
    congrArg (fun j : Fin p.fan.rays.size => p.fan.rays[j]) (order.rayOfVertex i)
  constructor
  · rintro ⟨i, inserted, eq⟩
    exact ⟨e i, (order.inserted_iff i).mp inserted, (named i).symm.trans eq⟩
  · rintro ⟨j, inserted, eq⟩
    let i := e.symm j
    have same := e.apply_symm_apply j
    refine ⟨i, (order.inserted_iff i).mpr ?_, (named i).trans ?_⟩
    · exact (congrArg (fun k : Fin p.cycle.vertices.length => p.cycle.vertices[k].id) same).symm ▸ inserted
    · exact (congrArg (fun k : Fin p.cycle.vertices.length => p.fan.rays[p.rayOfVertex k]) same).trans eq

private def decodeHistoryOrder (p : PresentationShape) (steps : Array ℕ) :
    Except HistoryOrderError (HistoryOrder p) := do
  let ⟨cycle, history⟩ ← (History.validate p.n steps).mapError .invalidHistory
  if leaves : history.addressed.leaves = p.history.addressed.leaves then
    return ⟨cycle, history, leaves⟩
  else
    .error .differentLeaves

private theorem decodeHistoryOrder_serializes {p : PresentationShape} {steps : Array ℕ}
    {order : HistoryOrder p} (checked : p.decodeHistoryOrder steps = .ok order) :
    order.history.edgeIndices.toArray = steps := by
  unfold decodeHistoryOrder at checked
  cases decoded : History.validate p.n steps with
  | error err => simp only [decoded, Except.mapError, bind, Except.bind] at checked; cases checked
  | ok result =>
    obtain ⟨cycle, history⟩ := result
    simp only [decoded, Except.mapError, bind, Except.bind] at checked
    split at checked
    · simp only [pure, Except.pure] at checked
      cases checked
      exact History.validate_serializes decoded
    · cases checked

/-- Check and replay a new insertion order for the same marked subdivision trees. -/
def reorderHistoryRankTen (p : PresentationShape) (steps : Array ℕ) : Except HistoryOrderError RankTenInput := do
  let order ← p.decodeHistoryOrder steps
  (RankTenInput.validatePreservingStep p order.shape rfl LinearMap.id).mapError .invalidPullback

/-- Change the insertion order using the general specified lattices. -/
def reorderHistoryStructural (source : ValidatedPresentation) (steps : Array ℕ) :
    Except HistoryOrderError {step : StructuralInput // step.source = source} := do
  let p := source.shape
  let order ← p.decodeHistoryOrder steps
  let step ← (StructuralInput.validateAuxiliaryMove source order.shape rfl
    ⟨.preserving, ⟨0, p.history.base_pos⟩⟩ LinearMap.id).mapError .invalidStructure
  return ⟨step.val, step.property.1⟩

/-- A successful reordering changes only the order of the contracted rays and acts by restriction of the identity. -/
theorem reorderHistoryStructural_spec (S : ValidatedPresentation) (steps : Array ℕ)
    (out : {a : StructuralInput // a.source = S})
    (checked : PresentationShape.reorderHistoryStructural S steps = .ok out) :
    ∃ (o : HistoryOrder S.shape), o.history.edgeIndices.toArray = steps ∧
      out.val.RestrictsAuxiliaryMap S o.shape ⟨.preserving, ⟨0, S.shape.history.base_pos⟩⟩ LinearMap.id := by
  let p := S.shape
  unfold PresentationShape.reorderHistoryStructural at checked
  cases decoded : p.decodeHistoryOrder steps with
  | error err => simp only [p, decoded, bind, Except.bind] at checked; cases checked
  | ok o =>
    change (do let order ← p.decodeHistoryOrder steps
               let result ← (StructuralInput.validateAuxiliaryMove S order.shape rfl
                 ⟨.preserving, ⟨0, p.history.base_pos⟩⟩ LinearMap.id).mapError .invalidStructure
               pure (⟨result.val, result.property.1⟩ : {a : StructuralInput // a.source = S})) = _ at checked
    simp only [decoded, bind, Except.bind] at checked
    cases checkedStep : StructuralInput.validateAuxiliaryMove S o.shape rfl
        ⟨.preserving, ⟨0, p.history.base_pos⟩⟩ LinearMap.id with
    | error err => simp only [checkedStep, Except.mapError] at checked; cases checked
    | ok res =>
      simp only [checkedStep, Except.mapError, pure, Except.pure] at checked
      cases Except.ok.inj checked
      exact ⟨o, decodeHistoryOrder_serializes decoded, StructuralInput.validateAuxiliaryMove_sound checkedStep⟩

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
      reorderHistoryStructural source order.history.edgeIndices.toArray = .ok ⟨step.input, step.restriction.source_eq⟩ := by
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

private def HistoryOrder.step (source : RankTenBoundaryCoordinates) (order : HistoryOrder source.shape)
    (target : RankTenBoundaryCoordinates) (shape : target.shape = order.shape) :
    RankTenInput.AuxiliaryStep (q := order.shape) (LinearEquiv.refl ℤ source.shape.LatticeCoordinates) ⟨source, rfl⟩ := by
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
  let action := RankTenInput.ofLinearEquiv source target hn marking R.val hpair hboundary
  have hs : action.source = source := RankTenInput.ofLinearEquiv_source
  have ht : action.target = target := RankTenInput.ofLinearEquiv_target
  have hm : action.HasIdentityMarking := by
    unfold RankTenInput.HasIdentityMarking
    have chosen : HEq action.marking marking := RankTenInput.ofLinearEquiv_marking
    exact eq_of_heq (chosen.trans (BoundaryMarking.heq_of_fields
      (congrArg (fun d : RankTenBoundaryCoordinates => d.shape.n) hs.symm) rfl rfl))
  refine ⟨action, hs, (congrArg RankTenBoundaryCoordinates.shape ht).trans shape, hm, ?_⟩
  intro x
  rw [RankTenBoundaryCoordinates.contracted_cast_of_eq ht shape, RankTenInput.ofLinearEquiv_pullbackEquiv]
  exact (R.property x).symm

private theorem HistoryOrder.step_reorders (source : RankTenBoundaryCoordinates) (order : HistoryOrder source.shape)
    (target : RankTenBoundaryCoordinates) (shape : target.shape = order.shape) :
    source.shape.reorderHistoryRankTen order.history.edgeIndices.toArray = .ok (order.step source target shape).input := by
  let result := order.step source target shape
  have validated : RankTenInput.validatePreservingStep source.shape order.shape rfl LinearMap.id = .ok result.input := by
    apply result.input.validatePreservingStep_eq_ok (congrArg RankTenBoundaryCoordinates.shape result.source_eq)
      result.target_shape rfl result.marking_eq LinearMap.id
    intro x
    rw [RankTenBoundaryCoordinates.contracted_cast_of_eq result.source_eq rfl]
    exact result.embedding_apply x
  unfold reorderHistoryRankTen decodeHistoryOrder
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
      reorderHistoryStructural source target.shape.toRaw.nodeHistory = .ok ⟨step.input, step.restriction.source_eq⟩ := by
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
def reorderHistoryRankTen_toShape {p : PresentationShape} (source : {c : RankTenBoundaryCoordinates // c.shape = p})
    (target : RankTenBoundaryCoordinates)
    (raw : { p.toRaw with nodeHistory := target.shape.toRaw.nodeHistory } = target.shape.toRaw)
    (leaves : target.shape.history.addressed.leaves = p.history.addressed.leaves)
    (sameFan : target.shape.fan = p.fan) (labelCount : target.shape.labels.size = p.labels.size) :
    {step : RankTenInput.AuxiliaryStep (p := p) (q := target.shape)
        (Eq.ndrec (motive := fun f => target.shape.LatticeCoordinates ≃ₗ[ℤ] f.Coordinates p.labels.size)
          (LinearEquiv.cast (R := ℤ) (M := target.shape.fan.Coordinates) labelCount) sameFan) source //
      source.val.shape.reorderHistoryRankTen target.shape.toRaw.nodeHistory = .ok step.input } := by
  obtain ⟨source, sourceEq⟩ := source
  subst p
  let endpoint := HistoryOrder.toShape source.shape target.shape raw leaves
  let order := endpoint.val
  have eq : order.shape = target.shape := endpoint.property.1
  have certificate := order.step_reorders source target eq.symm
  change source.shape.reorderHistoryRankTen order.history.edgeIndices.toArray = _ at certificate
  rw [endpoint.property.2] at certificate
  let castStep (q : PresentationShape)
      (h : q = order.shape) (hFan : q.fan = source.shape.fan) (hCount : q.labels.size = source.shape.labels.size) :
      {step : RankTenInput.AuxiliaryStep (q := q)
          (Eq.ndrec (motive := fun f => q.LatticeCoordinates ≃ₗ[ℤ] f.Coordinates source.shape.labels.size)
            (LinearEquiv.cast (R := ℤ) (M := q.fan.Coordinates) hCount) hFan) ⟨source, rfl⟩ //
        step.input = (order.step source target eq.symm).input } := by
    subst q
    exact ⟨order.step source target eq.symm, rfl⟩
  let out := castStep target.shape eq.symm sameFan labelCount
  exact ⟨out.val, certificate.trans (congrArg Except.ok out.property.symm)⟩

end ClusterFactorization.PresentationShape
