/-
Copyright (c) 2026 The ClusterFactorization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ClusterFactorization contributors
-/

module

public import ClusterFactorization.Algebra.Cluster.Factorization.Descent.Plane.Rigidity

/-! # Replaying the recovered terminal frame and labeling -/

public section

namespace ClusterFactorization.Descent.PlaneState

private theorem frameLabelCount (s : PlaneState) (one : s.degree = 1) :
    (s.synchronized.sourceSide.target.shape.inFrame (s.terminalFrame one)).labels.size =
      s.synchronized.targetSide.target.shape.labels.size := by
  have count := Fintype.card_congr (s.labelEquiv one)
  simp only [Fintype.card_fin] at count
  exact ((s.synchronized.sourceSide.target.shape).inFrame_labelCount _).trans count.symm

/-- The permutation of the framed source labels, read in target order. -/
def terminalLabelPermutation (s : PlaneState) (one : s.degree = 1) :
    Equiv.Perm (Fin (s.synchronized.sourceSide.target.shape.inFrame (s.terminalFrame one)).labels.size) :=
  let p := s.synchronized.sourceSide.target.shape
  (finCongr (s.frameLabelCount one)).trans <|
    (s.labelEquiv one).trans (finCongr (p.inFrame_labelCount (s.terminalFrame one)).symm)

/-- The actual decorated presentation produced by the terminal frame and label moves. -/
@[expose] def terminalShape (s : PlaneState) (one : s.degree = 1) : PresentationShape :=
  (s.synchronized.sourceSide.target.shape.inFrame (s.terminalFrame one)).relabelShape (s.terminalLabelPermutation one)

/-- The number of labels agrees with the synchronized target. -/
theorem terminalShape_labelCount (s : PlaneState) (one : s.degree = 1) :
    (s.terminalShape one).labels.size = s.synchronized.targetSide.target.shape.labels.size :=
  Array.size_ofFn.trans (s.frameLabelCount one)

private theorem terminalLabelIndex (s : PlaneState) (one : s.degree = 1)
    (i : Fin s.synchronized.targetSide.target.shape.labels.size) :
    let p := s.synchronized.sourceSide.target.shape
    let e := s.terminalFrame one
    let m := p.inFrame e
    let σ := s.terminalLabelPermutation one
    finCongr (p.inFrame_labelCount e)
      (m.relabelIndices σ (finCongr (s.terminalShape_labelCount one).symm i)) = s.labelEquiv one i := by
  let p := s.synchronized.sourceSide.target.shape
  let e := s.terminalFrame one
  let m := p.inFrame e
  let σ := s.terminalLabelPermutation one
  let a : (s.terminalShape one).labels.size = m.labels.size := Array.size_ofFn
  let b := s.frameLabelCount one
  let c := p.inFrame_labelCount e
  let h := s.terminalShape_labelCount one
  have inputIndex : finCongr b (finCongr a (finCongr h.symm i)) = i := Fin.ext rfl
  have outputIndex (j : Fin p.labels.size) : finCongr c (finCongr c.symm j) = j := Fin.ext rfl
  change finCongr c (finCongr c.symm (s.labelEquiv one (finCongr b (finCongr a (finCongr h.symm i))))) = _
  rw [inputIndex, outputIndex]

/-- The terminal moves give exactly the target's ordered label rays. -/
theorem terminalShape_labels (s : PlaneState) (one : s.degree = 1) :
    (s.terminalShape one).labels = s.synchronized.targetSide.target.shape.labels := by
  let w := s.synchronized
  let p := w.sourceSide.target.shape
  let q := w.targetSide.target.shape
  let e := s.terminalFrame one
  let m := p.inFrame e
  let σ := s.terminalLabelPermutation one
  let t := s.terminalShape one
  let size := s.terminalShape_labelCount one
  apply Array.ext size
  intro n ht hq
  let i : Fin q.labels.size := ⟨n, hq⟩
  let j : Fin t.labels.size := finCongr size.symm i
  let k := m.relabelIndices σ j
  have first := m.relabel_label σ j
  have second := p.inFrame_label e k
  have last := s.labelEquiv_support one i
  have index := s.terminalLabelIndex one i
  change finCongr (p.inFrame_labelCount e) k = s.labelEquiv one i at index
  change e.rays m.labels[k] = p.labels[finCongr (p.inFrame_labelCount e) k] at second
  have rays : e.rays = w.rayEquiv := s.terminalFrame_rays one
  let sourceLabel (u : Fin p.labels.size) := p.labels[u.val]'u.isLt
  have support : e.rays m.labels[k] = e.rays q.labels[i] := by
    calc
      _ = sourceLabel (finCongr (p.inFrame_labelCount e) k) := second
      _ = sourceLabel (s.labelEquiv one i) := congrArg sourceLabel index
      _ = w.rayEquiv q.labels[i] := last
      _ = e.rays q.labels[i] := congrArg (fun F => F q.labels[i]) rays.symm
  change t.labels[j] = q.labels[i]
  exact first.trans (e.rays.injective support)

/-- The frame and label steps used at a degree-one endpoint of the descent. -/
def terminalWord (s : PlaneState) (one : s.degree = 1) : List Move :=
  Move.frameWord (s.terminalFrame one) ++ [.relabel (Array.ofFn fun i => (s.terminalLabelPermutation one i).val)]

/-- The composite auxiliary pullback of the two terminal frame moves and the label permutation. -/
def terminalPullback (s : PlaneState) (one : s.degree = 1) :
    (s.terminalShape one).LatticeCoordinates ≃ₗ[ℤ] s.synchronized.sourceSide.target.shape.LatticeCoordinates :=
  let p := s.synchronized.sourceSide.target.shape
  let e := s.terminalFrame one
  ((p.inFrame e).relabelPullback (s.terminalLabelPermutation one)).trans (p.inFramePullback e)

/-- Coordinate transport by the terminal moves agrees with the given residual isometry. -/
theorem terminalPullback_eq (s : PlaneState) (one : s.degree = 1) :
    let w := s.synchronized
    let f := w.targetSide.target.shape.fan
    (LinearEquiv.cast (R := ℤ) (M := f.Coordinates) (s.terminalShape_labelCount one).symm).trans
      (s.terminalPullback one) = w.pullback := by
  let w := s.synchronized
  let p := w.sourceSide.target.shape
  let q := w.targetSide.target.shape
  let e := s.terminalFrame one
  let m := p.inFrame e
  let σ := s.terminalLabelPermutation one
  let t := s.terminalShape one
  let h := s.terminalShape_labelCount one
  let C : q.LatticeCoordinates ≃ₗ[ℤ] t.LatticeCoordinates :=
    LinearEquiv.cast (R := ℤ) (M := q.fan.Coordinates) h.symm
  let A := p.inFramePullback e
  let B : t.LatticeCoordinates ≃ₗ[ℤ] m.LatticeCoordinates := m.relabelPullback σ
  have composite (x : t.LatticeCoordinates) : s.terminalPullback one x = A (B x) := by
    unfold terminalPullback
    rfl
  apply LinearEquiv.toLinearMap_injective
  rw [s.terminalFrame_pullback one]
  apply (Pi.basisFun ℤ (q.fan.RemainingRay ⊕ Fin q.labels.size)).ext
  intro k
  rw [Pi.basisFun_apply, Fan.reindexCoordinates_single]
  cases k with
  | inl j =>
    change s.terminalPullback one (C (Pi.single (.inl j) 1)) =
      p.fan.reduce p.labels.size (Pi.single (.inl (e.rays j.val)) 1)
    have cast := PresentationShape.castCoordinates_toric q.fan h.symm j.val
    rw [← q.fan.toricBoundary_remaining q.labels.size j, ← p.fan.toricBoundary_eq_reduce]
    calc
      _ = A (B (q.fan.toricBoundary t.labels.size j.val)) :=
        (composite _).trans (congrArg (fun x : t.LatticeCoordinates => A (B x)) cast)
      _ = A (q.fan.toricBoundary m.labels.size j.val) := congrArg A (m.relabelPullback_toric σ j.val)
      _ = _ := p.inFramePullback_toric e j.val
  | inr j =>
    change s.terminalPullback one (C (q.exceptional j)) =
      p.fan.reduce p.labels.size (Pi.single (.inr (s.labelEquiv one j)) 1)
    rw [Fan.reduce_exceptional_unit]
    let k := finCongr h.symm j
    have cast : C (q.exceptional j) = t.exceptional k :=
      PresentationShape.castCoordinates_label q.fan h.symm j
    calc
      _ = A (B (t.exceptional k)) :=
        (composite _).trans (congrArg (fun x : t.LatticeCoordinates => A (B x)) cast)
      _ = A (m.exceptional (m.relabelIndices σ k)) := congrArg A (m.relabelPullback_exceptional σ k)
      _ = p.exceptional (finCongr (p.inFrame_labelCount e) (m.relabelIndices σ k)) :=
        p.inFramePullback_exceptional e _
      _ = _ := congrArg p.exceptional (s.terminalLabelIndex one j)

/-- The recovered frame and permutation replay through the ordinary checked interpreter. -/
def terminalReplay (s : PlaneState) (one : s.degree = 1) :
    { step : ValidInput.AuxiliaryStep (s.terminalPullback one) ⟨s.synchronized.sourceSide.target, rfl⟩ //
      replayChecked s.synchronized.sourceSide.target (s.terminalWord one) = .ok step.input } := by
  let start := s.synchronized.sourceSide.target
  let e := s.terminalFrame one
  let σ := s.terminalLabelPermutation one
  let frame := frameReplay start e
  let src : { c : CoordinateData // c.shape = start.shape.inFrame e } := ⟨frame.step.input.target, frame.step.target_shape⟩
  let relabel := (start.shape.inFrame e).relabelStep σ src
  let result := frame.step.comp relabel
  have second := replayChecked_single (Move.interpret_relabel src σ) relabel.source_eq
  refine ⟨result, ?_⟩
  change replayChecked start (Move.frameWord e ++ [.relabel (Array.ofFn fun i => (σ i).val)]) =
    .ok (frame.step.comp relabel).input
  exact (replayChecked_append frame.replay_eq second).trans
    (congrArg Except.ok (ValidInput.AuxiliaryStep.comp_input frame.step relabel).symm)

private theorem terminalShape_cycleMap (s : PlaneState) (one : s.degree = 1) :
    (s.terminalShape one).toRaw.finalCycleMap = s.synchronized.targetSide.target.shape.toRaw.finalCycleMap := by
  let w := s.synchronized
  let p := w.sourceSide.target.shape
  let q := w.targetSide.target.shape
  let e := s.terminalFrame one
  let m := p.inFrame e
  let t := s.terminalShape one
  let left := Array.ofFn (fun i : Fin p.cycle.vertices.length => (t.rayOfVertex i).val)
  let right := Array.ofFn (fun i : Fin q.cycle.vertices.length => (q.rayOfVertex i).val)
  change left = right
  have size : left.size = right.size := Array.size_ofFn.trans (w.cycle_size.symm.trans Array.size_ofFn.symm)
  apply Array.ext size
  intro n hn hk
  let i : Fin p.cycle.vertices.length := ⟨n, by simpa only [left, Array.size_ofFn] using hn⟩
  let j : Fin q.cycle.vertices.length := finCongr w.cycle_size.symm i
  have a : e.rays (t.rayOfVertex i) = p.rayOfVertex i := by
    have h := m.relabel_rayOfVertex (s.terminalLabelPermutation one) i
    exact (congrArg e.rays h).trans (p.inFrame_rayOfVertex e i)
  have b : w.rayEquiv (q.rayOfVertex j) = p.rayOfVertex i := by
    change p.rayOfVertex (finCongr w.cycle_size (q.rayOfVertex.symm (q.rayOfVertex j))) = _
    rw [Equiv.symm_apply_apply]
    exact congrArg p.rayOfVertex (Fin.ext rfl)
  have same : t.rayOfVertex i = q.rayOfVertex j := by
    apply e.rays.injective
    exact a.trans ((congrArg (fun g => g (q.rayOfVertex j)) (s.terminalFrame_rays one)).trans b).symm
  exact (Array.getElem_ofFn hn).trans ((congrArg Fin.val same).trans (Array.getElem_ofFn hk).symm)

private theorem terminalShape_raw (s : PlaneState) (one : s.degree = 1) :
    { (s.terminalShape one).toRaw with nodeHistory := s.synchronized.targetSide.target.shape.toRaw.nodeHistory } =
      s.synchronized.targetSide.target.shape.toRaw := by
  let w := s.synchronized
  let p := w.sourceSide.target.shape
  let q := w.targetSide.target.shape
  let t := s.terminalShape one
  have base : p.n = q.n := by
    exact (w.sourceSide.boundary_size.trans (congrArg (fun d : CoordinateData => d.shape.n) w.source_start)).trans
      (w.input.boundary_size.symm.trans ((congrArg (fun d : CoordinateData => d.shape.n) w.target_start).symm.trans
        w.targetSide.boundary_size.symm))
  change RawPresentation.mk q.fan.rays (t.labels.map Fin.val) p.n q.toRaw.nodeHistory t.toRaw.finalCycleMap = _
  rw [s.terminalShape_labels one, s.terminalShape_cycleMap one]
  exact congrArg (fun n => RawPresentation.mk q.fan.rays (q.labels.map Fin.val) n q.toRaw.nodeHistory
    q.toRaw.finalCycleMap) base

/-- Finish by recording the target's insertion order after the frame and label moves. -/
def terminalWordToTarget (s : PlaneState) (one : s.degree = 1) : List Move :=
  s.terminalWord one ++ [.reorderHistory s.synchronized.targetSide.target.shape.toRaw.nodeHistory]

/-- Certified terminal replay reaches the exact target, including its recorded history. -/
def terminalReplayToTarget (s : PlaneState) (one : s.degree = 1) :
    let w := s.synchronized
    let f := w.targetSide.target.shape.fan
    { step : ValidInput.AuxiliaryStep
        ((LinearEquiv.cast (R := ℤ) (M := f.Coordinates) (s.terminalShape_labelCount one).symm).trans
          (s.terminalPullback one)) ⟨w.sourceSide.target, rfl⟩ //
      replayChecked w.sourceSide.target (s.terminalWordToTarget one) = .ok step.input } := by
  let w := s.synchronized
  let first := s.terminalReplay one
  let mid := first.val.input.target
  let order := PresentationShape.reorderHistory_toShape ⟨mid, first.val.target_shape⟩ w.targetSide.target
    (s.terminalShape_raw one) w.leaves_eq rfl (s.terminalShape_labelCount one).symm
  let joined := first.val.comp order.val
  have tail := replayChecked_single (Move.interpret_reorderHistory mid order.property) order.val.source_eq
  refine ⟨joined, ?_⟩
  change replayChecked w.sourceSide.target (s.terminalWord one ++
    [.reorderHistory w.targetSide.target.shape.toRaw.nodeHistory]) = .ok joined.input
  exact (replayChecked_append first.property tail).trans
    (congrArg Except.ok (ValidInput.AuxiliaryStep.comp_input first.val order.val).symm)

/-- The complete terminal replay acts by the residual map on the minimal lattice. -/
theorem terminalReplay_minimal (s : PlaneState) (one : s.degree = 1) :
    let w := s.synchronized
    (s.terminalReplayToTarget one).val.input.pullbackEquiv =
      (w.targetSide.pullbackEquiv.trans w.input.pullbackEquiv).trans w.sourceSide.pullbackEquiv.symm := by
  let w := s.synchronized
  let p := w.sourceSide.target
  let q := w.targetSide.target
  let result := (s.terminalReplayToTarget one).val
  let R := (w.targetSide.pullbackEquiv.trans w.input.pullbackEquiv).trans w.sourceSide.pullbackEquiv.symm
  have target : result.input.target = q := CoordinateData.eq_of_shape_eq result.target_shape
  apply LinearEquiv.ext
  intro x
  change result.input.pullbackEquiv x = R x
  apply (Function.LeftInverse.injective p.contracted.project_embed)
  have out := result.embedding_apply x
  rw [CoordinateData.contracted_cast_of_eq target rfl] at out
  have minimal := LinearMap.congr_fun w.minimal_action x
  change w.pullback (q.contracted.embedding x) = p.contracted.embedding (R x) at minimal
  calc
    _ = _ := out.symm
    _ = w.pullback (q.contracted.embedding x) := DFunLike.congr_fun (s.terminalPullback_eq one) _
    _ = _ := minimal

end ClusterFactorization.Descent.PlaneState
