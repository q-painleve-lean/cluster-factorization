/-
Copyright (c) 2026 The ClusterFactorization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ClusterFactorization contributors
-/

module

public import ClusterFactorization.Algebra.Cluster.Factorization.Descent.Plane.Rigidity

/-! # Replaying the recovered terminal frame and labeling -/

public section

namespace ClusterFactorization.Descent.TerminalFrame

variable {p q : PresentationShape} {L : q.LatticeCoordinates ≃ₗ[ℤ] p.LatticeCoordinates}
  {rays : Fin q.fan.rays.size ≃ Fin p.fan.rays.size} (out : TerminalFrame p q L rays)

private theorem framedLabelCount : (p.inFrame out.frame).labels.size = q.labels.size :=
  (p.inFrame_labelCount _).trans (by simpa only [Fintype.card_fin] using (Fintype.card_congr out.labels).symm)

/-- Read the labels after the frame change in target order. -/
def permutation : Equiv.Perm (Fin (p.inFrame out.frame).labels.size) :=
  (finCongr out.framedLabelCount).trans (out.labels.trans (finCongr (p.inFrame_labelCount out.frame).symm))

/-- The presentation after the frame change and the label permutation. -/
@[expose] def decoratedSource : PresentationShape :=
  (p.inFrame out.frame).relabelShape out.permutation

theorem decoratedSource_labelCount : out.decoratedSource.labels.size = q.labels.size :=
  Array.size_ofFn.trans out.framedLabelCount

private theorem permutation_index (i : Fin q.labels.size) :
    let m := p.inFrame out.frame
    finCongr (p.inFrame_labelCount out.frame)
      (m.relabelIndices out.permutation (finCongr out.decoratedSource_labelCount.symm i)) = out.labels i := by
  let m := p.inFrame out.frame
  let a : out.decoratedSource.labels.size = m.labels.size := Array.size_ofFn
  let b := out.framedLabelCount
  let c := p.inFrame_labelCount out.frame
  let h := out.decoratedSource_labelCount
  have inputIndex : finCongr b (finCongr a (finCongr h.symm i)) = i := Fin.ext rfl
  have outputIndex (j : Fin p.labels.size) : finCongr c (finCongr c.symm j) = j := Fin.ext rfl
  change finCongr c (finCongr c.symm (out.labels (finCongr b (finCongr a (finCongr h.symm i))))) = _
  rw [inputIndex, outputIndex]

/-- The recovered frame and permutation give the exact target labels. -/
theorem decoratedSource_labels : out.decoratedSource.labels = q.labels := by
  let m := p.inFrame out.frame
  let t := out.decoratedSource
  let size := out.decoratedSource_labelCount
  apply Array.ext size
  intro n ht hq
  let i : Fin q.labels.size := ⟨n, hq⟩
  let j : Fin t.labels.size := finCongr size.symm i
  let k := m.relabelIndices out.permutation j
  have first := m.relabel_label out.permutation j
  have second := p.inFrame_label out.frame k
  have index := out.permutation_index i
  change finCongr (p.inFrame_labelCount out.frame) k = out.labels i at index
  change out.frame.rays m.labels[k] = p.labels[finCongr (p.inFrame_labelCount out.frame) k] at second
  let sourceLabel (u : Fin p.labels.size) := p.labels[u.val]'u.isLt
  have support : out.frame.rays m.labels[k] = out.frame.rays q.labels[i] :=
    second.trans ((congrArg sourceLabel index).trans (out.support i))
  change t.labels[j] = q.labels[i]
  exact first.trans (out.frame.rays.injective support)

/-- The two frame moves and the label permutation, in replay order. -/
def word : List Move := Move.frameWord out.frame ++ [.relabel (Array.ofFn fun i => (out.permutation i).val)]

/-- The pullback computed from the frame change and the label order. -/
def auxiliaryPullback : out.decoratedSource.LatticeCoordinates ≃ₗ[ℤ] p.LatticeCoordinates :=
  ((p.inFrame out.frame).relabelPullback out.permutation).trans (p.inFramePullback out.frame)

/-- The recovered word realizes the full auxiliary matrix in the same label numbering. -/
theorem auxiliaryPullback_eq :
    (LinearEquiv.cast (R := ℤ) (M := q.fan.Coordinates) out.decoratedSource_labelCount.symm).trans
      out.auxiliaryPullback = L := by
  let e := out.frame
  let m := p.inFrame e
  let σ := out.permutation
  let t := out.decoratedSource
  let h := out.decoratedSource_labelCount
  let C : q.LatticeCoordinates ≃ₗ[ℤ] t.LatticeCoordinates :=
    LinearEquiv.cast (R := ℤ) (M := q.fan.Coordinates) h.symm
  let A := p.inFramePullback e
  let B : t.LatticeCoordinates ≃ₗ[ℤ] m.LatticeCoordinates := m.relabelPullback σ
  have composite (x : t.LatticeCoordinates) : out.auxiliaryPullback x = A (B x) := by
    unfold auxiliaryPullback
    rfl
  apply LinearEquiv.toLinearMap_injective
  rw [out.action]
  apply (Pi.basisFun ℤ (q.fan.RemainingRay ⊕ Fin q.labels.size)).ext
  intro k
  rw [Pi.basisFun_apply, Fan.reindexCoordinates_single]
  cases k with
  | inl j =>
    change out.auxiliaryPullback (C (Pi.single (.inl j) 1)) =
      p.fan.reduce p.labels.size (Pi.single (.inl (e.rays j.val)) 1)
    have cast := PresentationShape.castCoordinates_toric q.fan h.symm j.val
    rw [← q.fan.toricBoundary_remaining q.labels.size j, ← p.fan.toricBoundary_eq_reduce]
    calc
      _ = A (B (q.fan.toricBoundary t.labels.size j.val)) :=
        (composite _).trans (congrArg (fun x : t.LatticeCoordinates => A (B x)) cast)
      _ = A (q.fan.toricBoundary m.labels.size j.val) := congrArg A (m.relabelPullback_toric σ j.val)
      _ = _ := p.inFramePullback_toric e j.val
  | inr j =>
    change out.auxiliaryPullback (C (q.exceptional j)) =
      p.fan.reduce p.labels.size (Pi.single (.inr (out.labels j)) 1)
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
      _ = _ := congrArg p.exceptional (out.permutation_index j)

private theorem decoratedSource_cycleMap (size : q.cycle.vertices.length = p.cycle.vertices.length)
    (directed : rays = p.boundaryRayEquiv q size) :
    out.decoratedSource.toRaw.finalCycleMap = q.toRaw.finalCycleMap := by
  let e := out.frame
  let m := p.inFrame e
  let t := out.decoratedSource
  let left := Array.ofFn (fun i : Fin p.cycle.vertices.length => (t.rayOfVertex i).val)
  let right := Array.ofFn (fun i : Fin q.cycle.vertices.length => (q.rayOfVertex i).val)
  change left = right
  apply Array.ext (Array.size_ofFn.trans (size.symm.trans Array.size_ofFn.symm))
  intro n hn hk
  let i : Fin p.cycle.vertices.length := ⟨n, by simpa only [left, Array.size_ofFn] using hn⟩
  let j : Fin q.cycle.vertices.length := finCongr size.symm i
  have source : e.rays (t.rayOfVertex i) = p.rayOfVertex i :=
    (congrArg e.rays (m.relabel_rayOfVertex out.permutation i)).trans (p.inFrame_rayOfVertex e i)
  have target : e.rays (q.rayOfVertex j) = p.rayOfVertex i := by
    rw [out.frame_rays, directed]
    change p.rayOfVertex (finCongr size (q.rayOfVertex.symm (q.rayOfVertex j))) = _
    rw [Equiv.symm_apply_apply]
    exact congrArg p.rayOfVertex (Fin.ext rfl)
  have same := e.rays.injective (source.trans target.symm)
  exact (Array.getElem_ofFn hn).trans ((congrArg Fin.val same).trans (Array.getElem_ofFn hk).symm)

/-- Once the target history is installed, every serialized field is the specified target. -/
theorem decoratedSource_raw (size : q.cycle.vertices.length = p.cycle.vertices.length)
    (directed : rays = p.boundaryRayEquiv q size) (base : p.n = q.n) :
    { out.decoratedSource.toRaw with nodeHistory := q.toRaw.nodeHistory } = q.toRaw := by
  let t := out.decoratedSource
  change RawPresentation.mk q.fan.rays (t.labels.map Fin.val) p.n q.toRaw.nodeHistory t.toRaw.finalCycleMap = _
  rw [out.decoratedSource_labels, out.decoratedSource_cycleMap size directed]
  exact congrArg (fun n => RawPresentation.mk q.fan.rays (q.labels.map Fin.val) n q.toRaw.nodeHistory
    q.toRaw.finalCycleMap) base

/-- The terminal moves in the direction of the prescribed target presentation. -/
def wordToTarget : List Move := out.word ++ [.reorderHistory q.toRaw.nodeHistory]

private def relabelInShape (source : Boundary.ValidatedPresentation) (m : PresentationShape)
    (same : source.shape = m) (σ : Equiv.Perm (Fin m.labels.size)) :
    { step : StructuralInput.AuxiliaryRestriction source (m.relabelShape σ)
        ((m.relabelPullback σ).trans (LinearEquiv.cast (R := ℤ) (M := fun a : PresentationShape =>
          a.LatticeCoordinates) same.symm)) ⟨.preserving, ⟨0, source.shape.history.base_pos⟩⟩ //
      (Move.relabel (Array.ofFn fun i => (σ i).val)).interpretStructural source =
        .ok ⟨step.input, step.source_eq⟩ } := by
  subst m
  exact ⟨PresentationShape.relabelStructuralStep source σ, Move.interpretStructural_relabel source σ⟩

/-- Independently replay the recovered frame and labels on the specified lattice. -/
private def replayFrameLabels (source : Boundary.ValidatedPresentation) {q : PresentationShape}
    {L : q.LatticeCoordinates ≃ₗ[ℤ] source.shape.LatticeCoordinates}
    {rays : Fin q.fan.rays.size ≃ Fin source.shape.fan.rays.size}
    (out : TerminalFrame source.shape q L rays) :
    { step : StructuralInput.AuxiliaryRestriction source out.decoratedSource out.auxiliaryPullback
        ⟨.preserving, ⟨0, source.shape.history.base_pos⟩⟩ //
      replayStructural source out.word = .ok ⟨step.input, step.source_eq⟩ } := by
  let e := out.frame
  let frame := frameReplayStructural source e
  let relabel := relabelInShape frame.step.input.target (source.shape.inFrame e) frame.step.target_shape out.permutation
  let assembled := frame.step.comp relabel.val
  have castCancel {a b : PresentationShape} (same : a = b) (x : b.LatticeCoordinates) :
      let castTo (h : a = b) :=
        LinearEquiv.cast (R := ℤ) (M := fun p : PresentationShape => p.LatticeCoordinates) h
      castTo same (LinearEquiv.cast (R := ℤ) (M := fun p : PresentationShape => p.LatticeCoordinates) same.symm x) =
        x := by
    subst b
    rfl
  let step := assembled.transportTarget (M := out.auxiliaryPullback) rfl (fun x =>
    (congrArg (source.shape.inFramePullback e) (castCancel frame.step.target_shape
      ((source.shape.inFrame e).relabelPullback out.permutation x))).symm)
  have replayed := replayStructural_append frame.replayed (replayStructural_single relabel.property)
  refine ⟨step, replayed.trans (congrArg Except.ok (Subtype.ext ?_))⟩
  exact ((assembled.transportTarget_input _ _).trans (frame.step.comp_input relabel.val)).symm

/-- Independently replay the terminal word, recovering the exact marked auxiliary action. -/
theorem replayToTarget (source target : Boundary.ValidatedPresentation)
    {L : target.shape.LatticeCoordinates ≃ₗ[ℤ] source.shape.LatticeCoordinates}
    (size : target.shape.cycle.vertices.length = source.shape.cycle.vertices.length)
    (out : TerminalFrame source.shape target.shape L (source.shape.boundaryRayEquiv target.shape size))
    (base : source.shape.n = target.shape.n)
    (leaves : target.shape.history.addressed.leaves = source.shape.history.addressed.leaves) :
    ∃ step : StructuralInput.AuxiliaryRestriction source target.shape L
        ⟨.preserving, ⟨0, source.shape.history.base_pos⟩⟩,
      replayStructural source out.wordToTarget = .ok ⟨step.input, step.source_eq⟩ := by
  let first := out.replayFrameLabels source
  let mid := first.val.input.target
  have seen : mid.shape = out.decoratedSource := first.val.target_shape
  have raw : { mid.shape.toRaw with nodeHistory := target.shape.toRaw.nodeHistory } = target.shape.toRaw := by
    rw [seen]
    exact out.decoratedSource_raw size rfl base
  have history : target.shape.history.addressed.leaves = mid.shape.history.addressed.leaves := by
    rw [seen]
    exact leaves
  have fan : target.shape.fan = mid.shape.fan := (congrArg PresentationShape.fan seen).symm
  have labels : target.shape.labels.size = mid.shape.labels.size :=
    ((congrArg (fun p : PresentationShape => p.labels.size) seen).trans out.decoratedSource_labelCount).symm
  obtain ⟨last, reordered⟩ := PresentationShape.reorderHistoryStructural_toShape mid target raw history fan labels
  have interpreted :
      (Move.reorderHistory target.shape.toRaw.nodeHistory).interpretStructural mid = .ok ⟨last.input, last.source_eq⟩ := by
    rw [Move.interpretStructural_reorderHistory, reordered]
    rfl
  let assembled := first.val.comp last
  have action (m : PresentationShape) (h : m = out.decoratedSource)
      (hf : target.shape.fan = m.fan) (hl : target.shape.labels.size = m.labels.size) :
      let R := Eq.ndrec (motive := fun f => target.shape.LatticeCoordinates ≃ₗ[ℤ] f.Coordinates m.labels.size)
        (LinearEquiv.cast (R := ℤ) (M := target.shape.fan.Coordinates) hl) hf
      R.trans ((LinearEquiv.cast (R := ℤ) (M := fun p : PresentationShape => p.LatticeCoordinates) h).trans
        out.auxiliaryPullback) = L := by
    subst m
    exact out.auxiliaryPullback_eq
  let step := assembled.transportTarget (M := L) rfl (fun x =>
    (LinearEquiv.congr_fun (action mid.shape seen fan labels) x).symm)
  have replayed := replayStructural_append first.property (replayStructural_single interpreted)
  refine ⟨step, replayed.trans (congrArg Except.ok (Subtype.ext ?_))⟩
  exact ((assembled.transportTarget_input _ _).trans (first.val.comp_input last)).symm

end ClusterFactorization.Descent.TerminalFrame

namespace ClusterFactorization.Descent.PlanePreparation

/-- The degree-one terminal word replays to the exact specified residual certificate. -/
theorem replayToTarget {input : StructuralInput} (s : PlanePreparation input) (marked : input.HasIdentityMarking)
    (one : planeDegree _ s.source (s.synchronized.goalClass marked s.target) = 1) :
    let w := s.synchronized
    let residual := Boundary.synchronizedResidual input w.source.action w.target.action
    replayStructural w.source.action.val.target (s.recoverFrame marked one).wordToTarget = .ok ⟨residual, rfl⟩ := by
  let w := s.synchronized
  let p := w.source.action.val.target
  let q := w.target.action.val.target
  let residual := Boundary.synchronizedResidual input w.source.action w.target.action
  have base : p.shape.n = q.shape.n :=
    (w.source.action.val.sameBoundarySize.trans
      (congrArg (fun p : Boundary.ValidatedPresentation => p.shape.n) w.source.action.property)).trans
      (input.sameBoundarySize.symm.trans
        ((congrArg (fun p : Boundary.ValidatedPresentation => p.shape.n) w.target.action.property).symm.trans
          w.target.action.val.sameBoundarySize.symm))
  obtain ⟨step, replayed⟩ := TerminalFrame.replayToTarget p q w.cycleSize (s.recoverFrame marked one) base w.same_leaves
  have target : step.input.target = q := by
    have validated := step.input.target.validate_toRaw
    rw [step.target_shape] at validated
    exact Except.ok.inj (validated.symm.trans q.validate_toRaw)
  have action (a : StructuralInput) (hs : a.source = p) (ht : a.target = q)
      (embedded : ∀ x,
        w.pullback marked (((congrArg Boundary.ValidatedPresentation.shape ht) ▸ a.target.contracted :
          Boundary.Coordinates q.shape a.target.rank).embedding x) =
        p.contracted.embedding (hs ▸ a.pullbackEquiv x)) :
      HEq a.pullbackEquiv residual.pullbackEquiv := by
    cases a with
    | mk left right rank size mark A cert =>
      change left = p at hs
      change right = q at ht
      subst left right
      apply heq_of_eq
      apply LinearEquiv.ext
      intro x
      apply (Function.LeftInverse.injective p.contracted.project_embed)
      exact (embedded x).symm.trans (w.pullback_embedding marked x)
  have sameMark : HEq step.input.marking residual.marking := by
    have h := step.hasIdentityMarking
    have k := w.residual_hasIdentityMarking marked
    exact (heq_of_eq h).trans ((BoundaryMarking.heq_of_fields
      (congrArg (fun p : Boundary.ValidatedPresentation => p.shape.n) step.source_eq) rfl rfl).trans
      (heq_of_eq k.symm))
  have exactStep : step.input = residual :=
    StructuralInput.ext step.source_eq target sameMark (action step.input step.source_eq target step.embedding_apply)
  exact replayed.trans (congrArg Except.ok (Subtype.ext exactStep))

end ClusterFactorization.Descent.PlanePreparation

namespace ClusterFactorization.Descent.PlaneState

/-- The recovered frame and permutation replay through the ordinary checked interpreter. -/
private def terminalReplay (s : PlaneState) (one : s.degree = 1) :
    { step : ValidInput.AuxiliaryStep (s.recoverFrame one).auxiliaryPullback ⟨s.synchronized.sourceSide.target, rfl⟩ //
      replayChecked s.synchronized.sourceSide.target (s.recoverFrame one).word = .ok step.input } := by
  let start := s.synchronized.sourceSide.target
  let out := s.recoverFrame one
  let e := out.frame
  let σ := out.permutation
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

/-- Finish by recording the target's insertion order after the frame and label moves. -/
def terminalWordToTarget (s : PlaneState) (one : s.degree = 1) : List Move :=
  (s.recoverFrame one).wordToTarget

/-- Certified terminal replay reaches the exact target, including its recorded history. -/
def terminalReplayToTarget (s : PlaneState) (one : s.degree = 1) :
    let w := s.synchronized
    let f := w.targetSide.target.shape.fan
    { step : ValidInput.AuxiliaryStep
        ((LinearEquiv.cast (R := ℤ) (M := f.Coordinates) (s.recoverFrame one).decoratedSource_labelCount.symm).trans
          (s.recoverFrame one).auxiliaryPullback) ⟨w.sourceSide.target, rfl⟩ //
      replayChecked w.sourceSide.target (s.terminalWordToTarget one) = .ok step.input } := by
  let w := s.synchronized
  let first := s.terminalReplay one
  let mid := first.val.input.target
  let frame := s.recoverFrame one
  have base : w.sourceSide.target.shape.n = w.targetSide.target.shape.n :=
    (w.sourceSide.boundary_size.trans (congrArg (fun d : CoordinateData => d.shape.n) w.source_start)).trans
      (w.input.boundary_size.symm.trans ((congrArg (fun d : CoordinateData => d.shape.n) w.target_start).symm.trans
        w.targetSide.boundary_size.symm))
  let order := PresentationShape.reorderHistory_toShape ⟨mid, first.val.target_shape⟩ w.targetSide.target
    (frame.decoratedSource_raw w.cycle_size rfl base) w.leaves_eq rfl (s.recoverFrame one).decoratedSource_labelCount.symm
  let joined := first.val.comp order.val
  have tail := replayChecked_single (Move.interpret_reorderHistory mid order.property) order.val.source_eq
  refine ⟨joined, ?_⟩
  change replayChecked w.sourceSide.target (frame.word ++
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
    _ = w.pullback (q.contracted.embedding x) := DFunLike.congr_fun (s.recoverFrame one).auxiliaryPullback_eq _
    _ = _ := minimal

end ClusterFactorization.Descent.PlaneState
