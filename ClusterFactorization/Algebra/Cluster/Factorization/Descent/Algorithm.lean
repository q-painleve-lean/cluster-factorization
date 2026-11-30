/-
Copyright (c) 2026 The ClusterFactorization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ClusterFactorization contributors
-/

module

public import ClusterFactorization.Algebra.Cluster.Factorization.Descent.Recovery

/-! # Initialization and checked execution of the degree-descent algorithm -/

public section

namespace ClusterFactorization.Descent

open Boundary

/-- The initial plane state with its preparation moves certified relative to synchronization. -/
private structure PlaneInitialization (input : ValidInput) where
  synchronized : Synchronization input
  plane : PlaneState
  sourceWord : List Move
  targetWord : List Move
  advances : synchronized.synchronized.Advances sourceWord targetWord plane.synchronized

private def refineToPlane {input : ValidInput} (initial : Synchronization input) :
    PlaneInitialization input := by
  let state := initial.synchronized
  let target := state.targetSide.target.shape.fan.commonRefinement planeFan
  let onTarget := SynchronizedInput.refineAlong .target target.leftPath state rfl
  let refined := initial.advance onTarget.val.advances
  have fan : refined.synchronized.targetSide.target.shape.fan = target.left := onTarget.property
  let normalize := refined.normalizeTarget (fan.symm ▸ target.frame)
  let targetPath := (target.rightPath.toEndpoint normalize.property.symm).val
  let source := normalize.val.synchronized.sourceSide.target.shape.fan.commonRefinement planeFan
  let onSource := SynchronizedInput.refineAlong .source source.leftPath normalize.val.synchronized rfl
  have arrived : onSource.val.synchronized.sourceSide.target.shape.fan = source.left := onSource.property
  let sourcePath : PlaneRefinement onSource.val.synchronized.sourceSide.target.shape.fan :=
    ⟨source.right, source.rightPath, arrived.symm ▸ source.frame⟩
  let plane := PlaneState.normalize onSource.val.synchronized sourcePath (targetPath.append onSource.val.targetPath)
  let frameWord := Move.frameWord sourcePath.frame
  have frame := PlaneState.normalize_advances onSource.val.synchronized sourcePath (targetPath.append onSource.val.targetPath)
  exact ⟨normalize.val, plane, onSource.val.sourceWord ++ frameWord, onSource.val.targetWord,
    by simpa only [List.append_nil] using onSource.val.advances.append frame⟩

/-- Choose plane paths on both sides. If the presentations are already in the plane frame,
the empty paths suffice. Otherwise use the common-refinement preparation. -/
private def initializePlane {input : ValidInput} (initial : Synchronization input) : PlaneInitialization input :=
  let state := initial.synchronized
  if planar : planeFan.rays = state.sourceSide.target.shape.fan.rays ∧
      planeFan.rays = state.targetSide.target.shape.fan.rays then
    let source : Fan.StarPath planeFan state.sourceSide.target.shape.fan :=
      Fan.ext planar.1 ▸ .nil planeFan
    let target : Fan.StarPath planeFan state.targetSide.target.shape.fan :=
      Fan.ext planar.2 ▸ .nil planeFan
    ⟨initial, ⟨state, source, target⟩, [], [], Boundary.SynchronizedInput.Advances.refl state⟩
  else
    refineToPlane initial

/-- Run the degree descent and recover a certified word in the original input bases. -/
private def PlaneInitialization.solve {input : ValidInput} (init : PlaneInitialization input) :
    { word : List Move // Realizes input word } :=
  let reduction : ReducedDescent init.plane.synchronized :=
    DescentState.synchronized_plane init.plane ▸ (DescentState.plane init.plane).reduce
  let run := reduction.prepend init.advances
  ⟨run.wordToTarget init.synchronized rfl, run.wordToTarget_realizes init.synchronized rfl⟩

end ClusterFactorization.Descent

namespace ClusterFactorization

/-- Compute an exact factorization of any certified signed boundary isometry. -/
def factorize (input : ValidInput) : { word : List Move // Realizes input word } :=
  (Descent.initializePlane (Boundary.synchronize input)).solve

/-- Validate raw finite data and then compute its factorization. -/
def factorizeRaw (raw : RawInput) : Except InputError (List Move) :=
  raw.validate.map (fun input => (factorize input).val)

/-- A raw input accepted by the validator yields the certified factorization's word. -/
theorem factorizeRaw_of_validate {raw : RawInput} {input : ValidInput} (checked : raw.validate = .ok input) :
    factorizeRaw raw = .ok (factorize input).val := by
  unfold factorizeRaw
  rw [checked]
  rfl

/-- A raw input rejected by the validator yields its original validation error. -/
theorem factorizeRaw_error {raw : RawInput} {err : InputError} :
    factorizeRaw raw = .error err ↔ raw.validate = .error err := by
  unfold factorizeRaw
  cases raw.validate <;> simp [Except.map]

/-- The raw factorizer succeeds exactly on the valid submissions. -/
theorem factorizeRaw_succeeds_iff (raw : RawInput) :
    (∃ word, factorizeRaw raw = .ok word) ↔ raw.Valid := by
  rw [raw.valid_iff_validate]
  unfold factorizeRaw
  cases raw.validate <;> simp [Except.map]

/-- Every word returned on raw data realizes exactly the submitted isometry. -/
theorem factorizeRaw_realizes {raw : RawInput} {word : List Move} (factored : factorizeRaw raw = .ok word) :
    raw.Valid ∧ RealizesRaw raw word := by
  unfold factorizeRaw at factored
  cases h : raw.validate with
  | error err => simp [h, Except.map] at factored
  | ok input =>
    simp only [h, Except.map, Except.ok.injEq] at factored
    have serialized := RawInput.validate_serializes h
    have realizes : Realizes input word := factored ▸ (factorize input).property
    exact ⟨(raw.valid_iff_validate).mpr ⟨input, h⟩, serialized ▸ realizes.toRaw⟩

/-- An invalid submission returns a validation error. -/
theorem factorizeRaw_rejects {raw : RawInput} (invalid : ¬raw.Valid) :
    ∃ err, factorizeRaw raw = .error err := by
  cases h : factorizeRaw raw with
  | error err => exact ⟨err, rfl⟩
  | ok word => exact (invalid ((factorizeRaw_succeeds_iff raw).mp ⟨word, h⟩)).elim

end ClusterFactorization
