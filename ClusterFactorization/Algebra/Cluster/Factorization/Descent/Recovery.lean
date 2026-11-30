/-
Copyright (c) 2026 The ClusterFactorization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ClusterFactorization contributors
-/

module

public import ClusterFactorization.Algebra.Cluster.Factorization.Descent.Blocks
public import ClusterFactorization.Algebra.Cluster.Factorization.Descent.Plane.Endpoint

/-! # Recovering the aligned target after degree descent -/

public section

namespace ClusterFactorization.Descent.ReducedDescent

variable {s : Boundary.SynchronizedInput} (run : ReducedDescent s) {input : ValidInput}
variable (initial : Boundary.Synchronization input) (start : s = initial.synchronized)

/-- Undo the target preparation and the target subdivisions used during descent. -/
private def undoTargetPreparation :
    ReplayExtends.InverseSuffix initial.alignment run.plane.synchronized.targetSide := by
  have later : ReplayExtends initial.synchronized.targetSide run.targetWord run.plane.synchronized.targetSide :=
    start ▸ run.advances.target
  exact initial.targetUndo.append (later.invertStars run.advances.target_stars)

/-- The parts of the word ending at the aligned target. The target subdivisions are all undone. -/
def wordToAlignedTarget : List Move :=
  ((initial.sourceWord ++ run.sourceWord) ++ run.plane.terminalWordToTarget run.degreeOne) ++
    (run.undoTargetPreparation initial start).word

/-- The word reaches the aligned target and acts by
the prescribed isometry composed with the initial alignment. -/
theorem wordToAlignedTarget_replay :
    ∃ action, replayChecked input.source (run.wordToAlignedTarget initial start) = .ok action ∧
      action.target = initial.alignment.target ∧
      action.HasIdentityMarking ∧
      action.pullbackEquiv = initial.alignment.pullbackEquiv.trans input.pullbackEquiv := by
  let w := run.plane.synchronized
  let terminal := run.plane.terminalReplayToTarget run.degreeOne
  let T := terminal.val.input
  let reverse := run.undoTargetPreparation initial start
  have sourceExtension :
      ReplayExtends initial.synchronized.sourceSide run.sourceWord w.sourceSide :=
    start ▸ run.advances.source
  have spine := sourceExtension.replay initial.source_replay
  have terminalReplay : replayChecked w.sourceSide.target (run.plane.terminalWordToTarget run.degreeOne) =
      .ok T := terminal.property
  have endpoint : T.target = w.targetSide.target :=
    CoordinateData.eq_of_shape_eq terminal.val.target_shape
  have throughTerminal := replayChecked_append spine terminalReplay
  obtain ⟨undo, adjacent, rewound, undo_marking, inverse⟩ := reverse.certified
  have last : replayChecked (w.sourceSide.comp T (replayChecked_source terminalReplay)).target reverse.word =
      .ok undo := by
    rw [ValidInput.comp_target, endpoint]
    exact rewound
  have done := replayChecked_append throughTerminal last
  have original_marking : s.sourceSide.HasIdentityMarking := start.symm ▸ initial.source_marking
  have descent_marking := run.advances.source_marking original_marking
  have through_marking := ValidInput.comp_hasIdentityMarking (replayChecked_source terminalReplay)
    descent_marking terminal.val.marking_eq
  have final_marking := ValidInput.comp_hasIdentityMarking (replayChecked_source last) through_marking undo_marking
  refine ⟨_, done, (ValidInput.comp_target _ _ _).trans
    (adjacent.symm.trans initial.alignment.symm_source), final_marking, ?_⟩
  have original : w.input = input := run.advances.input_eq.trans
    ((congrArg Boundary.SynchronizedInput.input start).trans initial.input_eq)
  have undo_action : w.targetSide.pullbackEquiv.symm =
      initial.alignment.pullbackEquiv.symm.trans undo.pullbackEquiv := by
    have effect := congrArg ValidInput.pullbackEquiv inverse
    simpa only [ValidInput.symm_pullbackEquiv, ValidInput.comp_pullbackEquiv] using effect
  have restored (x : Fin 10 → ℤ) :
      w.targetSide.pullbackEquiv (undo.pullbackEquiv x) = initial.alignment.pullbackEquiv x := by
    have h := DFunLike.congr_fun undo_action (initial.alignment.pullbackEquiv x)
    simp only [LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply] at h
    rw [← h, LinearEquiv.apply_symm_apply]
  have terminal_action : T.pullbackEquiv =
      (w.targetSide.pullbackEquiv.trans w.input.pullbackEquiv).trans w.sourceSide.pullbackEquiv.symm :=
    run.plane.terminalReplay_minimal run.degreeOne
  rw [ValidInput.comp_pullbackEquiv, ValidInput.comp_pullbackEquiv, terminal_action, original]
  ext x
  simp only [LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply, restored]

/-- The complete word, including the operation that restores the original target marking. -/
def wordToTarget : List Move :=
  run.wordToAlignedTarget initial start ++ Boundary.alignmentUndoWord input

/-- The computed word recovers the original target, integer matrix, orientation and shift. -/
theorem wordToTarget_realizes : Realizes input (run.wordToTarget initial start) := by
  obtain ⟨out, replayed, target, marking, action⟩ := run.wordToAlignedTarget_replay initial start
  let a := initial.alignment
  let joins : a.source = input.target := replayChecked_source initial.alignment_replay
  let expected := input.comp a joins
  have aligned : expected.HasIdentityMarking := initial.alignment_marking
  have sameSource : out.source = expected.source :=
    (replayChecked_source replayed).trans (ValidInput.comp_source input a joins).symm
  have sameTarget : out.target = expected.target := target.trans (ValidInput.comp_target input a joins).symm
  have same : out = expected := by
    apply ValidInput.ext sameSource sameTarget
    · have sameMarker (left right : CoordinateData) (h : left = right) :
          HEq (⟨.preserving, ⟨0, left.shape.history.base_pos⟩⟩ : BoundaryMarking left.shape.n)
            (⟨.preserving, ⟨0, right.shape.history.base_pos⟩⟩ : BoundaryMarking right.shape.n) := by
        subst right
        rfl
      change expected.HasIdentityMarking at aligned
      unfold ValidInput.HasIdentityMarking at marking aligned
      rw [marking, aligned]
      exact sameMarker _ _ sameSource
    · apply Matrix.toLin'.injective
      rw [← out.pullbackEquiv_toLinearMap, ← expected.pullbackEquiv_toLinearMap, ValidInput.comp_pullbackEquiv, action]
  have endReplay : replayChecked out.target (Boundary.alignmentUndoWord input) = .ok a.symm := by
    rw [target]
    exact initial.alignmentUndo_replay
  have final := replayChecked_append replayed endReplay
  have cancels (endAction : ValidInput) (h : endAction = ValidInput.refl input.target)
      (atTarget : endAction.source = input.target) :
      input.comp endAction atTarget = input := by
    subst endAction
    exact ValidInput.comp_refl input
  have combined (middle : ValidInput) (h : middle = expected) (adjacent : a.symm.source = middle.target) :
      middle.comp a.symm adjacent = input := by
    subst middle
    have rebuild := ValidInput.comp_assoc input a a.symm joins a.symm_source
    exact rebuild.trans (cancels _ (a.comp_symm.trans (congrArg ValidInput.refl joins)) _)
  rw [combined out same] at final
  exact Realizes.of_replayChecked final

end ClusterFactorization.Descent.ReducedDescent
