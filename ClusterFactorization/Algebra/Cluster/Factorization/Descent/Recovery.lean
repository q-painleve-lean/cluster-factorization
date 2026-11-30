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

namespace ClusterFactorization.Descent

open Boundary

/-- Compute the terminal plane and both replayed presentations of an aligned structural input. -/
def prepareTerminal (input : StructuralInput) (marked : input.HasIdentityMarking) (valid : input.Admissible) :
    DescentState.Terminal input marked :=
  (DescentState.plane (preparePlane (synchronizeAligned input))).reduce marked valid

namespace PlanePreparation

variable {input : StructuralInput} (s : PlanePreparation input) (marked : input.HasIdentityMarking)
  (one : planeDegree _ s.source (s.synchronized.goalClass marked s.target) = 1)

/-- The prefix through the terminal word ends at the prepared target. -/
def wordToPreparedTarget : List Move :=
  s.synchronized.source.word ++ (s.recoverFrame marked one).wordToTarget

/-- Replaying the prefix gives the original structural action followed by target preparation. -/
theorem wordToPreparedTarget_replay :
    let right := s.synchronized.target.action
    replayStructural input.source (s.wordToPreparedTarget marked one) =
      .ok ⟨input.comp right.val right.property, rfl⟩ := by
  let w := s.synchronized
  let left := w.source.action
  let right := w.target.action
  let residual := Boundary.synchronizedResidual input left right
  have terminal : replayStructural left.val.target (s.recoverFrame marked one).wordToTarget =
      .ok ⟨residual, rfl⟩ := s.replayToTarget marked one
  have checked := replayStructural_append w.source.replayed terminal
  have cancel (t : ValidatedPresentation) (h : input.source = t) :
      (StructuralInput.refl t).comp input h = input := by
    subst t
    exact input.refl_comp
  have startsAtInput : left.val.comp (left.val.symm.comp input left.property.symm) rfl = input := by
    refine (left.val.comp_assoc left.val.symm input rfl left.property.symm).symm.trans ?_
    exact (StructuralInput.comp_congr left.val.comp_symm rfl left.property.symm left.property.symm).trans (cancel _ left.property.symm)
  have whole : left.val.comp residual rfl = input.comp right.val right.property := by
    have e := (left.val.comp_assoc (left.val.symm.comp input left.property.symm) right.val rfl right.property).symm
    exact e.trans (StructuralInput.comp_congr startsAtInput rfl right.property right.property)
  have equal : (⟨left.val.comp residual rfl, left.property⟩ : {a : StructuralInput // a.source = input.source}) =
      ⟨input.comp right.val right.property, rfl⟩ := Subtype.ext whole
  change replayStructural input.source (s.wordToPreparedTarget marked one) =
    .ok ⟨left.val.comp residual rfl, left.property⟩ at checked
  exact checked.trans (congrArg Except.ok equal)

/-- Replaying the prepared word and then the inverse preparation gives the exact input certificate. -/
theorem wordToPreparedTarget_append_inverse
    (undo : s.synchronized.target.action.val.InverseReplay) :
    replayStructural input.source (s.wordToPreparedTarget marked one ++ undo.word) = .ok ⟨input, rfl⟩ := by
  let right := s.synchronized.target.action
  have checked := replayStructural_append (s.wordToPreparedTarget_replay marked one) undo.replayed
  have equal : (⟨(input.comp right.val right.property).comp right.val.symm rfl, rfl⟩ :
      {action : StructuralInput // action.source = input.source}) = ⟨input, rfl⟩ :=
    Subtype.ext (input.comp_cancel_right right.val right.property)
  exact checked.trans (congrArg Except.ok equal)

end PlanePreparation

/-- Compute a word for an admissible input with identity boundary marking. -/
private def factorizeAligned (input : StructuralInput) (marked : input.HasIdentityMarking) (valid : input.Admissible) :
    { word : List Move // replayStructural input.source word = .ok ⟨input, rfl⟩ } :=
  let terminal := prepareTerminal input marked valid
  let p := terminal.val
  let undo := p.synchronized.targetUndo
  ⟨p.wordToPreparedTarget marked terminal.property ++ undo.word,
    p.wordToPreparedTarget_append_inverse marked terminal.property undo⟩

/-- Construct a word realizing any admissible signed structural input by exact independent replay. -/
def _root_.ClusterFactorization.factorize (input : StructuralInput) (valid : input.Admissible) :
    { word : List Move // replayStructural input.source word = .ok ⟨input, rfl⟩ } := by
  let alignment := Boundary.alignSource input
  let rest := factorizeAligned alignment.residual alignment.residual_marked (alignment.residual_admissible valid)
  have replay (p : ValidatedPresentation) (h : alignment.residual.source = p) :
      replayStructural p rest.val = .ok ⟨alignment.residual, h⟩ := by
    subst p
    exact rest.property
  have tail := replay alignment.action.val.target alignment.residual_source
  have checked := replayStructural_append alignment.replayed tail
  have exactAction : (⟨alignment.action.val.comp alignment.residual alignment.residual_source, alignment.action.property⟩ :
      {action : StructuralInput // action.source = input.source}) = ⟨input, rfl⟩ := Subtype.ext alignment.comp_residual
  exact ⟨alignment.word ++ rest.val, checked.trans (congrArg Except.ok exactAction)⟩

end ClusterFactorization.Descent
