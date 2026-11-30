/-
Copyright (c) 2026 The ClusterFactorization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ClusterFactorization contributors
-/

module

public import ClusterFactorization.Combinatorics.Graph.Cycle.Addresses
public import ClusterFactorization.Algebra.Cluster.Factorization.Boundary.Admissibility
public import ClusterFactorization.Algebra.Cluster.Factorization.Move.Replay

import ClusterFactorization.Geometry.Toric.Algebraic.Lattice.Boundary.Coordinates.Synchronization

/-!
# Synchronizing directed boundary subdivisions

Match the two histories by their abstract edge addresses. Each copy of
the common history is built by star moves in its own fan.
-/

public section

namespace ClusterFactorization.Boundary

private abbrev StarWord := {word : List Move // ∀ m ∈ word, m.IsStar}

private def completeHistoryStep (state : PresentationShape × StarWord) (address : Address) :
    Option (PresentationShape × StarWord) := do
  let (shape, reverseWord) := state
  let history := shape.history.addressed
  if history.splits.any (fun split => split.1 == address) then
    pure (shape, reverseWord)
  else
    let position ← history.leaves.finIdxOf? address
    let edge := finCongr history.length_eq position
    let move := Move.starAt shape edge
    pure (shape.starSubdivide edge, ⟨move :: reverseWord.val, by
      intro m hm
      rcases List.mem_cons.mp hm with rfl | older
      · exact Move.isStar_starAt _ _
      · exact reverseWord.property _ older⟩)

private def ReplaysHistory (start : CoordinateData) (state : PresentationShape × StarWord) : Prop :=
  ∃ action, replayChecked start state.2.val.reverse = .ok action ∧ action.target.shape = state.1

private theorem completeHistoryStep_preserves {P : PresentationShape × StarWord → Prop}
    (extend : ∀ (s : PresentationShape) (word : StarWord) (edge : Fin s.cycle.vertices.length)
      (stars : ∀ m ∈ Move.starAt s edge :: word.val, m.IsStar), P (s, word) →
        P (s.starSubdivide edge, ⟨Move.starAt s edge :: word.val, stars⟩))
    {s : PresentationShape} {word : StarWord} {address : Address} {out : PresentationShape × StarWord}
    (previous : P (s, word)) (checked : completeHistoryStep (s, word) address = some out) : P out := by
  unfold completeHistoryStep at checked
  dsimp only at checked
  split at checked
  · exact Option.some.inj checked ▸ previous
  · cases located : s.history.addressed.leaves.finIdxOf? address with
    | none =>
      simp only [located] at checked
      cases checked
    | some position =>
      simp only [located] at checked
      cases checked
      exact extend s word _ _ previous

private theorem completeHistoryFold_preserves {P : PresentationShape × StarWord → Prop}
    (extend : ∀ (s : PresentationShape) (word : StarWord) (edge : Fin s.cycle.vertices.length)
      (stars : ∀ m ∈ Move.starAt s edge :: word.val, m.IsStar), P (s, word) →
        P (s.starSubdivide edge, ⟨Move.starAt s edge :: word.val, stars⟩))
    (addresses : List Address) {state out : PresentationShape × StarWord}
    (previous : P state) (checked : addresses.foldlM completeHistoryStep state = some out) : P out := by
  induction addresses generalizing state with
  | nil => exact Option.some.inj checked ▸ previous
  | cons address tail ih =>
    rw [List.foldlM_cons] at checked
    rcases state with ⟨s, word⟩
    cases step : completeHistoryStep (s, word) address with
    | none => rw [step] at checked; cases checked
    | some next =>
      rw [step] at checked
      exact ih (completeHistoryStep_preserves extend previous step) checked

private theorem replaysHistory_star (start : CoordinateData) (s : PresentationShape) (word : StarWord)
    (edge : Fin s.cycle.vertices.length) (stars : ∀ m ∈ Move.starAt s edge :: word.val, m.IsStar)
    (previous : ReplaysHistory start (s, word)) :
    ReplaysHistory start (s.starSubdivide edge, ⟨Move.starAt s edge :: word.val, stars⟩) := by
  obtain ⟨action, replayed, same⟩ := previous
  change action.target.shape = s at same
  subst s
  let step := PresentationShape.starStep action.target edge
  have forward := replayChecked_single (Move.interpret_starAt action.target edge) step.source_eq
  have replay := replayChecked_append replayed forward
  exact ⟨_, by simpa only [List.reverse_cons] using replay,
    (congrArg CoordinateData.shape (ValidInput.comp_target _ _ _)).trans step.target_shape⟩

private def ReplaysStructuralHistory (start : ValidatedPresentation) (state : PresentationShape × StarWord) : Prop :=
  ∃ action, replayStructural start state.2.val.reverse = .ok action ∧ action.val.target.shape = state.1 ∧
    action.val.HasIdentityMarking ∧ action.val.Admissible

private theorem replaysStructuralHistory_star (start : ValidatedPresentation) (s : PresentationShape) (word : StarWord)
    (edge : Fin s.cycle.vertices.length) (stars : ∀ m ∈ Move.starAt s edge :: word.val, m.IsStar)
    (previous : ReplaysStructuralHistory start (s, word)) :
    ReplaysStructuralHistory start (s.starSubdivide edge, ⟨Move.starAt s edge :: word.val, stars⟩) := by
  obtain ⟨action, replayed, same, marking, admissible⟩ := previous
  change action.val.target.shape = s at same
  subst s
  let step := PresentationShape.starStructuralStep action.val.target edge
  have forward := replayStructural_single (Move.interpretStructural_starAt action.val.target edge)
  have replay := replayStructural_append replayed forward
  exact ⟨_, by simpa only [List.reverse_cons] using replay, step.target_shape,
    StructuralInput.comp_hasIdentityMarking step.source_eq marking step.marking_eq,
    StructuralInput.Admissible.comp step.source_eq admissible step.admissible⟩

private theorem completeHistoryStep_success (s : PresentationShape) (word : StarWord) {a : Address}
    (available : (∃ i : Fin s.n, a = ⟨i.val, []⟩) ∨
      ∃ parent ∈ s.history.addressed.splits.map Prod.fst, a = parent.left ∨ a = parent.right) :
    ∃ next, completeHistoryStep (s, word) a = some next ∧ next.1.n = s.n ∧
      ∀ b, b ∈ next.1.history.addressed.splits.map Prod.fst ↔
        b ∈ s.history.addressed.splits.map Prod.fst ∨ b = a := by
  let h := s.history.addressed
  have alreadySplit : h.splits.any (fun split => split.1 == a) ↔ a ∈ h.splits.map Prod.fst := by
    simp only [List.any_eq_true, beq_iff_eq, List.mem_map]
  by_cases known : a ∈ h.splits.map Prod.fst
  · refine ⟨(s, word), ?_, rfl, ?_⟩
    · unfold completeHistoryStep
      exact ite_eq_left (alreadySplit.mpr known)
    · intro b
      exact ⟨Or.inl, fun entry => entry.elim id (fun same => same.symm ▸ known)⟩
  · have present := s.history.addressed_findLeaf known available
    have absent : h.splits.any (fun split => split.1 == a) = false :=
      Bool.eq_false_iff.mpr (fun found => known (alreadySplit.mp found))
    cases located : h.leaves.finIdxOf? a with
    | none => exact (present located).elim
    | some position =>
      let edge := finCongr h.length_eq position
      have found := (List.finIdxOf?_eq_some_iff.mp located).1
      have effect : (s.starSubdivide edge).history.addressed.splits.map Prod.fst =
          h.splits.map Prod.fst ++ [a] := by
        change (Boundary.History.insert s.history s.history.minimal_le edge).addressed.splits.map Prod.fst = _
        rw [s.history.addressed_insert_splits]
        have eq := congrArg (fun i : Fin h.leaves.length => h.leaves[i])
          (show finCongr h.length_eq.symm edge = position from Fin.ext rfl)
        exact congrArg (fun b => h.splits.map Prod.fst ++ [b]) (eq.trans found)
      have success : ∃ tail : StarWord, completeHistoryStep (s, word) a = some (s.starSubdivide edge, tail) := by
        unfold completeHistoryStep
        simp only [show s.history.addressed.splits.any (fun split => split.1 == a) = false from absent,
          Bool.false_eq_true, ite_false, show s.history.addressed.leaves.finIdxOf? a = some position from located]
        exact ⟨_, rfl⟩
      obtain ⟨tail, replayed⟩ := success
      exact ⟨(s.starSubdivide edge, tail), replayed, rfl, fun b => by
        simp only [effect, List.mem_append, List.mem_singleton, h]⟩

private theorem completeHistoryFold_success (state : PresentationShape × StarWord) {n : ℕ} {c : Cycle n}
    (target : History n c) (size : state.1.n = n) :
    ∃ out, (target.addressed.splits.map Prod.fst).foldlM completeHistoryStep state = some out ∧
      out.1.n = n ∧ ∀ b, b ∈ out.1.history.addressed.splits.map Prod.fst ↔
        b ∈ state.1.history.addressed.splits.map Prod.fst ∨ b ∈ target.addressed.splits.map Prod.fst := by
  induction target with
  | initial hn =>
    simp only [History.addressed_initial_splits, List.map_nil, List.foldlM_nil]
    exact ⟨state, rfl, size, by simp⟩
  | @insert old earlier lower edge ih =>
    obtain ⟨before, replayed, beforeSize, members⟩ := ih
    let p := finCongr earlier.addressed.length_eq.symm edge
    let last := earlier.addressed.leaves[p]
    have available : (∃ i : Fin before.1.n, last = ⟨i.val, []⟩) ∨
        ∃ parent ∈ before.1.history.addressed.splits.map Prod.fst, last = parent.left ∨ last = parent.right := by
      rcases earlier.addressed_leaf_origin (List.getElem_mem p.isLt) with ⟨i, origin⟩ | ⟨parent, split, child⟩
      · exact .inl ⟨finCongr beforeSize.symm i, origin⟩
      · exact .inr ⟨parent, (members parent).mpr (.inr split), child⟩
    obtain ⟨out, added, outSize, effect⟩ := completeHistoryStep_success before.1 before.2 available
    rw [earlier.addressed_insert_splits, List.foldlM_append, replayed]
    refine ⟨out, ?_, outSize.trans beforeSize, ?_⟩
    · change List.foldlM completeHistoryStep before [last] = some out
      simpa only [List.foldlM_cons, List.foldlM_nil, bind_pure] using added
    · intro a
      rw [effect, members, List.mem_append, List.mem_singleton, or_assoc]

private structure HistoryCompletion (s t : PresentationShape) where
  shape : PresentationShape
  word : StarWord
  size : shape.n = s.n
  members : ∀ b, b ∈ shape.history.addressed.splits.map Prod.fst ↔
    b ∈ s.history.addressed.splits.map Prod.fst ∨ b ∈ t.history.addressed.splits.map Prod.fst
  replay : ∀ start : CoordinateData, start.shape = s →
    ∃ action, replayChecked start word.val = .ok action ∧ action.target.shape = shape
  replayStructural : ∀ start : ValidatedPresentation, start.shape = s →
    ∃ action, ClusterFactorization.replayStructural start word.val = .ok action ∧ action.val.target.shape = shape ∧
      action.val.HasIdentityMarking ∧ action.val.Admissible

/-- Fill missing addresses from another checked history in its own insertion order. -/
private def completeHistory (s t : PresentationShape) (size : s.n = t.n) : HistoryCompletion s t :=
  let start : PresentationShape × StarWord := (s, ⟨[], by simp⟩)
  match h : (t.history.addressed.splits.map Prod.fst).foldlM completeHistoryStep start with
  | some (shape, reverseWord) =>
    have facts : shape.n = t.n ∧ ∀ b, b ∈ shape.history.addressed.splits.map Prod.fst ↔
        b ∈ s.history.addressed.splits.map Prod.fst ∨ b ∈ t.history.addressed.splits.map Prod.fst := by
      obtain ⟨out, done, base, members⟩ := completeHistoryFold_success start t.history size
      have same : out = (shape, reverseWord) := Option.some.inj (done.symm.trans h)
      subst out
      exact ⟨base, members⟩
    ⟨shape, ⟨reverseWord.val.reverse, fun m hm => reverseWord.property m (List.mem_reverse.mp hm)⟩,
      facts.1.trans size.symm, facts.2, by
        intro data same
        have initial : ReplaysHistory data start :=
          ⟨ValidInput.refl data, replayChecked_nil _, (congrArg CoordinateData.shape (ValidInput.refl_target _)).trans same⟩
        exact completeHistoryFold_preserves (replaysHistory_star data) _ initial h, by
        intro data same
        have initial : ReplaysStructuralHistory data start :=
          ⟨⟨StructuralInput.refl data, rfl⟩, replayStructural_nil data, same, rfl,
            StructuralInput.admissible_refl data⟩
        exact completeHistoryFold_preserves (replaysStructuralHistory_star data) _ initial h⟩
  | none => False.elim (by
    obtain ⟨out, done, _, _⟩ := completeHistoryFold_success start t.history size
    rw [done] at h
    cases h)

/-- A pair of actual refinements with the same ordered abstract leaves. -/
structure SynchronizedShapes (startSource startTarget : PresentationShape) where
  source : PresentationShape
  target : PresentationShape
  sourceWord : List Move
  targetWord : List Move
  same_splits : ∀ a, a ∈ source.history.addressed.splits.map Prod.fst ↔
    a ∈ target.history.addressed.splits.map Prod.fst
  leaves_eq : source.history.addressed.leaves = target.history.addressed.leaves
  source_stars : ∀ m ∈ sourceWord, m.IsStar
  target_stars : ∀ m ∈ targetWord, m.IsStar
  source_replays : ∀ start : CoordinateData, start.shape = startSource →
    ∃ action, replayChecked start sourceWord = .ok action ∧ action.target.shape = source
  target_replays : ∀ start : CoordinateData, start.shape = startTarget →
    ∃ action, replayChecked start targetWord = .ok action ∧ action.target.shape = target
  source_replaysStructural : ∀ start : ValidatedPresentation, start.shape = startSource →
    ∃ action, replayStructural start sourceWord = .ok action ∧ action.val.target.shape = source ∧
      action.val.HasIdentityMarking ∧ action.val.Admissible
  target_replaysStructural : ∀ start : ValidatedPresentation, start.shape = startTarget →
    ∃ action, replayStructural start targetWord = .ok action ∧ action.val.target.shape = target ∧
      action.val.HasIdentityMarking ∧ action.val.Admissible

/-- Fill the missing split addresses, assuming the minimal cycles have already been aligned. -/
def synchronizeShapes (source target : PresentationShape) (size : source.n = target.n) :
    SynchronizedShapes source target :=
  let left := completeHistory source target size
  let right := completeHistory target source size.symm
  have splits (a : Address) : a ∈ left.shape.history.addressed.splits.map Prod.fst ↔
      a ∈ right.shape.history.addressed.splits.map Prod.fst :=
    (left.members a).trans (or_comm.trans (right.members a).symm)
  have sameBase : left.shape.n = right.shape.n := left.size.trans (size.trans right.size.symm)
  have leaves := History.addressed_leaves_eq_of_splits left.shape.history right.shape.history sameBase splits
  ⟨left.shape, right.shape, left.word.val, right.word.val, splits, leaves, left.word.property, right.word.property,
    left.replay, right.replay, left.replayStructural, right.replayStructural⟩

/-- The accumulated admissible action at one side of a synchronized boundary. -/
structure ReplayedSide (start : ValidatedPresentation) (finish : PresentationShape) where
  word : List Move
  action : {a : StructuralInput // a.source = start}
  replayed : replayStructural start word = .ok action
  shape : action.val.target.shape = finish
  marking : action.val.HasIdentityMarking
  admissible : action.val.Admissible

/-- Regard a certified auxiliary replay as a segment of a synchronized side. -/
@[expose] def ReplayedSide.ofAuxiliary {start : ValidatedPresentation} {q : PresentationShape}
    {L : q.LatticeCoordinates ≃ₗ[ℤ] start.shape.LatticeCoordinates} {word : List Move}
    (replay : AuxiliaryReplay start q L word) : ReplayedSide start q :=
  ⟨word, ⟨replay.step.input, replay.step.source_eq⟩, replay.replayed, replay.step.target_shape,
    replay.step.hasIdentityMarking, replay.admissible⟩

/-- Compose two replayed segments, preserving the exact admissible action. -/
@[expose] def ReplayedSide.appendWord {start : ValidatedPresentation} {finish endShape : PresentationShape}
    (previous : ReplayedSide start finish) (suffix : ReplayedSide previous.action.val.target endShape) :
    ReplayedSide start endShape :=
  let step := suffix.action
  ⟨previous.word ++ suffix.word, ⟨previous.action.val.comp step.val step.property, previous.action.property⟩,
    replayStructural_append previous.replayed suffix.replayed, suffix.shape,
    StructuralInput.comp_hasIdentityMarking step.property previous.marking suffix.marking,
    StructuralInput.Admissible.comp step.property previous.admissible suffix.admissible⟩

/-- Append an admissible move that preserves the directed marking. -/
@[expose] def ReplayedSide.append {start : ValidatedPresentation} {finish : PresentationShape}
    (previous : ReplayedSide start finish) {move : Move} {step : StructuralInput}
    (adjacent : step.source = previous.action.val.target)
    (checked : move.interpretStructural previous.action.val.target = .ok ⟨step, adjacent⟩)
    (marking : step.HasIdentityMarking) (admissible : step.Admissible) :
    ReplayedSide start step.target.shape :=
  previous.appendWord ⟨[move], ⟨step, adjacent⟩, replayStructural_single checked, rfl, marking, admissible⟩

private def replayRefinement (start : ValidatedPresentation) (finish : PresentationShape) (word : List Move)
    (works : ∃ a, replayStructural start word = .ok a ∧ a.val.target.shape = finish ∧
      a.val.HasIdentityMarking ∧ a.val.Admissible) : ReplayedSide start finish :=
  match checked : replayStructural start word with
  | .error _ => False.elim (by
    obtain ⟨a, ok, _⟩ := works
    rw [checked] at ok
    cases ok)
  | .ok action => by
    have facts : action.val.target.shape = finish ∧ action.val.HasIdentityMarking ∧ action.val.Admissible := by
      obtain ⟨a, ok, facts⟩ := works
      rw [checked] at ok
      exact Except.ok.inj ok ▸ facts
    exact ⟨word, action, checked, facts.1, facts.2.1, facts.2.2⟩

/-- Reframe a replayed side using the ordinary two frame moves. -/
def ReplayedSide.inFrame {start : ValidatedPresentation} {finish : PresentationShape}
    (previous : ReplayedSide start finish) {f : Fan}
    (e : Fan.FrameChange f previous.action.val.target.shape.fan) :
    ReplayedSide start (previous.action.val.target.shape.inFrame e) :=
  previous.appendWord (.ofAuxiliary (frameReplayStructural previous.action.val.target e))

/-- The pending action between the synchronized specified lattices. -/
@[expose] def synchronizedResidual (input : StructuralInput)
    (left : {a : StructuralInput // a.source = input.source})
    (right : {a : StructuralInput // a.source = input.target}) : StructuralInput :=
  (left.val.symm.comp input left.property.symm).comp right.val right.property

private theorem synchronizedResidual_apply (input : StructuralInput)
    (left : {a : StructuralInput // a.source = input.source})
    (right : {a : StructuralInput // a.source = input.target}) (x : Fin right.val.target.rank → ℤ) :
    let targetCast := LinearEquiv.piCongrLeft' ℤ (fun _ => ℤ) (finCongr (congrArg ValidatedPresentation.rank right.property))
    let sourceCast := LinearEquiv.piCongrLeft' ℤ (fun _ => ℤ)
      (finCongr (congrArg ValidatedPresentation.rank left.property.symm))
    (synchronizedResidual input left right).pullbackEquiv x =
      left.val.pullbackEquiv.symm (sourceCast (input.pullbackEquiv (targetCast (right.val.pullbackEquiv x)))) := by
  let first := left.val.symm.comp input left.property.symm
  let targetCast := LinearEquiv.piCongrLeft' ℤ (fun _ => ℤ) (finCongr (congrArg ValidatedPresentation.rank right.property))
  let y := targetCast (right.val.pullbackEquiv x)
  exact (LinearEquiv.congr_fun (first.comp_pullbackEquiv right.val right.property) x).trans
    ((LinearEquiv.congr_fun (left.val.symm.comp_pullbackEquiv input left.property.symm) y).trans
      (LinearEquiv.congr_fun left.val.symm_pullbackEquiv _))

/-- Appending a source move composes the specified residual with the inverse of that move. -/
theorem synchronizedResidual_appendSource (input : StructuralInput)
    (left : {a : StructuralInput // a.source = input.source})
    (right : {a : StructuralInput // a.source = input.target})
    (step : StructuralInput) (adjacent : step.source = left.val.target)
    (x : Fin right.val.target.rank → ℤ) :
    step.pullbackEquiv
      ((synchronizedResidual input ⟨left.val.comp step adjacent, left.property⟩ right).pullbackEquiv x) =
    (LinearEquiv.piCongrLeft' ℤ (fun _ => ℤ) (finCongr (congrArg ValidatedPresentation.rank adjacent).symm))
      ((synchronizedResidual input left right).pullbackEquiv x) := by
  let e := LinearEquiv.piCongrLeft' ℤ (fun _ => ℤ) (finCongr (congrArg ValidatedPresentation.rank adjacent))
  let back := LinearEquiv.piCongrLeft' ℤ (fun _ => ℤ) (finCongr (congrArg ValidatedPresentation.rank adjacent).symm)
  let map := step.pullbackEquiv.trans (e.trans left.val.pullbackEquiv)
  have reverse : (left.val.comp step adjacent).pullbackEquiv.symm = map.symm :=
    congrArg (fun g : (Fin step.target.rank → ℤ) ≃ₗ[ℤ] (Fin left.val.source.rank → ℤ) => g.symm)
      (left.val.comp_pullbackEquiv step adjacent)
  let targetCast := LinearEquiv.piCongrLeft' ℤ (fun _ => ℤ) (finCongr (congrArg ValidatedPresentation.rank right.property))
  let sourceCast := LinearEquiv.piCongrLeft' ℤ (fun _ => ℤ)
    (finCongr (congrArg ValidatedPresentation.rank left.property.symm))
  let z := sourceCast (input.pullbackEquiv (targetCast (right.val.pullbackEquiv x)))
  have new := synchronizedResidual_apply input ⟨left.val.comp step adjacent, left.property⟩ right x
  have old := synchronizedResidual_apply input left right x
  calc
    _ = step.pullbackEquiv ((left.val.comp step adjacent).pullbackEquiv.symm z) := congrArg step.pullbackEquiv new
    _ = step.pullbackEquiv (map.symm z) := congrArg step.pullbackEquiv (LinearEquiv.congr_fun reverse z)
    _ = back (left.val.pullbackEquiv.symm z) := step.pullbackEquiv.apply_symm_apply _
    _ = _ := congrArg back old.symm

/-- Appending a target move precomposes the residual with that move's pullback. -/
theorem synchronizedResidual_appendTarget (input : StructuralInput)
    (left : {a : StructuralInput // a.source = input.source})
    (right : {a : StructuralInput // a.source = input.target})
    (step : StructuralInput) (adjacent : step.source = right.val.target)
    (x : Fin step.target.rank → ℤ) :
    (synchronizedResidual input left ⟨right.val.comp step adjacent, right.property⟩).pullbackEquiv x =
      (synchronizedResidual input left right).pullbackEquiv
        ((LinearEquiv.piCongrLeft' ℤ (fun _ => ℤ) (finCongr (congrArg ValidatedPresentation.rank adjacent)))
          (step.pullbackEquiv x)) := by
  let e := LinearEquiv.piCongrLeft' ℤ (fun _ => ℤ) (finCongr (congrArg ValidatedPresentation.rank adjacent))
  let targetCast := LinearEquiv.piCongrLeft' ℤ (fun _ => ℤ) (finCongr (congrArg ValidatedPresentation.rank right.property))
  let sourceCast := LinearEquiv.piCongrLeft' ℤ (fun _ => ℤ)
    (finCongr (congrArg ValidatedPresentation.rank left.property.symm))
  let carry := left.val.pullbackEquiv.symm ∘ sourceCast ∘ input.pullbackEquiv ∘ targetCast
  have new := synchronizedResidual_apply input left ⟨right.val.comp step adjacent, right.property⟩ x
  have old := synchronizedResidual_apply input left right (e (step.pullbackEquiv x))
  exact new.trans ((congrArg carry (LinearEquiv.congr_fun (right.val.comp_pullbackEquiv step adjacent) x)).trans old.symm)

/-- Synchronization at arbitrary rank when the input's directed origins already match. -/
structure AlignedSynchronization (input : StructuralInput) where
  sourceShape : PresentationShape
  targetShape : PresentationShape
  source : ReplayedSide input.source sourceShape
  target : ReplayedSide input.target targetShape
  leaves : targetShape.history.addressed.leaves = sourceShape.history.addressed.leaves
  splits : ∀ a, a ∈ targetShape.history.addressed.splits.map Prod.fst ↔
    a ∈ sourceShape.history.addressed.splits.map Prod.fst

theorem AlignedSynchronization.same_leaves {input : StructuralInput} (sync : AlignedSynchronization input) :
    sync.target.action.val.target.shape.history.addressed.leaves =
      sync.source.action.val.target.shape.history.addressed.leaves := by
  rw [sync.source.shape, sync.target.shape, sync.leaves]

theorem AlignedSynchronization.same_splits {input : StructuralInput} (sync : AlignedSynchronization input)
    (a : Address) : a ∈ sync.target.action.val.target.shape.history.addressed.splits.map Prod.fst ↔
      a ∈ sync.source.action.val.target.shape.history.addressed.splits.map Prod.fst := by
  rw [sync.source.shape, sync.target.shape]
  exact sync.splits a

theorem AlignedSynchronization.cycleSize {input : StructuralInput} (sync : AlignedSynchronization input) :
    sync.target.action.val.target.shape.cycle.vertices.length =
      sync.source.action.val.target.shape.cycle.vertices.length :=
  sync.target.action.val.target.shape.history.addressed.length_eq.symm.trans
    ((congrArg List.length sync.same_leaves).trans sync.source.action.val.target.shape.history.addressed.length_eq)

/-- The correspondence of the synchronized rays, in the two fan index types. -/
@[expose] def AlignedSynchronization.rayEquiv {input : StructuralInput} (sync : AlignedSynchronization input) :
    Fin sync.target.action.val.target.shape.fan.rays.size ≃ Fin sync.source.action.val.target.shape.fan.rays.size :=
  sync.source.action.val.target.shape.boundaryRayEquiv sync.target.action.val.target.shape sync.cycleSize

theorem AlignedSynchronization.rayEquiv_succ {input : StructuralInput} (sync : AlignedSynchronization input)
    (u : Fin sync.target.action.val.target.shape.fan.rays.size) :
    sync.rayEquiv (finRotate _ u) = finRotate _ (sync.rayEquiv u) :=
  PresentationShape.boundaryRayEquiv_succ _ _ _ u

/-- Continue the source word with an auxiliary replay that preserves the addressed history. -/
@[expose] def AlignedSynchronization.applySource {input : StructuralInput} (sync : AlignedSynchronization input)
    {q : PresentationShape} {L : q.LatticeCoordinates ≃ₗ[ℤ] sync.source.action.val.target.shape.LatticeCoordinates}
    {word : List Move} (replay : AuxiliaryReplay sync.source.action.val.target q L word)
    (leaves : q.history.addressed.leaves = sync.source.action.val.target.shape.history.addressed.leaves)
    (splits : ∀ a, a ∈ q.history.addressed.splits.map Prod.fst ↔
      a ∈ sync.source.action.val.target.shape.history.addressed.splits.map Prod.fst) :
    AlignedSynchronization input :=
  ⟨q, sync.targetShape, sync.source.appendWord (.ofAuxiliary replay), sync.target,
    (congrArg (fun p : PresentationShape => p.history.addressed.leaves) sync.target.shape).symm.trans
      (sync.same_leaves.trans leaves.symm), fun a => by
        rw [← sync.target.shape]
        exact (sync.same_splits a).trans (splits a).symm⟩

/-- Reframe the source while keeping the synchronized target presentation. -/
def AlignedSynchronization.inSourceFrame {input : StructuralInput} (sync : AlignedSynchronization input)
    {f : Fan} (e : Fan.FrameChange f sync.source.action.val.target.shape.fan) :
    {next : AlignedSynchronization input //
      next.source.action.val.target.shape.fan = f ∧ next.target.action = sync.target.action} :=
  let frame := frameReplayStructural sync.source.action.val.target e
  let next := sync.applySource frame rfl (fun _ => Iff.rfl)
  ⟨next, congrArg PresentationShape.fan frame.step.target_shape, rfl⟩

theorem AlignedSynchronization.inSourceFrame_source_shape {input : StructuralInput}
    (sync : AlignedSynchronization input) {f : Fan} (e : Fan.FrameChange f sync.source.action.val.target.shape.fan) :
    (sync.inSourceFrame e).val.source.action.val.target.shape = sync.source.action.val.target.shape.inFrame e :=
  (frameReplayStructural sync.source.action.val.target e).step.target_shape

/-- The target refinement is retained by a source frame change. -/
def AlignedSynchronization.inSourceFrame_targetPath {input : StructuralInput} (sync : AlignedSynchronization input)
    {f base : Fan} (e : Fan.FrameChange f sync.source.action.val.target.shape.fan)
    (path : Fan.StarPath base sync.target.action.val.target.shape.fan) :
    Fan.StarPath base (sync.inSourceFrame e).val.target.action.val.target.shape.fan :=
  let same := congrArg (fun step => step.val.target.shape.fan) (sync.inSourceFrame e).property.2
  (path.toEndpoint same.symm).val

theorem AlignedSynchronization.inSourceFrame_targetPath_eq {input : StructuralInput} (sync : AlignedSynchronization input)
    {f base : Fan} (e : Fan.FrameChange f sync.source.action.val.target.shape.fan)
    (path : Fan.StarPath base sync.target.action.val.target.shape.fan) :
    let same := congrArg (fun step => step.val.target.shape.fan) (sync.inSourceFrame e).property.2
    sync.inSourceFrame_targetPath e path = (path.toEndpoint same.symm).val := by
  unfold inSourceFrame_targetPath
  rfl

/-- Reframe the target while keeping the synchronized source presentation. -/
def AlignedSynchronization.inTargetFrame {input : StructuralInput} (sync : AlignedSynchronization input)
    {f : Fan} (e : Fan.FrameChange f sync.target.action.val.target.shape.fan) :
    {next : AlignedSynchronization input //
      next.target.action.val.target.shape.fan = f ∧ next.source.action = sync.source.action} := by
  let step := sync.target.inFrame e
  let next : AlignedSynchronization input :=
    ⟨sync.sourceShape, _, sync.source, step,
      sync.same_leaves.trans (congrArg (fun p : PresentationShape => p.history.addressed.leaves) sync.source.shape),
      fun a => by
        rw [← sync.source.shape]
        exact sync.same_splits a⟩
  exact ⟨next, congrArg PresentationShape.fan step.shape, rfl⟩

/-- Refine the two directed histories by taking their union in abstract addresses. -/
def synchronizeAligned (input : StructuralInput) : AlignedSynchronization input :=
  let shapes := synchronizeShapes input.source.shape input.target.shape input.sameBoundarySize.symm
  ⟨shapes.source, shapes.target,
    replayRefinement input.source shapes.source shapes.sourceWord (shapes.source_replaysStructural input.source rfl),
    replayRefinement input.target shapes.target shapes.targetWord (shapes.target_replaysStructural input.target rfl),
    shapes.leaves_eq.symm, fun a => (shapes.same_splits a).symm⟩

theorem AlignedSynchronization.residual_hasIdentityMarking {input : StructuralInput}
    (sync : AlignedSynchronization input) (marking : input.HasIdentityMarking) :
    (synchronizedResidual input sync.source.action sync.target.action).HasIdentityMarking := by
  let left := sync.source.action
  let right := sync.target.action
  let first := left.val.symm.comp input left.property.symm
  exact StructuralInput.comp_hasIdentityMarking (first := first) (second := right.val) right.property
    (StructuralInput.comp_hasIdentityMarking (first := left.val.symm) (second := input) left.property.symm
      (left.val.symm_hasIdentityMarking sync.source.marking) marking) sync.target.marking

/-- Extend the synchronized residual action to the full auxiliary lattices. -/
def AlignedSynchronization.extend {input : StructuralInput} (sync : AlignedSynchronization input)
    (marking : input.HasIdentityMarking) :
    let residual := synchronizedResidual input sync.source.action sync.target.action
    residual.source.contracted.HistoryExtension residual.target.contracted residual.pullbackEquiv sync.cycleSize := by
  let residual := synchronizedResidual input sync.source.action sync.target.action
  exact residual.extendAlignedBoundary (sync.residual_hasIdentityMarking marking) sync.same_leaves sync.same_splits

theorem AlignedSynchronization.residual_admissible {input : StructuralInput}
    (sync : AlignedSynchronization input) (admissible : input.Admissible) :
    (synchronizedResidual input sync.source.action sync.target.action).Admissible := by
  let left := sync.source.action
  let right := sync.target.action
  let first := left.val.symm.comp input left.property.symm
  exact StructuralInput.Admissible.comp (first := first) (second := right.val) right.property
    (StructuralInput.Admissible.comp (first := left.val.symm) (second := input)
      left.property.symm sync.source.admissible.symm admissible) sync.target.admissible

/-- The full auxiliary isometry after synchronizing the two boundaries. -/
def AlignedSynchronization.pullback {input : StructuralInput} (sync : AlignedSynchronization input)
    (marking : input.HasIdentityMarking) :
    sync.target.action.val.target.shape.LatticeCoordinates ≃ₗ[ℤ]
      sync.source.action.val.target.shape.LatticeCoordinates :=
  let residual := synchronizedResidual input sync.source.action sync.target.action
  residual.source.contracted.extendByExceptional residual.target.contracted residual.pullbackEquiv
    (sync.extend marking).exceptionals

/-- On the embedded specified lattice the auxiliary map acts by the replayed residual. -/
theorem AlignedSynchronization.pullback_embedding {input : StructuralInput} (sync : AlignedSynchronization input)
    (marking : input.HasIdentityMarking) :
    let residual := synchronizedResidual input sync.source.action sync.target.action
    ∀ x, sync.pullback marking (residual.target.contracted.embedding x) =
      residual.source.contracted.embedding (residual.pullbackEquiv x) :=
  let residual := synchronizedResidual input sync.source.action sync.target.action
  residual.source.contracted.extendByExceptional_embedding _ _ (sync.extend marking).exceptionals

theorem AlignedSynchronization.pullback_pairing {input : StructuralInput} (sync : AlignedSynchronization input)
    (marking : input.HasIdentityMarking) :
    let p := sync.source.action.val.target.shape
    let q := sync.target.action.val.target.shape
    ∀ x y, (p.fan.gram p.labels.size).toBilin' (sync.pullback marking x) (sync.pullback marking y) =
      (q.fan.gram q.labels.size).toBilin' x y := by
  let residual := synchronizedResidual input sync.source.action sync.target.action
  exact residual.source.contracted.extendByExceptional_pairing _ _ _ residual.preserves_pairing

theorem AlignedSynchronization.pullback_canonical {input : StructuralInput} (sync : AlignedSynchronization input)
    (marking : input.HasIdentityMarking) :
    sync.pullback marking sync.target.action.val.target.shape.canonicalClass =
      sync.source.action.val.target.shape.canonicalClass := by
  let residual := synchronizedResidual input sync.source.action sync.target.action
  exact residual.extendByExceptional_canonical (sync.extend marking).exceptionals

theorem AlignedSynchronization.pullback_boundary {input : StructuralInput} (sync : AlignedSynchronization input)
    (marking : input.HasIdentityMarking) :
    let p := sync.source.action.val.target.shape
    let q := sync.target.action.val.target.shape
    ∀ i, sync.pullback marking (q.boundaryClass (q.rayOfVertex i)) =
      p.boundaryClass (p.rayOfVertex (finCongr sync.cycleSize i)) :=
  (sync.extend marking).boundary

private theorem cast_boundary {p q : PresentationShape} (same : p = q) (i : Fin p.cycle.vertices.length) :
    (same ▸ p.boundaryClass (p.rayOfVertex i) : q.LatticeCoordinates) =
      q.boundaryClass (q.rayOfVertex (finCongr (congrArg (fun a : PresentationShape => a.cycle.vertices.length) same) i)) := by
  subst q
  rfl

private theorem cast_rank_back {p q : ValidatedPresentation} (same : p = q) (x : Fin q.rank → ℤ) :
    (same ▸ (LinearEquiv.piCongrLeft' ℤ (fun _ => ℤ) (finCongr (congrArg ValidatedPresentation.rank same).symm)) x :
      Fin q.rank → ℤ) = x := by
  subst q
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- A source word transports the synchronized auxiliary map by its certified inverse action. -/
theorem AlignedSynchronization.applySource_pullback {input : StructuralInput} (sync : AlignedSynchronization input)
    (marking : input.HasIdentityMarking) {q : PresentationShape}
    {L : q.LatticeCoordinates ≃ₗ[ℤ] sync.source.action.val.target.shape.LatticeCoordinates} {word : List Move}
    (replay : AuxiliaryReplay sync.source.action.val.target q L word)
    (leaves : q.history.addressed.leaves = sync.source.action.val.target.shape.history.addressed.leaves)
    (splits : ∀ a, a ∈ q.history.addressed.splits.map Prod.fst ↔
      a ∈ sync.source.action.val.target.shape.history.addressed.splits.map Prod.fst)
    (cycle : q.cycle.vertices.length = sync.source.action.val.target.shape.cycle.vertices.length)
    (boundary_image : ∀ i : Fin sync.source.action.val.target.shape.cycle.vertices.length,
      L (q.boundaryClass (q.rayOfVertex (finCongr cycle.symm i))) =
        sync.source.action.val.target.shape.boundaryClass (sync.source.action.val.target.shape.rayOfVertex i))
    (x : sync.target.action.val.target.shape.LatticeCoordinates) :
    let out := sync.applySource replay leaves splits
    let shape : out.source.action.val.target.shape = q := out.source.shape
    L (shape ▸ out.pullback marking x : q.LatticeCoordinates) = sync.pullback marking x := by
  let endpoint := sync.source.action.val.target
  let target := sync.target.action.val.target
  let step := replay.step
  let out := sync.applySource replay leaves splits
  let shape : out.source.action.val.target.shape = q := out.source.shape
  let cast := LinearEquiv.cast (R := ℤ) (M := fun p : PresentationShape => p.LatticeCoordinates) shape
  let A := (L.toLinearMap.comp cast.toLinearMap).comp (out.pullback marking).toLinearMap
  let B := (sync.pullback marking).toLinearMap
  have cast_apply {p q : PresentationShape} (same : p = q) (z : p.LatticeCoordinates) :
      (LinearEquiv.cast (R := ℤ) (M := fun a : PresentationShape => a.LatticeCoordinates) same) z =
        (same ▸ z : q.LatticeCoordinates) := by
    subst q
    rfl
  have transport (z : out.source.action.val.target.shape.LatticeCoordinates) :
      cast z = (shape ▸ z : q.LatticeCoordinates) := cast_apply shape z
  change L (shape ▸ out.pullback marking x : q.LatticeCoordinates) = sync.pullback marking x
  rw [← transport]
  change A x = B x
  apply LinearMap.congr_fun (target.contracted.auxiliaryMap_ext target.contraction_eq (A := A) (B := B) ?_ ?_)
  · intro y
    change L
      (cast (out.pullback marking (target.contracted.embedding y))) =
      sync.pullback marking (target.contracted.embedding y)
    rw [transport]
    have new := out.pullback_embedding marking y
    have old := sync.pullback_embedding marking y
    let g := synchronizedResidual input sync.source.action sync.target.action
    let next := synchronizedResidual input out.source.action out.target.action
    change out.pullback marking (target.contracted.embedding y) =
      step.input.target.contracted.embedding (next.pullbackEquiv y) at new
    change sync.pullback marking (target.contracted.embedding y) = endpoint.contracted.embedding (g.pullbackEquiv y) at old
    rw [new, old]
    have embed := step.embedding_apply (next.pullbackEquiv y)
    rw [Coordinates.embedding_castShape] at embed
    have update := synchronizedResidual_appendSource input sync.source.action sync.target.action step.input step.source_eq y
    have acted :
        Eq.rec (motive := fun p _ => Fin p.rank → ℤ)
          (step.input.pullbackEquiv (next.pullbackEquiv y)) step.source_eq =
          g.pullbackEquiv y := by
      change step.input.pullbackEquiv (next.pullbackEquiv y) = _ at update
      rw [update]
      exact cast_rank_back step.source_eq (g.pullbackEquiv y)
    exact embed.trans (congrArg endpoint.contracted.embedding acted)
  · intro u
    let i := target.shape.rayOfVertex.symm u
    have ray : target.shape.rayOfVertex i = u := target.shape.rayOfVertex.apply_symm_apply u
    have old := sync.pullback_boundary marking i
    have new := out.pullback_boundary marking i
    change L
      (cast (out.pullback marking (target.shape.boundaryClass u))) =
      sync.pullback marking (target.shape.boundaryClass u)
    rw [transport, ← ray]
    have boundary := cast_boundary shape (finCongr out.cycleSize i)
    have index : finCongr (congrArg (fun a : PresentationShape => a.cycle.vertices.length) shape)
        (finCongr out.cycleSize i) =
        finCongr cycle.symm (finCongr sync.cycleSize i) := Fin.ext rfl
    rw [index] at boundary
    exact (congrArg (fun z => L (shape ▸ z)) new).trans
      ((congrArg L boundary).trans ((boundary_image (finCongr sync.cycleSize i)).trans old.symm))

/-- Express the residual after reframing in the old source coordinates. -/
theorem AlignedSynchronization.inSourceFrame_pullback {input : StructuralInput}
    (sync : AlignedSynchronization input) (marking : input.HasIdentityMarking)
    {f : Fan} (e : Fan.FrameChange f sync.source.action.val.target.shape.fan)
    (x : sync.target.action.val.target.shape.LatticeCoordinates) :
    let out := sync.inSourceFrame e
    let shape := sync.inSourceFrame_source_shape e
    let target := congrArg (fun step : {a : StructuralInput // a.source = input.target} =>
      step.val.target.shape) out.property.2
    sync.source.action.val.target.shape.inFramePullback e
      (shape ▸ out.val.pullback marking (target.symm ▸ x) :
        (sync.source.action.val.target.shape.inFrame e).LatticeCoordinates) =
      sync.pullback marking x :=
  sync.applySource_pullback marking (frameReplayStructural sync.source.action.val.target e)
    rfl (fun _ => Iff.rfl) rfl (sync.source.action.val.target.shape.inFramePullback_marked e) x

theorem AlignedSynchronization.pullback_boundaryClass {input : StructuralInput} (sync : AlignedSynchronization input)
    (marking : input.HasIdentityMarking) (u : Fin sync.target.action.val.target.shape.fan.rays.size) :
    sync.pullback marking (sync.target.action.val.target.shape.boundaryClass u) =
      sync.source.action.val.target.shape.boundaryClass (sync.rayEquiv u) := by
  let q := sync.target.action.val.target.shape
  have h := sync.pullback_boundary marking (q.rayOfVertex.symm u)
  rwa [Equiv.apply_symm_apply] at h

theorem AlignedSynchronization.pullback_admissible {input : StructuralInput} (sync : AlignedSynchronization input)
    (marking : input.HasIdentityMarking) (admissible : input.Admissible) :
    let p := sync.source.action.val.target.shape
    let q := sync.target.action.val.target.shape
    let L := sync.pullback marking
    let S := (p.fan.gram p.labels.size).toBilin'
    let T := (q.fan.gram q.labels.size).toBilin'
    L '' Lattice.positiveCone T q.numericalMonoid = Lattice.positiveCone S p.numericalMonoid ∧
      L '' Lattice.positiveNumericalExceptionals T q.canonicalClass q.numericalMonoid =
        Lattice.positiveNumericalExceptionals S p.canonicalClass p.numericalMonoid :=
  (sync.residual_admissible admissible).extendByExceptional (sync.extend marking).exceptionals

private def alignmentDirection : Orientation → List Move
  | .preserving => []
  | .reversing => [.reverseOrientation]

private def alignmentRotation {n : ℕ} (shift : Fin n) : List Move :=
  if shift.val = 0 then [] else [.rotateBoundary shift.val]

private def alignmentStructuralWord (input : StructuralInput) : List Move :=
  haveI := input.marking.shift.neZero
  alignmentDirection input.marking.orientation ++ alignmentRotation (-input.marking.shift)

private theorem alignmentStructuralDirection (start : ValidatedPresentation) (orientation : Orientation) :
    ∃ action, replayStructural start (alignmentDirection orientation) = .ok action ∧
      HEq action.val.marking (⟨orientation, ⟨0, start.shape.history.base_pos⟩⟩ : BoundaryMarking start.shape.n) ∧
      action.val.Admissible := by
  cases orientation with
  | preserving =>
    exact ⟨_, replayStructural_nil start, HEq.rfl, StructuralInput.admissible_refl start⟩
  | reversing =>
    obtain ⟨step, seen, marking, admissible⟩ := PresentationShape.reverseOrientationStructural_succeeds start
    have interpreted : Move.reverseOrientation.interpretStructural start = .ok step := by
      rw [Move.interpretStructural_reverseOrientation, seen]
      rfl
    exact ⟨step, replayStructural_single interpreted, marking, admissible⟩

private theorem alignmentStructuralRotation (start : ValidatedPresentation) {n : ℕ}
    (size : start.shape.n = n) (shift : Fin n) :
    ∃ action, replayStructural start (alignmentRotation shift) = .ok action ∧
      HEq action.val.marking (⟨.preserving, shift⟩ : BoundaryMarking n) ∧ action.val.Admissible := by
  by_cases zero : shift.val = 0
  · rw [alignmentRotation, ite_eq_left zero]
    exact ⟨_, replayStructural_nil start, BoundaryMarking.heq_of_fields size rfl zero.symm,
      StructuralInput.admissible_refl start⟩
  · rw [alignmentRotation, ite_eq_right zero]
    let localShift := finCongr size.symm shift
    obtain ⟨step, seen, marking, admissible⟩ := PresentationShape.rotateBoundaryStructural_succeeds start localShift
    have interpreted : (Move.rotateBoundary shift.val).interpretStructural start = .ok step := by
      change (Move.rotateBoundary localShift.val).interpretStructural start = .ok step
      rw [Move.interpretStructural_rotateBoundary, seen]
      rfl
    exact ⟨step, replayStructural_single interpreted,
      marking.trans (BoundaryMarking.heq_of_fields size rfl rfl), admissible⟩

private theorem alignmentStructuralWord_succeeds (input : StructuralInput) :
    ∃ action, replayStructural input.target (alignmentStructuralWord input) = .ok action ∧
      (input.comp action.val action.property).HasIdentityMarking ∧ action.val.Admissible := by
  have := input.marking.shift.neZero
  let positive := input.source.shape.history.base_pos
  let direction : BoundaryMarking input.source.shape.n := ⟨input.marking.orientation, ⟨0, positive⟩⟩
  let rotation : BoundaryMarking input.source.shape.n := ⟨.preserving, -input.marking.shift⟩
  obtain ⟨turn, turned, markingTurn, admissibleTurn⟩ := alignmentStructuralDirection input.target input.marking.orientation
  let sizes := (congrArg (fun p : ValidatedPresentation => p.shape.n) turn.property).trans input.sameBoundarySize
  obtain ⟨shift, shifted, markingShift, admissibleShift⟩ :=
    alignmentStructuralRotation turn.val.target (turn.val.sameBoundarySize.trans sizes) rotation.shift
  let align := turn.val.comp shift.val shift.property
  have markingDir : HEq turn.val.marking direction :=
    markingTurn.trans (BoundaryMarking.heq_of_fields input.sameBoundarySize rfl rfl)
  have inverse : HEq align.marking input.marking.symm :=
    (StructuralInput.comp_marking shift.property sizes markingDir markingShift).trans
      (heq_of_eq (input.marking.symm_eq_reflect_rotate positive))
  refine ⟨⟨align, turn.property⟩, replayStructural_append turned shifted, ?_,
    StructuralInput.Admissible.comp shift.property admissibleTurn admissibleShift⟩
  apply eq_of_heq
  exact (StructuralInput.comp_marking (first := input) (second := align) turn.property rfl HEq.rfl inverse).trans
    (heq_of_eq (input.marking.comp_symm positive))

/-- Align the target of an arbitrary signed input and synchronize the two resulting histories. -/
structure StructuralSynchronization (input : StructuralInput) where
  alignmentWord : List Move
  alignment : {a : StructuralInput // a.source = input.target}
  replayed : replayStructural input.target alignmentWord = .ok alignment
  admissible : alignment.val.Admissible
  marking : (input.comp alignment.val alignment.property).HasIdentityMarking
  synchronized : AlignedSynchronization (input.comp alignment.val alignment.property)

/-- Construct the two finite words used for alignment and history synchronization. -/
def synchronizeStructural (input : StructuralInput) : StructuralSynchronization input :=
  let word := alignmentStructuralWord input
  match checked : replayStructural input.target word with
  | .error _ => False.elim (by
    obtain ⟨action, replayed, _⟩ := alignmentStructuralWord_succeeds input
    rw [show replayStructural input.target (alignmentStructuralWord input) = .error _ from checked] at replayed
    cases replayed)
  | .ok alignment => by
    have facts : (input.comp alignment.val alignment.property).HasIdentityMarking ∧ alignment.val.Admissible := by
      obtain ⟨action, replayed, facts⟩ := alignmentStructuralWord_succeeds input
      have eq : action = alignment := Except.ok.inj (replayed.symm.trans checked)
      exact eq ▸ facts
    exact ⟨word, alignment, checked, facts.2, facts.1, synchronizeAligned (input.comp alignment.val alignment.property)⟩

/-- Correct the target direction and then rotate its marked boundary to cancel the input marking. -/
def alignmentWord (input : ValidInput) : List Move :=
  haveI := input.marking.shift.neZero
  alignmentDirection input.marking.orientation ++ alignmentRotation (-input.marking.shift)

private theorem nil_marking {start : CoordinateData} {result : ValidInput} {n : ℕ}
    (size : start.shape.n = n) {marking : BoundaryMarking n}
    (direction : marking.orientation = .preserving) (shift : marking.shift.val = 0)
    (replayed : replayChecked start [] = .ok result) : HEq result.marking marking := by
  rw [replayChecked_nil] at replayed
  have eq := Except.ok.inj replayed
  subst result
  have identity := ValidInput.refl_hasIdentityMarking start
  unfold ValidInput.HasIdentityMarking at identity
  have same := (congrArg (fun c : CoordinateData => c.shape.n) (ValidInput.refl_source start)).trans size
  exact (heq_of_eq identity).trans (BoundaryMarking.heq_of_fields same direction.symm shift.symm)

private theorem alignmentDirection_marking {start : CoordinateData} {result : ValidInput} {n : ℕ}
    (size : start.shape.n = n) (positive : 0 < n) (orientation : Orientation)
    (replayed : replayChecked start (alignmentDirection orientation) = .ok result) :
    HEq result.marking (⟨orientation, ⟨0, positive⟩⟩ : BoundaryMarking n) := by
  cases orientation with
  | preserving => exact nil_marking size rfl rfl replayed
  | reversing =>
    have marking := Move.interpret_reverseOrientation_marking (replayChecked_single_of_ok replayed)
    exact marking.trans (BoundaryMarking.heq_of_fields size rfl rfl)

private theorem alignmentRotation_marking {start : CoordinateData} {result : ValidInput} {n : ℕ}
    (size : start.shape.n = n) (shift : Fin n)
    (replayed : replayChecked start (alignmentRotation shift) = .ok result) :
    HEq result.marking (⟨.preserving, shift⟩ : BoundaryMarking n) := by
  by_cases zero : shift.val = 0
  · rw [alignmentRotation, ite_eq_left zero] at replayed
    exact nil_marking size rfl zero replayed
  · rw [alignmentRotation, ite_eq_right zero] at replayed
    let localShift := finCongr size.symm shift
    have marking := Move.interpret_rotateBoundary_marking localShift (replayChecked_single_of_ok replayed)
    exact marking.trans (BoundaryMarking.heq_of_fields size rfl rfl)

private theorem alignmentDirection_inverse {start : CoordinateData} {result : ValidInput}
    (orientation : Orientation) (replayed : replayChecked start (alignmentDirection orientation) = .ok result) :
    replayChecked result.target (alignmentDirection orientation) = .ok result.symm := by
  cases orientation with
  | preserving =>
    simp only [alignmentDirection, replayChecked_nil, Except.ok.injEq] at replayed
    subst result
    simp only [alignmentDirection, replayChecked_nil, ValidInput.refl_target, ValidInput.symm_refl]
  | reversing =>
    exact replayChecked_single
      (Move.interpret_reverseOrientation_inverse (replayChecked_single_of_ok replayed)) result.symm_source

private theorem alignmentRotation_inverse {start : CoordinateData} {result : ValidInput} {n : ℕ}
    (size : start.shape.n = n) (shift : Fin n)
    (replayed : replayChecked start (alignmentRotation shift) = .ok result) :
    haveI := shift.neZero
    replayChecked result.target (alignmentRotation (-shift)) = .ok result.symm := by
  subst n
  have := shift.neZero
  by_cases zero : shift = 0
  · subst shift
    simp only [alignmentRotation, Fin.val_zero, ite_true, replayChecked_nil, Except.ok.injEq] at replayed
    subst result
    simp only [neg_zero, alignmentRotation, Fin.val_zero, ite_true, replayChecked_nil,
      ValidInput.refl_target, ValidInput.symm_refl]
  · have nz : shift.val ≠ 0 := fun h => zero (Fin.ext h)
    have backNz : (-shift).val ≠ 0 := fun h => zero (neg_eq_zero.mp (Fin.ext h))
    rw [alignmentRotation, ite_eq_right nz] at replayed
    rw [alignmentRotation, ite_eq_right backNz]
    exact replayChecked_single
      (Move.interpret_rotateBoundary_inverse shift (replayChecked_single_of_ok replayed)) result.symm_source

private theorem alignmentWord_marking (input : ValidInput) {alignment : ValidInput}
    (replayed : replayChecked input.target (alignmentWord input) = .ok alignment) :
    HEq alignment.marking input.marking.symm := by
  have := input.marking.shift.neZero
  obtain ⟨direction, rotation, turned, shifted, rfl⟩ := replayChecked_append_of_ok replayed
  let size : direction.source.shape.n = input.source.shape.n :=
    (congrArg (fun c : CoordinateData => c.shape.n) (replayChecked_source turned)).trans input.boundary_size
  have hdir := alignmentDirection_marking input.boundary_size input.source.shape.history.base_pos
    input.marking.orientation turned
  have hshift := alignmentRotation_marking (direction.boundary_size.trans size) (-input.marking.shift) shifted
  exact (ValidInput.comp_marking (replayChecked_source shifted) size hdir hshift).trans
    (heq_of_eq (input.marking.symm_eq_reflect_rotate input.source.shape.history.base_pos))

private theorem alignmentWord_correct (input : ValidInput) {alignment : ValidInput}
    (replayed : replayChecked input.target (alignmentWord input) = .ok alignment) :
    (input.comp alignment (replayChecked_source replayed)).HasIdentityMarking := by
  let action := input.comp alignment (replayChecked_source replayed)
  have marking := ValidInput.comp_marking (replayChecked_source replayed) rfl HEq.rfl
    (alignmentWord_marking input replayed)
  have identity := input.marking.comp_symm input.source.shape.history.base_pos
  have size := congrArg (fun c : CoordinateData => c.shape.n)
    (ValidInput.comp_source input alignment (replayChecked_source replayed)).symm
  change action.marking = ⟨.preserving, ⟨0, action.source.shape.history.base_pos⟩⟩
  exact eq_of_heq (marking.trans ((heq_of_eq identity).trans (BoundaryMarking.heq_of_fields size rfl rfl)))

/-- The synchronized presentations and their extended target-to-source lattice map. -/
structure SynchronizedInput where
  input : ValidInput
  sourceSide : ValidInput
  targetSide : ValidInput
  source_start : sourceSide.source = input.source
  target_start : targetSide.source = input.target
  pullback : targetSide.target.shape.LatticeCoordinates ≃ₗ[ℤ]
    sourceSide.target.shape.LatticeCoordinates
  preservesPairing : ∀ x y, (sourceSide.target.shape.fan.gram sourceSide.target.shape.labels.size).toBilin'
      (pullback x) (pullback y) =
    (targetSide.target.shape.fan.gram targetSide.target.shape.labels.size).toBilin' x y
  minimal_action :
    pullback.toLinearMap.comp targetSide.target.contracted.embedding =
      sourceSide.target.contracted.embedding.comp
        (((targetSide.pullbackEquiv.trans input.pullbackEquiv).trans
          sourceSide.pullbackEquiv.symm).toLinearMap)
  cycle_size : targetSide.target.shape.cycle.vertices.length =
    sourceSide.target.shape.cycle.vertices.length
  leaves_eq : targetSide.target.shape.history.addressed.leaves = sourceSide.target.shape.history.addressed.leaves
  preservesBoundary : ∀ i,
    pullback (targetSide.target.shape.boundaryClass (targetSide.target.shape.rayOfVertex i)) =
      sourceSide.target.shape.boundaryClass
        (sourceSide.target.shape.rayOfVertex (finCongr cycle_size i))

/-- The ray identification induced by the synchronized directed boundary. -/
@[expose] def SynchronizedInput.rayEquiv (s : SynchronizedInput) :
    Fin s.targetSide.target.shape.fan.rays.size ≃ Fin s.sourceSide.target.shape.fan.rays.size :=
  s.sourceSide.target.shape.boundaryRayEquiv s.targetSide.target.shape s.cycle_size

@[simp] theorem SynchronizedInput.rayEquiv_succ (s : SynchronizedInput)
    (u : Fin s.targetSide.target.shape.fan.rays.size) :
    s.rayEquiv (finRotate _ u) = finRotate _ (s.rayEquiv u) :=
  PresentationShape.boundaryRayEquiv_succ _ _ _ u

/-- The auxiliary pullback carries the strict boundary along the marked ray identification. -/
theorem SynchronizedInput.pullback_boundaryClass (s : SynchronizedInput)
    (u : Fin s.targetSide.target.shape.fan.rays.size) :
    s.pullback (s.targetSide.target.shape.boundaryClass u) =
      s.sourceSide.target.shape.boundaryClass (s.rayEquiv u) := by
  have h := s.preservesBoundary (s.targetSide.target.shape.rayOfVertex.symm u)
  rwa [Equiv.apply_symm_apply] at h

/-- The two recorded words extend both side actions while retaining the original input. -/
structure SynchronizedInput.Advances (s : SynchronizedInput) (sourceWord targetWord : List Move)
    (t : SynchronizedInput) : Prop where
  input_eq : t.input = s.input
  source : ReplayExtends s.sourceSide sourceWord t.sourceSide
  target : ReplayExtends s.targetSide targetWord t.targetSide
  target_stars : ∀ m ∈ targetWord, m.IsStar
  source_marking : s.sourceSide.HasIdentityMarking → t.sourceSide.HasIdentityMarking

namespace SynchronizedInput.Advances

/-- Keeping the same presentation on both sides contributes no moves. -/
theorem refl (s : SynchronizedInput) : s.Advances [] [] s :=
  ⟨rfl, ReplayExtends.nil _, ReplayExtends.nil _, by simp, id⟩

/-- Concatenate both synchronized replay words and retain their original input. -/
theorem append {s t u : SynchronizedInput} {a b c d : List Move} (first : s.Advances a b t)
    (second : t.Advances c d u) : s.Advances (a ++ c) (b ++ d) u where
  input_eq := second.input_eq.trans first.input_eq
  source := first.source.append second.source
  target := first.target.append second.target
  target_stars m hm := (List.mem_append.mp hm).elim (first.target_stars m) (second.target_stars m)
  source_marking := second.source_marking ∘ first.source_marking

end SynchronizedInput.Advances

/-- A synchronized state with a specified original input and a prescribed auxiliary pullback
on the two terminal presentations. -/
structure SynchronizedInput.WithPullback (input : ValidInput) (p q : PresentationShape)
    (L : q.LatticeCoordinates ≃ₗ[ℤ] p.LatticeCoordinates) where
  synchronized : SynchronizedInput
  input_eq : synchronized.input = input
  source_shape : synchronized.sourceSide.target.shape = p
  target_shape : synchronized.targetSide.target.shape = q
  pullback_eq : (source_shape ▸ (target_shape ▸ synchronized.pullback :
    q.LatticeCoordinates ≃ₗ[ℤ] synchronized.sourceSide.target.shape.LatticeCoordinates) :
    q.LatticeCoordinates ≃ₗ[ℤ] p.LatticeCoordinates) = L

/-- Assemble a synchronized state from the two composed side actions on its terminal presentations. -/
@[expose] def SynchronizedInput.ofSides (input left right : ValidInput)
    (hl : left.source = input.source) (hr : right.source = input.target)
    {p q : PresentationShape} (hp : left.target.shape = p) (hq : right.target.shape = q)
    (L : q.LatticeCoordinates ≃ₗ[ℤ] p.LatticeCoordinates)
    (pairing : ∀ x y, (p.fan.gram p.labels.size).toBilin' (L x) (L y) =
      (q.fan.gram q.labels.size).toBilin' x y)
    (minimal : ∀ x, L ((hq ▸ right.target.contracted : Boundary.Coordinates q 10).embedding x) =
      (hp ▸ left.target.contracted : Boundary.Coordinates p 10).embedding
        (left.pullbackEquiv.symm (input.pullbackEquiv (right.pullbackEquiv x))))
    (cycleSize : q.cycle.vertices.length = p.cycle.vertices.length)
    (leaves : q.history.addressed.leaves = p.history.addressed.leaves)
    (boundary : ∀ i, L (q.boundaryClass (q.rayOfVertex i)) =
      p.boundaryClass (p.rayOfVertex (finCongr cycleSize i))) :
    SynchronizedInput.WithPullback input p q L := by
  let cached := L.cacheReindexed (q.fan.coordinateIndex q.labels.size) (p.fan.coordinateIndex p.labels.size)
  let actual : right.target.shape.LatticeCoordinates ≃ₗ[ℤ] left.target.shape.LatticeCoordinates :=
    hp.symm ▸ (hq.symm ▸ cached : right.target.shape.LatticeCoordinates ≃ₗ[ℤ] p.LatticeCoordinates)
  let lengthEq := (congrArg (fun x : PresentationShape => x.cycle.vertices.length) hq).trans
    (cycleSize.trans (congrArg (fun x : PresentationShape => x.cycle.vertices.length) hp.symm))
  refine ⟨⟨input, left, right, hl, hr, actual, ?_, ?_, lengthEq, ?_, ?_⟩, rfl, hp, hq, ?_⟩
  · subst p q
    simpa only [actual, cached, LinearEquiv.cacheReindexed_eq] using pairing
  · subst p q
    simpa only [actual, cached, LinearEquiv.cacheReindexed_eq] using LinearMap.ext minimal
  · subst p q
    exact leaves
  · subst p q
    simpa only [actual, cached, LinearEquiv.cacheReindexed_eq] using boundary
  · subst p q
    exact LinearEquiv.cacheReindexed_eq _ _ _

/-- Apply a checked boundary-preserving change to the source while transporting
the exact residual target-to-source map. -/
def SynchronizedInput.applySource (s : SynchronizedInput) {p : PresentationShape}
    (A : p.LatticeCoordinates ≃ₗ[ℤ] s.sourceSide.target.shape.LatticeCoordinates)
    (step : ValidInput.AuxiliaryStep A ⟨s.sourceSide.target, rfl⟩)
    (isometry : ∀ x y, (s.sourceSide.target.shape.fan.gram
      s.sourceSide.target.shape.labels.size).toBilin' (A x) (A y) =
        (p.fan.gram p.labels.size).toBilin' x y)
    (size : p.cycle.vertices.length = s.sourceSide.target.shape.cycle.vertices.length)
    (leaves : p.history.addressed.leaves = s.sourceSide.target.shape.history.addressed.leaves)
    (marked : ∀ i : Fin p.cycle.vertices.length,
      A (p.boundaryClass (p.rayOfVertex i)) =
        s.sourceSide.target.shape.boundaryClass (s.sourceSide.target.shape.rayOfVertex (finCongr size i))) :
    SynchronizedInput.WithPullback s.input p s.targetSide.target.shape (s.pullback.trans A.symm) := by
  let left := s.sourceSide.comp step.input step.source_eq
  have hleft : left.target = step.input.target := ValidInput.comp_target _ _ _
  refine SynchronizedInput.ofSides s.input left s.targetSide
    ((ValidInput.comp_source _ _ _).trans s.source_start) s.target_start
    ((congrArg CoordinateData.shape hleft).trans step.target_shape) rfl
    (s.pullback.trans A.symm) ?_ ?_ (s.cycle_size.trans size.symm) (s.leaves_eq.trans leaves.symm) ?_
  · intro x y
    rw [← isometry]
    simpa only [LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply] using s.preservesPairing x y
  · intro x
    rw [CoordinateData.contracted_cast_of_eq hleft step.target_shape]
    apply A.injective
    change A (A.symm (s.pullback (s.targetSide.target.contracted.embedding x))) =
      A ((step.target_shape ▸ step.input.target.contracted : Boundary.Coordinates p 10).embedding
        (left.pullbackEquiv.symm (s.input.pullbackEquiv (s.targetSide.pullbackEquiv x))))
    rw [LinearEquiv.apply_symm_apply, step.embedding_apply]
    have hmin := LinearMap.congr_fun s.minimal_action x
    simpa only [left, ValidInput.comp_pullbackEquiv, LinearEquiv.trans_apply, LinearEquiv.trans_symm,
      LinearEquiv.apply_symm_apply, LinearMap.comp_apply, LinearEquiv.coe_coe] using hmin
  · intro i
    apply A.injective
    rw [LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply, s.preservesBoundary, marked]
    rfl

/-- A source update extends the synchronized replay when its certified step is the replay result. -/
theorem SynchronizedInput.applySource_advances (s : SynchronizedInput) {p : PresentationShape}
    (A : p.LatticeCoordinates ≃ₗ[ℤ] s.sourceSide.target.shape.LatticeCoordinates)
    (step : ValidInput.AuxiliaryStep A ⟨s.sourceSide.target, rfl⟩)
    (isometry : ∀ x y, (s.sourceSide.target.shape.fan.gram
      s.sourceSide.target.shape.labels.size).toBilin' (A x) (A y) =
        (p.fan.gram p.labels.size).toBilin' x y)
    (size : p.cycle.vertices.length = s.sourceSide.target.shape.cycle.vertices.length)
    (leaves : p.history.addressed.leaves = s.sourceSide.target.shape.history.addressed.leaves)
    (marked : ∀ i : Fin p.cycle.vertices.length,
      A (p.boundaryClass (p.rayOfVertex i)) =
        s.sourceSide.target.shape.boundaryClass (s.sourceSide.target.shape.rayOfVertex (finCongr size i)))
    {word : List Move} (replayed : replayChecked s.sourceSide.target word = .ok step.input) :
    s.Advances word [] (s.applySource A step isometry size leaves marked).synchronized := by
  refine ⟨(s.applySource A step isometry size leaves marked).input_eq, ?_, ?_, by simp, ?_⟩
  · change ReplayExtends s.sourceSide word (s.sourceSide.comp step.input step.source_eq)
    exact ReplayExtends.ofSuffix replayed
  · change ReplayExtends s.targetSide [] s.targetSide
    exact ReplayExtends.nil _
  · exact fun original => ValidInput.comp_hasIdentityMarking step.source_eq original step.marking_eq

/-- Normalize the source to the frame of a new base refinement. The same
certified step is used by independent replay of the two frame moves. -/
def SynchronizedInput.normalizeSource (s : SynchronizedInput) {f : Fan}
    (e : Fan.FrameChange f s.sourceSide.target.shape.fan) :
    let p := s.sourceSide.target.shape
    SynchronizedInput.WithPullback s.input (p.inFrame e) s.targetSide.target.shape
      (s.pullback.trans (p.inFramePullback e).symm) :=
  let p := s.sourceSide.target.shape
  s.applySource (p.inFramePullback e) (frameReplay s.sourceSide.target e).step
    (p.inFramePullback_pairing e) rfl rfl (p.inFramePullback_marked e)

/-- Normalization contributes exactly the independent replay of its two frame moves. -/
theorem SynchronizedInput.normalizeSource_advances (s : SynchronizedInput) {f : Fan}
    (e : Fan.FrameChange f s.sourceSide.target.shape.fan) :
    s.Advances (Move.frameWord e) [] (s.normalizeSource e).synchronized := by
  unfold normalizeSource
  exact s.applySource_advances _ _ _ _ _ _ (frameReplay s.sourceSide.target e).replay_eq

/-- The common auxiliary boundary correspondence carries the full canonical class. -/
theorem SynchronizedInput.preserves_canonical (s : SynchronizedInput) :
    s.pullback s.targetSide.target.shape.canonicalClass =
      s.sourceSide.target.shape.canonicalClass := by
  simp only [PresentationShape.canonicalClass, map_neg, map_sum]
  exact congrArg Neg.neg (Fintype.sum_equiv s.rayEquiv _ _ s.pullback_boundaryClass)

/-- The auxiliary map carries the total transform of the minimal boundary sum. -/
theorem SynchronizedInput.preserves_weightedBoundary (s : SynchronizedInput) :
    s.pullback s.targetSide.target.shape.weightedBoundary =
      s.sourceSide.target.shape.weightedBoundary := by
  rw [← s.targetSide.target.identities.1, ← s.sourceSide.target.identities.1]
  have h := LinearMap.congr_fun s.minimal_action s.targetSide.target.delta
  change s.pullback (s.targetSide.target.contracted.embedding s.targetSide.target.delta) =
    s.sourceSide.target.contracted.embedding (s.sourceSide.pullbackEquiv.symm
      (s.input.pullbackEquiv (s.targetSide.pullbackEquiv s.targetSide.target.delta))) at h
  rw [s.targetSide.preserves_delta, s.target_start, s.input.preserves_delta, ← s.source_start,
    ← s.sourceSide.preserves_delta, s.sourceSide.pullbackEquiv.symm_apply_apply] at h
  exact h

/-- The initial synchronized state and the checked words that prepare both endpoints. -/
structure Synchronization (input : ValidInput) where
  synchronized : SynchronizedInput
  input_eq : synchronized.input = input
  sourceWord : List Move
  source_replay : replayChecked input.source sourceWord = .ok synchronized.sourceSide
  source_marking : synchronized.sourceSide.HasIdentityMarking
  alignment : ValidInput
  alignment_replay : replayChecked input.target (alignmentWord input) = .ok alignment
  alignment_marking : (input.comp alignment (replayChecked_source alignment_replay)).HasIdentityMarking
  targetUndo : ReplayExtends.InverseSuffix alignment synchronized.targetSide

/-- Extend the initial synchronized presentations by certified preparation moves. -/
@[expose] def Synchronization.advance {input : ValidInput} (initial : Synchronization input)
    {state : SynchronizedInput} {sourceWord targetWord : List Move}
    (prep : initial.synchronized.Advances sourceWord targetWord state) : Synchronization input :=
  ⟨state, prep.input_eq.trans initial.input_eq, initial.sourceWord ++ sourceWord,
    prep.source.replay initial.source_replay, prep.source_marking initial.source_marking,
    initial.alignment, initial.alignment_replay, initial.alignment_marking,
    initial.targetUndo.append (prep.target.invertStars prep.target_stars)⟩

/-- Normalize the target frame while retaining the inverse of that change for target recovery. -/
def Synchronization.normalizeTarget {input : ValidInput} (initial : Synchronization input)
    {f : Fan} (e : Fan.FrameChange f initial.synchronized.targetSide.target.shape.fan) :
    { out : Synchronization input // out.synchronized.targetSide.target.shape.fan = f } := by
  let s := initial.synchronized
  let q := s.targetSide.target.shape
  let p := s.sourceSide.target.shape
  let framed := frameReplay s.targetSide.target e
  let step := framed.step
  let right := s.targetSide.comp step.input step.source_eq
  let A := q.inFramePullback e
  let dst := q.inFrame e
  have target : right.target = step.input.target := ValidInput.comp_target _ _ _
  have shape : right.target.shape = dst :=
    (congrArg CoordinateData.shape target).trans step.target_shape
  let prepared := SynchronizedInput.ofSides s.input s.sourceSide right s.source_start
    ((ValidInput.comp_source _ _ _).trans s.target_start) (p := p) (q := dst) rfl shape
    (A.trans s.pullback) (fun x y => (s.preservesPairing (A x) (A y)).trans (q.inFramePullback_pairing e x y))
    (fun x => by
      rw [CoordinateData.contracted_cast_of_eq target step.target_shape, LinearEquiv.trans_apply, step.embedding_apply]
      have old := LinearMap.congr_fun s.minimal_action (step.input.pullbackEquiv x)
      simpa only [right, ValidInput.comp_pullbackEquiv, LinearMap.comp_apply, LinearEquiv.coe_coe,
        LinearEquiv.trans_apply] using old)
    s.cycle_size s.leaves_eq (fun i =>
      (congrArg s.pullback (q.inFramePullback_marked e i)).trans (s.preservesBoundary i))
  let inverse := framed.inverse
  let undo := ReplayExtends.InverseSuffix.ofReplay framed.replay_eq inverse.val inverse.property step.marking_eq
  have unchanged : prepared.synchronized.sourceSide = s.sourceSide := rfl
  have nextTarget : prepared.synchronized.targetSide = right := rfl
  have preparedUndo : ReplayExtends.InverseSuffix initial.alignment prepared.synchronized.targetSide :=
    nextTarget.symm ▸ initial.targetUndo.append (show ReplayExtends.InverseSuffix s.targetSide right from undo)
  refine ⟨⟨prepared.synchronized, prepared.input_eq.trans initial.input_eq, initial.sourceWord,
    unchanged.symm ▸ initial.source_replay, unchanged.symm ▸ initial.source_marking,
    initial.alignment, initial.alignment_replay, initial.alignment_marking, preparedUndo⟩, ?_⟩
  exact congrArg PresentationShape.fan prepared.target_shape

/-- Undo the initial boundary rotation, then undo its direction change. -/
def alignmentUndoWord (input : ValidInput) : List Move :=
  alignmentRotation input.marking.shift ++ alignmentDirection input.marking.orientation

/-- The computed word recovers exactly the inverse of the original target alignment. -/
theorem Synchronization.alignmentUndo_replay {input : ValidInput} (initial : Synchronization input) :
    replayChecked initial.alignment.target (alignmentUndoWord input) = .ok initial.alignment.symm := by
  have := input.marking.shift.neZero
  obtain ⟨direction, rotation, turned, shifted, eq⟩ := replayChecked_append_of_ok initial.alignment_replay
  let size : direction.target.shape.n = input.source.shape.n :=
    (direction.boundary_size.trans (congrArg (fun c : CoordinateData => c.shape.n) (replayChecked_source turned))).trans
      input.boundary_size
  have undoRotation := alignmentRotation_inverse size (-input.marking.shift) shifted
  have revertShift : replayChecked rotation.target (alignmentRotation input.marking.shift) = .ok rotation.symm := by
    simpa only [neg_neg] using undoRotation
  have undoDirection := alignmentDirection_inverse input.marking.orientation turned
  have reverseSource : rotation.symm.target = direction.target :=
    rotation.symm_target.trans (replayChecked_source shifted)
  rw [← reverseSource] at undoDirection
  have undo := replayChecked_append revertShift undoDirection
  rw [alignmentUndoWord, eq, ValidInput.symm_comp, ValidInput.comp_target]
  exact undo

private theorem alignmentRotation_succeeds (start : CoordinateData) {n : ℕ}
    (size : start.shape.n = n) (shift : Fin n) :
    ∃ action, replayChecked start (alignmentRotation shift) = .ok action := by
  by_cases zero : shift.val = 0
  · rw [alignmentRotation, ite_eq_left zero]
    exact ⟨_, replayChecked_nil start⟩
  · rw [alignmentRotation, ite_eq_right zero]
    obtain ⟨action, interpreted, same⟩ := Move.interpret_rotateBoundary_succeeds start (finCongr size.symm shift)
    exact ⟨action, replayChecked_single interpreted same⟩

private theorem alignmentDirection_succeeds (start : CoordinateData) (orientation : Orientation) :
    ∃ action, replayChecked start (alignmentDirection orientation) = .ok action := by
  cases orientation with
  | preserving => exact ⟨_, replayChecked_nil start⟩
  | reversing =>
    obtain ⟨action, interpreted, same⟩ := Move.interpret_reverseOrientation_succeeds start
    exact ⟨action, replayChecked_single interpreted same⟩

private theorem alignmentWord_succeeds (input : ValidInput) :
    ∃ action, replayChecked input.target (alignmentWord input) = .ok action := by
  obtain ⟨direction, replayed⟩ := alignmentDirection_succeeds input.target input.marking.orientation
  let _ := input.marking.shift.neZero
  have size : direction.target.shape.n = input.source.shape.n := direction.boundary_size.trans
    ((congrArg (fun c : CoordinateData => c.shape.n) (replayChecked_source replayed)).trans input.boundary_size)
  obtain ⟨rotation, shifted⟩ := alignmentRotation_succeeds direction.target size (-input.marking.shift)
  exact ⟨direction.comp rotation (replayChecked_source shifted), replayChecked_append replayed shifted⟩

private def synchronizeReplay (input : ValidInput) :
    { result : ValidInput // replayChecked input.target (alignmentWord input) = .ok result } :=
  match replayed : replayChecked input.target (alignmentWord input) with
  | .error _ => False.elim (by
      obtain ⟨_, success⟩ := alignmentWord_succeeds input
      rw [replayed] at success
      cases success)
  | .ok action => ⟨action, rfl⟩

private def replaySynchronizedShape (start : CoordinateData) (word : List Move) (shape : PresentationShape)
    (valid : ∃ action, replayChecked start word = .ok action ∧ action.target.shape = shape) :
    { action : ValidInput // replayChecked start word = .ok action ∧ action.target.shape = shape } :=
  match replayed : replayChecked start word with
  | .error _ => False.elim (by
      obtain ⟨_, h, _⟩ := valid
      rw [replayed] at h
      cases h)
  | .ok action => ⟨action, rfl, by
      obtain ⟨other, h, target⟩ := valid
      exact (Except.ok.inj (replayed.symm.trans h)).symm ▸ target⟩

/-- Align the directed minimal marking, replay both star lists, and extend the prescribed
isometry by matching exceptional classes at identical abstract addresses. -/
def synchronize (input : ValidInput) : Synchronization input := by
  let ⟨rearranged, reoriented⟩ := synchronizeReplay input
  have size : rearranged.target.shape.n = input.source.shape.n :=
    rearranged.boundary_size.trans
      ((congrArg (fun c : CoordinateData => c.shape.n) (replayChecked_source reoriented)).trans input.boundary_size)
  let shapes := synchronizeShapes input.source.shape rearranged.target.shape size.symm
  let ⟨sourceSide, sourceReplay, sourceShape⟩ := replaySynchronizedShape input.source shapes.sourceWord
    shapes.source (shapes.source_replays input.source rfl)
  let ⟨suffix, starReplay, targetShape⟩ := replaySynchronizedShape rearranged.target shapes.targetWord
    shapes.target (shapes.target_replays rearranged.target rfl)
  let targetSide := rearranged.comp suffix (replayChecked_source starReplay)
  have hsStart := replayChecked_source sourceReplay
  have htStart : targetSide.source = input.target :=
    (ValidInput.comp_source _ _ _).trans (replayChecked_source reoriented)
  let source := sourceSide.target
  let target := targetSide.target
  let p := source.shape
  let q := target.shape
  have hp : p = shapes.source := sourceShape
  have hq : q = shapes.target := (congrArg CoordinateData.shape (ValidInput.comp_target _ _ _)).trans targetShape
  have leaves : q.history.addressed.leaves = p.history.addressed.leaves := by
    rw [hp, hq]
    exact shapes.leaves_eq.symm
  have hs : q.cycle.vertices.length = p.cycle.vertices.length :=
    q.history.addressed.length_eq.symm.trans
      ((congrArg List.length leaves).trans p.history.addressed.length_eq)
  have sameSplits (a : Address) : a ∈ q.history.addressed.splits.map Prod.fst ↔
      a ∈ p.history.addressed.splits.map Prod.fst := by
    rw [hp, hq]
    exact (shapes.same_splits a).symm
  let minimal := (targetSide.pullbackEquiv.trans input.pullbackEquiv).trans sourceSide.pullbackEquiv.symm
  let markedTarget := input.comp targetSide htStart
  have sourceMarking := replayChecked_stars_hasIdentityMarking shapes.source_stars sourceReplay
  have targetMarking : markedTarget.HasIdentityMarking := by
    unfold markedTarget targetSide
    rw [← ValidInput.comp_assoc _ _ _ (replayChecked_source reoriented) (replayChecked_source starReplay)]
    exact ValidInput.comp_hasIdentityMarking _ (alignmentWord_correct input reoriented)
      (replayChecked_stars_hasIdentityMarking shapes.target_stars starReplay)
  let joins : markedTarget.source = sourceSide.symm.target :=
    (ValidInput.comp_source input targetSide htStart).trans (hsStart.symm.trans sourceSide.symm_target.symm)
  let residual := sourceSide.symm.comp markedTarget joins
  have identity : residual.HasIdentityMarking :=
    ValidInput.comp_hasIdentityMarking joins (sourceSide.symm_marking_of_preserving_zero sourceMarking) targetMarking
  have sameMap : residual.pullbackEquiv = minimal := by
    simp only [residual, markedTarget, ValidInput.comp_pullbackEquiv, ValidInput.symm_pullbackEquiv, minimal]
  have residualSource : residual.source = source := (ValidInput.comp_source _ _ _).trans sourceSide.symm_source
  have residualTarget : residual.target = target := (ValidInput.comp_target _ _ _).trans (ValidInput.comp_target _ _ _)
  have minimal_pairing (x y : Fin 10 → ℤ) :
      source.contracted.gram.toBilin' (minimal x) (minimal y) = target.contracted.gram.toBilin' x y := by
    rw [← sameMap, ← residualSource, ← residualTarget]
    exact residual.preserves_pairing x y
  have base : q.n = p.n :=
    (congrArg (fun c : CoordinateData => c.shape.n) residualTarget).symm.trans
      (residual.boundary_size.trans (congrArg (fun c : CoordinateData => c.shape.n) residualSource))
  have preserves_of (g : ValidInput) (marking : g.HasIdentityMarking)
      (a b : CoordinateData) (ha : g.source = a) (hb : g.target = b)
      (size : b.shape.n = a.shape.n) (j : Fin b.shape.n) :
      g.pullbackEquiv (b.contracted.boundaryAt j) =
        a.contracted.boundaryAt (finCongr size j) := by
    subst a b
    have moved := g.pullbackEquiv_boundary j
    rw [marking, BoundaryMarking.vertices_preserving_zero] at moved
    simpa only [CoordinateData.boundaryAt_eq] using moved
  have preserves (j : Fin q.n) : minimal (target.contracted.boundaryAt j) =
      source.contracted.boundaryAt (finCongr base j) := by
    rw [← sameMap]
    exact preserves_of residual identity source target residualSource residualTarget base j
  let extension := Coordinates.extendByHistory source.contraction_eq target.contraction_eq
    minimal base hs leaves sameSplits preserves
  let pullback := source.contracted.extendByExceptional target.contracted minimal extension.exceptionals
  have hmin : pullback.toLinearMap.comp target.contracted.embedding =
      source.contracted.embedding.comp minimal.toLinearMap := by
    apply LinearMap.ext
    intro x
    exact source.contracted.extendByExceptional_embedding target.contracted minimal extension.exceptionals x
  let synchronized : SynchronizedInput := ⟨input, sourceSide, targetSide, hsStart, htStart, pullback,
    source.contracted.extendByExceptional_pairing target.contracted minimal extension.exceptionals minimal_pairing,
    hmin, hs, leaves, extension.boundary⟩
  exact ⟨synchronized, rfl, shapes.sourceWord, sourceReplay,
    sourceMarking, rearranged, reoriented,
    alignmentWord_correct input reoriented,
    (ReplayExtends.ofSuffix starReplay).invertStars shapes.target_stars⟩

end ClusterFactorization.Boundary
