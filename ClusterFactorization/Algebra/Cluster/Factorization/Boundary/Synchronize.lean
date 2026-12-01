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
    StructuralInput.comp_hasIdentityMarking step.source_eq marking step.hasIdentityMarking,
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
        have initial : ReplaysStructuralHistory data start :=
          ⟨⟨StructuralInput.refl data, rfl⟩, replayStructural_nil data, same, StructuralInput.refl_hasIdentityMarking data,
            StructuralInput.admissible_refl data⟩
        exact completeHistoryFold_preserves (replaysStructuralHistory_star data) _ initial h⟩
  | none => False.elim (by
    obtain ⟨out, done, _, _⟩ := completeHistoryFold_success start t.history size
    rw [done] at h
    cases h)

/-- A pair of actual refinements with the same ordered abstract leaves. -/
structure SynchronizedShapes (startSource startTarget : PresentationShape) where
  /-- The source presentation after synchronizing the boundary histories. -/
  source : PresentationShape
  /-- The target presentation after synchronizing the boundary histories. -/
  target : PresentationShape
  /-- The source subdivisions used to realize the synchronized history. -/
  sourceWord : List Move
  /-- The target subdivisions used to realize the synchronized history. -/
  targetWord : List Move
  same_splits : ∀ a, a ∈ source.history.addressed.splits.map Prod.fst ↔
    a ∈ target.history.addressed.splits.map Prod.fst
  leaves_eq : source.history.addressed.leaves = target.history.addressed.leaves
  source_stars : ∀ m ∈ sourceWord, m.IsStar
  target_stars : ∀ m ∈ targetWord, m.IsStar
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
    left.replayStructural, right.replayStructural⟩

/-- The accumulated admissible action at one side of a synchronized boundary. -/
structure ReplayedSide (start : ValidatedPresentation) (finish : PresentationShape) where
  /-- The moves replayed from the initial presentation to the prescribed shape. -/
  word : List Move
  /-- The checked lattice action obtained by replaying the word. -/
  action : {a : StructuralInput // a.source = start}
  replayed : replayStructural start word = .ok action
  shape : action.val.target.shape = finish
  marking : action.val.HasIdentityMarking
  admissible : action.val.Admissible

/-- Regard a certified auxiliary replay as a segment of a synchronized side. -/
@[expose] def ReplayedSide.ofAuxiliary {start : ValidatedPresentation} {q : PresentationShape}
    {L : q.LatticeCoordinates ≃ₗ[ℤ] start.shape.LatticeCoordinates} {word : List Move}
    (replay : AuxiliaryReplay start q L word) : ReplayedSide start q :=
  ⟨word, ⟨replay.step.input, replay.step.restriction.source_eq⟩, replay.replayed, replay.step.restriction.target_shape,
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

private theorem replayRefinement_word (start : ValidatedPresentation) (finish : PresentationShape) (word : List Move)
    (works : ∃ a, replayStructural start word = .ok a ∧ a.val.target.shape = finish ∧
      a.val.HasIdentityMarking ∧ a.val.Admissible) : (replayRefinement start finish word works).word = word := by
  unfold replayRefinement
  split
  · rename_i err failure
    obtain ⟨a, checked, _⟩ := works
    rw [failure] at checked
    cases checked
  · rfl

/-- Reframe a replayed side using the ordinary two frame moves. -/
def ReplayedSide.inFrame {start : ValidatedPresentation} {finish : PresentationShape}
    (previous : ReplayedSide start finish) {f : Fan}
    (e : Fan.FrameChange f previous.action.val.target.shape.fan) :
    ReplayedSide start (previous.action.val.target.shape.inFrame e) :=
  previous.appendWord (.ofAuxiliary (frameReplayStructural previous.action.val.target e))

/-- The pending action between the synchronized specified lattices. -/
def synchronizedResidual (input : StructuralInput)
    (left : {a : StructuralInput // a.source = input.source})
    (right : {a : StructuralInput // a.source = input.target}) : StructuralInput :=
  (left.val.symm.comp input left.property.symm).comp right.val right.property

@[simp] theorem synchronizedResidual_source (input : StructuralInput)
    (left : {a : StructuralInput // a.source = input.source})
    (right : {a : StructuralInput // a.source = input.target}) :
    (synchronizedResidual input left right).source = left.val.target := by
  unfold synchronizedResidual
  rfl

@[simp] theorem synchronizedResidual_target (input : StructuralInput)
    (left : {a : StructuralInput // a.source = input.source})
    (right : {a : StructuralInput // a.source = input.target}) :
    (synchronizedResidual input left right).target = right.val.target := by
  unfold synchronizedResidual
  rfl

/-- The residual pullback in the coordinate types of the two synchronized endpoints. -/
def synchronizedResidualEquiv (input : StructuralInput)
    (left : {a : StructuralInput // a.source = input.source})
    (right : {a : StructuralInput // a.source = input.target}) :
    (Fin right.val.target.rank → ℤ) ≃ₗ[ℤ] (Fin left.val.target.rank → ℤ) :=
  (synchronizedResidual input left right).pullbackEquiv

theorem synchronizedResidualEquiv_heq (input : StructuralInput)
    (left : {a : StructuralInput // a.source = input.source})
    (right : {a : StructuralInput // a.source = input.target}) :
    HEq (synchronizedResidualEquiv input left right) (synchronizedResidual input left right).pullbackEquiv := by
  unfold synchronizedResidualEquiv synchronizedResidual
  rfl

theorem synchronizedResidualEquiv_apply (input : StructuralInput)
    (left : {a : StructuralInput // a.source = input.source})
    (right : {a : StructuralInput // a.source = input.target}) (x : Fin right.val.target.rank → ℤ) :
    let targetCast := LinearEquiv.piCongrLeft' ℤ (fun _ => ℤ) (finCongr (congrArg ValidatedPresentation.rank right.property))
    let sourceCast := LinearEquiv.piCongrLeft' ℤ (fun _ => ℤ)
      (finCongr (congrArg ValidatedPresentation.rank left.property.symm))
    synchronizedResidualEquiv input left right x =
      left.val.pullbackEquiv.symm (sourceCast (input.pullbackEquiv (targetCast (right.val.pullbackEquiv x)))) := by
  let first := left.val.symm.comp input left.property.symm
  let targetCast := LinearEquiv.piCongrLeft' ℤ (fun _ => ℤ) (finCongr (congrArg ValidatedPresentation.rank right.property))
  let y := targetCast (right.val.pullbackEquiv x)
  exact (LinearEquiv.congr_fun (first.comp_pullbackEquiv right.val right.property) x).trans
    ((LinearEquiv.congr_fun (left.val.symm.comp_pullbackEquiv input left.property.symm) y).trans
      (LinearEquiv.congr_fun left.val.symm_pullbackEquiv _))

/-- Replaying the source prefix followed by the residual gives the input followed by the target prefix. -/
theorem comp_synchronizedResidual (input : StructuralInput)
    (left : {a : StructuralInput // a.source = input.source})
    (right : {a : StructuralInput // a.source = input.target}) :
    left.val.comp (synchronizedResidual input left right) (synchronizedResidual_source input left right) =
      input.comp right.val right.property := by
  unfold synchronizedResidual
  have startsAtInput : left.val.comp (left.val.symm.comp input left.property.symm) rfl = input := by
    refine (left.val.comp_assoc left.val.symm input rfl left.property.symm).symm.trans ?_
    exact (StructuralInput.comp_congr left.val.comp_symm rfl left.property.symm left.property.symm).trans
      (input.refl_comp_of_source_eq left.property.symm)
  refine (left.val.comp_assoc (left.val.symm.comp input left.property.symm) right.val rfl right.property).symm.trans ?_
  exact StructuralInput.comp_congr startsAtInput rfl right.property right.property

/-- Appending a source move composes the specified residual with the inverse of that move. -/
theorem synchronizedResidual_appendSource (input : StructuralInput)
    (left : {a : StructuralInput // a.source = input.source})
    (right : {a : StructuralInput // a.source = input.target})
    (step : StructuralInput) (adjacent : step.source = left.val.target)
    (x : Fin right.val.target.rank → ℤ) :
    step.pullbackEquiv
      (synchronizedResidualEquiv input ⟨left.val.comp step adjacent, left.property⟩ right x) =
    (LinearEquiv.piCongrLeft' ℤ (fun _ => ℤ) (finCongr (congrArg ValidatedPresentation.rank adjacent).symm))
      (synchronizedResidualEquiv input left right x) := by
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
  have new := synchronizedResidualEquiv_apply input ⟨left.val.comp step adjacent, left.property⟩ right x
  have old := synchronizedResidualEquiv_apply input left right x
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
    synchronizedResidualEquiv input left ⟨right.val.comp step adjacent, right.property⟩ x =
      synchronizedResidualEquiv input left right
        ((LinearEquiv.piCongrLeft' ℤ (fun _ => ℤ) (finCongr (congrArg ValidatedPresentation.rank adjacent)))
          (step.pullbackEquiv x)) := by
  let e := LinearEquiv.piCongrLeft' ℤ (fun _ => ℤ) (finCongr (congrArg ValidatedPresentation.rank adjacent))
  let targetCast := LinearEquiv.piCongrLeft' ℤ (fun _ => ℤ) (finCongr (congrArg ValidatedPresentation.rank right.property))
  let sourceCast := LinearEquiv.piCongrLeft' ℤ (fun _ => ℤ)
    (finCongr (congrArg ValidatedPresentation.rank left.property.symm))
  let carry := left.val.pullbackEquiv.symm ∘ sourceCast ∘ input.pullbackEquiv ∘ targetCast
  have new := synchronizedResidualEquiv_apply input left ⟨right.val.comp step adjacent, right.property⟩ x
  have old := synchronizedResidualEquiv_apply input left right (e (step.pullbackEquiv x))
  exact new.trans ((congrArg carry (LinearEquiv.congr_fun (right.val.comp_pullbackEquiv step adjacent) x)).trans old.symm)

/-- Synchronization at arbitrary rank when the input's directed origins already match. -/
structure AlignedSynchronization (input : StructuralInput) where
  /-- The prescribed synchronized shape on the source side. -/
  sourceShape : PresentationShape
  /-- The prescribed synchronized shape on the target side. -/
  targetShape : PresentationShape
  /-- The replay from the original source to its synchronized shape. -/
  source : ReplayedSide input.source sourceShape
  /-- The replay from the original target to its synchronized shape. -/
  target : ReplayedSide input.target targetShape
  /-- Moves that undo the target preparation with its full lattice action. -/
  targetUndo : target.action.val.InverseReplay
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
  ⟨q, sync.targetShape, sync.source.appendWord (.ofAuxiliary replay), sync.target, sync.targetUndo,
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
  ⟨next, congrArg PresentationShape.fan frame.step.restriction.target_shape, rfl⟩

theorem AlignedSynchronization.inSourceFrame_source_shape {input : StructuralInput}
    (sync : AlignedSynchronization input) {f : Fan} (e : Fan.FrameChange f sync.source.action.val.target.shape.fan) :
    (sync.inSourceFrame e).val.source.action.val.target.shape = sync.source.action.val.target.shape.inFrame e :=
  (frameReplayStructural sync.source.action.val.target e).step.restriction.target_shape

/-- The target refinement is retained by a source frame change. -/
def AlignedSynchronization.targetPathInSourceFrame {input : StructuralInput} (sync : AlignedSynchronization input)
    {f base : Fan} (e : Fan.FrameChange f sync.source.action.val.target.shape.fan)
    (path : Fan.StarPath base sync.target.action.val.target.shape.fan) :
    Fan.StarPath base (sync.inSourceFrame e).val.target.action.val.target.shape.fan :=
  let same := congrArg (fun step => step.val.target.shape.fan) (sync.inSourceFrame e).property.2
  (path.toEndpoint same.symm).val

theorem AlignedSynchronization.targetPathInSourceFrame_eq {input : StructuralInput} (sync : AlignedSynchronization input)
    {f base : Fan} (e : Fan.FrameChange f sync.source.action.val.target.shape.fan)
    (path : Fan.StarPath base sync.target.action.val.target.shape.fan) :
    let same := congrArg (fun step => step.val.target.shape.fan) (sync.inSourceFrame e).property.2
    sync.targetPathInSourceFrame e path = (path.toEndpoint same.symm).val := by
  unfold targetPathInSourceFrame
  rfl

/-- Reframe the target while keeping the synchronized source presentation. -/
def AlignedSynchronization.inTargetFrame {input : StructuralInput} (sync : AlignedSynchronization input)
    {f : Fan} (e : Fan.FrameChange f sync.target.action.val.target.shape.fan) :
    {next : AlignedSynchronization input //
      next.target.action.val.target.shape.fan = f ∧ next.source.action = sync.source.action} := by
  let step := sync.target.inFrame e
  let undo := sync.targetUndo.append (inverseFrameReplayStructural e)
    (frameReplayStructural sync.target.action.val.target e).step.restriction.source_eq
  let next : AlignedSynchronization input :=
    ⟨sync.sourceShape, _, sync.source, step, undo,
      sync.same_leaves.trans (congrArg (fun p : PresentationShape => p.history.addressed.leaves) sync.source.shape),
      fun a => by
        rw [← sync.source.shape]
        exact sync.same_splits a⟩
  exact ⟨next, congrArg PresentationShape.fan step.shape, rfl⟩

/-- Refine the two directed histories by taking their union in abstract addresses. -/
def synchronizeAligned (input : StructuralInput) : AlignedSynchronization input :=
  let shapes := synchronizeShapes input.source.shape input.target.shape input.sameBoundarySize.symm
  let works := shapes.target_replaysStructural input.target rfl
  let right := replayRefinement input.target shapes.target shapes.targetWord works
  have stars : ∀ m ∈ right.word, m.IsStar := by
    rw [replayRefinement_word input.target shapes.target shapes.targetWord works]
    exact shapes.target_stars
  ⟨shapes.source, shapes.target,
    replayRefinement input.source shapes.source shapes.sourceWord (shapes.source_replaysStructural input.source rfl),
    right, StructuralInput.InverseReplay.ofStars right.replayed stars,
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
    sync.source.action.val.target.contracted.HistoryExtension sync.target.action.val.target.contracted
      (synchronizedResidualEquiv input sync.source.action sync.target.action) sync.cycleSize := by
  let residual := synchronizedResidual input sync.source.action sync.target.action
  exact residual.extendAlignedBoundary (residual.hasIdentityMarking_iff.mp (sync.residual_hasIdentityMarking marking))
    sync.same_leaves sync.same_splits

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
  sync.source.action.val.target.contracted.extendByExceptional sync.target.action.val.target.contracted
    (synchronizedResidualEquiv input sync.source.action sync.target.action)
    (sync.extend marking).exceptionals

/-- On the embedded specified lattice the auxiliary map acts by the replayed residual. -/
theorem AlignedSynchronization.pullback_embedding {input : StructuralInput} (sync : AlignedSynchronization input)
    (marking : input.HasIdentityMarking) (x : Fin sync.target.action.val.target.rank → ℤ) :
    sync.pullback marking (sync.target.action.val.target.contracted.embedding x) =
      sync.source.action.val.target.contracted.embedding
        (synchronizedResidualEquiv input sync.source.action sync.target.action x) :=
  let residual := synchronizedResidual input sync.source.action sync.target.action
  residual.source.contracted.extendByExceptional_embedding _ _ (sync.extend marking).exceptionals x

/-- The residual certificate is the restriction of the synchronized auxiliary pullback. -/
theorem AlignedSynchronization.residual_restrictsAuxiliaryMap {input : StructuralInput}
    (sync : AlignedSynchronization input) (marked : input.HasIdentityMarking) :
    let p := sync.source.action.val.target
    let q := sync.target.action.val.target
    (synchronizedResidual input sync.source.action sync.target.action).RestrictsAuxiliaryMap p q.shape
      ⟨.preserving, ⟨0, p.shape.history.base_pos⟩⟩ (sync.pullback marked).toLinearMap := by
  let residual := synchronizedResidual input sync.source.action sync.target.action
  refine ⟨rfl, rfl, ?_, sync.pullback_embedding marked⟩
  exact heq_of_eq (residual.hasIdentityMarking_iff.mp (sync.residual_hasIdentityMarking marked))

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
  have transport (z : out.source.action.val.target.shape.LatticeCoordinates) :
      cast z = (shape ▸ z : q.LatticeCoordinates) := PresentationShape.latticeCoordinates_cast_apply shape z
  change L (shape ▸ out.pullback marking x : q.LatticeCoordinates) = sync.pullback marking x
  rw [← transport]
  change A x = B x
  apply LinearMap.congr_fun (target.contracted.auxiliaryMap_ext target.contraction_eq (A := A) (B := B) ?_ ?_)
  · intro y
    change L
      (cast (out.pullback marking (target.contracted.embedding y))) =
      sync.pullback marking (target.contracted.embedding y)
    rw [transport]
    let g := synchronizedResidualEquiv input sync.source.action sync.target.action
    let next := synchronizedResidualEquiv input out.source.action out.target.action
    -- The source replay ends at the lattice of the certified step.
    have newEmbedding : out.pullback marking (target.contracted.embedding y) =
        step.input.target.contracted.embedding (next y) := out.pullback_embedding marking y
    rw [newEmbedding, sync.pullback_embedding marking y]
    have embed := step.restriction.embedding_apply (next y)
    have castEmbedding := Coordinates.embedding_castShape step.restriction.target_shape
      step.input.target.contracted (next y)
    have restricted := (congrArg L castEmbedding.symm).trans embed
    have update := synchronizedResidual_appendSource input sync.source.action sync.target.action step.input step.restriction.source_eq y
    have acted :
        Eq.rec (motive := fun p _ => Fin p.rank → ℤ)
          (step.input.pullbackEquiv (next y)) step.restriction.source_eq = g y := by
      exact (congrArg (fun z : Fin step.input.source.rank → ℤ =>
        Eq.rec (motive := fun p _ => Fin p.rank → ℤ) z step.restriction.source_eq) update).trans
          (ValidatedPresentation.rank_cast_piCongr_symm step.restriction.source_eq (g y))
    exact restricted.trans (congrArg endpoint.contracted.embedding acted)
  · intro u
    let i := target.shape.rayOfVertex.symm u
    have ray : target.shape.rayOfVertex i = u := target.shape.rayOfVertex.apply_symm_apply u
    have old := sync.pullback_boundary marking i
    have new := out.pullback_boundary marking i
    change L
      (cast (out.pullback marking (target.shape.boundaryClass u))) =
      sync.pullback marking (target.shape.boundaryClass u)
    rw [transport, ← ray]
    have boundary := PresentationShape.boundaryClass_rayOfVertex_cast shape (finCongr out.cycleSize i)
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
    L '' LinearMap.BilinForm.positiveCone T q.numericalMonoid = LinearMap.BilinForm.positiveCone S p.numericalMonoid ∧
      L '' LinearMap.BilinForm.positiveNumericalExceptionals T q.canonicalClass q.numericalMonoid =
        LinearMap.BilinForm.positiveNumericalExceptionals S p.canonicalClass p.numericalMonoid :=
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
  apply (input.comp align turn.property).hasIdentityMarking_iff.mpr
  apply eq_of_heq
  exact (StructuralInput.comp_marking (first := input) (second := align) turn.property rfl HEq.rfl inverse).trans
    (heq_of_eq (input.marking.comp_symm positive))

/-- The initial admissible word on the source and its effect on the boundary marking. -/
structure SourceAlignment (input : StructuralInput) where
  /-- The moves that bring the source boundary marking into alignment. -/
  word : List Move
  /-- The checked pullback for the source alignment. -/
  action : {a : StructuralInput // a.source = input.source}
  replayed : replayStructural input.source word = .ok action
  admissible : action.val.Admissible
  marked : (input.symm.comp action.val action.property).HasIdentityMarking

namespace SourceAlignment

variable {input : StructuralInput} (align : SourceAlignment input)

/-- The resulting action from the new source to the original target. -/
def residual : StructuralInput :=
  (input.symm.comp align.action.val align.action.property).symm

@[simp] theorem residual_source : align.residual.source = align.action.val.target := by
  unfold residual
  rfl

@[simp] theorem residual_target : align.residual.target = input.target := by
  unfold residual
  rfl

theorem residual_marked : align.residual.HasIdentityMarking :=
  (input.symm.comp align.action.val align.action.property).symm_hasIdentityMarking align.marked

theorem residual_admissible (valid : input.Admissible) : align.residual.Admissible :=
  (StructuralInput.Admissible.comp align.action.property valid.symm align.admissible).symm

/-- Prepending the alignment to its residual recovers the original action. -/
theorem comp_residual : align.action.val.comp align.residual align.residual_source = input := by
  let a := align.action.val
  let inverse := input.symm.comp a align.action.property
  have cancels : inverse.comp a.symm rfl = input.symm :=
    input.symm.comp_cancel_right a align.action.property
  change a.comp inverse.symm rfl = input
  exact (StructuralInput.comp_congr (b := inverse.symm) a.symm_symm.symm rfl rfl rfl).trans
    ((inverse.symm_comp a.symm rfl).symm.trans
      ((congrArg StructuralInput.symm cancels).trans input.symm_symm))

end SourceAlignment

/-- Use the same signed alignment word on the inverse arrow to align the source. -/
def alignSource (input : StructuralInput) : SourceAlignment input :=
  let word := alignmentStructuralWord input.symm
  match checked : replayStructural input.source word with
  | .error _ => False.elim (by
    obtain ⟨action, replayed, _⟩ := alignmentStructuralWord_succeeds input.symm
    rw [show replayStructural input.symm.target (alignmentStructuralWord input.symm) = .error _ from checked] at replayed
    cases replayed)
  | .ok alignment => by
    have facts : (input.symm.comp alignment.val alignment.property).HasIdentityMarking ∧ alignment.val.Admissible := by
      obtain ⟨action, replayed, facts⟩ := alignmentStructuralWord_succeeds input.symm
      have eq : action = alignment := Except.ok.inj (replayed.symm.trans checked)
      exact eq ▸ facts
    exact ⟨word, alignment, checked, facts.2, facts.1⟩

end ClusterFactorization.Boundary
