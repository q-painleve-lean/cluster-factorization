/-
Copyright (c) 2026 The ClusterFactorization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ClusterFactorization contributors
-/

module

public import ClusterFactorization.Combinatorics.Graph.Cycle.Addresses
public import ClusterFactorization.Algebra.Cluster.Factorization.Move.Replay

import ClusterFactorization.Geometry.Toric.Algebraic.Lattice.Boundary.Coordinates.Splitting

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

private theorem completeHistoryStep_replays {start : CoordinateData} {s : PresentationShape}
    {word : StarWord} {address : Address} {out : PresentationShape × StarWord}
    (previous : ReplaysHistory start (s, word)) (checked : completeHistoryStep (s, word) address = some out) :
    ReplaysHistory start out := by
  obtain ⟨action, replayed, same⟩ := previous
  change action.target.shape = s at same
  subst s
  unfold completeHistoryStep at checked
  dsimp only at checked
  split at checked
  · exact Option.some.inj checked ▸ ⟨action, replayed, rfl⟩
  · let history := action.target.shape.history.addressed
    cases located : history.leaves.finIdxOf? address with
    | none =>
      change action.target.shape.history.addressed.leaves.finIdxOf? address = none at located
      simp only [located] at checked
      cases checked
    | some position =>
      change action.target.shape.history.addressed.leaves.finIdxOf? address = some position at located
      simp only [located] at checked
      let edge := finCongr history.length_eq position
      let step := PresentationShape.starStep action.target edge
      have forward := replayChecked_single (Move.interpret_starAt action.target edge) step.source_eq
      have replay := replayChecked_append replayed forward
      cases checked
      exact ⟨_, by simpa only [List.reverse_cons] using replay,
        (congrArg CoordinateData.shape (ValidInput.comp_target _ _ _)).trans step.target_shape⟩

private theorem completeHistoryFold_replays {start : CoordinateData} {state out : PresentationShape × StarWord}
    (addresses : List Address) (previous : ReplaysHistory start state)
    (checked : addresses.foldlM completeHistoryStep state = some out) : ReplaysHistory start out := by
  induction addresses generalizing state with
  | nil => exact Option.some.inj checked ▸ previous
  | cons address tail ih =>
    rw [List.foldlM_cons] at checked
    rcases state with ⟨s, word⟩
    cases step : completeHistoryStep (s, word) address with
    | none => rw [step] at checked; cases checked
    | some next =>
      rw [step] at checked
      exact ih (completeHistoryStep_replays previous step) checked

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
        exact completeHistoryFold_replays _ initial h⟩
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
    left.replay, right.replay⟩

private def alignmentDirection : Orientation → List Move
  | .preserving => []
  | .reversing => [.reverseOrientation]

private def alignmentRotation {n : ℕ} (shift : Fin n) : List Move :=
  if shift.val = 0 then [] else [.rotateBoundary shift.val]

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
  (s.targetSide.target.shape.rayOfVertex.symm.trans (finCongr s.cycle_size)).trans
    s.sourceSide.target.shape.rayOfVertex

@[simp] theorem SynchronizedInput.rayEquiv_succ (s : SynchronizedInput)
    (u : Fin s.targetSide.target.shape.fan.rays.size) :
    s.rayEquiv (finRotate _ u) = finRotate _ (s.rayEquiv u) := by
  let p := s.sourceSide.target.shape
  let q := s.targetSide.target.shape
  have back : q.rayOfVertex.symm (finRotate _ u) = finRotate _ (q.rayOfVertex.symm u) := by
    apply q.rayOfVertex.injective
    rw [q.rayOfVertex_succ, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  change p.rayOfVertex (finCongr s.cycle_size (q.rayOfVertex.symm (finRotate _ u))) = _
  rw [back, Fin.finCongr_rotate, p.rayOfVertex_succ]
  rfl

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

private theorem exceptional_count (data : CoordinateData) :
    data.contracted.exceptional.length = data.shape.history.addressed.splits.length := by
  have ids := (coordinates_exceptionalIds data.contraction_eq).trans data.shape.history.reverseInsertions_ids
  simpa only [List.length_map] using congrArg List.length ids

private theorem exceptional_boundary_pairing (data : CoordinateData)
    (i : Fin data.shape.cycle.vertices.length) (k : Fin data.contracted.exceptional.length) :
    let p := data.shape
    let a := p.history.addressed.splits[finCongr (exceptional_count data) k].1
    (p.fan.gram p.labels.size).toBilin' (p.boundaryClass (p.rayOfVertex i)) data.contracted.exceptional[k].2 =
      a.boundaryPairing p.n (p.history.vertexAddressAt i) := by
  let p := data.shape
  let entry := data.contracted.exceptional[k]
  let index := finCongr (exceptional_count data) k
  let split := p.history.addressed.splits[index]
  obtain ⟨r, hr, id, incidence⟩ := coordinates_exceptionalIncidence data.contraction_eq entry (List.getElem_mem k.isLt)
  have ids := (coordinates_exceptionalIds data.contraction_eq).trans p.history.reverseInsertions_ids
  have sameId : entry.1 = split.2 := by
    have atIndex := List.getElem_of_eq ids (i := k.val) (by simpa only [List.length_map] using k.isLt)
    change data.contracted.exceptional[k.val].1 =
      (p.history.addressed.splits[k.val]'(by rw [← exceptional_count data]; exact k.isLt)).2
    simpa only [List.getElem_map] using atIndex
  have eq : split = (split.1, r.insertedId) := Prod.ext rfl (sameId.symm.trans id)
  have recorded : (split.1, r.insertedId) ∈ p.history.addressed.splits := by
    rw [← eq]
    exact List.getElem_mem index.isLt
  exact (incidence i).trans (p.history.insertion_boundaryPairing hr recorded i)

private theorem projected_boundary (g : ValidInput) (marking : g.HasIdentityMarking)
    (source target : CoordinateData) (hs : g.source = source) (ht : g.target = target)
    (leaves : target.shape.history.addressed.leaves = source.shape.history.addressed.leaves)
    (size : target.shape.cycle.vertices.length = source.shape.cycle.vertices.length)
    (i : Fin target.shape.cycle.vertices.length) :
    g.pullbackEquiv (target.contracted.projection (target.shape.boundaryClass (target.shape.rayOfVertex i))) =
      source.contracted.projection (source.shape.boundaryClass (source.shape.rayOfVertex (finCongr size i))) := by
  subst source
  subst target
  let target := g.target
  let source := g.source
  let j := finCongr size i
  have tags := congrArg (List.map Address.minimalTail) leaves
  rw [target.shape.history.addressed_minimalIds, source.shape.history.addressed_minimalIds] at tags
  have tagsAt : target.shape.cycle.vertices[i].minimalId target.shape.n =
      source.shape.cycle.vertices[j].minimalId source.shape.n := by
    have atIndex := List.getElem_of_eq tags (i := i.val) (by simpa only [List.length_map] using i.isLt)
    simpa only [List.getElem_map, Fin.getElem_fin, j, finCongr_apply, Fin.val_cast] using atIndex
  cases tag : target.shape.cycle.vertices[i].minimalId target.shape.n with
  | none =>
    rw [tag] at tagsAt
    have inserted := (Vertex.minimalId_eq_none_iff _ _).mp tag
    have insertedSource := (Vertex.minimalId_eq_none_iff _ _).mp tagsAt.symm
    rw [target.boundary_projection_inserted i inserted, source.boundary_projection_inserted j insertedSource, map_zero]
  | some id =>
    rw [tag] at tagsAt
    have onTarget := (Vertex.minimalId_eq_some_iff _ _).mp tag
    have onSource := (Vertex.minimalId_eq_some_iff _ _).mp tagsAt.symm
    let boundary : Fin target.shape.n := ⟨id, onTarget.2 ▸ onTarget.1⟩
    change g.marking = ⟨.preserving, ⟨0, g.source.shape.history.base_pos⟩⟩ at marking
    have moved := g.pullbackEquiv_boundary boundary
    rw [marking, BoundaryMarking.vertices_preserving_zero] at moved
    rw [target.boundary_projection i boundary onTarget.2,
      source.boundary_projection j (finCongr g.boundary_size boundary) onSource.2]
    exact moved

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
  let targetIndices := finCongr (exceptional_count target)
  let sourceIndices := finCongr (exceptional_count source)
  let matched := q.history.splitIndexEquiv p.history sameSplits
  let exceptionals := targetIndices.trans (matched.val.trans sourceIndices.symm)
  let minimal := (targetSide.pullbackEquiv.trans input.pullbackEquiv).trans sourceSide.pullbackEquiv.symm
  let pullback := source.contracted.extendByExceptional target.contracted minimal exceptionals
  have hmin : pullback.toLinearMap.comp target.contracted.embedding =
      source.contracted.embedding.comp minimal.toLinearMap := by
    apply LinearMap.ext
    intro x
    exact source.contracted.extendByExceptional_embedding target.contracted minimal exceptionals x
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
  have projected (i : Fin q.cycle.vertices.length) :
      minimal (target.contracted.projection (q.boundaryClass (q.rayOfVertex i))) =
        source.contracted.projection (p.boundaryClass (p.rayOfVertex (finCongr hs i))) := by
    rw [← sameMap]
    exact projected_boundary residual identity source target residualSource residualTarget leaves hs i
  let Ds (i : Fin p.cycle.vertices.length) := p.boundaryClass (p.rayOfVertex i)
  let Dt (i : Fin q.cycle.vertices.length) := q.boundaryClass (q.rayOfVertex i)
  have base : q.n = p.n :=
    (congrArg (fun c : CoordinateData => c.shape.n) residualTarget).symm.trans
      (residual.boundary_size.trans (congrArg (fun c : CoordinateData => c.shape.n) residualSource))
  have hn (i : Fin q.cycle.vertices.length) (k : Fin source.contracted.exceptional.length) :
      (target.contracted.orthogonalCoordinates (Dt i)).2 (exceptionals.symm k) =
        (source.contracted.orthogonalCoordinates (Ds (finCongr hs i))).2 k := by
    let j := targetIndices (exceptionals.symm k)
    have matchIndex : matched.val j = sourceIndices k := by
      apply sourceIndices.symm.injective
      exact (exceptionals.apply_symm_apply k).trans (sourceIndices.symm_apply_apply k).symm
    have address : p.history.addressed.splits[sourceIndices k].1 = q.history.addressed.splits[j].1 :=
      (congrArg (fun idx : Fin p.history.addressed.splits.length => p.history.addressed.splits[idx].1)
        matchIndex).symm.trans (matched.property j)
    have vertex := q.history.vertexAddressAt_eq_of_leaves p.history base leaves hs i
    unfold Dt Ds
    rw [Coordinates.orthogonalCoordinates_snd, Coordinates.orthogonalCoordinates_snd,
      exceptional_boundary_pairing, exceptional_boundary_pairing]
    change -(q.history.addressed.splits[j].1.boundaryPairing q.n (q.history.vertexAddressAt i)) =
      -(p.history.addressed.splits[sourceIndices k].1.boundaryPairing p.n (p.history.vertexAddressAt (finCongr hs i)))
    rw [address, vertex]
    exact congrArg (fun m => -(q.history.addressed.splits[j].1.boundaryPairing m
      (p.history.vertexAddressAt (finCongr hs i)))) base
  have hb (i : Fin q.cycle.vertices.length) : pullback (Dt i) = Ds (finCongr hs i) := by
    apply source.contracted.orthogonalCoordinates.injective
    change source.contracted.orthogonalCoordinates (source.contracted.extendByExceptional
      target.contracted minimal exceptionals (Dt i)) = _
    rw [source.contracted.orthogonalCoordinates_extendByExceptional]
    apply Prod.ext
    · simpa only [Coordinates.orthogonalCoordinates_fst] using projected i
    · exact funext (hn i)
  let synchronized : SynchronizedInput := ⟨input, sourceSide, targetSide, hsStart, htStart, pullback,
    source.contracted.extendByExceptional_pairing target.contracted minimal exceptionals minimal_pairing,
    hmin, hs, leaves, hb⟩
  exact ⟨synchronized, rfl, shapes.sourceWord, sourceReplay,
    sourceMarking, rearranged, reoriented,
    alignmentWord_correct input reoriented,
    (ReplayExtends.ofSuffix starReplay).invertStars shapes.target_stars⟩

end ClusterFactorization.Boundary
