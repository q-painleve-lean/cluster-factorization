/-
Copyright (c) 2026 The ClusterFactorization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ClusterFactorization contributors
-/

module

public import ClusterFactorization.Algebra.Cluster.Factorization.Descent.Plane.Corner
public import ClusterFactorization.Algebra.Cluster.Factorization.Descent.Plane.Interior
public import ClusterFactorization.Algebra.Cluster.Factorization.Descent.Plane.Preparation
public import ClusterFactorization.Algebra.Cluster.Factorization.Descent.Plane.State
public import ClusterFactorization.Algebra.Cluster.Factorization.Descent.Ruled.TrackedExit

/-! # The finite blocks of degree descent -/

public section

namespace ClusterFactorization.Descent

open Boundary.SynchronizedInput

/-- Select a proper high center and carry the plane state to a lower ruled degree. -/
def PlanePreparation.descend {input : StructuralInput} (s : PlanePreparation input)
    (marked : input.HasIdentityMarking) (valid : input.Admissible)
    (large : 1 < planeDegree _ s.source (s.synchronized.goalClass marked s.target)) :
    { out : Σ k : ℕ, RuledPreparation input k //
      0 < (out.2.coefficients marked).sectionCoeff ∧
        3 * (out.2.coefficients marked).sectionCoeff <
          2 * planeDegree _ s.source (s.synchronized.goalClass marked s.target) } := by
  let w := s.synchronized
  let H := w.goalClass marked s.target
  let p := w.source.action.val.target.shape
  let d := planeDegree p s.source H
  let c := w.firstPlaneCenter marked valid s.source s.target large
  cases selected : c.val with
  | inl i =>
    have proper : IsProperCenter p s.source (.inl i) := selected ▸ c.property.1
    have high : d < 3 * centerMultiplicity p s.source H (.inl i) := selected ▸ c.property.2
    let pivot := w.planeCornerPivot marked valid s.source s.target i proper high
    let next : RuledPreparation input 1 := ⟨w, _, planeCornerFrame pivot.val.edge, pivot.val.remaining, s.target⟩
    exact ⟨⟨1, next⟩, pivot.property⟩
  | inr i =>
    have proper : IsProperCenter p s.source (.inr i) := selected ▸ c.property.1
    have high : d < 3 * centerMultiplicity p s.source H (.inr i) := selected ▸ c.property.2
    let axis := properLabelBaseRay p s.source i proper
    let pivot := w.planeInteriorPivot s.source s.target axis.val i axis.property.charge_eq
    let next : RuledPreparation input 0 :=
      ⟨pivot.synchronized, _, planePivotFrame axis.val, pivot.sourcePath, pivot.targetPath⟩
    exact ⟨⟨0, next⟩, w.planeInteriorPivot_decreases marked s.source s.target axis.val i
      axis.property.charge_eq large high⟩

/-- The two kinds of marked source used during descent. -/
inductive DescentState
  | plane (state : PlaneState)
  | ruled {k : ℕ} (state : RuledState k)

namespace DescentState

/-- The common synchronization carried by either kind of source. -/
def synchronized : DescentState → Boundary.SynchronizedInput
  | .plane s => s.synchronized
  | .ruled s => s.synchronized

@[simp] theorem synchronized_plane (s : PlaneState) :
    (DescentState.plane s).synchronized = s.synchronized := by
  unfold synchronized
  rfl

/-- The first component of the descent measure in integer coordinates. -/
def degreeWeight : DescentState → ℤ
  | .plane s => 2 * s.degree
  | .ruled s => 3 * s.coefficients.sectionCoeff

/-- The second component of the descent measure in integer coordinates. -/
def totalMultiplicity : DescentState → ℤ
  | .plane s => s.totalMultiplicity
  | .ruled s => s.coefficients.totalMultiplicity

theorem degreeWeight_pos (s : DescentState) : 0 < s.degreeWeight := by
  cases s with
  | plane p => exact mul_pos (by decide) p.degree_pos
  | ruled r =>
    have pos := (r.synchronized.ruledCoefficients_bounds r.marking r.source r.target).1
    change 0 < r.coefficients.sectionCoeff at pos
    exact mul_pos (by decide) pos

theorem totalMultiplicity_nonnegative (s : DescentState) : 0 ≤ s.totalMultiplicity := by
  cases s with
  | plane p => exact p.totalMultiplicity_nonnegative
  | ruled r => exact r.totalMultiplicity_nonnegative

/-- Lexicographic measure of a marked state, calculated without any choice of eigenspaces. -/
def measure (s : DescentState) : ℕ × ℕ :=
  (s.degreeWeight.toNat, s.totalMultiplicity.toNat)

/-- A positive-degree plane of degree one is ready for endpoint identification. -/
def IsTerminal : DescentState → Prop
  | .plane s => s.degree = 1
  | .ruled _ => False

end DescentState

/-- A computed block and its strict decrease. The target word records paired refinements. -/
structure DescentStep (s : DescentState) where
  next : DescentState
  sourceWord : List Move
  targetWord : List Move
  advances : s.synchronized.Advances sourceWord targetWord next.synchronized
  decrease : Prod.Lex (· < ·) (· < ·) next.measure s.measure

/-- A choice of a degree-one endpoint or a strict descent block. -/
inductive DescentDecision (s : DescentState)
  | terminal (degreeOne : s.IsTerminal)
  | more (step : DescentStep s)

namespace DescentStep

private def ofDegree {s : DescentState} (next : DescentState) (sourceWord targetWord : List Move)
    (advances : s.synchronized.Advances sourceWord targetWord next.synchronized)
    (lt : next.degreeWeight < s.degreeWeight) : DescentStep s := by
  refine ⟨next, sourceWord, targetWord, advances, ?_⟩
  have pos := next.degreeWeight_pos
  exact Prod.Lex.left _ _ (by omega : next.degreeWeight.toNat < s.degreeWeight.toNat)

private def ofMultiplicity {s : DescentState} (next : DescentState) (sourceWord targetWord : List Move)
    (advances : s.synchronized.Advances sourceWord targetWord next.synchronized)
    (same : next.degreeWeight = s.degreeWeight) (lt : next.totalMultiplicity < s.totalMultiplicity) :
    DescentStep s := by
  refine ⟨next, sourceWord, targetWord, advances, ?_⟩
  have nonnegative := next.totalMultiplicity_nonnegative
  unfold DescentState.measure
  rw [same]
  exact Prod.Lex.right _ (by omega : next.totalMultiplicity.toNat < s.totalMultiplicity.toNat)

private def toPlane {s : DescentState} (sync : Boundary.SynchronizedInput)
    (source : PlaneRefinement sync.sourceSide.target.shape.fan)
    (target : Fan.StarPath planeFan sync.targetSide.target.shape.fan)
    (sourceWord targetWord : List Move)
    (advances : s.synchronized.Advances sourceWord targetWord sync)
    (lt : let p := sync.sourceSide.target.shape
      2 * (p.fan.gram p.labels.size).toBilin' (sync.goalClass target) (source.line p.labels.size) <
        s.degreeWeight) : DescentStep s :=
  ofDegree (.plane (PlaneState.normalize sync source target))
    (sourceWord ++ Move.frameWord source.frame) targetWord
    (by
      change s.synchronized.Advances (sourceWord ++ Move.frameWord source.frame) targetWord
        (PlaneState.normalize sync source target).synchronized
      simpa only [List.append_nil] using advances.append (PlaneState.normalize_advances sync source target)) (by
      change 2 * (PlaneState.normalize sync source target).degree < _
      rw [PlaneState.normalize_degree]
      exact lt)

end DescentStep

/-- Perform the chosen plane pivot once the degree exceeds one. -/
def PlaneState.descend (s : PlaneState) (large : 1 < s.degree) : DescentStep (.plane s) := by
  let w := s.synchronized
  let c := w.firstPlaneCenter s.source s.target large
  cases choice : c.val with
  | inl i =>
    have proper : IsProperCenter w.sourceSide.target.shape s.source (.inl i) := choice ▸ c.property.1
    have high : s.degree < 3 * centerMultiplicity w.sourceSide.target.shape s.source (w.goalClass s.target) (.inl i) :=
      choice ▸ c.property.2
    let pivot := w.planeCornerPivot s.source s.target i proper high
    let next : RuledState 1 := ⟨w, _, planeCornerFrame pivot.val.edge, pivot.val.remaining, s.target⟩
    exact DescentStep.ofDegree (.ruled next) [] [] (.refl w) pivot.property.2
  | inr i =>
    have proper : IsProperCenter w.sourceSide.target.shape s.source (.inr i) := choice ▸ c.property.1
    have high : s.degree < 3 * centerMultiplicity w.sourceSide.target.shape s.source (w.goalClass s.target) (.inr i) :=
      choice ▸ c.property.2
    let axis := properLabelBaseRay _ s.source i proper
    have charge := axis.property.charge_eq
    let pivot := w.planeInteriorPivot s.source s.target axis.val i charge
    let next := RuledState.ofPullback pivot.synchronized (planePivotFrame axis.val)
      pivot.pivot.sourcePath.val pivot.prepared.targetPath
    have deg := RuledState.ofPullback_degrees pivot.synchronized (planePivotFrame axis.val)
      pivot.pivot.sourcePath.val pivot.prepared.targetPath
    have bound := w.planeInteriorPivot_decreases s.source s.target axis.val i charge large high
    have out : 3 * next.coefficients.sectionCoeff < 2 * s.degree := by
      change 3 * (RuledState.ofPullback pivot.synchronized (planePivotFrame axis.val)
        pivot.pivot.sourcePath.val pivot.prepared.targetPath).coefficients.sectionCoeff < 2 * s.degree
      rw [deg.1]
      exact bound.2
    exact DescentStep.ofDegree (.ruled next) pivot.sourceWord pivot.prepared.targetWord pivot.advances out

namespace RuledState

private def descendHigh {k : ℕ} (s : RuledState k) (side : HirzebruchSection k)
    (c : Fin s.source.edges.length ⊕ Fin s.synchronized.sourceSide.target.shape.labels.size)
    (proper : IsProperCenter s.synchronized.sourceSide.target.shape s.source c)
    (hit : OnBaseRay s.synchronized.sourceSide.target.shape s.source (s.marking.rays side.ray) c)
    (high : s.coefficients.sectionCoeff <
      2 * centerMultiplicity s.synchronized.sourceSide.target.shape s.source (s.synchronized.goalClass s.target) c) :
    DescentStep (.ruled s) := by
  let pivot := s.pivotAt side c proper hit
  refine DescentStep.ofMultiplicity (.ruled pivot.next) pivot.sourceWord pivot.targetWord (s.pivotAt_advances side c proper hit) ?_ ?_
  · change 3 * pivot.next.coefficients.sectionCoeff = 3 * s.coefficients.sectionCoeff
    rw [(s.pivotAt_degrees side c proper hit).1]
  · change pivot.next.coefficients.totalMultiplicity < s.coefficients.totalMultiplicity
    rw [s.pivotAt_totalMultiplicity side c proper hit]
    omega

private def descendWithoutSection {k : ℕ} (s : RuledState k)
    (sections : ∀ u : Fin 4, u = 0 ∨ u = 2 →
      s.synchronized.findRuledCenterOnRay s.marking s.source s.target u = none) : DescentStep (.ruled s) := by
  let w := s.synchronized
  if high : (w.ruledHighCenters s.marking s.source s.target).Nonempty then
    match s.trackedFiberExit sections high with
    | .inl exit =>
      exact DescentStep.toPlane exit.val.synchronized exit.val.source exit.val.target
        exit.val.sourceWord exit.val.targetWord exit.property.2.2 exit.property.2.1
    | .inr exit =>
      exact DescentStep.ofDegree (.ruled exit.val.next) exit.val.sourceWord exit.val.targetWord exit.property.2.2
        (mul_lt_mul_of_pos_left exit.property.2.1 (by decide : (0 : ℤ) < 3))
  else
    have small (c : Fin s.source.edges.length ⊕ Fin w.sourceSide.target.shape.labels.size) :
        2 * centerMultiplicity w.sourceSide.target.shape s.source (w.goalClass s.target) c ≤
          s.coefficients.sectionCoeff :=
      le_of_not_gt (fun hc => high ⟨c, (w.mem_ruledHighCenters s.marking s.source s.target c).mpr hc⟩)
    have exits := w.ruled_no_high s.marking s.source s.target small
    if zero : k = 0 then
      subst k
      have lt := (exits.resolve_right (by omega)).2
      let switched := w.swapRuling s.target s.marking s.source lt
      exact DescentStep.ofDegree (.ruled {s with marking := switched.val}) [] [] (.refl w)
        (mul_lt_mul_of_pos_left switched.property (by decide : (0 : ℤ) < 3))
    else
      have h := exits.resolve_left (fun bad => zero bad.1)
      have one := h.1
      subst k
      let exit := w.exitRuledOne s.marking s.source s.target h.2
      exact DescentStep.toPlane w exit.val s.target [] [] (.refl w) exit.property.2

private def descendOpposite {k : ℕ} (s : RuledState k)
    (c : Fin s.source.edges.length ⊕ Fin s.synchronized.sourceSide.target.shape.labels.size)
    (proper : IsProperCenter s.synchronized.sourceSide.target.shape s.source c)
    (hit : OnBaseRay s.synchronized.sourceSide.target.shape s.source (s.marking.rays (2 : Fin 4)) c)
    (high : s.coefficients.sectionCoeff <
      2 * centerMultiplicity s.synchronized.sourceSide.target.shape s.source (s.synchronized.goalClass s.target) c) :
    DescentStep (.ruled s) := by
  cases k with
  | succ k => exact s.descendHigh (.positive k) c proper hit high
  | zero =>
    let swap := hirzebruchRulingSwap
    let rotated : RuledState 0 := {s with marking := swap.trans (swap.trans s.marking)}
    have ray : rotated.marking.rays (HirzebruchSection.negative 0).ray = s.marking.rays (2 : Fin 4) := by
      let zero : Fin (hirzebruchFan 0).rays.size := (0 : Fin 4)
      change (swap.trans (swap.trans s.marking)).rays zero = _
      calc
        _ = (swap.trans s.marking).rays (swap.rays zero) := swap.trans_rays _ _
        _ = s.marking.rays (swap.rays (swap.rays zero)) := swap.trans_rays _ _
        _ = s.marking.rays (2 : Fin 4) := congrArg s.marking.rays (by
          change hirzebruchRulingSwap.rays (hirzebruchRulingSwap.rays zero) = _
          rw [hirzebruchRulingSwap_rays, hirzebruchRulingSwap_rays]
          rfl)
    have degree : rotated.coefficients.sectionCoeff = s.coefficients.sectionCoeff :=
      (s.synchronized.ruledCoefficients_swap s.target (swap.trans s.marking) s.source).1.trans
        (s.synchronized.ruledCoefficients_swap s.target s.marking s.source).2
    have total : rotated.coefficients.totalMultiplicity = s.coefficients.totalMultiplicity :=
      rotated.totalMultiplicity_eq_sum.trans s.totalMultiplicity_eq_sum.symm
    have measure : (DescentState.ruled rotated).measure = (DescentState.ruled s).measure := by
      change ((3 * rotated.coefficients.sectionCoeff).toNat, rotated.coefficients.totalMultiplicity.toNat) =
        ((3 * s.coefficients.sectionCoeff).toNat, s.coefficients.totalMultiplicity.toNat)
      rw [degree, total]
    let next := rotated.descendHigh (.negative 0) c proper (ray.symm ▸ hit) (degree.symm ▸ high)
    exact ⟨next.next, next.sourceWord, next.targetWord, next.advances, measure ▸ next.decrease⟩

/-- Choose a marked section pivot if possible, then dispatch the remaining fiber and low cases. -/
def descend {k : ℕ} (s : RuledState k) : DescentStep (.ruled s) := by
  let w := s.synchronized
  let m := centerMultiplicity w.sourceSide.target.shape s.source (w.goalClass s.target)
  cases negative : w.findRuledCenterOnRay s.marking s.source s.target 0 with
  | some n =>
    match w.findRuledCenterOnRay s.marking s.source s.target 2 with
    | none => exact s.descendHigh (.negative k) n.val n.property.1.1 n.property.2 n.property.1.2
    | some p =>
      if centerPriority m n.val < centerPriority m p.val then
        exact s.descendOpposite p.val p.property.1.1 p.property.2 p.property.1.2
      else
        exact s.descendHigh (.negative k) n.val n.property.1.1 n.property.2 n.property.1.2
  | none =>
    cases positive : w.findRuledCenterOnRay s.marking s.source s.target 2 with
    | some p => exact s.descendOpposite p.val p.property.1.1 p.property.2 p.property.1.2
    | none =>
      apply s.descendWithoutSection
      rintro u (rfl | rfl)
      · exact negative
      · exact positive

end RuledState

/-- Compute one block of descent, or detect that the remaining plane has degree one. -/
def DescentState.decideBlock (s : DescentState) : DescentDecision s :=
  match s with
  | .plane p =>
    if one : p.degree = 1 then .terminal one
    else .more (p.descend (by have positive := p.degree_pos; omega))
  | .ruled r => .more r.descend

/-- The remaining plane state and both certified replay words after degree descent. -/
structure ReducedDescent (s : Boundary.SynchronizedInput) where
  plane : PlaneState
  degreeOne : plane.degree = 1
  sourceWord : List Move
  targetWord : List Move
  advances : s.Advances sourceWord targetWord plane.synchronized

/-- Include the words used to prepare a descent state in the certified reduction. -/
def ReducedDescent.prepend {s t : Boundary.SynchronizedInput} {sourceWord targetWord : List Move}
    (run : ReducedDescent t) (preparation : s.Advances sourceWord targetWord t) : ReducedDescent s :=
  ⟨run.plane, run.degreeOne, sourceWord ++ run.sourceWord, targetWord ++ run.targetWord,
    preparation.append run.advances⟩

/-- Compute the degree-one state using well-founded descent on the two integer measures. -/
def DescentState.reduce (s : DescentState) : ReducedDescent s.synchronized :=
  match s.decideBlock with
  | .terminal one =>
    match s, one with
    | .plane p, one => ⟨p, one, [], [], .refl _⟩
    | .ruled _, impossible => impossible.elim
  | .more step =>
    let rest := step.next.reduce
    rest.prepend step.advances
termination_by s.measure
decreasing_by exact step.decrease

end ClusterFactorization.Descent
