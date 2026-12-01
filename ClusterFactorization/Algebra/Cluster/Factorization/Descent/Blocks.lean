/-
Copyright (c) 2026 The ClusterFactorization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ClusterFactorization contributors
-/

module

public import ClusterFactorization.Algebra.Cluster.Factorization.Descent.Plane.Corner
public import ClusterFactorization.Algebra.Cluster.Factorization.Descent.Plane.Interior
public import ClusterFactorization.Algebra.Cluster.Factorization.Descent.Plane.Preparation
public import ClusterFactorization.Algebra.Cluster.Factorization.Descent.Ruled.TrackedExit

/-! # The finite blocks of degree descent -/

public section

namespace ClusterFactorization.Descent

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
    refine ⟨⟨1, next⟩, ?_⟩
    simpa only [RuledPreparation.coefficients_def] using pivot.property
  | inr i =>
    have proper : IsProperCenter p s.source (.inr i) := selected ▸ c.property.1
    have high : d < 3 * centerMultiplicity p s.source H (.inr i) := selected ▸ c.property.2
    let axis := properLabelBaseRay p s.source i proper
    let pivot := w.planeInteriorPivot s.source s.target axis.val i axis.property.charge_eq
    let next : RuledPreparation input 0 :=
      ⟨pivot.synchronized, _, planePivotFrame axis.val, pivot.sourcePath, pivot.targetPath⟩
    refine ⟨⟨0, next⟩, ?_⟩
    simpa only [RuledPreparation.coefficients_def] using
      w.planeInteriorPivot_decreases marked s.source s.target axis.val i axis.property.charge_eq large high

namespace RuledPreparation

variable {input : StructuralInput} {k : ℕ} (s : RuledPreparation input k)

/-- A section pivot keeps the fiber degree and decreases the total multiplicity. -/
private abbrev SectionDecrease (marking : input.HasIdentityMarking) :=
  { next : Σ j : ℕ, RuledPreparation input j //
    (next.2.coefficients marking).sectionCoeff = (s.coefficients marking).sectionCoeff ∧
      (next.2.coefficients marking).totalMultiplicity < (s.coefficients marking).totalMultiplicity }

private def sectionStep (side : HirzebruchSection k) (marking : input.HasIdentityMarking)
    (c : Fin s.source.edges.length ⊕ Fin s.synchronized.source.action.val.target.shape.labels.size)
    (proper : IsProperCenter _ s.source c)
    (hit : OnBaseRay _ s.source (s.frame.rays side.ray) c)
    (high : (s.coefficients marking).sectionCoeff <
      2 * centerMultiplicity _ s.source (s.synchronized.goalClass marking s.target) c) : s.SectionDecrease marking := by
  let next := s.pivotAt side marking c proper hit
  exact ⟨⟨side.nextIndex, next.val⟩, next.property.1, by
    rw [next.property.2.2]
    omega⟩

private def oppositeSectionStep (marking : input.HasIdentityMarking)
    (c : Fin s.source.edges.length ⊕ Fin s.synchronized.source.action.val.target.shape.labels.size)
    (proper : IsProperCenter _ s.source c)
    (hit : OnBaseRay _ s.source (s.frame.rays (2 : Fin 4)) c)
    (high : (s.coefficients marking).sectionCoeff <
      2 * centerMultiplicity _ s.source (s.synchronized.goalClass marking s.target) c) : s.SectionDecrease marking := by
  cases k with
  | succ k => exact s.sectionStep (.positive k) marking c proper hit high
  | zero =>
    let swap := hirzebruchRulingSwap
    let rotated : RuledPreparation input 0 := {s with frame := swap.trans (swap.trans s.frame)}
    let p := s.synchronized.source.action.val.target.shape
    let H := s.synchronized.goalClass marking s.target
    have ray : rotated.frame.rays (HirzebruchSection.negative 0).ray = s.frame.rays (2 : Fin 4) := by
      let zero : Fin (hirzebruchFan 0).rays.size := (0 : Fin 4)
      change (swap.trans (swap.trans s.frame)).rays zero = _
      calc
        _ = (swap.trans s.frame).rays (swap.rays zero) := swap.trans_rays _ _
        _ = s.frame.rays (swap.rays (swap.rays zero)) := swap.trans_rays _ _
        _ = s.frame.rays (2 : Fin 4) := congrArg s.frame.rays (by
          change hirzebruchRulingSwap.rays (hirzebruchRulingSwap.rays zero) = _
          rw [hirzebruchRulingSwap_rays, hirzebruchRulingSwap_rays]
          rfl)
    have degree : (rotated.coefficients marking).sectionCoeff = (s.coefficients marking).sectionCoeff := by
      simp only [RuledPreparation.coefficients_def]
      exact (hirzebruchPathCoefficients_swap p (swap.trans s.frame) s.source H).1.trans
        (hirzebruchPathCoefficients_swap p s.frame s.source H).2
    have total : (rotated.coefficients marking).totalMultiplicity = (s.coefficients marking).totalMultiplicity := by
      rw [RuledPreparation.coefficients_def, RuledPreparation.coefficients_def]
      rw [HirzebruchCoordinates.totalMultiplicity_def, HirzebruchCoordinates.totalMultiplicity_def]
      rw [hirzebruchPathCoefficients_centers, hirzebruchPathCoefficients_centers]
    let next := rotated.sectionStep (.negative 0) marking c proper (ray.symm ▸ hit) (degree.symm ▸ high)
    exact ⟨next.val, next.property.1.trans degree, next.property.2.trans_eq total⟩

/-- Descend at the highest-priority section center, or certify absence on both sections. -/
private def descendOnSection (marking : input.HasIdentityMarking) (valid : input.Admissible) :
    s.SectionDecrease marking ⊕ PLift
      (∀ u : Fin 4, u = 0 ∨ u = 2 → s.findHighCenterOnRay marking valid u = none) := by
  let m := centerMultiplicity _ s.source (s.synchronized.goalClass marking s.target)
  cases negative : s.findHighCenterOnRay marking valid 0 with
  | some n =>
    have high : (s.coefficients marking).sectionCoeff < 2 * m n.val := by
      simpa only [coefficients_def] using n.property.1.2
    match s.findHighCenterOnRay marking valid 2 with
    | none => exact .inl (s.sectionStep (.negative k) marking n.val n.property.1.1 n.property.2 high)
    | some p =>
      if centerPriority m n.val < centerPriority m p.val then
        exact .inl (s.oppositeSectionStep marking p.val p.property.1.1 p.property.2
          (by simpa only [coefficients_def] using p.property.1.2))
      else
        exact .inl (s.sectionStep (.negative k) marking n.val n.property.1.1 n.property.2 high)
  | none =>
    cases positive : s.findHighCenterOnRay marking valid 2 with
    | some p => exact .inl (s.oppositeSectionStep marking p.val p.property.1.1 p.property.2
          (by simpa only [coefficients_def] using p.property.1.2))
    | none =>
      refine .inr ⟨?_⟩
      rintro u (rfl | rfl)
      · exact negative
      · exact positive

end RuledPreparation

/-- The two supported source bases of an admissible structural descent. -/
inductive DescentState (input : StructuralInput)
  | plane (state : PlanePreparation input)
  | ruled {k : ℕ} (state : RuledPreparation input k)

namespace DescentState

variable {input : StructuralInput}

/-- The degree component of the lexicographic descent measure. -/
def degreeWeight (marked : input.HasIdentityMarking) : DescentState input → ℤ
  | .plane p => 2 * planeDegree _ p.source (p.synchronized.goalClass marked p.target)
  | .ruled r => 3 * (r.coefficients marked).sectionCoeff

/-- The total multiplicity at all current centers. -/
def totalMultiplicity (marked : input.HasIdentityMarking) : DescentState input → ℤ
  | .plane p => ∑ c, centerMultiplicity _ p.source (p.synchronized.goalClass marked p.target) c
  | .ruled r => (r.coefficients marked).totalMultiplicity

theorem degreeWeight_pos (marked : input.HasIdentityMarking) (valid : input.Admissible) (s : DescentState input) :
    0 < s.degreeWeight marked := by
  cases s with
  | plane p =>
    exact mul_pos (by decide) (p.synchronized.goalClass_planeDegree_pos marked valid p.source p.target)
  | ruled r => exact mul_pos (by decide) (r.coefficients_bounds marked valid).1

theorem totalMultiplicity_nonnegative (marked : input.HasIdentityMarking) (valid : input.Admissible)
    (s : DescentState input) : 0 ≤ s.totalMultiplicity marked := by
  cases s with
  | plane p => exact Finset.sum_nonneg fun c _ => p.synchronized.centerMultiplicity_nonnegative marked valid p.target p.source c
  | ruled r =>
    change 0 ≤ (r.coefficients marked).totalMultiplicity
    rw [RuledPreparation.coefficients_def]
    rw [HirzebruchCoordinates.totalMultiplicity_def]
    rw [hirzebruchPathCoefficients_centers]
    exact Finset.sum_nonneg fun c _ => r.synchronized.centerMultiplicity_nonnegative marked valid r.target r.source c

/-- The natural-number lexicographic measure used to bound the number of blocks. -/
def measure (s : DescentState input) (marked : input.HasIdentityMarking) : ℕ × ℕ :=
  ((s.degreeWeight marked).toNat, (s.totalMultiplicity marked).toNat)

/-- A computed next state at the prescribed input, together with a strict measure decrease. -/
abbrev Step (s : DescentState input) (marked : input.HasIdentityMarking) :=
  { next : DescentState input // Prod.Lex (· < ·) (· < ·) (next.measure marked) (s.measure marked) }

private def degreeStep {s : DescentState input} (marked : input.HasIdentityMarking) (valid : input.Admissible)
    (next : DescentState input) (lt : next.degreeWeight marked < s.degreeWeight marked) : s.Step marked := by
  have pos := next.degreeWeight_pos marked valid
  refine ⟨next, Prod.Lex.left _ _ ?_⟩
  omega

private def multiplicityStep {s : DescentState input} (marked : input.HasIdentityMarking) (valid : input.Admissible)
    (next : DescentState input) (same : next.degreeWeight marked = s.degreeWeight marked)
    (lt : next.totalMultiplicity marked < s.totalMultiplicity marked) : s.Step marked := by
  have nonnegative := next.totalMultiplicity_nonnegative marked valid
  refine ⟨next, ?_⟩
  unfold measure
  rw [same]
  exact Prod.Lex.right _ (by omega)

private def descendWithoutSection {k : ℕ} (s : RuledPreparation input k)
    (marked : input.HasIdentityMarking) (valid : input.Admissible)
    (sections : ∀ u : Fin 4, u = 0 ∨ u = 2 → s.findHighCenterOnRay marked valid u = none) :
    (DescentState.ruled s).Step marked := by
  let w := s.synchronized
  let p := w.source.action.val.target.shape
  let H := w.goalClass marked s.target
  let nonnegative := w.centerMultiplicity_nonnegative marked valid s.target s.source
  let boundary := w.goalClass_boundary_bounds marked s.target
  match found : s.highFiberCenters marked valid with
  | [] =>
    have length : (s.highFiberCenters marked valid).length = (ruledHighCenters p s.frame s.source H).card :=
      ruledHighFiberCenters_length p s.frame s.source H nonnegative boundary sections
    rw [found, List.length_nil] at length
    have empty : ruledHighCenters p s.frame s.source H = ∅ := Finset.card_eq_zero.mp length.symm
    have small (c) : 2 * centerMultiplicity p s.source H c ≤ (s.coefficients marked).sectionCoeff := by
      by_contra! high
      rw [RuledPreparation.coefficients_def] at high
      have mem := (mem_ruledHighCenters p s.frame s.source H c).mpr high
      rw [empty] at mem
      exact Finset.notMem_empty c mem
    match s.descendOfSmallMultiplicities marked valid small with
    | .inl out => exact degreeStep marked valid (.ruled out.val) out.property
    | .inr out => exact degreeStep marked valid (.plane out.val) out.property
  | [(u, c)] =>
    let out := s.singleTrackedFiberExit marked valid sections found
    exact degreeStep marked valid (.plane out.val) out.property
  | [(u, c), (v, d)] =>
    have marks := ruledHighFiberCenters_marks_of_two p s.frame s.source H nonnegative boundary (u, c) (v, d) found
    obtain ⟨rfl, rfl⟩ := marks
    let out := s.doubleTrackedFiberExit marked valid sections found
    exact degreeStep marked valid (.ruled out.val) (mul_lt_mul_of_pos_left out.property (by decide : (0 : ℤ) < 3))
  | a :: b :: c :: rest =>
    have length : (s.highFiberCenters marked valid).length ≤ 2 :=
      ruledHighFiberCenters_length_le_two p s.frame s.source H nonnegative boundary
    rw [found] at length
    simp only [List.length_cons] at length
    omega

/-- Select the next strictly smaller state for every ruled source. -/
def ruledStep {k : ℕ} (s : RuledPreparation input k) (marked : input.HasIdentityMarking) (valid : input.Admissible) :
    (DescentState.ruled s).Step marked :=
  match s.descendOnSection marked valid with
  | .inl out =>
    multiplicityStep marked valid (.ruled out.val.2) (congrArg (3 * ·) out.property.1) out.property.2
  | .inr absent => descendWithoutSection s marked valid absent.down

/-- A terminal plane and the degree-one certificate for its actual residual. -/
abbrev Terminal (input : StructuralInput) (marked : input.HasIdentityMarking) :=
  { p : PlanePreparation input // planeDegree _ p.source (p.synchronized.goalClass marked p.target) = 1 }

/-- The finite decision at a descent state either terminates or computes a strictly smaller state. -/
def decideBlock (s : DescentState input) (marked : input.HasIdentityMarking) (valid : input.Admissible) :
    Terminal input marked ⊕ s.Step marked :=
  match s with
  | .ruled r => .inr (ruledStep r marked valid)
  | .plane p =>
    if large : 1 < planeDegree _ p.source (p.synchronized.goalClass marked p.target) then
      let out := p.descend marked valid large
      .inr (degreeStep marked valid (.ruled out.val.2) out.property.2)
    else
      .inl ⟨p, by
        have pos := p.synchronized.goalClass_planeDegree_pos marked valid p.source p.target
        omega⟩

/-- Follow the strictly decreasing blocks until the degree-one endpoint is reached. -/
def reduce (s : DescentState input) (marked : input.HasIdentityMarking) (valid : input.Admissible) :
    Terminal input marked :=
  match s.decideBlock marked valid with
  | .inl terminal => terminal
  | .inr next => next.val.reduce marked valid
termination_by s.measure marked
decreasing_by exact next.property

end DescentState

end ClusterFactorization.Descent
