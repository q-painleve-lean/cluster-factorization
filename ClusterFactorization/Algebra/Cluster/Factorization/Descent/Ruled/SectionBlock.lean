/-
Copyright (c) 2026 The ClusterFactorization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ClusterFactorization contributors
-/

module

public import ClusterFactorization.Algebra.Cluster.Factorization.Descent.Ruled.Fiber
public import ClusterFactorization.Algebra.Cluster.Factorization.Descent.Ruled.Interior
public import ClusterFactorization.Algebra.Cluster.Factorization.Descent.Ruled.State
public import ClusterFactorization.Algebra.Cluster.Factorization.Descent.Ruled.ZeroCorner

import Mathlib.Data.Multiset.MapFold

/-! # Positive-section pivots reducing the ruled index -/

public section

namespace ClusterFactorization.Descent

namespace RuledPreparation

variable {input : StructuralInput} {k : ℕ} (s : RuledPreparation input k)

/-- Replay the pivot at an actual proper section center. -/
def pivotAt (side : HirzebruchSection k) (marking : input.HasIdentityMarking)
    (c : Fin s.source.edges.length ⊕ Fin s.synchronized.source.action.val.target.shape.labels.size)
    (proper : IsProperCenter _ s.source c)
    (hit : OnBaseRay _ s.source (s.frame.rays side.ray) c) :
    let y := s.coefficients marking
    let m := centerMultiplicity _ s.source (s.synchronized.goalClass marking s.target) c
    { next : RuledPreparation input side.nextIndex //
      (next.coefficients marking).sectionCoeff = y.sectionCoeff ∧
        (next.coefficients marking).fiberCoeff =
          y.fiberCoeff + (if k < side.nextIndex then y.sectionCoeff else 0) - m ∧
        (next.coefficients marking).totalMultiplicity = y.totalMultiplicity + y.sectionCoeff - 2 * m } :=
  match c with
  | .inl i => s.pivotAtCorner side marking i proper hit
  | .inr i => s.pivotAtInterior side marking i hit

/-- Search the marked ray for a proper center above half the fiber degree. -/
@[expose] def findHighCenterOnRay (marking : input.HasIdentityMarking) (valid : input.Admissible) (u : Fin 4) :=
  let w := s.synchronized
  findRuledCenterOnRay _ s.frame s.source (w.goalClass marking s.target)
    (w.centerMultiplicity_nonnegative marking valid s.target s.source) (w.goalClass_boundary_nonnegative marking s.target) u

theorem findHighCenterOnRay_none_iff (marking : input.HasIdentityMarking) (valid : input.Admissible) (u : Fin 4) :
    s.findHighCenterOnRay marking valid u = none ↔ ∀ c, IsProperCenter _ s.source c →
      OnBaseRay _ s.source (s.frame.rays u) c →
        2 * centerMultiplicity _ s.source (s.synchronized.goalClass marking s.target) c ≤ (s.coefficients marking).sectionCoeff := by
  rw [coefficients_def]
  exact findRuledCenterOnRay_none_iff _ s.frame s.source (s.synchronized.goalClass marking s.target) _ _ u

end RuledPreparation

open Classical in
private theorem actual_sectionMultiplicities (p : PresentationShape) {f : Fan}
    (path : Fan.StarPath f p.fan) (u : Fin f.rays.size) (H : p.LatticeCoordinates) :
    let Q (c : Fin path.edges.length ⊕ Fin p.labels.size) := Sum.elim
      (fun j => path.rayIncidence u j ≠ 0) (fun j => p.labels[j] = path.rayPosition u) c
    let B := (p.fan.gram p.labels.size).toBilin' H
    let M := Sum.elim (fun j => B (path.cornerExceptional p.labels.size j))
      (fun j => B (Pi.single (.inr j) 1))
    (Finset.univ.filter Q).val.map M = centerMultiplicitiesOnRay p path H u := by
  dsimp only
  unfold centerMultiplicitiesOnRay
  apply Multiset.map_congr
  · apply congrArg Finset.val
    ext c
    cases c <;> simp
  · intro c _
    cases c <;> simp only [Sum.elim_inl, Sum.elim_inr, centerMultiplicity_corner, centerMultiplicity_label]
    rfl

namespace RuledPreparation

variable {input : StructuralInput}

/-- A positive-section pivot and its effect on the marked degrees and continued section. -/
structure PositivePivot {k : ℕ} (s : RuledPreparation input (k + 1)) (marked : input.HasIdentityMarking) where
  next : RuledPreparation input k
  selectedMultiplicity : ℤ
  sectionCoeff_eq : (next.coefficients marked).sectionCoeff = (s.coefficients marked).sectionCoeff
  fiberCoeff_eq : (next.coefficients marked).fiberCoeff = (s.coefficients marked).fiberCoeff - selectedMultiplicity
  erased : next.positiveSectionMultiplicities marked = (s.positiveSectionMultiplicities marked).erase selectedMultiplicity
  maximum : let J := s.positiveSectionMultiplicities marked
    (J = 0 ∧ selectedMultiplicity = 0) ∨ (selectedMultiplicity ∈ J ∧ ∀ x ∈ J, x ≤ selectedMultiplicity)

private theorem normalizedCorner_erases {k : ℕ} (s : RuledPreparation input (k + 1))
    (marked : input.HasIdentityMarking) (neighbor : SectionNeighbor) {i : Fin s.source.edges.length}
    (first : s.source.CornerFirst i)
    (edge : first.edge = s.frame.rays ((HirzebruchSection.positive k).cornerEdge neighbor))
    (hit : OnBaseRay _ s.source (s.frame.rays (hirzebruchPositiveSectionRay (k + 1))) (.inl i)) :
    let next := (HirzebruchSection.positive k).rebaseCorner neighbor s.frame first edge
    (normalizeRuled s.synchronized next s.target).positiveSectionMultiplicities marked =
      (s.positiveSectionMultiplicities marked).erase
        (centerMultiplicity _ s.source (s.synchronized.goalClass marked s.target) (.inl i)) := by
  let side := HirzebruchSection.positive k
  let w := s.synchronized
  let p := w.source.action.val.target.shape
  let H := w.goalClass marked s.target
  let u := s.frame.rays side.ray
  let next := side.rebaseCorner neighbor s.frame first edge
  have updated := side.rebaseCorner_sectionMultiplicities neighbor s.frame first edge p.labels.size
    (fun j => p.labels[j]) ((p.fan.gram p.labels.size).toBilin' H) ((onBaseRay_inl p s.source u i).mp hit)
  dsimp only at updated
  have old := actual_sectionMultiplicities p s.source u H
  dsimp only at old
  rw [old] at updated
  simp only [Sum.elim_inl, ← centerMultiplicity_corner p s.source H i] at updated
  dsimp only
  rw [RuledPreparation.positiveSectionMultiplicities_def (s := s)]
  exact (normalizeRuled_sectionMultiplicities w next marked s.target).trans updated

private theorem paddedSection_empty {k : ℕ} (s : RuledPreparation input (k + 1))
    (marked : input.HasIdentityMarking)
    (empty : ∀ c, ¬ OnBaseRay _ s.source (s.frame.rays (hirzebruchPositiveSectionRay (k + 1))) c) :
    let side := HirzebruchSection.positive k
    let out := s.synchronized.prepareRoot s.source s.target (s.frame.rays side.ray)
    let r := out.rebaseRuledCorner side s.frame
    (normalizeRuled out.synchronized r out.targetPath).positiveSectionMultiplicities marked = 0 := by
  let side := HirzebruchSection.positive k
  let u := s.frame.rays side.ray
  let out := s.synchronized.prepareRoot s.source s.target u
  let p := out.source
  let H := out.synchronized.goalClass marked out.targetPath
  let full := Fan.StarPath.cons u out.sourcePath
  let first := Fan.StarPath.CornerFirst.head u out.sourcePath
  let next := out.rebaseRuledCorner side s.frame
  have only := s.synchronized.prepareRoot_only_center s.source s.target u empty
  have hit : full.rayIncidence u (0 : Fin (out.sourcePath.edges.length + 1)) ≠ 0 := by
    rw [Fan.StarPath.rayIncidence_cons_zero]
    exact (s.base.starEndpointCoefficient_ne_zero_iff u u).mpr (.inl rfl)
  have updated := side.rebaseCorner_sectionMultiplicities .after s.frame first
    (Fan.StarPath.CornerFirst.head_edge u out.sourcePath) p.labels.size (fun j => p.labels[j])
    ((p.fan.gram p.labels.size).toBilin' H) hit
  have before := actual_sectionMultiplicities p full u H
  dsimp only at updated before only
  rw [before, centerMultiplicitiesOnRay, only] at updated
  refine (normalizeRuled_sectionMultiplicities out.synchronized next marked out.targetPath).trans (updated.trans ?_)
  simp only [Finset.singleton_val, Multiset.map_singleton, Sum.elim_inl]
  let j : Fin (out.sourcePath.edges.length + 1) := 0
  let m := (p.fan.gram p.labels.size).toBilin' H (full.cornerExceptional p.labels.size j)
  exact (congrArg (fun a : ℤ => ({a} : Multiset ℤ).erase m)
    (centerMultiplicity_corner p full H j)).trans (Multiset.erase_singleton m)

private theorem maximum_mem {k : ℕ} (s : RuledPreparation input (k + 1))
    (marked : input.HasIdentityMarking) (i : Fin s.source.edges.length ⊕ Fin s.synchronized.source.action.val.target.shape.labels.size)
    (hit : OnBaseRay _ s.source (s.frame.rays (hirzebruchPositiveSectionRay (k + 1))) i)
    (maximum : ∀ c, OnBaseRay _ s.source (s.frame.rays (hirzebruchPositiveSectionRay (k + 1))) c →
      centerMultiplicity _ s.source (s.synchronized.goalClass marked s.target) c ≤
        centerMultiplicity _ s.source (s.synchronized.goalClass marked s.target) i) :
    let m := centerMultiplicity _ s.source (s.synchronized.goalClass marked s.target) i
    m ∈ s.positiveSectionMultiplicities marked ∧ ∀ x ∈ s.positiveSectionMultiplicities marked, x ≤ m := by
  dsimp only
  constructor
  · exact (s.mem_positiveSectionMultiplicities marked _).mpr ⟨i, hit, rfl⟩
  · intro x hx
    obtain ⟨j, hj, rfl⟩ := (s.mem_positiveSectionMultiplicities marked x).mp hx
    exact maximum j hj

/-- Pivot at the maximum center on the positive section, padding with a zero corner when it is empty. -/
def positivePivot {k : ℕ} (s : RuledPreparation input (k + 1)) (marked : input.HasIdentityMarking)
    (valid : input.Admissible) : s.PositivePivot marked := by
  let w := s.synchronized
  let p := w.source.action.val.target.shape
  let H := w.goalClass marked s.target
  let side := HirzebruchSection.positive k
  let u := s.frame.rays side.ray
  let nonnegative := w.centerMultiplicity_nonnegative marked valid s.target s.source
  let boundary := w.goalClass_boundary_nonnegative marked s.target
  have index : ¬ k + 1 < side.nextIndex := Nat.not_succ_lt_self
  match found : findMaxCenterOnRay p s.source H nonnegative boundary u with
  | some ⟨.inl i, proper, hit, max⟩ =>
    let next := s.pivotAtCorner side marked i proper hit
    let first := s.source.cornerFirst i ((isProperCenter_inl p s.source i).mp proper)
    let neighbor := side.neighborAt s.frame first ((onBaseRay_inl p s.source u i).mp hit)
    let out : RuledPreparation input k := next.val
    have fiber : (out.coefficients marked).fiberCoeff =
        (s.coefficients marked).fiberCoeff + (if k + 1 < side.nextIndex then (s.coefficients marked).sectionCoeff else 0) -
          centerMultiplicity p s.source H (.inl i) := next.property.2.1
    rw [ite_eq_right index, add_zero] at fiber
    exact ⟨out, centerMultiplicity p s.source H (.inl i), next.property.1, fiber,
      normalizedCorner_erases s marked neighbor.val first neighbor.property hit,
      .inr (maximum_mem s marked (.inl i) hit max)⟩
  | some ⟨.inr i, _, hit, max⟩ =>
    let next := s.pivotAtInterior side marked i hit
    let pivot := RuledInteriorMutation.compute p side s.frame s.source i hit.charge_eq
    let out : RuledPreparation input k := next.val
    have fiber : (out.coefficients marked).fiberCoeff =
        (s.coefficients marked).fiberCoeff + (if k + 1 < side.nextIndex then (s.coefficients marked).sectionCoeff else 0) -
          centerMultiplicity p s.source H (.inr i) := next.property.2.1
    rw [ite_eq_right index, add_zero] at fiber
    exact ⟨out, centerMultiplicity p s.source H (.inr i), next.property.1, fiber,
      pivot.replay_positiveSection s marked, .inr (maximum_mem s marked (.inr i) hit max)⟩
  | none =>
    have empty := (findMaxCenterOnRay_none_iff p s.source H nonnegative boundary u).mp found
    have absent (i : Fin s.source.edges.length) : s.source.rayIncidence u i = 0 := by
      by_contra h
      exact empty (.inl i) ((onBaseRay_inl p s.source u i).mpr h)
    let out := w.prepareRoot s.source s.target u
    let r := out.rebaseRuledCorner side s.frame
    let next := normalizeRuled out.synchronized r out.targetPath
    have degrees := w.ruledZeroCorner_degrees marked side s.frame s.source s.target absent
    have values := normalizeRuled_coefficients out.synchronized r marked out.targetPath
    have zero := (centerMultiplicitiesOnRay_eq_zero_iff p s.source H u).mpr empty
    dsimp only at degrees
    rw [ite_eq_right index, add_zero] at degrees
    have sectionCoeff : (next.coefficients marked).sectionCoeff = (s.coefficients marked).sectionCoeff := by
      simpa only [RuledPreparation.coefficients_def] using (congrArg Prod.fst values).trans degrees.1
    have fiberCoeff : (next.coefficients marked).fiberCoeff = (s.coefficients marked).fiberCoeff - 0 := by
      simpa only [RuledPreparation.coefficients_def] using
        (congrArg (fun y => y.2.1) values).trans (degrees.2.trans (sub_zero _).symm)
    have emptySection : s.positiveSectionMultiplicities marked = 0 :=
      (s.positiveSectionMultiplicities_def marked).trans zero
    refine ⟨next, 0, sectionCoeff, fiberCoeff, ?_, .inl ⟨emptySection, rfl⟩⟩
    rw [emptySection, Multiset.erase_zero]
    exact paddedSection_empty s marked empty

/-- Execute all positive-section pivots. The computed square has lost exactly the top section multiplicities. -/
def reduceToSquare (marked : input.HasIdentityMarking) (valid : input.Admissible) :
    {k : ℕ} → (s : RuledPreparation input k) →
      { next : RuledPreparation input 0 //
        (next.coefficients marked).sectionCoeff = (s.coefficients marked).sectionCoeff ∧
        (next.coefficients marked).fiberCoeff =
          (s.coefficients marked).fiberCoeff - Multiset.largestSum (s.positiveSectionMultiplicities marked) k }
  | 0, s => ⟨s, rfl, by rw [Multiset.largestSum_zero, sub_zero]⟩
  | k + 1, s => by
    let pivot := s.positivePivot marked valid
    let rest := reduceToSquare marked valid pivot.next
    have top : Multiset.largestSum (s.positiveSectionMultiplicities marked) (k + 1) =
        pivot.selectedMultiplicity + Multiset.largestSum (pivot.next.positiveSectionMultiplicities marked) k := by
      rw [pivot.erased]
      rcases pivot.maximum with ⟨empty, zero⟩ | ⟨mem, upper⟩
      · change s.positiveSectionMultiplicities marked = 0 at empty
        rw [empty, zero, Multiset.erase_zero, Multiset.largestSum_empty, Multiset.largestSum_empty, zero_add]
      · exact Multiset.largestSum_succ_of_max mem upper k
    exact ⟨rest.val, rest.property.1.trans pivot.sectionCoeff_eq, by
      rw [rest.property.2, pivot.fiberCoeff_eq, sub_sub, top]⟩

/-- Exceeding half the fiber degree can occur only on a marked fiber once both section searches are empty. -/
theorem reduceToSquare_highFiberExitBound {k : ℕ} (s : RuledPreparation input k)
    (marked : input.HasIdentityMarking) (valid : input.Admissible)
    (sections : ∀ u : Fin 4, u = 0 ∨ u = 2 → s.findHighCenterOnRay marked valid u = none)
    (hasHigh : let w := s.synchronized
      (ruledHighCenters w.source.action.val.target.shape s.frame s.source (w.goalClass marked s.target)).Nonempty) :
    let w := s.synchronized
    let p := w.source.action.val.target.shape
    let H := w.goalClass marked s.target
    let high := ruledHighCenters p s.frame s.source H
    let y := ((s.reduceToSquare marked valid).val.coefficients marked)
    2 * (y.fiberCoeff - ∑ c ∈ high, centerMultiplicity p s.source H c) <
      (2 - (high.card : ℤ)) * y.sectionCoeff := by
  let w := s.synchronized
  let pairing := w.pullback_pairing marked
  have degrees := (s.reduceToSquare marked valid).property
  dsimp only at ⊢
  rw [degrees.1, degrees.2]
  simp only [RuledPreparation.coefficients_def, RuledPreparation.positiveSectionMultiplicities_def]
  exact ruledHighCenters_exit_bound _ s.frame s.source (w.goalClass marked s.target)
    (w.centerMultiplicity_nonnegative marked valid s.target s.source) (w.goalClass_boundary_bounds marked s.target)
    (w.goalClass_toric_nonneg marked valid s.target) (planeLinePullback_square _ pairing s.target)
    (planeLinePullback_canonical _ pairing (w.pullback_canonical marked) s.target)
    (fun u hu => by
      simpa only [RuledPreparation.coefficients_def] using
        (s.findHighCenterOnRay_none_iff marked valid u).mp (sections u hu)) hasHigh

/-- A proved lower bound for a proper center on the specified marked ray. -/
private def HasCenterOnRay {k : ℕ} (s : RuledPreparation input k) (marked : input.HasIdentityMarking) (u : Fin 4) (lower : ℤ) : Prop :=
  let w := s.synchronized
  let p := w.source.action.val.target.shape
  ∃ c, IsProperCenter p s.source c ∧ OnBaseRay p s.source (s.frame.rays u) c ∧
    lower ≤ centerMultiplicity p s.source (w.goalClass marked s.target) c

private theorem atCorner_hasCorner {s : Boundary.AlignedSynchronization input} {k : ℕ}
    (refinement : RuledRefinement k s.source.action.val.target.shape.fan)
    (target : Fan.StarPath planeFan s.target.action.val.target.shape.fan)
    (marked : input.HasIdentityMarking)
    (u : Fin 4) (i : Fin refinement.view.path.edges.length) (lower : ℤ)
    (proper : ∀ a, refinement.view.path.cornerIncidence a i = 0)
    (onRay : refinement.view.path.rayIncidence (refinement.marking.rays u) i ≠ 0)
    (weight : let p := s.source.action.val.target.shape
      lower ≤ (p.fan.gram p.labels.size).toBilin' (s.goalClass marked target)
        (refinement.view.frame.coordinates p.labels.size (refinement.view.path.cornerExceptional p.labels.size i))) :
    (normalizeRuled s refinement target).HasCenterOnRay marked u lower := by
  let c := normalizeRuled_centerIndex s refinement target (.inl i)
  have data := normalizeRuled_centerData s refinement target marked u (.inl i) proper onRay
  exact ⟨c, data.1, data.2.1, weight.trans_eq data.2.2.symm⟩

private theorem atCorner_hasLabel {s : Boundary.AlignedSynchronization input} {k : ℕ}
    (refinement : RuledRefinement k s.source.action.val.target.shape.fan)
    (target : Fan.StarPath planeFan s.target.action.val.target.shape.fan)
    (marked : input.HasIdentityMarking)
    (u : Fin 4) (i : Fin s.source.action.val.target.shape.labels.size) (lower : ℤ)
    (onRay : s.source.action.val.target.shape.labels[i] =
      refinement.view.frame.rays (refinement.view.path.rayPosition (refinement.marking.rays u)))
    (weight : let p := s.source.action.val.target.shape
      lower ≤ (p.fan.gram p.labels.size).toBilin' (s.goalClass marked target) (p.exceptional i)) :
    (normalizeRuled s refinement target).HasCenterOnRay marked u lower := by
  let c := normalizeRuled_centerIndex s refinement target (.inr i)
  have data := normalizeRuled_centerData s refinement target marked u (.inr i) True.intro onRay
  exact ⟨c, data.1, data.2.1, weight.trans_eq data.2.2.symm⟩

private theorem atExistingCorner_hasFiber {s : Boundary.AlignedSynchronization input} {k : ℕ} {base : Fan}
    (side : HirzebruchSection k) (marking : Fan.FrameChange (hirzebruchFan k) base)
    (source : Fan.StarPath base s.source.action.val.target.shape.fan)
    (target : Fan.StarPath planeFan s.target.action.val.target.shape.fan)
    (neighbor : SectionNeighbor) {i : Fin source.edges.length}
    (first : source.CornerFirst i) (edge : first.edge = marking.rays (side.cornerEdge neighbor))
    (marked : input.HasIdentityMarking) (valid : input.Admissible) (u : Fin 4) (fiber : u = 1 ∨ u = 3)
    (lower : ℤ) (tracked : (⟨s, base, marking, source, target⟩ : RuledPreparation input k).HasCenterOnRay marked u lower)
    (different : ∀ c, OnBaseRay s.source.action.val.target.shape source (marking.rays u) c →
      lower ≤ centerMultiplicity s.source.action.val.target.shape source (s.goalClass marked target) c → c ≠ .inl i) :
    (normalizeRuled s (side.rebaseCorner neighbor marking first edge) target).HasCenterOnRay marked u lower := by
  let p := s.source.action.val.target.shape
  let next := side.rebaseCorner neighbor marking first edge
  obtain ⟨c, proper, hit, weight⟩ := tracked
  have distinct := different c hit weight
  by_cases same : u = (side.cornerFiberRay neighbor : Fin 4)
  · subst u
    let inverse := side.rebaseCorner_inverseIndex neighbor marking first edge
    have inc := side.rebaseCorner_inverseFiberIncidence neighbor marking first edge
    change next.view.path.rayIncidence (next.marking.rays (side.cornerFiberRay neighbor : Fin 4)) inverse = 1 at inc
    exact atCorner_hasCorner next target marked _ inverse lower
      (side.rebaseCorner_inverse_proper neighbor marking first edge) (by rw [inc]; decide)
      (weight.trans (ruledCorner_inverseMultiplicity_ge p side neighbor marking source (s.goalClass marked target) first edge
        (s.centerMultiplicity_nonnegative marked valid target source) (s.goalClass_boundary_bounds marked target) c distinct hit))
  · cases c with
    | inr j =>
      have pos := side.rebaseCorner_rayPosition neighbor marking first edge u same
      have onRay : p.labels[j] = next.view.frame.rays (next.view.path.rayPosition (next.marking.rays u)) :=
        ((onBaseRay_inr p source (marking.rays u) j).mp hit).trans pos.symm
      exact atCorner_hasLabel next target marked u j lower onRay
        (by simpa only [centerMultiplicity_label] using weight)
    | inl j =>
      have hj : j ≠ i := fun eq => distinct (congrArg Sum.inl eq)
      obtain ⟨t, rfl⟩ := first.exists_remainingIndex hj
      let keep := finCongr (side.rebaseCorner_length neighbor marking first edge).symm
        (finCongr first.length_eq t.succ)
      have inc := side.rebaseCorner_remainingRayIncidence neighbor marking first edge u same t
      change next.view.path.rayIncidence (next.marking.rays u) keep = _ at inc
      have keepWeight := side.rebaseCorner_oldCorner neighbor marking first edge p.labels.size t
      change next.view.frame.coordinates p.labels.size (next.view.path.cornerExceptional p.labels.size keep) = _ at keepWeight
      have incident := (onBaseRay_inl p source (marking.rays u) (first.remainingIndex t)).mp hit
      have separated := (isProperCenter_inl p source (first.remainingIndex t)).mp proper
      refine atCorner_hasCorner next target marked u keep lower
        (side.rebaseCorner_remainingFiberProper neighbor marking first edge u fiber same t incident separated)
        (fun hz => incident (inc.symm.trans hz)) ?_
      change lower ≤ (p.fan.gram p.labels.size).toBilin' (s.goalClass marked target)
        (next.view.frame.coordinates p.labels.size (next.view.path.cornerExceptional p.labels.size keep))
      rw [keepWeight]
      simpa only [centerMultiplicity_corner] using weight

private theorem prepareRoot_retains_center_on_otherFiber {s : Boundary.AlignedSynchronization input} {k : ℕ} {base : Fan}
    (side : HirzebruchSection k) (marking : Fan.FrameChange (hirzebruchFan k) base)
    (source : Fan.StarPath base s.source.action.val.target.shape.fan)
    (target : Fan.StarPath planeFan s.target.action.val.target.shape.fan)
    (marked : input.HasIdentityMarking)
    (absent : ∀ i, source.rayIncidence (marking.rays side.ray) i = 0)
    (u : Fin 4) (fiber : u = 1 ∨ u = 3) (lower : ℤ)
    (different : u ≠ (side.cornerFiberRay .after : Fin 4))
    (tracked : (⟨s, base, marking, source, target⟩ : RuledPreparation input k).HasCenterOnRay marked u lower) :
    let root := marking.rays side.ray
    let out := s.prepareRoot source target root
    (⟨out.synchronized, base, marking, Fan.StarPath.cons root out.sourcePath, out.targetPath⟩ :
      RuledPreparation input k).HasCenterOnRay marked u lower := by
  let p := s.source.action.val.target.shape
  let root := marking.rays side.ray
  let out := s.prepareRoot source target root
  let full := Fan.StarPath.cons root out.sourcePath
  obtain ⟨c, proper, hit, weight⟩ := tracked
  cases c with
  | inr j =>
    let j' := out.labelIndex j
    have charged : out.source.charge j' = base.rays[marking.rays u] :=
      (out.preservesCharges j).trans hit.charge_eq
    have onRay : OnBaseRay out.source full (marking.rays u) (.inr j') :=
      (onBaseRay_inr out.source full (marking.rays u) j').mpr
        (out.source.fan.ray_index_injective (charged.trans (full.rayPosition_ray (marking.rays u)).symm))
    exact ⟨.inr j', onRay.label_proper, onRay,
      weight.trans_eq (s.prepareRoot_labelMultiplicity marked source target root j).symm⟩
  | inl j =>
    obtain ⟨e, corners, rays, classes⟩ := s.prepareRoot_retainedCorners marked source target root absent
    let j' := (e j).succ
    -- Transport the incidence and properness of the old corner through the retained-index equivalence.
    have onRay : full.rayIncidence (marking.rays u) j' ≠ 0 := by
      rw [Fan.StarPath.rayIncidence_cons_succ, rays]
      exact (onBaseRay_inl p source (marking.rays u) j).mp hit
    -- The newly inserted corner has endpoints on the chosen section and its following fiber.
    let zero : Fin (out.sourcePath.edges.length + 1) := 0
    have off : full.rayIncidence (marking.rays u) zero = 0 := by
      rw [Fan.StarPath.rayIncidence_cons_zero]
      by_contra h
      rcases (base.starEndpointCoefficient_ne_zero_iff root (marking.rays u)).mp h with left | right
      · have mark : u = (side.ray : Fin 4) := marking.rays.injective left
        have hs := side.ray_isSection
        rcases fiber with rfl | rfl <;> rcases hs with hs | hs <;> rw [hs] at mark <;> contradiction
      · apply different
        rw [HirzebruchSection.cornerFiberRay_after]
        apply marking.rays.injective
        exact right.trans (marking.succ_eq side.ray).symm
    have tailProper (i : Fin out.sourcePath.edges.length) :
        out.sourcePath.cornerIncidence i (e j) = 0 := by
      obtain ⟨earlier, rfl⟩ := e.surjective i
      rw [corners]
      exact (isProperCenter_inl p source j).mp proper earlier
    have proper' := Fan.StarPath.cornerIncidence_cons_eq_zero_of_rayIncidence root
      out.sourcePath (marking.rays u) (e j) onRay off tailProper
    -- The pairing with the transported exceptional class gives the retained multiplicity.
    let y (r : ℕ) := planeClass r 1 (fun _ => 0)
    have eq := classes j y
    dsimp only at eq
    rw [← planePathClass_line_eq_pullback, ← planePathClass_line_eq_pullback] at eq
    refine ⟨.inl j', (isProperCenter_inl out.source full j').mpr proper',
      (onBaseRay_inl out.source full (marking.rays u) j').mpr onRay, ?_⟩
    have old := centerMultiplicity_corner p source (s.goalClass marked target) j
    have new := centerMultiplicity_corner out.source full (out.synchronized.goalClass marked out.targetPath) j'
    have changeClass : full.cornerExceptional out.source.labels.size j' =
        out.sourcePath.cornerExceptional out.source.labels.size (e j) :=
      Fan.StarPath.cornerExceptional_cons_succ root out.sourcePath out.source.labels.size (e j)
    rw [changeClass] at new
    exact weight.trans_eq (old.trans (eq.symm.trans new.symm))

private theorem atZeroCorner_hasFiber {s : Boundary.AlignedSynchronization input} {k : ℕ} {base : Fan}
    (side : HirzebruchSection k) (marking : Fan.FrameChange (hirzebruchFan k) base)
    (source : Fan.StarPath base s.source.action.val.target.shape.fan)
    (target : Fan.StarPath planeFan s.target.action.val.target.shape.fan)
    (marked : input.HasIdentityMarking) (valid : input.Admissible)
    (absent : ∀ i, source.rayIncidence (marking.rays side.ray) i = 0)
    (u : Fin 4) (fiber : u = 1 ∨ u = 3) (lower : ℤ) (positive : 0 < lower)
    (tracked : (⟨s, base, marking, source, target⟩ : RuledPreparation input k).HasCenterOnRay marked u lower) :
    let root := marking.rays side.ray
    let out := s.prepareRoot source target root
    (normalizeRuled out.synchronized (out.rebaseRuledCorner side marking) out.targetPath).HasCenterOnRay marked u lower := by
  let p := s.source.action.val.target.shape
  let root := marking.rays side.ray
  let out := s.prepareRoot source target root
  let full := Fan.StarPath.cons root out.sourcePath
  let first := Fan.StarPath.CornerFirst.head root out.sourcePath
  let edge := Fan.StarPath.CornerFirst.head_edge root out.sourcePath
  let next := out.rebaseRuledCorner side marking
  by_cases same : u = (side.cornerFiberRay .after : Fin 4)
  · subst u
    obtain ⟨c, _, hit, weight⟩ := tracked
    let inv := side.rebaseCorner_inverseIndex .after marking first edge
    have hinc := side.rebaseCorner_inverseFiberIncidence .after marking first edge
    change next.view.path.rayIncidence (next.marking.rays (side.cornerFiberRay .after : Fin 4)) inv = 1 at hinc
    have bound := ruledFiber_center_le_degree p marking source (s.goalClass marked target)
      (s.centerMultiplicity_nonnegative marked valid target source) (s.goalClass_boundary_bounds marked target)
      (side.cornerFiberRay .after) fiber c hit
    have inverse := s.ruledZeroCorner_inverseMultiplicity marked side marking source target absent
    refine atCorner_hasCorner next out.targetPath marked _ inv lower
      (side.rebaseCorner_inverse_proper .after marking first edge) (by rw [hinc]; decide) ?_
    exact (weight.trans bound).trans_eq inverse.symm
  · have tracked' := prepareRoot_retains_center_on_otherFiber
      side marking source target marked absent u fiber lower same tracked
    have different (c) (_ : OnBaseRay out.source full (marking.rays u) c)
        (weight : lower ≤ centerMultiplicity out.source full (out.synchronized.goalClass marked out.targetPath) c) :
        c ≠ .inl (0 : Fin (out.sourcePath.edges.length + 1)) := by
      intro eq
      rw [eq] at weight
      have zero : centerMultiplicity out.source full (out.synchronized.goalClass marked out.targetPath)
          (.inl (0 : Fin (out.sourcePath.edges.length + 1))) = 0 :=
        s.prepareRoot_zero_corner marked source target root
          (s.prepareRoot_of_no_incidence source target root absent).1
      exact (not_le_of_gt positive) (weight.trans_eq zero)
    exact atExistingCorner_hasFiber side marking full out.targetPath .after first edge
      marked valid u fiber lower tracked' different

private theorem atInterior_hasFiber {k : ℕ} (s : RuledPreparation input k)
    (marked : input.HasIdentityMarking) {side : HirzebruchSection k}
    {i : Fin s.synchronized.source.action.val.target.shape.labels.size}
    (pivot : RuledInteriorMutation s.synchronized.source.action.val.target.shape side s.frame i)
    (u : Fin 4) (fiber : u = 1 ∨ u = 3) (lower : ℤ)
    (tracked : s.HasCenterOnRay marked u lower) : (pivot.replay s).HasCenterOnRay marked u lower := by
  obtain ⟨c, proper, onRay, weight⟩ := tracked
  have distinct : c ≠ .inr i := by
    intro eq
    subst c
    have same : u = (side.ray : Fin 4) :=
      s.frame.rays.injective (s.base.ray_index_injective (onRay.charge_eq.symm.trans pivot.charge_eq))
    rcases fiber with rfl | rfl <;> rcases side.ray_isSection with hr | hr <;> rw [hr] at same <;> contradiction
  let d := pivot.replay_retainedCenterIndex s c
  have data := pivot.replay_retainedCenterData s marked u c proper onRay distinct
  exact ⟨d, data.1, data.2.1, weight.trans_eq data.2.2.symm⟩

/-- A positive-section pivot on a low section carries a high center on a marked fiber. -/
private theorem positivePivot_hasCenterOnFiber {k : ℕ} (s : RuledPreparation input (k + 1))
    (marked : input.HasIdentityMarking) (valid : input.Admissible)
    (u : Fin 4) (fiber : u = 1 ∨ u = 3) (lower : ℤ)
    (high : (s.coefficients marked).sectionCoeff < 2 * lower)
    (low : ∀ m ∈ s.positiveSectionMultiplicities marked, 2 * m ≤ (s.coefficients marked).sectionCoeff)
    (tracked : s.HasCenterOnRay marked u lower) :
    (s.positivePivot marked valid).next.HasCenterOnRay marked u lower := by
  let w := s.synchronized
  let p := w.source.action.val.target.shape
  let H := w.goalClass marked s.target
  let side := HirzebruchSection.positive k
  let ray := s.frame.rays side.ray
  unfold positivePivot
  dsimp only
  split
  · rename_i i proper hit maximum found
    let first := s.source.cornerFirst i ((isProperCenter_inl p s.source i).mp proper)
    let neighbor := side.neighborAt s.frame first ((onBaseRay_inl p s.source ray i).mp hit)
    apply atExistingCorner_hasFiber side s.frame s.source s.target neighbor.val first neighbor.property
      marked valid u fiber lower tracked
    intro c _ weight eq
    subst c
    have mem := (maximum_mem s marked (.inl i) hit maximum).1
    have bound := low _ mem
    omega
  · rename_i i proper hit maximum found
    let pivot := RuledInteriorMutation.compute p side s.frame s.source i hit.charge_eq
    exact atInterior_hasFiber s marked pivot u fiber lower tracked
  · rename_i missing
    have empty := (findMaxCenterOnRay_none_iff p s.source H
      (w.centerMultiplicity_nonnegative marked valid s.target s.source) (w.goalClass_boundary_nonnegative marked s.target) ray).mp missing
    have absent (i : Fin s.source.edges.length) : s.source.rayIncidence ray i = 0 := by
      by_contra h
      exact empty (.inl i) ((onBaseRay_inl p s.source ray i).mpr h)
    have positive : 0 < (s.coefficients marked).sectionCoeff := (s.coefficients_bounds marked valid).1
    rw [RuledPreparation.coefficients_def] at positive high
    exact atZeroCorner_hasFiber side s.frame s.source s.target marked valid absent u fiber lower (by omega) tracked

/-- The selected fiber still contains a proper center with at least the initial multiplicity in the square. -/
private theorem reduceToSquare_hasCenterOnFiber {k : ℕ} (s : RuledPreparation input k)
    (marked : input.HasIdentityMarking) (valid : input.Admissible)
    (u : Fin 4) (fiber : u = 1 ∨ u = 3) (lower : ℤ)
    (high : (s.coefficients marked).sectionCoeff < 2 * lower)
    (low : ∀ m ∈ s.positiveSectionMultiplicities marked, 2 * m ≤ (s.coefficients marked).sectionCoeff)
    (tracked : s.HasCenterOnRay marked u lower) :
    (s.reduceToSquare marked valid).val.HasCenterOnRay marked u lower := by
  induction k with
  | zero => exact tracked
  | succ k ih =>
    let pivot := s.positivePivot marked valid
    have now := s.positivePivot_hasCenterOnFiber marked valid u fiber lower high low tracked
    change (pivot.next.reduceToSquare marked valid).val.HasCenterOnRay marked u lower
    apply ih pivot.next (pivot.sectionCoeff_eq ▸ high) _ now
    intro m hm
    rw [pivot.erased] at hm
    exact pivot.sectionCoeff_eq ▸ low _ (Multiset.mem_of_mem_erase hm)

/-- Search the two actual marked fibers in order. -/
@[expose] def highFiberCenters {k : ℕ} (s : RuledPreparation input k)
    (marked : input.HasIdentityMarking) (valid : input.Admissible) :
    List (Fin 4 × (Fin s.source.edges.length ⊕ Fin s.synchronized.source.action.val.target.shape.labels.size)) :=
  let w := s.synchronized
  ruledHighFiberCenters _ s.frame s.source (w.goalClass marked s.target)
    (w.centerMultiplicity_nonnegative marked valid s.target s.source) (w.goalClass_boundary_bounds marked s.target)

/-- The finite fiber search in the square finds a transported center with at least its initial multiplicity. -/
theorem reduceToSquare_findTrackedFiber {k : ℕ} (s : RuledPreparation input k)
    (marked : input.HasIdentityMarking) (valid : input.Admissible)
    (sectionEmpty : s.findHighCenterOnRay marked valid 2 = none)
    {u : Fin 4} {c : Fin s.source.edges.length ⊕ Fin s.synchronized.source.action.val.target.shape.labels.size}
    (tracked : (u, c) ∈ s.highFiberCenters marked valid) :
    let w := s.synchronized
    let next := (s.reduceToSquare marked valid).val
    ∃ d, (next.findHighCenterOnRay marked valid u).map Subtype.val = some d ∧
      centerMultiplicity _ s.source (w.goalClass marked s.target) c ≤
        centerMultiplicity _ next.source (next.synchronized.goalClass marked next.target) d := by
  let w := s.synchronized
  let p := w.source.action.val.target.shape
  let H := w.goalClass marked s.target
  let next := (s.reduceToSquare marked valid).val
  let lower := centerMultiplicity p s.source H c
  let nonnegative := w.centerMultiplicity_nonnegative marked valid s.target s.source
  let boundary := w.goalClass_boundary_bounds marked s.target
  have data := (mem_ruledHighFiberCenters p s.frame s.source H nonnegative boundary u c).mp tracked
  have high : (s.coefficients marked).sectionCoeff < 2 * lower := by
    rw [RuledPreparation.coefficients_def]
    exact (mem_ruledHighCenters p s.frame s.source H c).mp data.2.2.2
  have low : ∀ m ∈ s.positiveSectionMultiplicities marked, 2 * m ≤ (s.coefficients marked).sectionCoeff := by
    intro m hm
    obtain ⟨i, hit, rfl⟩ := (s.mem_positiveSectionMultiplicities marked m).mp hm
    let ray := s.frame.rays (hirzebruchPositiveSectionRay k)
    cases found : findMaxCenterOnRay p s.source H nonnegative (fun u => (boundary u).1) ray with
    | none => exact ((findMaxCenterOnRay_none_iff p s.source H nonnegative _ ray).mp found i hit).elim
    | some best =>
      have bound := (s.findHighCenterOnRay_none_iff marked valid 2).mp sectionEmpty best.val
        best.property.1 best.property.2.1
      exact (mul_le_mul_of_nonneg_left (best.property.2.2 i hit) (by decide)).trans bound
  obtain ⟨d, proper, onRay, weight⟩ := s.reduceToSquare_hasCenterOnFiber marked valid u data.1 lower high low
    ⟨c, data.2.1, data.2.2.1, le_rfl⟩
  have finalHigh : (next.coefficients marked).sectionCoeff <
      2 * centerMultiplicity _ next.source (next.synchronized.goalClass marked next.target) d := by
    have degree : (next.coefficients marked).sectionCoeff = (s.coefficients marked).sectionCoeff :=
      (s.reduceToSquare marked valid).property.1
    rw [degree]
    change lower ≤ centerMultiplicity _ next.source (next.synchronized.goalClass marked next.target) d at weight
    omega
  let sync := next.synchronized
  rw [RuledPreparation.coefficients_def] at finalHigh
  exact ⟨d, findRuledCenterOnFiber_value _ next.frame next.source (sync.goalClass marked next.target)
    (sync.centerMultiplicity_nonnegative marked valid next.target next.source) (sync.goalClass_boundary_bounds marked next.target)
    u data.1 d proper onRay finalHigh, weight⟩

/-- Recover the tracked center by finite search of its marked fiber in the square. -/
def trackedFiberAtSquare {k : ℕ} (s : RuledPreparation input k)
    (marked : input.HasIdentityMarking) (valid : input.Admissible)
    (sectionEmpty : s.findHighCenterOnRay marked valid 2 = none)
    {u : Fin 4} {c : Fin s.source.edges.length ⊕ Fin s.synchronized.source.action.val.target.shape.labels.size}
    (tracked : (u, c) ∈ s.highFiberCenters marked valid) :
    let next := (s.reduceToSquare marked valid).val
    { d // IsProperCenter _ next.source d ∧ OnBaseRay _ next.source (next.frame.rays u) d ∧
      centerMultiplicity _ s.source (s.synchronized.goalClass marked s.target) c ≤
        centerMultiplicity _ next.source (next.synchronized.goalClass marked next.target) d } :=
  let next := (s.reduceToSquare marked valid).val
  match found : next.findHighCenterOnRay marked valid u with
  | none => False.elim (by
    obtain ⟨d, eq, _⟩ := s.reduceToSquare_findTrackedFiber marked valid sectionEmpty tracked
    change (next.findHighCenterOnRay marked valid u).map Subtype.val = some d at eq
    simp only [found, Option.map_none, reduceCtorEq] at eq)
  | some chosen =>
    ⟨chosen.val, chosen.property.1.1, chosen.property.2, by
      obtain ⟨d, eq, weight⟩ := s.reduceToSquare_findTrackedFiber marked valid sectionEmpty tracked
      change (next.findHighCenterOnRay marked valid u).map Subtype.val = some d at eq
      simp only [found, Option.map_some, Option.some.injEq] at eq
      exact eq.symm ▸ weight⟩

end RuledPreparation

end ClusterFactorization.Descent
