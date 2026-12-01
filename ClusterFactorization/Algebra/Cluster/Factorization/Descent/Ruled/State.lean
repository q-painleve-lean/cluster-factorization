/-
Copyright (c) 2026 The ClusterFactorization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ClusterFactorization contributors
-/

module

public import ClusterFactorization.Algebra.Cluster.Factorization.Descent.Ruled.Basic

/-! # Synchronized ruled states and their transported center indices -/

public section

namespace ClusterFactorization.Descent

/-- Actual ruled and plane refinements of a general synchronized pair. -/
structure RuledPreparation (input : StructuralInput) (k : ℕ) where
  /-- The synchronized pair underlying the ruled descent step. -/
  synchronized : Boundary.AlignedSynchronization input
  /-- The framed Hirzebruch base of the source refinement. -/
  base : Fan
  /-- The lattice and ray identification from the standard Hirzebruch fan to the source base. -/
  frame : Fan.FrameChange (hirzebruchFan k) base
  /-- The refinement of the ruled base giving the current source fan. -/
  source : Fan.StarPath base synchronized.source.action.val.target.shape.fan
  /-- The refinement of the plane fan giving the current target fan. -/
  target : Fan.StarPath planeFan synchronized.target.action.val.target.shape.fan

namespace RuledPreparation

variable {input : StructuralInput} {k : ℕ} (s : RuledPreparation input k)

/-- The target plane line in the marked ruled basis of the source. -/
def coefficients (marked : input.HasIdentityMarking) :
    HirzebruchCoordinates s.source.edges.length s.synchronized.source.action.val.target.shape.labels.size :=
  hirzebruchPathCoefficients _ k s.frame s.source (s.synchronized.goalClass marked s.target)

/-- The multiset of multiplicities directly incident to the marked positive section. -/
def positiveSectionMultiplicities (marked : input.HasIdentityMarking) : Multiset ℤ :=
  centerMultiplicitiesOnRay _ s.source (s.synchronized.goalClass marked s.target)
    (s.frame.rays (hirzebruchPositiveSectionRay k))

theorem coefficients_def (marked : input.HasIdentityMarking) :
    s.coefficients marked =
      hirzebruchPathCoefficients _ k s.frame s.source (s.synchronized.goalClass marked s.target) := by rfl

theorem coefficients_sectionCoeff (marked : input.HasIdentityMarking) :
    let p := s.synchronized.source.action.val.target.shape
    let x := s.synchronized.goalClass marked s.target
    (s.coefficients marked).sectionCoeff = (p.fan.gram p.labels.size).toBilin' x
      (s.source.pullback p.labels.size (s.base.toricBoundary p.labels.size (s.frame.rays (hirzebruchFiberRay k)))) :=
  (hirzebruchPathCoefficients_pairings _ k s.frame s.source
    (s.synchronized.goalClass marked s.target)).1.symm

theorem coefficients_fiberCoeff (marked : input.HasIdentityMarking) :
    let p := s.synchronized.source.action.val.target.shape
    let x := s.synchronized.goalClass marked s.target
    (s.coefficients marked).fiberCoeff = (p.fan.gram p.labels.size).toBilin' x
      (s.source.pullback p.labels.size
        (s.base.toricBoundary p.labels.size (s.frame.rays (hirzebruchPositiveSectionRay k)))) :=
  (hirzebruchPathCoefficients_positive_pairing _ k s.frame s.source
    (s.synchronized.goalClass marked s.target)).symm

theorem positiveSectionMultiplicities_def (marked : input.HasIdentityMarking) :
    s.positiveSectionMultiplicities marked =
      centerMultiplicitiesOnRay _ s.source (s.synchronized.goalClass marked s.target)
        (s.frame.rays (hirzebruchPositiveSectionRay k)) := by rfl

theorem mem_positiveSectionMultiplicities (marked : input.HasIdentityMarking) (m : ℤ) :
    m ∈ s.positiveSectionMultiplicities marked ↔
      ∃ c, OnBaseRay _ s.source (s.frame.rays (hirzebruchPositiveSectionRay k)) c ∧
        centerMultiplicity _ s.source (s.synchronized.goalClass marked s.target) c = m :=
  mem_centerMultiplicitiesOnRay _ _ _ _ _

theorem coefficients_bounds (marked : input.HasIdentityMarking) (valid : input.Admissible) :
    0 < (s.coefficients marked).sectionCoeff ∧ k * (s.coefficients marked).sectionCoeff ≤ (s.coefficients marked).fiberCoeff :=
  s.synchronized.goalClass_ruled_bounds marked valid k s.frame s.source s.target

end RuledPreparation

/-- Replay the source frame changes of a ruled refinement. -/
def normalizeRuled {input : StructuralInput} {k : ℕ} (sync : Boundary.AlignedSynchronization input)
    (r : RuledRefinement k sync.source.action.val.target.shape.fan)
    (target : Fan.StarPath planeFan sync.target.action.val.target.shape.fan) : RuledPreparation input k :=
  let out := sync.inSourceFrame r.view.frame
  let path := (r.view.path.toEndpoint out.property.1.symm).val
  ⟨out.val, r.base, r.marking, path, sync.targetPathInSourceFrame r.view.frame target⟩

/-- Read the degrees and total multiplicity after replaying the source frame changes. -/
theorem normalizeRuled_coefficients {input : StructuralInput} {k : ℕ} (sync : Boundary.AlignedSynchronization input)
    (r : RuledRefinement k sync.source.action.val.target.shape.fan) (marking : input.HasIdentityMarking)
    (target : Fan.StarPath planeFan sync.target.action.val.target.shape.fan) :
    let out := normalizeRuled sync r target
    let p := sync.source.action.val.target.shape
    let H := sync.goalClass marking target
    let L := (p.fan.gram p.labels.size).toBilin' H
    let R (j : Fin (hirzebruchFan k).rays.size) :=
      L (r.view.frame.coordinates p.labels.size (r.view.path.pullback p.labels.size
        (r.base.toricBoundary p.labels.size (r.marking.rays j))))
    let y := out.coefficients marking
    (y.sectionCoeff, y.fiberCoeff, y.totalMultiplicity) =
      (R (hirzebruchFiberRay k), R (hirzebruchPositiveSectionRay k), r.totalMultiplicity H) := by
  let out := normalizeRuled sync r target
  let source_eq := sync.inSourceFrame_source_shape r.view.frame
  let H := out.synchronized.goalClass marking out.target
  have goal := sync.goalClass_inSourceFrame marking r.view.frame target
  change (source_eq ▸ H : (sync.source.action.val.target.shape.inFrame r.view.frame).LatticeCoordinates) =
    (sync.source.action.val.target.shape.inFramePullback r.view.frame).symm (sync.goalClass marking target) at goal
  have between := hirzebruchPathCoefficients_toEndpoint source_eq r.marking r.view.path H
  dsimp only at between
  rw [goal] at between
  exact between.trans (r.coefficients_inFrame (sync.goalClass marking target))

open Classical in
theorem normalizeRuled_sectionMultiplicities {input : StructuralInput} {k : ℕ}
    (sync : Boundary.AlignedSynchronization input)
    (refinement : RuledRefinement k sync.source.action.val.target.shape.fan) (marking : input.HasIdentityMarking)
    (target : Fan.StarPath planeFan sync.target.action.val.target.shape.fan) :
    let p := sync.source.action.val.target.shape
    let e := refinement.view.frame
    let path := refinement.view.path
    let v := refinement.marking.rays (hirzebruchPositiveSectionRay k)
    (normalizeRuled sync refinement target).positiveSectionMultiplicities marking =
      (Finset.univ.filter (OnFramedBaseRay p e path v)).val.map
        (framedCenterMultiplicity p e path (sync.goalClass marking target)) := by
  let out := normalizeRuled sync refinement target
  let shape := sync.inSourceFrame_source_shape refinement.view.frame
  let H := out.synchronized.goalClass marking out.target
  have moved := sync.goalClass_inSourceFrame marking refinement.view.frame target
  change (shape ▸ H : (sync.source.action.val.target.shape.inFrame refinement.view.frame).LatticeCoordinates) =
    (sync.source.action.val.target.shape.inFramePullback refinement.view.frame).symm (sync.goalClass marking target) at moved
  have same := centerMultiplicitiesOnRay_toEndpoint shape refinement.view.path H
    (refinement.marking.rays (hirzebruchPositiveSectionRay k))
  rw [moved] at same
  exact same.trans (centerMultiplicitiesOnRay_inFrame _ refinement.view.frame refinement.view.path
    (sync.goalClass marking target) (refinement.marking.rays (hirzebruchPositiveSectionRay k)))

/-- Identify a center in the reframed basis with the center in the actual replayed presentation. -/
def normalizeRuledCenterIndex {input : StructuralInput} {k : ℕ} (sync : Boundary.AlignedSynchronization input)
    (r : RuledRefinement k sync.source.action.val.target.shape.fan)
    (target : Fan.StarPath planeFan sync.target.action.val.target.shape.fan) :
    let p := sync.source.action.val.target.shape
    let out := normalizeRuled sync r target
    (Fin r.view.path.edges.length ⊕ Fin p.labels.size) ≃
      (Fin out.source.edges.length ⊕ Fin out.synchronized.source.action.val.target.shape.labels.size) :=
  let p := sync.source.action.val.target.shape
  (inFrameCenterIndex p r.view.frame r.view.path).symm.trans
    (centerIndexToEndpoint (sync.inSourceFrame_source_shape r.view.frame) r.view.path)

/-- Normalization transports the specified proper center with its marked ray and multiplicity. -/
theorem normalizeRuled_centerData {input : StructuralInput} {k : ℕ} (sync : Boundary.AlignedSynchronization input)
    (r : RuledRefinement k sync.source.action.val.target.shape.fan)
    (target : Fan.StarPath planeFan sync.target.action.val.target.shape.fan) (marking : input.HasIdentityMarking) (u : Fin 4)
    (c : Fin r.view.path.edges.length ⊕ Fin sync.source.action.val.target.shape.labels.size)
    (proper : Sum.elim (fun i => ∀ j, r.view.path.cornerIncidence j i = 0) (fun _ => True) c)
    (incident : OnFramedBaseRay _ r.view.frame r.view.path (r.marking.rays u) c) :
    let p := sync.source.action.val.target.shape
    let e := r.view.frame
    let path := r.view.path
    let out := normalizeRuled sync r target
    let d := normalizeRuledCenterIndex sync r target c
    let q := out.synchronized.source.action.val.target.shape
    IsProperCenter q out.source d ∧ OnBaseRay q out.source (out.frame.rays u) d ∧
      centerMultiplicity q out.source (out.synchronized.goalClass marking out.target) d =
        framedCenterMultiplicity p e path (sync.goalClass marking target) c := by
  let p := sync.source.action.val.target.shape
  let e := r.view.frame
  let path := r.view.path
  let out := normalizeRuled sync r target
  let shape := sync.inSourceFrame_source_shape e
  let H := out.synchronized.goalClass marking out.target
  let E := inFrameCenterIndex p e path
  let z := E.symm c
  have origin : inFrameCenterIndex p e path z = c := E.apply_symm_apply c
  have hit : OnBaseRay (p.inFrame e) path (r.marking.rays u) z := by
    refine (onBaseRay_inFrame p e path (r.marking.rays u) z).2 ?_
    simpa only [origin] using incident
  have good : IsProperCenter (p.inFrame e) path z := by
    have h : Sum.elim (fun i => ∀ j, path.cornerIncidence j i = 0) (fun _ => True) (E z) := by
      rwa [origin]
    cases sum : z with
    | inl i =>
      rw [sum] at h
      simp only [E, inFrameCenterIndex_corner, Sum.elim_inl] at h
      exact (isProperCenter_inl (p.inFrame e) path i).mpr h
    | inr j =>
      rw [sum] at hit
      exact hit.label_proper
  have data := centerData_toEndpoint shape path H (r.marking.rays u) z
  refine ⟨data.1.mpr good, data.2.1.mpr hit, data.2.2.trans ?_⟩
  have moved := sync.goalClass_inSourceFrame marking e target
  change (shape ▸ H : (p.inFrame e).LatticeCoordinates) = (p.inFramePullback e).symm (sync.goalClass marking target) at moved
  rw [moved]
  have eq := centerMultiplicity_inFrame p e path (sync.goalClass marking target) z
  simpa only [origin] using eq

end ClusterFactorization.Descent
