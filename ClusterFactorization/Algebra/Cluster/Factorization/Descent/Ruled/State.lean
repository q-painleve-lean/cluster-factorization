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
  synchronized : Boundary.AlignedSynchronization input
  base : Fan
  frame : Fan.FrameChange (hirzebruchFan k) base
  source : Fan.StarPath base synchronized.source.action.val.target.shape.fan
  target : Fan.StarPath planeFan synchronized.target.action.val.target.shape.fan

namespace RuledPreparation

variable {input : StructuralInput} {k : ℕ} (s : RuledPreparation input k)

/-- The target plane line in the marked ruled basis of the source. -/
@[expose] def coefficients (marked : input.HasIdentityMarking) :
    HirzebruchCoordinates s.source.edges.length s.synchronized.source.action.val.target.shape.labels.size :=
  hirzebruchPathCoefficients _ k s.frame s.source (s.synchronized.goalClass marked s.target)

theorem coefficients_bounds (marked : input.HasIdentityMarking) (valid : input.Admissible) :
    0 < (s.coefficients marked).sectionCoeff ∧ k * (s.coefficients marked).sectionCoeff ≤ (s.coefficients marked).fiberCoeff :=
  s.synchronized.goalClass_ruled_bounds marked valid k s.frame s.source s.target

end RuledPreparation

/-- Compute the total of all center multiplicities on the actual presentation. -/
@[expose] def RuledRefinement.totalMultiplicity {k : ℕ} {p : PresentationShape}
    (next : RuledRefinement k p.fan) (x : p.LatticeCoordinates) : ℤ :=
  let L := (p.fan.gram p.labels.size).toBilin' x
  (∑ j : Fin next.view.path.edges.length, L (next.view.frame.coordinates p.labels.size
    (next.view.path.cornerExceptional p.labels.size j))) +
    ∑ i : Fin p.labels.size, L (p.exceptional i)

/-- The normalized degrees and total multiplicity read the same classes on the original presentation. -/
theorem RuledRefinement.coefficients_inFrame {k : ℕ} {p : PresentationShape}
    (refinement : RuledRefinement k p.fan) (H : p.LatticeCoordinates) :
    let e := refinement.view.frame
    let q := p.inFrame e
    let path := refinement.view.path
    let y := hirzebruchPathCoefficients q k refinement.marking path ((p.inFramePullback e).symm H)
    let L := (p.fan.gram p.labels.size).toBilin' H
    let R (j : Fin (hirzebruchFan k).rays.size) :=
      L (e.coordinates p.labels.size (path.pullback p.labels.size
        (refinement.base.toricBoundary p.labels.size (refinement.marking.rays j))))
    (y.sectionCoeff, y.fiberCoeff, y.totalMultiplicity) =
      (R (hirzebruchFiberRay k), R (hirzebruchPositiveSectionRay k), refinement.totalMultiplicity H) := by
  let e := refinement.view.frame
  let q := p.inFrame e
  let path : Fan.StarPath refinement.base q.fan := refinement.view.path
  let A := p.inFramePullback e
  let H' := A.symm H
  have pair (j : Fin (hirzebruchFan k).rays.size) :
      let x (r : ℕ) :=
        refinement.view.path.pullback r (refinement.base.toricBoundary r (refinement.marking.rays j))
      (q.fan.gram q.labels.size).toBilin' (A.symm H) (x _) =
        (p.fan.gram p.labels.size).toBilin' H (e.coordinates p.labels.size (x _)) := by
    let x (r : ℕ) :=
      refinement.view.path.pullback r (refinement.base.toricBoundary r (refinement.marking.rays j))
    have h := (p.inFramePullback_pairing e (A.symm H) (x q.labels.size)).symm
    change _ = (p.fan.gram p.labels.size).toBilin' (A (A.symm H)) (A (x q.labels.size)) at h
    rw [A.apply_symm_apply] at h
    exact h.trans (congrArg ((p.fan.gram p.labels.size).toBilin' H) (p.inFramePullback_family e x))
  have b := (hirzebruchPathCoefficients_pairings q k refinement.marking refinement.view.path (A.symm H)).1
  have a := hirzebruchPathCoefficients_positive_pairing q k refinement.marking refinement.view.path (A.symm H)
  dsimp only
  apply Prod.ext (b.symm.trans (pair _))
  apply Prod.ext (a.symm.trans (pair _))
  let B := (p.fan.gram p.labels.size).toBilin' H
  let M := Sum.elim (fun i => B (e.coordinates p.labels.size (path.cornerExceptional p.labels.size i)))
    (fun j => B (Pi.single (.inr j) 1))
  let indices := inFrameCenterIndex p e path
  change (hirzebruchPathCoefficients q k refinement.marking path H').totalMultiplicity = _
  unfold HirzebruchCoordinates.totalMultiplicity
  rw [hirzebruchPathCoefficients_centers q refinement.marking path H']
  have eq (c : Fin path.edges.length ⊕ Fin q.labels.size) :
      centerMultiplicity q path H' c = M (indices c) :=
    centerMultiplicity_inFrame p e path H c
  calc
    _ = ∑ c, M (indices c) := Finset.sum_congr rfl (fun c _ => eq c)
    _ = ∑ c, M c := Equiv.sum_comp indices M
    _ = refinement.totalMultiplicity H := by
      unfold RuledRefinement.totalMultiplicity
      exact Fintype.sum_sum_type M

/-- Transport degrees and total multiplicity along a presentation equality. -/
theorem hirzebruchPathCoefficients_toEndpoint {a b : PresentationShape} (same : a = b)
    {k : ℕ} {base : Fan} (frame : Fan.FrameChange (hirzebruchFan k) base)
    (path : Fan.StarPath base b.fan) (x : a.LatticeCoordinates) :
    let u := hirzebruchPathCoefficients a k frame (path.toEndpoint (congrArg PresentationShape.fan same).symm).val x
    let v := hirzebruchPathCoefficients b k frame path (same ▸ x)
    (u.sectionCoeff, u.fiberCoeff, u.totalMultiplicity) = (v.sectionCoeff, v.fiberCoeff, v.totalMultiplicity) := by
  subst b
  rfl

/-- Replay the source frame changes of a ruled refinement. -/
def normalizeRuled {input : StructuralInput} {k : ℕ} (sync : Boundary.AlignedSynchronization input)
    (r : RuledRefinement k sync.source.action.val.target.shape.fan)
    (target : Fan.StarPath planeFan sync.target.action.val.target.shape.fan) : RuledPreparation input k :=
  let out := sync.inSourceFrame r.view.frame
  let path := (r.view.path.toEndpoint out.property.1.symm).val
  ⟨out.val, r.base, r.marking, path, sync.inSourceFrame_targetPath r.view.frame target⟩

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

/-- A synchronized ruled source with a marked base and a plane target. -/
structure RuledState (k : ℕ) where
  synchronized : Boundary.SynchronizedInput
  base : Fan
  marking : Fan.FrameChange (hirzebruchFan k) base
  source : Fan.StarPath base synchronized.sourceSide.target.shape.fan
  target : Fan.StarPath planeFan synchronized.targetSide.target.shape.fan

namespace RuledState

/-- Transport the supplied refinements onto the exact outputs of a synchronized step. -/
@[expose] def ofPullback {input : ValidInput} {p q : PresentationShape}
    {L : q.LatticeCoordinates ≃ₗ[ℤ] p.LatticeCoordinates}
    (out : Boundary.SynchronizedInput.WithPullback input p q L) {k : ℕ} {base : Fan}
    (marking : Fan.FrameChange (hirzebruchFan k) base) (source : Fan.StarPath base p.fan)
    (target : Fan.StarPath planeFan q.fan) : RuledState k :=
  ⟨out.synchronized, base, marking,
    (congrArg PresentationShape.fan out.source_shape).symm ▸ source,
    (congrArg PresentationShape.fan out.target_shape).symm ▸ target⟩

/-- Read the current fiber and section degrees and center multiplicities. -/
@[expose] def coefficients {k : ℕ} (s : RuledState k) :
    HirzebruchCoordinates s.source.edges.length s.synchronized.sourceSide.target.shape.labels.size :=
  s.synchronized.ruledCoefficients s.marking s.source s.target

/-- The multiset on the section marked by the third ray, including at index zero. -/
@[expose] def positiveSectionMultiplicities {k : ℕ} (s : RuledState k) : Multiset ℤ :=
  centerMultiplicitiesOnRay s.synchronized.sourceSide.target.shape s.source
    (s.synchronized.goalClass s.target) (s.marking.rays (hirzebruchPositiveSectionRay k))

/-- Degrees on an output refinement can be read in its specified presentation. -/
theorem ofPullback_degrees {input : ValidInput} {p q : PresentationShape}
    {L : q.LatticeCoordinates ≃ₗ[ℤ] p.LatticeCoordinates}
    (w : Boundary.SynchronizedInput.WithPullback input p q L) {k : ℕ} {base : Fan}
    (marking : Fan.FrameChange (hirzebruchFan k) base) (source : Fan.StarPath base p.fan)
    (target : Fan.StarPath planeFan q.fan) :
    let next := (ofPullback w marking source target).coefficients
    let specified := hirzebruchPathCoefficients p k marking source (L (planePathClass q target 1 (fun _ => 0) (fun _ => 0)))
    next.sectionCoeff = specified.sectionCoeff ∧ next.fiberCoeff = specified.fiberCoeff := by
  obtain ⟨state, _, hs, ht, hL⟩ := w
  dsimp only at *
  subst p q L
  exact ⟨rfl, rfl⟩

theorem ofPullback_sectionMultiplicities {input : ValidInput} {p q : PresentationShape}
    {L : q.LatticeCoordinates ≃ₗ[ℤ] p.LatticeCoordinates}
    (w : Boundary.SynchronizedInput.WithPullback input p q L) {k : ℕ} {base : Fan}
    (marking : Fan.FrameChange (hirzebruchFan k) base) (source : Fan.StarPath base p.fan)
    (target : Fan.StarPath planeFan q.fan) :
    (ofPullback w marking source target).positiveSectionMultiplicities =
      centerMultiplicitiesOnRay p source (L (planePathClass q target 1 (fun _ => 0) (fun _ => 0)))
        (marking.rays (hirzebruchPositiveSectionRay k)) := by
  obtain ⟨state, _, hs, ht, hL⟩ := w
  subst p q L
  rfl

/-- Read the total center multiplicity in the supplied presentation. -/
theorem ofPullback_totalMultiplicity {input : ValidInput} {p q : PresentationShape}
    {L : q.LatticeCoordinates ≃ₗ[ℤ] p.LatticeCoordinates}
    (w : Boundary.SynchronizedInput.WithPullback input p q L) {k : ℕ} {base : Fan}
    (marking : Fan.FrameChange (hirzebruchFan k) base) (source : Fan.StarPath base p.fan)
    (target : Fan.StarPath planeFan q.fan) :
    (ofPullback w marking source target).coefficients.totalMultiplicity =
      (hirzebruchPathCoefficients p k marking source (L (planePathClass q target 1 (fun _ => 0) (fun _ => 0)))).totalMultiplicity := by
  obtain ⟨state, _, hs, ht, hL⟩ := w
  subst p q L
  rfl

theorem totalMultiplicity_eq_sum {k : ℕ} (s : RuledState k) :
    s.coefficients.totalMultiplicity =
      ∑ c, centerMultiplicity s.synchronized.sourceSide.target.shape s.source
        (s.synchronized.goalClass s.target) c := by
  unfold coefficients Boundary.SynchronizedInput.ruledCoefficients HirzebruchCoordinates.totalMultiplicity
  rw [hirzebruchPathCoefficients_centers]

theorem totalMultiplicity_nonnegative {k : ℕ} (s : RuledState k) :
    0 ≤ s.coefficients.totalMultiplicity := by
  rw [totalMultiplicity_eq_sum]
  exact Finset.sum_nonneg (fun c _ => s.synchronized.centerMultiplicity_nonnegative s.target s.source c)

/-- Identify the supplied centers with the centers in the synchronized output. -/
def ofPullback_centerIndex {input : ValidInput} {p q : PresentationShape}
    {L : q.LatticeCoordinates ≃ₗ[ℤ] p.LatticeCoordinates}
    (w : Boundary.SynchronizedInput.WithPullback input p q L) {k : ℕ} {base : Fan}
    (marking : Fan.FrameChange (hirzebruchFan k) base) (source : Fan.StarPath base p.fan)
    (target : Fan.StarPath planeFan q.fan) :
    let next := ofPullback w marking source target
    (Fin source.edges.length ⊕ Fin p.labels.size) ≃
      (Fin next.source.edges.length ⊕ Fin next.synchronized.sourceSide.target.shape.labels.size) := by
  obtain ⟨state, _, hs, ht, hL⟩ := w
  subst p q L
  exact Equiv.refl _

/-- Properness, incidence, and multiplicity agree in the specified and output presentations. -/
theorem ofPullback_centerData {input : ValidInput} {p q : PresentationShape}
    {L : q.LatticeCoordinates ≃ₗ[ℤ] p.LatticeCoordinates}
    (w : Boundary.SynchronizedInput.WithPullback input p q L) {k : ℕ} {base : Fan}
    (marking : Fan.FrameChange (hirzebruchFan k) base) (source : Fan.StarPath base p.fan)
    (target : Fan.StarPath planeFan q.fan) (c : Fin source.edges.length ⊕ Fin p.labels.size)
    (u : Fin 4) :
    let next := ofPullback w marking source target
    let c' := ofPullback_centerIndex w marking source target c
    let p' := next.synchronized.sourceSide.target.shape
    (IsProperCenter p' next.source c' ↔ IsProperCenter p source c) ∧
      (OnBaseRay p' next.source (next.marking.rays u) c' ↔ OnBaseRay p source (marking.rays u) c) ∧
      centerMultiplicity p' next.source (next.synchronized.goalClass next.target) c' =
        centerMultiplicity p source (L (planePathClass q target 1 (fun _ => 0) (fun _ => 0))) c := by
  obtain ⟨state, _, hs, ht, hL⟩ := w
  subst p q L
  exact ⟨Iff.rfl, Iff.rfl, rfl⟩

/-- Carry an explicitly indexed center through the frame normalization of a refinement. -/
def normalizedCenterIndex (s : Boundary.SynchronizedInput) {k : ℕ}
    (r : RuledRefinement k s.sourceSide.target.shape.fan)
    (target : Fan.StarPath planeFan s.targetSide.target.shape.fan) :
    let p := s.sourceSide.target.shape
    let e := r.view.frame
    let path := r.view.path
    let next := ofPullback (s.normalizeSource e) r.marking path target
    (Fin path.edges.length ⊕ Fin p.labels.size) ≃
      (Fin next.source.edges.length ⊕ Fin next.synchronized.sourceSide.target.shape.labels.size) :=
  let p := s.sourceSide.target.shape
  let e := r.view.frame
  (inFrameCenterIndex p e r.view.path).symm.trans
    (ofPullback_centerIndex (s.normalizeSource e) r.marking r.view.path target)

/-- Frame normalization retains properness, incidence, and the transported multiplicity. -/
theorem normalizedCenterData (s : Boundary.SynchronizedInput) {k : ℕ}
    (r : RuledRefinement k s.sourceSide.target.shape.fan)
    (target : Fan.StarPath planeFan s.targetSide.target.shape.fan) (u : Fin 4)
    (c : Fin r.view.path.edges.length ⊕ Fin s.sourceSide.target.shape.labels.size)
    (proper : Sum.elim (fun i => ∀ j, r.view.path.cornerIncidence j i = 0) (fun _ => True) c)
    (incident : let p := s.sourceSide.target.shape
      let ray := r.marking.rays u
      Sum.elim (fun j => r.view.path.rayIncidence ray j ≠ 0)
        (fun j => p.labels[j] = r.view.frame.rays (r.view.path.rayPosition ray)) c) :
    let p := s.sourceSide.target.shape
    let e := r.view.frame
    let path := r.view.path
    let next := ofPullback (s.normalizeSource e) r.marking path target
    let d := normalizedCenterIndex s r target c
    let q := next.synchronized.sourceSide.target.shape
    let B := (p.fan.gram p.labels.size).toBilin' (s.goalClass target)
    IsProperCenter q next.source d ∧ OnBaseRay q next.source (next.marking.rays u) d ∧
      centerMultiplicity q next.source (next.synchronized.goalClass next.target) d =
        Sum.elim (fun i => B (e.coordinates p.labels.size (path.cornerExceptional p.labels.size i)))
          (fun j => B (p.exceptional j)) c := by
  let p := s.sourceSide.target.shape
  let e := r.view.frame
  let path := r.view.path
  let E := inFrameCenterIndex p e path
  let z := E.symm c
  have origin : E z = c := E.apply_symm_apply c
  have hit : OnBaseRay (p.inFrame e) path (r.marking.rays u) z := by
    refine (onBaseRay_inFrame p e path (r.marking.rays u) z).2 ?_
    change Sum.elim _ _ (E z)
    rw [origin]
    exact incident
  have good : IsProperCenter (p.inFrame e) path z := by
    have h : Sum.elim (fun i => ∀ j, path.cornerIncidence j i = 0) (fun _ => True) (E z) := by
      rw [origin]
      exact proper
    cases sum : z with
    | inl i =>
      rw [sum] at h
      simp only [E, inFrameCenterIndex_corner, Sum.elim_inl] at h
      exact h
    | inr j =>
      rw [sum] at hit
      exact hit.label_proper
  have data := ofPullback_centerData (s.normalizeSource e) r.marking path target z u
  dsimp only at data ⊢
  refine ⟨data.1.mpr good, data.2.1.mpr hit, data.2.2.trans ?_⟩
  rw [LinearEquiv.trans_apply, ← Boundary.SynchronizedInput.goalClass]
  have eq := centerMultiplicity_inFrame p e path (s.goalClass target) z
  dsimp only at eq
  change _ = Sum.elim _ _ (E z) at eq
  rw [origin] at eq
  exact eq

end RuledState
end ClusterFactorization.Descent
