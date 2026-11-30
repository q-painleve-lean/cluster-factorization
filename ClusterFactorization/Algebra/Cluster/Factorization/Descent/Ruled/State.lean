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
