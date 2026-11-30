/-
Copyright (c) 2026 The ClusterFactorization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ClusterFactorization contributors
-/

module

public import ClusterFactorization.Geometry.Toric.Algebraic.Lattice.Hirzebruch.Frame
public import ClusterFactorization.Algebra.Cluster.Factorization.Descent.Proximity

/-! # Numerical invariants for a ruled source and a plane target -/

public section

namespace ClusterFactorization.Descent

/-- The two families of ruled coefficients give the intrinsic center multiplicities. -/
theorem hirzebruchPathCoefficients_centers (p : PresentationShape) {k : ℕ} {base : Fan}
    (frame : Fan.FrameChange (hirzebruchFan k) base) (path : Fan.StarPath base p.fan)
    (x : p.LatticeCoordinates) :
    let y := hirzebruchPathCoefficients p k frame path x
    Sum.elim y.cornerMultiplicity y.labelMultiplicity = centerMultiplicity p path x := by
  funext c
  cases c with
  | inl i =>
    simpa only [Sum.elim_inl, centerMultiplicity_corner] using
      hirzebruchPathCoefficients_corner p k frame path x i
  | inr i =>
    simpa only [Sum.elim_inr, centerMultiplicity_label] using
      hirzebruchPathCoefficients_label p k frame path x i

/-- If no center exceeds half the section coefficient, only the two ruled exits are possible. -/
theorem hirzebruchPathCoefficients_no_high (p : PresentationShape) {k : ℕ} {base : Fan}
    (frame : Fan.FrameChange (hirzebruchFan k) base) (path : Fan.StarPath base p.fan)
    (x : p.LatticeCoordinates) (square : (p.fan.gram p.labels.size).toBilin' x x = 1)
    (canonical : (p.fan.gram p.labels.size).toBilin' p.canonicalClass x = -3)
    (toric : ∀ u, 0 ≤ (p.fan.gram p.labels.size).toBilin' x (p.fan.toricBoundary p.labels.size u))
    (nonnegative : ∀ c, 0 ≤ centerMultiplicity p path x c)
    (small : ∀ c, 2 * centerMultiplicity p path x c ≤ (hirzebruchPathCoefficients p k frame path x).sectionCoeff) :
    let y := hirzebruchPathCoefficients p k frame path x
    (k = 0 ∧ y.fiberCoeff < y.sectionCoeff) ∨ (k = 1 ∧ 2 * y.fiberCoeff < 3 * y.sectionCoeff) := by
  let y := hirzebruchPathCoefficients p k frame path x
  let m := Sum.elim y.cornerMultiplicity y.labelMultiplicity
  have bounds := hirzebruchPathCoefficients_bounds p k frame path x square toric
  have ⟨sq, can⟩ := hirzebruchPathCoefficients_identities p k frame path x square canonical
  have hm (c) : m c = centerMultiplicity p path x c :=
    congrFun (hirzebruchPathCoefficients_centers p frame path x) c
  have nonneg (c) : 0 ≤ m c := by rw [hm]; exact nonnegative c
  have low (c) : 2 * m c ≤ y.sectionCoeff := by rw [hm]; exact small c
  have exit := hirzebruch_no_high m y.fiberCoeff y.sectionCoeff (k : ℤ)
    bounds.1 (Int.natCast_nonneg _) bounds.2 nonneg low sq can
  rcases exit with ⟨hk, hlt⟩ | ⟨hk, hlt⟩
  · exact Or.inl ⟨by omega, hlt⟩
  · exact Or.inr ⟨by omega, hlt⟩

end ClusterFactorization.Descent

namespace ClusterFactorization.Boundary.SynchronizedInput

open Descent

variable (s : SynchronizedInput) {k : ℕ} {base : Fan}
  (frame : Fan.FrameChange (hirzebruchFan k) base)
  (source : Fan.StarPath base s.sourceSide.target.shape.fan)
  (target : Fan.StarPath planeFan s.targetSide.target.shape.fan)

/-- Coordinates of the target line pulled back to a ruled source refinement. -/
@[expose] def ruledCoefficients : HirzebruchCoordinates source.edges.length s.sourceSide.target.shape.labels.size :=
  hirzebruchPathCoefficients s.sourceSide.target.shape k frame source (s.goalClass target)

theorem ruledCoefficients_center (c : Fin source.edges.length ⊕ Fin s.sourceSide.target.shape.labels.size) :
    let y := s.ruledCoefficients frame source target
    Sum.elim y.cornerMultiplicity y.labelMultiplicity c =
        centerMultiplicity s.sourceSide.target.shape source (s.goalClass target) c :=
  congrFun (hirzebruchPathCoefficients_centers _ frame source (s.goalClass target)) c

/-- The ruled coefficients are measured by intersection with the marked base rays. -/
theorem ruledCoefficients_pairings :
    let p := s.sourceSide.target.shape
    let y := s.ruledCoefficients frame source target
    let L := (p.fan.gram p.labels.size).toBilin' (s.goalClass target)
    L (source.pullback p.labels.size (base.toricBoundary p.labels.size (frame.rays (hirzebruchFiberRay k)))) =
      y.sectionCoeff ∧
    L (source.pullback p.labels.size (base.toricBoundary p.labels.size (frame.rays (hirzebruchSectionRay k)))) =
      y.fiberCoeff - k * y.sectionCoeff :=
  hirzebruchPathCoefficients_pairings _ k frame source (s.goalClass target)

/-- The computed fiber degree is positive and the negative section has nonnegative intersection. -/
theorem ruledCoefficients_bounds :
    let y := s.ruledCoefficients frame source target
    0 < y.sectionCoeff ∧ k * y.sectionCoeff ≤ y.fiberCoeff :=
  hirzebruchPathCoefficients_bounds _ k frame source _
    (s.goalClass_square target) (s.goalClass_toric_nonnegative target)

/-- If no center exceeds half the fiber degree, only the two numerical exits are possible. -/
theorem ruled_no_high
    (small : ∀ c, 2 * centerMultiplicity s.sourceSide.target.shape source (s.goalClass target) c ≤
      (s.ruledCoefficients frame source target).sectionCoeff) :
    let y := s.ruledCoefficients frame source target
    (k = 0 ∧ y.fiberCoeff < y.sectionCoeff) ∨ (k = 1 ∧ 2 * y.fiberCoeff < 3 * y.sectionCoeff) :=
  hirzebruchPathCoefficients_no_high _ frame source _
    (s.goalClass_square target) (s.goalClass_canonical target) (s.goalClass_toric_nonnegative target)
    (s.centerMultiplicity_nonnegative target source) small

/-- Select the first proper center above half the fiber degree, when one exists. -/
def findRuledCenter :
    Option { c // IsProperCenter s.sourceSide.target.shape source c ∧
      (s.ruledCoefficients frame source target).sectionCoeff <
        2 * centerMultiplicity s.sourceSide.target.shape source (s.goalClass target) c } :=
  s.findProperHighCenter target source 2 (s.ruledCoefficients frame source target).sectionCoeff

/-- When the search returns none, the ruled coordinates are in one of the two exit cases. -/
theorem findRuledCenter_none (h : s.findRuledCenter frame source target = none) :
    let y := s.ruledCoefficients frame source target
    (k = 0 ∧ y.fiberCoeff < y.sectionCoeff) ∨ (k = 1 ∧ 2 * y.fiberCoeff < 3 * y.sectionCoeff) := by
  unfold findRuledCenter at h
  exact s.ruled_no_high frame source target
    ((s.findProperHighCenter_none_iff target source 2 _ (by decide)).mp h)

/-- Select a largest incident center when its multiplicity exceeds half the fiber degree. -/
def findRuledCenterOnRay (u : Fin 4) :
    Option { c // (IsProperCenter s.sourceSide.target.shape source c ∧
      (s.ruledCoefficients frame source target).sectionCoeff <
        2 * centerMultiplicity s.sourceSide.target.shape source (s.goalClass target) c) ∧
      OnBaseRay s.sourceSide.target.shape source (frame.rays u) c } :=
  (s.findMaxCenterOnRay target source (frame.rays u)).bind fun c =>
    if high : (s.ruledCoefficients frame source target).sectionCoeff <
        2 * centerMultiplicity s.sourceSide.target.shape source (s.goalClass target) c.val then
      some ⟨c.val, ⟨c.property.1, high⟩, c.property.2.1⟩
    else none

theorem findRuledCenterOnRay_none_iff (u : Fin 4) :
    s.findRuledCenterOnRay frame source target u = none ↔ ∀ c,
      IsProperCenter s.sourceSide.target.shape source c →
      OnBaseRay s.sourceSide.target.shape source (frame.rays u) c →
      2 * centerMultiplicity s.sourceSide.target.shape source (s.goalClass target) c ≤
        (s.ruledCoefficients frame source target).sectionCoeff := by
  unfold findRuledCenterOnRay
  cases found : s.findMaxCenterOnRay target source (frame.rays u) with
  | none =>
    have absent := (s.findMaxCenterOnRay_none_iff target source (frame.rays u)).mp found
    exact ⟨fun _ c _ on => (absent c on).elim, fun _ => rfl⟩
  | some c =>
    simp only [Option.bind_some]
    split
    · rename_i high
      simp only [reduceCtorEq, false_iff]
      exact fun low => (not_lt_of_ge (low c.val c.property.1 c.property.2.1)) high
    · rename_i low
      simp only [true_iff]
      intro d _ on
      exact (mul_le_mul_of_nonneg_left (c.property.2.2 d on) (by decide)).trans (le_of_not_gt low)

end ClusterFactorization.Boundary.SynchronizedInput

namespace ClusterFactorization.Boundary.AlignedSynchronization

open Descent

/-- The two low-multiplicity exits for an admissible ruled-to-plane state at arbitrary rank. -/
theorem ruled_no_high {input : StructuralInput} (s : AlignedSynchronization input)
    (marking : input.HasIdentityMarking) (valid : input.Admissible)
    {k : ℕ} {base : Fan} (frame : Fan.FrameChange (hirzebruchFan k) base)
    (source : Fan.StarPath base s.source.action.val.target.shape.fan)
    (target : Fan.StarPath planeFan s.target.action.val.target.shape.fan)
    (small : ∀ c, let p := s.source.action.val.target.shape
      let x := s.goalClass marking target
      2 * centerMultiplicity p source x c ≤ (hirzebruchPathCoefficients p k frame source x).sectionCoeff) :
    let y := hirzebruchPathCoefficients s.source.action.val.target.shape k frame source (s.goalClass marking target)
    (k = 0 ∧ y.fiberCoeff < y.sectionCoeff) ∨ (k = 1 ∧ 2 * y.fiberCoeff < 3 * y.sectionCoeff) :=
  hirzebruchPathCoefficients_no_high _ frame source _
    (planeLinePullback_square _ (s.pullback_pairing marking) target)
    (planeLinePullback_canonical _ (s.pullback_pairing marking) (s.pullback_canonical marking) target)
    (s.goalClass_toric_nonneg marking valid target) (s.centerMultiplicity_nonnegative marking valid target source) small

end ClusterFactorization.Boundary.AlignedSynchronization
