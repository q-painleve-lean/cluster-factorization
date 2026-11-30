/-
Copyright (c) 2026 The ClusterFactorization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ClusterFactorization contributors
-/

module

public import ClusterFactorization.Algebra.Cluster.Factorization.Descent.Plane.Preparation
public import ClusterFactorization.Algebra.Cluster.Factorization.Descent.Ruled.State
public import ClusterFactorization.Geometry.Toric.Algebraic.Lattice.Plane.Frame
public import ClusterFactorization.Geometry.Toric.Algebraic.Lattice.StarSubdivision.Frame

/-! # Ruling exchange and the return to a plane base -/

public section

namespace ClusterFactorization.Descent

private def exitAxis : Fin planeFan.rays.size := ⟨0, by decide⟩

/-- Change the base to a plane while keeping the terminal fan identified with the actual fan. -/
def ruledOneToPlane {base actual : Fan} (frame : Fan.FrameChange (hirzebruchFan 1) base)
    (path : Fan.StarPath base actual) : PlaneRefinement actual :=
  let edge := planeOppositeEdge exitAxis
  let moved := path.reindexTo (frame.symm.trans (planeCornerFrame edge))
  ⟨moved.fan, .cons edge moved.refinement, moved.frame.symm⟩

/-- The negative section becomes one additional corner in the plane path. -/
theorem ruledOneToPlane_length {base actual : Fan} (frame : Fan.FrameChange (hirzebruchFan 1) base)
    (path : Fan.StarPath base actual) :
    (ruledOneToPlane frame path).path.edges.length = path.edges.length + 1 :=
  congrArg Nat.succ (path.reindexTo (frame.symm.trans (planeCornerFrame (planeOppositeEdge exitAxis)))).length_eq

/-- The first plane corner is the total transform of the old negative section. -/
theorem ruledOneToPlane_first_corner {base actual : Fan}
    (frame : Fan.FrameChange (hirzebruchFan 1) base) (path : Fan.StarPath base actual) (r : ℕ) :
    let p := ruledOneToPlane frame path
    let first : Fin p.path.edges.length := finCongr (ruledOneToPlane_length frame path).symm 0
    p.frame.coordinates r (p.path.cornerExceptional r first) =
      path.pullback r (base.toricBoundary r (frame.rays (hirzebruchSectionRay 1))) := by
  let edge := planeOppositeEdge exitAxis
  let e := frame.symm.trans (planeCornerFrame edge)
  let moved := path.reindexTo e
  let B := base.toricBoundary r (frame.rays (hirzebruchSectionRay 1))
  have index : e.rays (frame.rays (hirzebruchSectionRay 1)) = planeFan.starSubdivideInserted edge := by
    simp [e, planeCornerFrame_section]
  have h := path.reindexTo_pullback e r B
  change moved.frame.coordinates r (path.pullback r B) =
    moved.refinement.pullback r (e.coordinates r (base.toricBoundary r (frame.rays (hirzebruchSectionRay 1)))) at h
  rw [e.coordinates_toricBoundary, index] at h
  have first : finCongr (ruledOneToPlane_length frame path).symm (0 : Fin (path.edges.length + 1)) =
      (0 : Fin (moved.refinement.edges.length + 1)) := by
    apply Fin.ext
    rfl
  dsimp only
  rw [first]
  change moved.frame.symm.coordinates r ((Fan.StarPath.cons edge moved.refinement).cornerExceptional r 0) = _
  rw [Fan.StarPath.cornerExceptional_cons_zero, ← h, ← moved.frame.coordinates_symm, LinearEquiv.symm_apply_apply]

/-- Old ruled corners retain their classes in the tail of the new plane path. -/
theorem ruledOneToPlane_old_corner {base actual : Fan}
    (frame : Fan.FrameChange (hirzebruchFan 1) base) (path : Fan.StarPath base actual) (r : ℕ)
    (i : Fin path.edges.length) :
    let p := ruledOneToPlane frame path
    let next := finCongr (ruledOneToPlane_length frame path).symm i.succ
    p.frame.coordinates r (p.path.cornerExceptional r next) = path.cornerExceptional r i := by
  let edge := planeOppositeEdge exitAxis
  let e := frame.symm.trans (planeCornerFrame edge)
  let moved := path.reindexTo e
  have index : finCongr (ruledOneToPlane_length frame path).symm i.succ =
      (finCongr moved.length_eq.symm i).succ := by
    apply Fin.ext
    rfl
  have h := path.reindexTo_corner e r i
  change moved.frame.coordinates r (path.cornerExceptional r i) =
    moved.refinement.cornerExceptional r (finCongr moved.length_eq.symm i) at h
  dsimp only
  rw [index]
  change moved.frame.symm.coordinates r ((Fan.StarPath.cons edge moved.refinement).cornerExceptional r _) = _
  rw [Fan.StarPath.cornerExceptional_cons_succ, ← h, ← moved.frame.coordinates_symm, LinearEquiv.symm_apply_apply]

/-- On the actual source fan, the new plane line is the pullback of the two
ruled generators. -/
theorem ruledOneToPlane_line {base actual : Fan} (frame : Fan.FrameChange (hirzebruchFan 1) base)
    (path : Fan.StarPath base actual) (r : ℕ) :
    (ruledOneToPlane frame path).line r = path.pullback r
      (base.toricBoundary r (frame.rays (hirzebruchFiberRay 1)) +
        base.toricBoundary r (frame.rays (hirzebruchSectionRay 1))) := by
  let edge := planeOppositeEdge exitAxis
  let e := frame.symm.trans (planeCornerFrame edge)
  let moved := path.reindexTo e
  let x := base.toricBoundary r (frame.rays (hirzebruchFiberRay 1)) +
    base.toricBoundary r (frame.rays (hirzebruchSectionRay 1))
  have hrays (i : Fin (hirzebruchFan 1).rays.size) : e.rays (frame.rays i) = (planeCornerFrame edge).rays i := by
    simp [e]
  have hx : e.coordinates r x = planeFan.starPullback edge r (planeClass r 1 (fun _ => 0)) := by
    rw [show x = _ from rfl, map_add, e.coordinates_toricBoundary, e.coordinates_toricBoundary, hrays, hrays]
    exact planeCornerFrame_line exitAxis r
  have h := path.reindexTo_pullback e r x
  change moved.frame.coordinates r (path.pullback r x) = moved.refinement.pullback r (e.coordinates r x) at h
  rw [hx] at h
  unfold PlaneRefinement.line ruledOneToPlane
  change moved.frame.symm.coordinates r ((Fan.StarPath.cons edge moved.refinement).pullback r _) = _
  rw [Fan.StarPath.pullback_cons, ← h, ← moved.frame.coordinates_symm, LinearEquiv.symm_apply_apply]

/-- Exchanging the ruling of the square fan swaps the two degree coefficients. -/
theorem hirzebruchPathCoefficients_swap (p : PresentationShape) {base : Fan}
    (frame : Fan.FrameChange (hirzebruchFan 0) base) (source : Fan.StarPath base p.fan)
    (x : p.LatticeCoordinates) :
    let old := hirzebruchPathCoefficients p 0 frame source x
    let new := hirzebruchPathCoefficients p 0 (hirzebruchRulingSwap.trans frame) source x
    new.sectionCoeff = old.fiberCoeff ∧ new.fiberCoeff = old.sectionCoeff := by
  let swapped := hirzebruchRulingSwap.trans frame
  have fiber : swapped.rays (hirzebruchFiberRay 0) = frame.rays (hirzebruchSectionRay 0) := by
    rw [Fan.FrameChange.trans_rays, hirzebruchRulingSwap_rays]
    congr 1
  have sectionRay : swapped.rays (hirzebruchSectionRay 0) =
      frame.rays (finRotate _ (hirzebruchSectionRay 0)) := by
    rw [Fan.FrameChange.trans_rays, hirzebruchRulingSwap_rays]
  have sectionClass :
      base.toricBoundary p.labels.size (swapped.rays (hirzebruchSectionRay 0)) =
      base.toricBoundary p.labels.size (frame.rays (hirzebruchFiberRay 0)) := by
    rw [sectionRay, ← frame.coordinates_toricBoundary, hirzebruchFiber_eq_next, frame.coordinates_toricBoundary]
  have ⟨oldF, oldB⟩ := hirzebruchPathCoefficients_pairings p 0 frame source x
  have ⟨newF, newB⟩ := hirzebruchPathCoefficients_pairings p 0 swapped source x
  rw [fiber] at newF
  rw [sectionClass] at newB
  simp only [Nat.cast_zero, zero_mul, sub_zero] at oldB newB
  exact ⟨newF.symm.trans oldB, newB.symm.trans oldF⟩

/-- Returning from the ruled index-one fan makes the fiber coefficient the plane degree. -/
theorem ruledOneToPlane_pairing (p : PresentationShape) {base : Fan}
    (frame : Fan.FrameChange (hirzebruchFan 1) base) (source : Fan.StarPath base p.fan)
    (x : p.LatticeCoordinates) :
    (p.fan.gram p.labels.size).toBilin' x ((ruledOneToPlane frame source).line p.labels.size) =
      (hirzebruchPathCoefficients p 1 frame source x).fiberCoeff := by
  have ⟨hf, hb⟩ := hirzebruchPathCoefficients_pairings p 1 frame source x
  rw [ruledOneToPlane_line, map_add, map_add, hf, hb]
  simp

/-- Execute the two ruled exits when all centers are below or at half of the section coefficient. -/
def RuledPreparation.descendOfSmallMultiplicities {input : StructuralInput} {k : ℕ}
    (s : RuledPreparation input k) (marking : input.HasIdentityMarking) (valid : input.Admissible)
    (small : ∀ c, 2 * centerMultiplicity _ s.source (s.synchronized.goalClass marking s.target) c ≤
      (s.coefficients marking).sectionCoeff) :
    { next : RuledPreparation input 0 // 3 * (next.coefficients marking).sectionCoeff <
        3 * (s.coefficients marking).sectionCoeff } ⊕
      { next : PlanePreparation input //
        2 * planeDegree _ next.source (next.synchronized.goalClass marking next.target) <
          3 * (s.coefficients marking).sectionCoeff } := by
  have exits : (k = 0 ∧ (s.coefficients marking).fiberCoeff < (s.coefficients marking).sectionCoeff) ∨
      (k = 1 ∧ 2 * (s.coefficients marking).fiberCoeff < 3 * (s.coefficients marking).sectionCoeff) :=
    s.synchronized.ruled_no_high marking valid s.frame s.source s.target small
  if zero : k = 0 then
    subst k
    let next : RuledPreparation input 0 := {s with frame := hirzebruchRulingSwap.trans s.frame}
    have exchanged : (next.coefficients marking).sectionCoeff = (s.coefficients marking).fiberCoeff :=
      (hirzebruchPathCoefficients_swap _ s.frame s.source (s.synchronized.goalClass marking s.target)).1
    have lower := (exits.resolve_right (by omega)).2
    exact .inl ⟨next, mul_lt_mul_of_pos_left (exchanged.trans_lt lower) (by decide : (0 : ℤ) < 3)⟩
  else
    have ⟨one, lower⟩ := exits.resolve_left (fun h => zero h.1)
    subst k
    let r := ruledOneToPlane s.frame s.source
    let next := normalizePlane s.synchronized r s.target
    have d : planeDegree _ next.source (next.synchronized.goalClass marking next.target) =
        (s.coefficients marking).fiberCoeff :=
      (normalizePlane_degree s.synchronized marking r s.target).trans
        (ruledOneToPlane_pairing _ s.frame s.source (s.synchronized.goalClass marking s.target))
    exact .inr ⟨next, d.symm ▸ lower⟩

end ClusterFactorization.Descent

namespace ClusterFactorization.Boundary.SynchronizedInput

open Descent

section Swap

variable (s : SynchronizedInput) (target : Fan.StarPath planeFan s.targetSide.target.shape.fan)

/-- Changing the ruling at index zero exchanges the two computed degrees
in the same synchronized state. -/
theorem ruledCoefficients_swap {base : Fan} (frame : Fan.FrameChange (hirzebruchFan 0) base)
    (source : Fan.StarPath base s.sourceSide.target.shape.fan) :
    let old := s.ruledCoefficients frame source target
    let new := s.ruledCoefficients (hirzebruchRulingSwap.trans frame) source target
    new.sectionCoeff = old.fiberCoeff ∧ new.fiberCoeff = old.sectionCoeff := by
  exact hirzebruchPathCoefficients_swap _ frame source (s.goalClass target)

/-- In the square-fan exit, the exchanged ruling strictly decreases the fiber degree. -/
def swapRuling {base : Fan} (frame : Fan.FrameChange (hirzebruchFan 0) base)
    (source : Fan.StarPath base s.sourceSide.target.shape.fan)
    (decreases : (s.ruledCoefficients frame source target).fiberCoeff <
      (s.ruledCoefficients frame source target).sectionCoeff) :
    { next : Fan.FrameChange (hirzebruchFan 0) base //
      (s.ruledCoefficients next source target).sectionCoeff < (s.ruledCoefficients frame source target).sectionCoeff } :=
  ⟨hirzebruchRulingSwap.trans frame,
    (s.ruledCoefficients_swap target frame source).1.symm ▸ decreases⟩

end Swap

/-- The new plane degree is the coefficient of the old fiber class. -/
theorem ruledOneToPlane_degree (s : SynchronizedInput) {base : Fan}
    (frame : Fan.FrameChange (hirzebruchFan 1) base)
    (source : Fan.StarPath base s.sourceSide.target.shape.fan)
    (target : Fan.StarPath planeFan s.targetSide.target.shape.fan) :
    let p := s.sourceSide.target.shape
    (p.fan.gram p.labels.size).toBilin' (s.goalClass target) ((ruledOneToPlane frame source).line p.labels.size) =
      (s.ruledCoefficients frame source target).fiberCoeff := by
  exact ruledOneToPlane_pairing _ frame source (s.goalClass target)

/-- Resolve the ruled index-one exit by changing the base to a plane with smaller degree measure. -/
def exitRuledOne (s : SynchronizedInput) {base : Fan}
    (frame : Fan.FrameChange (hirzebruchFan 1) base)
    (source : Fan.StarPath base s.sourceSide.target.shape.fan)
    (target : Fan.StarPath planeFan s.targetSide.target.shape.fan)
    (decreases : 2 * (s.ruledCoefficients frame source target).fiberCoeff <
      3 * (s.ruledCoefficients frame source target).sectionCoeff) :
    { next : PlaneRefinement s.sourceSide.target.shape.fan //
      let p := s.sourceSide.target.shape
      let d := (p.fan.gram p.labels.size).toBilin' (s.goalClass target) (next.line p.labels.size)
      0 < d ∧ 2 * d < 3 * (s.ruledCoefficients frame source target).sectionCoeff } := by
  refine ⟨ruledOneToPlane frame source, ?_⟩
  dsimp only
  rw [s.ruledOneToPlane_degree frame source target]
  have h := s.ruledCoefficients_bounds frame source target
  simp only [Nat.cast_one, one_mul] at h
  exact ⟨h.1.trans_le h.2, decreases⟩

end ClusterFactorization.Boundary.SynchronizedInput
