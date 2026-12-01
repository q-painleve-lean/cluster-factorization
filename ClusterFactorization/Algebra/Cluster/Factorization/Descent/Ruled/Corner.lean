/-
Copyright (c) 2026 The ClusterFactorization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ClusterFactorization contributors
-/

module

public import ClusterFactorization.Algebra.Cluster.Factorization.Descent.Ruled.State
public import ClusterFactorization.Geometry.Toric.Algebraic.Lattice.Hirzebruch.Corner

import ClusterFactorization.Algebra.Cluster.Factorization.Descent.Ruled.Fiber

/-! # Replaying a corner pivot in a synchronized ruled preparation -/

public section

namespace ClusterFactorization.Descent

/-- Replay a proper corner pivot and compute the three updated coefficients. -/
@[expose] def RuledPreparation.pivotAtCorner {input : StructuralInput} {k : ℕ} (state : RuledPreparation input k)
    (side : HirzebruchSection k) (marking : input.HasIdentityMarking)
    (i : Fin state.source.edges.length)
    (proper : IsProperCenter _ state.source (.inl i))
    (hit : OnBaseRay _ state.source (state.frame.rays side.ray) (.inl i)) : let y := state.coefficients marking
    let m := centerMultiplicity _ state.source (state.synchronized.goalClass marking state.target) (.inl i)
    { next : RuledPreparation input side.nextIndex //
      (next.coefficients marking).sectionCoeff = y.sectionCoeff ∧
        (next.coefficients marking).fiberCoeff =
          y.fiberCoeff + (if k < side.nextIndex then y.sectionCoeff else 0) - m ∧
        (next.coefficients marking).totalMultiplicity = y.totalMultiplicity + y.sectionCoeff - 2 * m } := by
  let sync := state.synchronized
  let p := sync.source.action.val.target.shape
  let H := sync.goalClass marking state.target
  let first := state.source.cornerFirst i ((isProperCenter_inl p state.source i).mp proper)
  let neighbor := side.neighborAt state.frame first ((onBaseRay_inl p state.source (state.frame.rays side.ray) i).mp hit)
  let r := side.rebaseCorner neighbor.val state.frame first neighbor.property
  let next := normalizeRuled sync r state.target
  let y := state.coefficients marking
  have degrees := ruledCorner_degrees p side neighbor.val state.frame state.source H first neighbor.property
  have total := ruledCorner_totalMultiplicity p side neighbor.val state.frame state.source H first neighbor.property
  have actual := normalizeRuled_coefficients sync r marking state.target
  have selected : y.cornerMultiplicity i = centerMultiplicity p state.source H (.inl i) := by
    dsimp only [y]
    rw [RuledPreparation.coefficients_def]
    exact congrFun (hirzebruchPathCoefficients_centers p state.frame state.source H) (.inl i)
  have sectionCoeff : (next.coefficients marking).sectionCoeff = y.sectionCoeff := by
    simpa only [y, RuledPreparation.coefficients_def] using (congrArg Prod.fst actual).trans degrees.1
  refine ⟨next, sectionCoeff, ?_, ?_⟩
  · have eq : (next.coefficients marking).fiberCoeff =
        y.fiberCoeff + (if k < side.nextIndex then y.sectionCoeff else 0) - y.cornerMultiplicity i := by
      simpa only [y, RuledPreparation.coefficients_def] using (congrArg (fun v => v.2.1) actual).trans degrees.2
    exact eq.trans (congrArg (_ - ·) selected)
  · have eq : (next.coefficients marking).totalMultiplicity =
        y.totalMultiplicity + y.sectionCoeff - 2 * y.cornerMultiplicity i := by
      simpa only [y, RuledPreparation.coefficients_def] using (congrArg (fun v => v.2.2) actual).trans total
    exact eq.trans (congrArg (fun m => y.totalMultiplicity + y.sectionCoeff - 2 * m) selected)

section

variable (p : PresentationShape) {k : ℕ} {base : Fan} (side : HirzebruchSection k) (neighbor : SectionNeighbor)
    (marking : Fan.FrameChange (hirzebruchFan k) base) (source : Fan.StarPath base p.fan) (H : p.LatticeCoordinates)
    {i : Fin source.edges.length} (first : source.CornerFirst i)
    (edge : first.edge = marking.rays (side.cornerEdge neighbor))

/-- A tracked center on the replaced fiber can switch to the inverse corner without losing multiplicity. -/
theorem ruledCorner_inverseMultiplicity_ge
    (nonnegative : ∀ c, 0 ≤ centerMultiplicity p source H c)
    (boundary : ∀ u, let b := (p.fan.gram p.labels.size).toBilin' H (p.boundaryClass u)
      0 ≤ b ∧ b ≤ 1)
    (c : Fin source.edges.length ⊕ Fin p.labels.size)
    (different : c ≠ .inl i)
    (onFiber : OnBaseRay p source (marking.rays (side.cornerFiberRay neighbor)) c) :
    let new := side.rebaseCorner neighbor marking first edge
    let inverse := side.rebaseCorner_inverseIndex neighbor marking first edge
    centerMultiplicity p source H c ≤
      (p.fan.gram p.labels.size).toBilin' H
        (new.view.frame.coordinates p.labels.size (new.view.path.cornerExceptional p.labels.size inverse)) := by
  let u := side.cornerFiberRay neighbor
  have selected : OnBaseRay p source (marking.rays u) (.inl i) := by
    rw [onBaseRay_inl, side.rebaseCorner_selectedFiberIncidence neighbor marking first edge]
    exact Int.one_ne_zero
  have pair := Descent.ruledFiber_pair_multiplicity_le p marking source H nonnegative boundary u (side.cornerFiberRay_isFiber neighbor)
    different onFiber selected
  have old := congrFun (hirzebruchPathCoefficients_centers p marking source H) (.inl i)
  simp only [Sum.elim_inl] at old
  dsimp only
  rw [ruledCorner_inverseMultiplicity p side neighbor marking source H first edge, old]
  omega

end

end ClusterFactorization.Descent
