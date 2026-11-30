/-
Copyright (c) 2026 The ClusterFactorization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ClusterFactorization contributors
-/

module

public import ClusterFactorization.Algebra.Cluster.Factorization.Descent.Ruled.Exit
public import ClusterFactorization.Algebra.Cluster.Factorization.Descent.Ruled.SectionBlock

/-! # Exits from the square with tracked high fiber centers -/

public section

namespace ClusterFactorization.Descent

namespace RuledState

open Boundary.SynchronizedInput

private def fiberToSection (u : Fin 4) : Fan.FrameChange (hirzebruchFan 0) (hirzebruchFan 0) :=
  if u = 1 then hirzebruchRulingSwap else hirzebruchRulingSwap.symm

private theorem fiberToSection_ray (u : Fin 4) (fiber : u = 1 ∨ u = 3) :
    (fiberToSection u).rays (hirzebruchSectionRay 0) = u := by
  rcases fiber with rfl | rfl
  · simp only [fiberToSection, ite_true, hirzebruchRulingSwap_rays]
    rfl
  · have h : (3 : Fin 4) ≠ 1 := by decide
    simp only [fiberToSection, ite_eq_right h, Fan.FrameChange.symm_rays]
    apply hirzebruchRulingSwap.rays.injective
    rw [Equiv.apply_symm_apply]
    exact (hirzebruchRulingSwap_rays (show Fin (hirzebruchFan 0).rays.size from (3 : Fin 4))).symm

private theorem fiberToSection_degrees (s : RuledState 0) (u : Fin 4) :
    let swapped := { s with marking := (fiberToSection u).trans s.marking }
    swapped.coefficients.sectionCoeff = s.coefficients.fiberCoeff ∧
      swapped.coefficients.fiberCoeff = s.coefficients.sectionCoeff := by
  let w := s.synchronized
  by_cases first : u = 1
  · simpa only [coefficients, fiberToSection, ite_eq_left first] using w.ruledCoefficients_swap s.target s.marking s.source
  · let e := hirzebruchRulingSwap
    let marking := e.symm.trans s.marking
    have eq : e.trans marking = s.marking := by
      apply Fan.FrameChange.ext_rays
      ext j
      simp only [marking, Fan.FrameChange.trans_rays, Fan.FrameChange.symm_rays, Equiv.symm_apply_apply]
    have swap := w.ruledCoefficients_swap s.target marking s.source
    change _ = _ ∧ _ = _ at swap
    have forward : (w.ruledCoefficients (e.trans marking) s.source s.target).sectionCoeff =
        (w.ruledCoefficients marking s.source s.target).fiberCoeff ∧
        (w.ruledCoefficients (e.trans marking) s.source s.target).fiberCoeff =
        (w.ruledCoefficients marking s.source s.target).sectionCoeff := swap
    rw [eq] at forward
    simpa only [coefficients, fiberToSection, ite_eq_right first] using And.intro forward.2.symm forward.1.symm

/-- An exit with a plane source, a fixed plane target, and the two words
connecting the actual presentations to the initial ends of the block. -/
structure TrackedPlaneExit where
  synchronized : Boundary.SynchronizedInput
  source : PlaneRefinement synchronized.sourceSide.target.shape.fan
  target : Fan.StarPath planeFan synchronized.targetSide.target.shape.fan
  sourceWord : List Move
  targetWord : List Move

/-- Read the degree of the new line in the actual lattice. -/
@[expose] def TrackedPlaneExit.degree (x : TrackedPlaneExit) : ℤ :=
  let p := x.synchronized.sourceSide.target.shape
  (p.fan.gram p.labels.size).toBilin' (x.synchronized.goalClass x.target) (x.source.line p.labels.size)

/-- With exactly one tracked high fiber, pivot on that section after swapping
rulings and return to a plane of strictly smaller descent measure. -/
def singleTrackedFiberExit {k : ℕ} (s : RuledState k)
    (sections : ∀ u : Fin 4, u = 0 ∨ u = 2 →
      s.synchronized.findRuledCenterOnRay s.marking s.source s.target u = none)
    {u : Fin 4} {c : Fin s.source.edges.length ⊕ Fin s.synchronized.sourceSide.target.shape.labels.size}
    (singleton : s.synchronized.ruledHighFiberCenters s.marking s.source s.target = [(u, c)]) :
    { exit : TrackedPlaneExit // 0 < exit.degree ∧ 2 * exit.degree < 3 * s.coefficients.sectionCoeff ∧
      s.synchronized.Advances exit.sourceWord exit.targetWord exit.synchronized } := by
  let w := s.synchronized
  have tracked : (u, c) ∈ w.ruledHighFiberCenters s.marking s.source s.target := by
    rw [singleton]
    exact List.mem_cons_self
  have fiber := ((w.mem_ruledHighFiberCenters s.marking s.source s.target u c).mp tracked).1
  let block := s.reduceToSquare
  let square := block.next
  let found := s.trackedFiberAtSquare sections tracked
  let swapped := { square with marking := (fiberToSection u).trans square.marking }
  have hit : OnBaseRay swapped.synchronized.sourceSide.target.shape swapped.source
      (swapped.marking.rays (HirzebruchSection.negative 0).ray) found.val := by
    have ray : swapped.marking.rays (HirzebruchSection.negative 0).ray = square.marking.rays u := by
      change ((fiberToSection u).trans square.marking).rays (hirzebruchSectionRay 0) = square.marking.rays u
      rw [Fan.FrameChange.trans_rays, fiberToSection_ray u fiber]
    rw [ray]
    exact found.property.2.1
  let pivot := swapped.pivotAt (.negative 0) found.val found.property.1 hit
  let next := pivot.next
  let out : TrackedPlaneExit :=
    ⟨next.synchronized, ruledOneToPlane next.marking next.source, next.target,
      block.sourceWord ++ pivot.sourceWord, block.targetWord ++ pivot.targetWord⟩
  have nd : out.degree = next.coefficients.fiberCoeff :=
    next.synchronized.ruledOneToPlane_degree next.marking next.source next.target
  have pos := (next.synchronized.ruledCoefficients_bounds next.marking next.source next.target)
  dsimp only at pos
  change 0 < next.coefficients.sectionCoeff ∧ _ ≤ next.coefficients.fiberCoeff at pos
  simp only [HirzebruchSection.nextIndex] at pos
  have step := (swapped.pivotAt_degrees (.negative 0) found.val found.property.1 hit).2
  let mu := centerMultiplicity square.synchronized.sourceSide.target.shape square.source
    (square.synchronized.goalClass square.target) found.val
  change next.coefficients.fiberCoeff =
    swapped.coefficients.fiberCoeff + swapped.coefficients.sectionCoeff - mu at step
  have swap := square.fiberToSection_degrees u
  change swapped.coefficients.sectionCoeff = square.coefficients.fiberCoeff ∧
    swapped.coefficients.fiberCoeff = square.coefficients.sectionCoeff at swap
  have retained : square.coefficients.sectionCoeff = s.coefficients.sectionCoeff := s.reduceToSquare_degrees.1
  have step' : next.coefficients.fiberCoeff =
      s.coefficients.sectionCoeff + square.coefficients.fiberCoeff - mu :=
    step.trans (congrArg (fun total => total - mu)
      (congrArg₂ (· + ·) (swap.2.trans retained) swap.1))
  let weight := centerMultiplicity w.sourceSide.target.shape s.source (w.goalClass s.target)
  have nonempty : (w.ruledHighCenters s.marking s.source s.target).Nonempty :=
    ⟨c, ((w.mem_ruledHighFiberCenters s.marking s.source s.target u c).mp tracked).2.2.2⟩
  have bound := s.reduceToSquare_highFiberExitBound sections nonempty
  have card := w.ruledHighFiberCenters_length s.marking s.source s.target sections
  rw [singleton] at card
  have card' : (w.ruledHighCenters s.marking s.source s.target).card = 1 := card.symm
  have sum := w.ruledHighFiberCenters_sum s.marking s.source s.target sections weight
  rw [singleton] at sum
  have sum' : (∑ d ∈ w.ruledHighCenters s.marking s.source s.target, weight d) = weight c := by
    simpa only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Function.comp_apply, add_zero] using sum.symm
  change 2 * (square.coefficients.fiberCoeff -
      ∑ d ∈ w.ruledHighCenters s.marking s.source s.target, weight d) <
    (2 - ((w.ruledHighCenters s.marking s.source s.target).card : ℤ)) * square.coefficients.sectionCoeff at bound
  rw [card', sum', retained] at bound
  have carried : weight c ≤ mu := found.property.2.2
  refine ⟨out, ?_, ?_, ?_⟩
  · have le : next.coefficients.sectionCoeff ≤ next.coefficients.fiberCoeff := by
      have h : (1 : ℤ) * next.coefficients.sectionCoeff ≤ next.coefficients.fiberCoeff := pos.2
      simpa only [one_mul] using h
    exact nd.symm ▸ pos.1.trans_le le
  · have lt : 2 * (s.coefficients.sectionCoeff + square.coefficients.fiberCoeff - mu) <
        3 * s.coefficients.sectionCoeff := by omega
    exact (congrArg (2 * ·) (nd.trans step')).symm ▸ lt
  · exact s.reduceToSquare_advances.append (swapped.pivotAt_advances (.negative 0) found.val found.property.1 hit)

private def oppositeCenterAfterCorner {s : Boundary.SynchronizedInput} {base : Fan}
    (marking : Fan.FrameChange (hirzebruchFan 0) base)
    {source : Fan.StarPath base s.sourceSide.target.shape.fan}
    {i : Fin source.edges.length} (first : source.CornerFirst i) (neighbor : SectionNeighbor)
    (edge : first.edge = marking.rays ((HirzebruchSection.negative 0).cornerEdge neighbor))
    (c : Fin source.edges.length ⊕ Fin s.sourceSide.target.shape.labels.size) :
    let next := (HirzebruchSection.negative 0).rebaseCorner neighbor marking first edge
    Fin next.view.path.edges.length ⊕ Fin s.sourceSide.target.shape.labels.size :=
  let side := HirzebruchSection.negative 0
  c.map
    (fun i => finCongr (side.rebaseCorner_length neighbor marking first edge).symm
      (finCongr first.length_eq (first.headIndex i)))
    id

private theorem oppositeCenterAfterCorner_data {s : Boundary.SynchronizedInput} {base : Fan}
    (marking : Fan.FrameChange (hirzebruchFan 0) base)
    {source : Fan.StarPath base s.sourceSide.target.shape.fan}
    (target : Fan.StarPath planeFan s.targetSide.target.shape.fan)
    {i : Fin source.edges.length} (first : source.CornerFirst i) (neighbor : SectionNeighbor)
    (edge : first.edge = marking.rays ((HirzebruchSection.negative 0).cornerEdge neighbor))
    (iProper : IsProperCenter s.sourceSide.target.shape source (.inl i))
    (iHit : OnBaseRay s.sourceSide.target.shape source (marking.rays (0 : Fin 4)) (.inl i))
    (c : Fin source.edges.length ⊕ Fin s.sourceSide.target.shape.labels.size)
    (proper : IsProperCenter s.sourceSide.target.shape source c)
    (hit : OnBaseRay s.sourceSide.target.shape source (marking.rays (2 : Fin 4)) c)
    (excess : (s.ruledCoefficients marking source target).sectionCoeff <
      centerMultiplicity s.sourceSide.target.shape source (s.goalClass target) (.inl i) +
        centerMultiplicity s.sourceSide.target.shape source (s.goalClass target) c) :
    let p := s.sourceSide.target.shape
    let next := (HirzebruchSection.negative 0).rebaseCorner neighbor marking first edge
    let c' := oppositeCenterAfterCorner marking first neighbor edge c
    let m j := (p.fan.gram p.labels.size).toBilin' (s.goalClass target) j
    let u := next.marking.rays (2 : Fin 4)
    Sum.elim (fun i => ∀ j, next.view.path.cornerIncidence j i = 0) (fun _ => True) c' ∧
      Sum.elim (fun i => next.view.path.rayIncidence u i ≠ 0)
        (fun j => p.labels[j] = next.view.frame.rays (next.view.path.rayPosition u)) c' ∧
      Sum.elim (fun j => m (next.view.frame.coordinates p.labels.size (next.view.path.cornerExceptional p.labels.size j)))
        (fun j => m (p.exceptional j)) c' = centerMultiplicity p source (s.goalClass target) c := by
  let p := s.sourceSide.target.shape
  let side := HirzebruchSection.negative 0
  let next := side.rebaseCorner neighbor marking first edge
  let v := side.cornerFiberRay neighbor
  have vFiber := side.cornerFiberRay_isFiber neighbor
  have twoOff : (2 : Fin 4) ≠ v := by
    rcases vFiber with eq | eq
    · rw [show v = (1 : Fin 4) from eq]; decide
    · rw [show v = (3 : Fin 4) from eq]; decide
  cases c with
  | inr j =>
    refine ⟨True.intro, ?_, ?_⟩
    · exact (show p.labels[j] = source.rayPosition (marking.rays (2 : Fin 4)) from hit).trans
        (side.rebaseCorner_rayPosition neighbor marking first edge 2 twoOff).symm
    · exact (centerMultiplicity_label p source (s.goalClass target) j).symm
  | inl j =>
    have distinct : j ≠ i := fun eq =>
      oppositeSections_distinct marking source (.inl i) (.inl j) iProper iHit hit
        (congrArg Sum.inl eq.symm)
    have iFiber : OnBaseRay p source (marking.rays v) (.inl i) := by
      change source.rayIncidence (marking.rays v) i ≠ 0
      have inc := side.rebaseCorner_selectedFiberIncidence neighbor marking first edge
      change source.rayIncidence (marking.rays v) i = 1 at inc
      rw [inc]
      exact one_ne_zero
    have off := oppositeSections_not_sameFiber marking source target (.inl i) (.inl j)
      iProper iHit hit excess v vFiber iFiber
    obtain ⟨u, uFiber, jFiber⟩ := properCorner_on_markedFiber marking source proper
    have other : u ≠ v := by
      intro eq
      subst u
      exact off jFiber
    obtain ⟨t, rfl⟩ := first.exists_remainingIndex distinct
    let nextIndex := finCongr (side.rebaseCorner_length neighbor marking first edge).symm
      (finCongr first.length_eq t.succ)
    have index : oppositeCenterAfterCorner marking first neighbor edge (.inl (first.remainingIndex t)) =
        .inl nextIndex := by
      unfold oppositeCenterAfterCorner
      simp only [Sum.map_inl, first.headIndex_remaining]
      rfl
    dsimp only
    rw [index]
    simp only [Sum.elim_inl]
    refine ⟨side.rebaseCorner_remainingFiberProper neighbor marking first edge u uFiber other t jFiber proper,
      ?_, ?_⟩
    · have inc := side.rebaseCorner_remainingRayIncidence neighbor marking first edge 2 twoOff t
      exact fun zero => hit (inc.symm.trans zero)
    · rw [centerMultiplicity_corner]
      exact congrArg ((p.fan.gram p.labels.size).toBilin' (s.goalClass target))
        (side.rebaseCorner_oldCorner neighbor marking first edge p.labels.size t)


private structure SquareOppositePivot (s : RuledState 0)
    (c : Fin s.source.edges.length ⊕ Fin s.synchronized.sourceSide.target.shape.labels.size)
    (proper : IsProperCenter s.synchronized.sourceSide.target.shape s.source c)
    (hit : OnBaseRay s.synchronized.sourceSide.target.shape s.source (s.marking.rays (HirzebruchSection.negative 0).ray) c)
    (d : Fin s.source.edges.length ⊕ Fin s.synchronized.sourceSide.target.shape.labels.size) where
  block : SectionBlock 1
  second : Fin block.next.source.edges.length ⊕ Fin block.next.synchronized.sourceSide.target.shape.labels.size
  block_eq : block = s.pivotAt (.negative 0) c proper hit
  secondProper : IsProperCenter block.next.synchronized.sourceSide.target.shape block.next.source second
  secondOnSection : OnBaseRay block.next.synchronized.sourceSide.target.shape block.next.source
    (block.next.marking.rays (HirzebruchSection.positive 0).ray) second
  secondWeight : centerMultiplicity block.next.synchronized.sourceSide.target.shape block.next.source
    (block.next.synchronized.goalClass block.next.target) second =
    centerMultiplicity s.synchronized.sourceSide.target.shape s.source (s.synchronized.goalClass s.target) d

private def pivotAtWithOppositeCenter (s : RuledState 0)
    (c d : Fin s.source.edges.length ⊕ Fin s.synchronized.sourceSide.target.shape.labels.size)
    (proper : IsProperCenter s.synchronized.sourceSide.target.shape s.source c)
    (hit : OnBaseRay s.synchronized.sourceSide.target.shape s.source (s.marking.rays (HirzebruchSection.negative 0).ray) c)
    (otherProper : IsProperCenter s.synchronized.sourceSide.target.shape s.source d)
    (otherHit : OnBaseRay s.synchronized.sourceSide.target.shape s.source (s.marking.rays (2 : Fin 4)) d)
    (excess : s.coefficients.sectionCoeff <
      centerMultiplicity s.synchronized.sourceSide.target.shape s.source (s.synchronized.goalClass s.target) c +
      centerMultiplicity s.synchronized.sourceSide.target.shape s.source (s.synchronized.goalClass s.target) d) :
    SquareOppositePivot s c proper hit d := by
  let w := s.synchronized
  let p := w.sourceSide.target.shape
  let side := HirzebruchSection.negative 0
  let h := w.goalClass s.target
  cases c with
  | inr i =>
    let pivot := RuledInteriorMutation.compute w.sourceSide.target.shape side s.marking s.source i hit.charge_eq
    let f := pivot.sheared.marking
    let path := (pivot.sourcePath s.source).val
    let next := ofPullback (w.mutateSource pivot.mutation.auxiliaryPullback) f path s.target
    let c' := pivot.retainedCenterIndex s.source d
    let d' := ofPullback_centerIndex (w.mutateSource pivot.mutation.auxiliaryPullback) f path s.target c'
    have distinct := oppositeSections_distinct s.marking s.source (.inr i) d proper hit otherHit
    have a := pivot.retainedCenterData s.source h 2 d otherProper otherHit distinct.symm
    have b := ofPullback_centerData (w.mutateSource pivot.mutation.auxiliaryPullback) f path s.target c' 2
    refine ⟨⟨next, [.mutate i.val], [], centerMultiplicity p s.source h (.inr i)⟩,
      d', (s.pivotAt_inr side i proper hit).symm, b.1.2 a.1, b.2.1.2 a.2.1, ?_⟩
    have eq : w.sourceMutationPullback pivot.mutation.auxiliaryPullback
        (planePathClass w.targetSide.target.shape s.target 1 (fun _ => 0) (fun _ => 0)) =
        pivot.goalClass (w.goalClass s.target) := by
      simp only [Boundary.SynchronizedInput.sourceMutationPullback_apply, Boundary.SynchronizedInput.goalClass,
        RuledInteriorMutation.goalClass]
    have wb := b.2.2
    dsimp only at wb a
    rw [eq] at wb
    exact wb.trans a.2.2
  | inl i =>
    let first := s.source.cornerFirst i proper
    let neighbor := side.neighborAt s.marking first hit
    let r := side.rebaseCorner neighbor.val s.marking first neighbor.property
    let c' := oppositeCenterAfterCorner s.marking first neighbor.val neighbor.property d
    let d' := normalizedCenterIndex w r s.target c'
    have a := oppositeCenterAfterCorner_data s.marking s.target first neighbor.val neighbor.property
      proper hit d otherProper otherHit excess
    have b := normalizedCenterData w r s.target 2 c' a.1 a.2.1
    exact ⟨SectionBlock.atCorner r s.target [] [] (centerMultiplicity p s.source h (.inl i)),
      d', (s.pivotAt_inl side i proper hit).symm, b.1, b.2.1, b.2.2.trans a.2.2⟩


private structure SquareTrackedPair (s : RuledState 0) where
  first : Fin s.source.edges.length ⊕ Fin s.synchronized.sourceSide.target.shape.labels.size
  second : Fin s.source.edges.length ⊕ Fin s.synchronized.sourceSide.target.shape.labels.size
  firstProper : IsProperCenter s.synchronized.sourceSide.target.shape s.source first
  secondProper : IsProperCenter s.synchronized.sourceSide.target.shape s.source second
  firstFiber : OnBaseRay s.synchronized.sourceSide.target.shape s.source (s.marking.rays (1 : Fin 4)) first
  secondFiber : OnBaseRay s.synchronized.sourceSide.target.shape s.source (s.marking.rays (3 : Fin 4)) second
  sum_gt : s.coefficients.fiberCoeff <
    centerMultiplicity s.synchronized.sourceSide.target.shape s.source (s.synchronized.goalClass s.target) first +
    centerMultiplicity s.synchronized.sourceSide.target.shape s.source (s.synchronized.goalClass s.target) second

private def twoTrackedFibersAtSquare {k : ℕ} (s : RuledState k)
    (sections : ∀ u : Fin 4, u = 0 ∨ u = 2 →
      s.synchronized.findRuledCenterOnRay s.marking s.source s.target u = none)
    {c d : Fin s.source.edges.length ⊕ Fin s.synchronized.sourceSide.target.shape.labels.size}
    (two : s.synchronized.ruledHighFiberCenters s.marking s.source s.target = [(1, c), (3, d)]) :
    SquareTrackedPair s.reduceToSquare.next := by
  let w := s.synchronized
  let square := s.reduceToSquare.next
  let final := square.synchronized
  have hc : ((1 : Fin 4), c) ∈ w.ruledHighFiberCenters s.marking s.source s.target := by
    rw [two]
    exact List.mem_cons_self
  have hd : ((3 : Fin 4), d) ∈ w.ruledHighFiberCenters s.marking s.source s.target := by
    rw [two]
    exact List.mem_cons_of_mem _ List.mem_cons_self
  let first := s.trackedFiberAtSquare sections hc
  let second := s.trackedFiberAtSquare sections hd
  refine ⟨first.val, second.val, first.property.1, second.property.1, first.property.2.1, second.property.2.1, ?_⟩
  let wt := centerMultiplicity w.sourceSide.target.shape s.source (w.goalClass s.target)
  let wt' := centerMultiplicity final.sourceSide.target.shape square.source (final.goalClass square.target)
  have nonempty : (w.ruledHighCenters s.marking s.source s.target).Nonempty :=
    ⟨c, ((w.mem_ruledHighFiberCenters s.marking s.source s.target 1 c).mp hc).2.2.2⟩
  have bound := s.reduceToSquare_highFiberExitBound sections nonempty
  have card := w.ruledHighFiberCenters_length s.marking s.source s.target sections
  rw [two] at card
  have card' : (w.ruledHighCenters s.marking s.source s.target).card = 2 := card.symm
  have sum := w.ruledHighFiberCenters_sum s.marking s.source s.target sections wt
  rw [two] at sum
  have sum' : (∑ x ∈ w.ruledHighCenters s.marking s.source s.target, wt x) = wt c + wt d := by
    simpa only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Function.comp_apply, add_zero] using sum.symm
  change 2 * (square.coefficients.fiberCoeff - ∑ x ∈ w.ruledHighCenters s.marking s.source s.target, wt x) <
    (2 - ((w.ruledHighCenters s.marking s.source s.target).card : ℤ)) * square.coefficients.sectionCoeff at bound
  rw [card', sum'] at bound
  have carried : wt c ≤ wt' first.val := first.property.2.2
  have carried' : wt d ≤ wt' second.val := second.property.2.2
  change square.coefficients.fiberCoeff < wt' first.val + wt' second.val
  omega


/-- With exactly two high fibers, make the two pivots on opposite sections
and swap rulings again to obtain a strictly smaller fiber degree. -/
def doubleTrackedFiberExit {k : ℕ} (s : RuledState k)
    (sections : ∀ u : Fin 4, u = 0 ∨ u = 2 →
      s.synchronized.findRuledCenterOnRay s.marking s.source s.target u = none)
    {c d : Fin s.source.edges.length ⊕ Fin s.synchronized.sourceSide.target.shape.labels.size}
    (two : s.synchronized.ruledHighFiberCenters s.marking s.source s.target = [(1, c), (3, d)]) :
    { out : SectionBlock 0 // 0 < out.next.coefficients.sectionCoeff ∧
      out.next.coefficients.sectionCoeff < s.coefficients.sectionCoeff ∧
      s.synchronized.Advances out.sourceWord out.targetWord out.next.synchronized } := by
  let reduced := s.reduceToSquare
  let square := reduced.next
  let pair := s.twoTrackedFibersAtSquare sections two
  let swapped := { square with marking := (fiberToSection 1).trans square.marking }
  let p := square.synchronized.sourceSide.target.shape
  let H := square.synchronized.goalClass square.target
  let mu := centerMultiplicity p square.source H
  have firstOn : OnBaseRay p square.source (swapped.marking.rays (HirzebruchSection.negative 0).ray) pair.first := by
    have h : swapped.marking.rays (HirzebruchSection.negative 0).ray = square.marking.rays (1 : Fin 4) := by
      change ((fiberToSection 1).trans square.marking).rays (hirzebruchSectionRay 0) = _
      rw [Fan.FrameChange.trans_rays, fiberToSection_ray 1 (.inl rfl)]
    rw [h]
    exact pair.firstFiber
  have secondOn : OnBaseRay p square.source (swapped.marking.rays (2 : Fin 4)) pair.second := by
    have h : swapped.marking.rays (2 : Fin 4) = square.marking.rays (3 : Fin 4) := by
      have composed : swapped.marking.rays (2 : Fin 4) =
          square.marking.rays ((fiberToSection 1).rays (2 : Fin 4)) :=
        Fan.FrameChange.trans_rays (fiberToSection 1) square.marking
          (show Fin (hirzebruchFan 0).rays.size from (2 : Fin 4))
      have rotated : (fiberToSection 1).rays (2 : Fin 4) = (3 : Fin 4) := by
        simp only [fiberToSection, ite_true]
        exact hirzebruchRulingSwap_rays (show Fin (hirzebruchFan 0).rays.size from (2 : Fin 4))
      exact composed.trans (congrArg square.marking.rays rotated)
    rw [h]
    exact pair.secondFiber
  have swap := square.fiberToSection_degrees 1
  change swapped.coefficients.sectionCoeff = square.coefficients.fiberCoeff ∧
    swapped.coefficients.fiberCoeff = square.coefficients.sectionCoeff at swap
  have excess : swapped.coefficients.sectionCoeff < mu pair.first + mu pair.second := by
    rw [swap.1]
    exact pair.sum_gt
  let first := pivotAtWithOppositeCenter swapped pair.first pair.second
    pair.firstProper firstOn pair.secondProper secondOn excess
  let b := first.block
  let second := b.next.pivotAt (.positive 0) first.second first.secondProper first.secondOnSection
  let final := { second.next with marking := (fiberToSection 1).trans second.next.marking }
  let out : SectionBlock 0 := ⟨final,
    reduced.sourceWord ++ b.sourceWord ++ second.sourceWord,
    reduced.targetWord ++ b.targetWord ++ second.targetWord,
    reduced.selectedMultiplicity + b.selectedMultiplicity + second.selectedMultiplicity⟩
  have degOne : b.next.coefficients.fiberCoeff =
      swapped.coefficients.fiberCoeff + swapped.coefficients.sectionCoeff - mu pair.first := by
    change first.block.next.coefficients.fiberCoeff = _
    rw [first.block_eq]
    exact (swapped.pivotAt_degrees (.negative 0) pair.first pair.firstProper firstOn).2
  have degTwo : second.next.coefficients.fiberCoeff = b.next.coefficients.fiberCoeff - mu pair.second := by
    have h := (b.next.pivotAt_degrees (.positive 0) first.second first.secondProper first.secondOnSection).2
    change second.next.coefficients.fiberCoeff = b.next.coefficients.fiberCoeff + 0 -
      centerMultiplicity b.next.synchronized.sourceSide.target.shape b.next.source
        (b.next.synchronized.goalClass b.next.target) first.second at h
    have eq : centerMultiplicity b.next.synchronized.sourceSide.target.shape b.next.source
        (b.next.synchronized.goalClass b.next.target) first.second = mu pair.second := first.secondWeight
    rw [add_zero, eq] at h
    exact h
  have exchanged : final.coefficients.sectionCoeff = second.next.coefficients.fiberCoeff :=
    (second.next.fiberToSection_degrees 1).1
  have kept : square.coefficients.sectionCoeff = s.coefficients.sectionCoeff := s.reduceToSquare_degrees.1
  have less : final.coefficients.sectionCoeff < s.coefficients.sectionCoeff := by
    rw [exchanged, degTwo, degOne, swap.2, kept]
    omega
  have pos : 0 < final.coefficients.sectionCoeff :=
    (final.synchronized.ruledCoefficients_bounds final.marking final.source final.target).1
  have advanceFirst : swapped.synchronized.Advances b.sourceWord b.targetWord b.next.synchronized := by
    change swapped.synchronized.Advances first.block.sourceWord first.block.targetWord first.block.next.synchronized
    rw [first.block_eq]
    exact swapped.pivotAt_advances (.negative 0) pair.first pair.firstProper firstOn
  have advanceSecond := b.next.pivotAt_advances (.positive 0) first.second first.secondProper first.secondOnSection
  exact ⟨out, pos, less, (s.reduceToSquare_advances.append advanceFirst).append advanceSecond⟩


/-- Exhaust the high-fiber cases when neither marked section has a high proper center. -/
def trackedFiberExit {k : ℕ} (s : RuledState k)
    (sections : ∀ u : Fin 4, u = 0 ∨ u = 2 →
      s.synchronized.findRuledCenterOnRay s.marking s.source s.target u = none)
    (nonempty : (s.synchronized.ruledHighCenters s.marking s.source s.target).Nonempty) :
    Sum { out : TrackedPlaneExit // 0 < out.degree ∧ 2 * out.degree < 3 * s.coefficients.sectionCoeff ∧
      s.synchronized.Advances out.sourceWord out.targetWord out.synchronized }
      { out : SectionBlock 0 // 0 < out.next.coefficients.sectionCoeff ∧
        out.next.coefficients.sectionCoeff < s.coefficients.sectionCoeff ∧
      s.synchronized.Advances out.sourceWord out.targetWord out.next.synchronized } := by
  let w := s.synchronized
  cases found : w.ruledHighFiberCenters s.marking s.source s.target with
  | nil =>
    have length := w.ruledHighFiberCenters_length s.marking s.source s.target sections
    rw [found] at length
    have zero : (w.ruledHighCenters s.marking s.source s.target).card = 0 := length.symm
    exact False.elim ((Nat.ne_of_gt (Finset.card_pos.mpr nonempty)) zero)
  | cons a rest =>
    cases rest with
    | nil =>
      obtain ⟨u, c⟩ := a
      exact .inl (s.singleTrackedFiberExit sections found)
    | cons b tail =>
      cases tail with
      | nil =>
        obtain ⟨u, c⟩ := a
        obtain ⟨v, d⟩ := b
        have marks := w.ruledHighFiberCenters_marks_of_two s.marking s.source s.target (u, c) (v, d) found
        obtain ⟨e₁, e₂⟩ := marks
        change u = (1 : Fin 4) at e₁
        change v = (3 : Fin 4) at e₂
        subst u v
        exact .inr (s.doubleTrackedFiberExit sections found)
      | cons c rest =>
        have length := w.ruledHighFiberCenters_length_le_two s.marking s.source s.target
        rw [found] at length
        exact False.elim (by simp only [List.length_cons] at length; omega)

end RuledState

end ClusterFactorization.Descent
