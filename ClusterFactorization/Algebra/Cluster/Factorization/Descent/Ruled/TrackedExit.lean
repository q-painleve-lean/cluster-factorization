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

private theorem fiberToSection_coefficients (p : PresentationShape) {base : Fan}
    (frame : Fan.FrameChange (hirzebruchFan 0) base) (source : Fan.StarPath base p.fan)
    (H : p.LatticeCoordinates) (u : Fin 4) :
    let old := hirzebruchPathCoefficients p 0 frame source H
    let swapped := hirzebruchPathCoefficients p 0 ((fiberToSection u).trans frame) source H
    swapped.sectionCoeff = old.fiberCoeff ∧
      swapped.fiberCoeff = old.sectionCoeff := by
  by_cases first : u = 1
  · simpa only [fiberToSection, ite_eq_left first] using hirzebruchPathCoefficients_swap p frame source H
  · let e := hirzebruchRulingSwap
    let marking := e.symm.trans frame
    have eq : e.trans marking = frame := by
      apply Fan.FrameChange.ext_rays
      ext j
      simp only [marking, Fan.FrameChange.trans_rays, Fan.FrameChange.symm_rays, Equiv.symm_apply_apply]
    have swap := hirzebruchPathCoefficients_swap p marking source H
    change _ = _ ∧ _ = _ at swap
    have forward : (hirzebruchPathCoefficients p 0 (e.trans marking) source H).sectionCoeff =
        (hirzebruchPathCoefficients p 0 marking source H).fiberCoeff ∧
        (hirzebruchPathCoefficients p 0 (e.trans marking) source H).fiberCoeff =
        (hirzebruchPathCoefficients p 0 marking source H).sectionCoeff := swap
    rw [eq] at forward
    simpa only [fiberToSection, ite_eq_right first] using And.intro forward.2.symm forward.1.symm

private def oppositeCenterAfterCorner (p : PresentationShape) {base : Fan}
    (marking : Fan.FrameChange (hirzebruchFan 0) base)
    {source : Fan.StarPath base p.fan}
    {i : Fin source.edges.length} (first : source.CornerFirst i) (neighbor : SectionNeighbor)
    (edge : first.edge = marking.rays ((HirzebruchSection.negative 0).cornerEdge neighbor))
    (c : Fin source.edges.length ⊕ Fin p.labels.size) :
    let next := (HirzebruchSection.negative 0).rebaseCorner neighbor marking first edge
    Fin next.view.path.edges.length ⊕ Fin p.labels.size :=
  let side := HirzebruchSection.negative 0
  c.map
    (fun i => finCongr (side.rebaseCorner_length neighbor marking first edge).symm
      (finCongr first.length_eq (first.headIndex i)))
    id

private theorem oppositeCenterAfterCorner_data (p : PresentationShape) {base : Fan}
    (marking : Fan.FrameChange (hirzebruchFan 0) base)
    {source : Fan.StarPath base p.fan}
    (H : p.LatticeCoordinates) (nonnegative : ∀ c, 0 ≤ centerMultiplicity p source H c)
    (boundary : ∀ u, let b := (p.fan.gram p.labels.size).toBilin' H (p.boundaryClass u)
      0 ≤ b ∧ b ≤ 1)
    {i : Fin source.edges.length} (first : source.CornerFirst i) (neighbor : SectionNeighbor)
    (edge : first.edge = marking.rays ((HirzebruchSection.negative 0).cornerEdge neighbor))
    (iProper : IsProperCenter p source (.inl i))
    (iHit : OnBaseRay p source (marking.rays (0 : Fin 4)) (.inl i))
    (c : Fin source.edges.length ⊕ Fin p.labels.size)
    (proper : IsProperCenter p source c)
    (hit : OnBaseRay p source (marking.rays (2 : Fin 4)) c)
    (excess : (hirzebruchPathCoefficients p 0 marking source H).sectionCoeff <
      centerMultiplicity p source H (.inl i) +
        centerMultiplicity p source H c) :
    let next := (HirzebruchSection.negative 0).rebaseCorner neighbor marking first edge
    let c' := oppositeCenterAfterCorner p marking first neighbor edge c
    let u := next.marking.rays (2 : Fin 4)
    Sum.elim (fun i => ∀ j, next.view.path.cornerIncidence j i = 0) (fun _ => True) c' ∧
      OnFramedBaseRay p next.view.frame next.view.path u c' ∧
      framedCenterMultiplicity p next.view.frame next.view.path H c' = centerMultiplicity p source H c := by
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
    have index : oppositeCenterAfterCorner p marking first neighbor edge (.inr j) = .inr j := rfl
    dsimp only
    rw [index]
    simp only [Sum.elim_inr, onFramedBaseRay_label_iff, framedCenterMultiplicity_label]
    refine ⟨True.intro, ?_, ?_⟩
    · exact ((onBaseRay_inr p source (marking.rays (2 : Fin 4)) j).mp hit).trans
        (side.rebaseCorner_rayPosition neighbor marking first edge 2 twoOff).symm
    · exact (centerMultiplicity_label p source H j).symm
  | inl j =>
    have distinct : j ≠ i := fun eq =>
      oppositeSections_distinct p marking source (.inl i) (.inl j) iProper iHit hit
        (congrArg Sum.inl eq.symm)
    have iFiber : OnBaseRay p source (marking.rays v) (.inl i) := by
      rw [onBaseRay_inl]
      have inc := side.rebaseCorner_selectedFiberIncidence neighbor marking first edge
      change source.rayIncidence (marking.rays v) i = 1 at inc
      rw [inc]
      exact one_ne_zero
    have off : ¬ OnBaseRay p source (marking.rays v) (.inl j) := by
      intro jFiber
      have bound := ruledFiber_pair_multiplicity_le p marking source H nonnegative boundary v vFiber
        (fun eq => distinct (Sum.inl.inj eq).symm) iFiber jFiber
      exact (not_lt_of_ge bound) excess
    obtain ⟨u, uFiber, jFiber⟩ := properCorner_on_markedFiber p marking source proper
    have other : u ≠ v := by
      intro eq
      subst u
      exact off jFiber
    obtain ⟨t, rfl⟩ := first.exists_remainingIndex distinct
    let nextIndex := finCongr (side.rebaseCorner_length neighbor marking first edge).symm
      (finCongr first.length_eq t.succ)
    have index : oppositeCenterAfterCorner p marking first neighbor edge (.inl (first.remainingIndex t)) =
        .inl nextIndex := by
      unfold oppositeCenterAfterCorner
      simp only [Sum.map_inl, first.headIndex_remaining]
      rfl
    dsimp only
    rw [index]
    simp only [Sum.elim_inl, onFramedBaseRay_corner_iff, framedCenterMultiplicity_corner]
    have incident := (onBaseRay_inl p source (marking.rays u) (first.remainingIndex t)).mp jFiber
    have separated := (isProperCenter_inl p source (first.remainingIndex t)).mp proper
    refine ⟨side.rebaseCorner_remainingFiberProper neighbor marking first edge u uFiber other t incident separated, ?_, ?_⟩
    · have inc := side.rebaseCorner_remainingRayIncidence neighbor marking first edge 2 twoOff t
      exact fun zero =>
        (onBaseRay_inl p source (marking.rays (2 : Fin 4)) (first.remainingIndex t)).mp hit (inc.symm.trans zero)
    · rw [centerMultiplicity_corner]
      exact congrArg ((p.fan.gram p.labels.size).toBilin' H)
        (side.rebaseCorner_oldCorner neighbor marking first edge p.labels.size t)


namespace RuledPreparation

variable {input : StructuralInput}

/-- The bound for the computed square expressed using the actual list of tracked fibers. -/
private theorem trackedSquareExitBound {k : ℕ} (s : RuledPreparation input k)
    (marked : input.HasIdentityMarking) (valid : input.Admissible)
    (sections : ∀ u : Fin 4, u = 0 ∨ u = 2 → s.findHighCenterOnRay marked valid u = none)
    {u : Fin 4} {c : Fin s.source.edges.length ⊕ Fin s.synchronized.source.action.val.target.shape.labels.size}
    (tracked : (u, c) ∈ s.highFiberCenters marked valid) :
    let w := s.synchronized
    let m := centerMultiplicity _ s.source (w.goalClass marked s.target)
    let square := (s.reduceToSquare marked valid).val
    let found := s.highFiberCenters marked valid
    2 * ((square.coefficients marked).fiberCoeff - (found.map (m ∘ Prod.snd)).sum) <
      (2 - (found.length : ℤ)) * (square.coefficients marked).sectionCoeff := by
  let w := s.synchronized
  let p := w.source.action.val.target.shape
  let H := w.goalClass marked s.target
  let m := centerMultiplicity p s.source H
  let nonnegative := w.centerMultiplicity_nonnegative marked valid s.target s.source
  let boundary := w.goalClass_boundary_bounds marked s.target
  have data := (mem_ruledHighFiberCenters p s.frame s.source H nonnegative boundary u c).mp tracked
  have nonempty : (ruledHighCenters p s.frame s.source H).Nonempty := ⟨c, data.2.2.2⟩
  have length : (s.highFiberCenters marked valid).length = (ruledHighCenters p s.frame s.source H).card :=
    ruledHighFiberCenters_length p s.frame s.source H nonnegative boundary sections
  have sum : ((s.highFiberCenters marked valid).map (m ∘ Prod.snd)).sum =
      ∑ c ∈ ruledHighCenters p s.frame s.source H, m c :=
    ruledHighFiberCenters_sum p s.frame s.source H nonnegative boundary sections m
  dsimp only
  rw [length, sum]
  exact s.reduceToSquare_highFiberExitBound marked valid sections nonempty

/-- Turn the tracked fiber into the negative section of a square without changing the displayed surface lattice. -/
private theorem fiberToSection_incidence (s : RuledPreparation input 0)
    {u : Fin 4} (fiber : u = 1 ∨ u = 3)
    {c : Fin s.source.edges.length ⊕ Fin s.synchronized.source.action.val.target.shape.labels.size}
    (hit : OnBaseRay _ s.source (s.frame.rays u) c) :
    OnBaseRay _ s.source (((fiberToSection u).trans s.frame).rays (HirzebruchSection.negative 0).ray) c := by
  have ray : ((fiberToSection u).trans s.frame).rays (hirzebruchSectionRay 0) = s.frame.rays u := by
    rw [Fan.FrameChange.trans_rays, fiberToSection_ray u fiber]
  change OnBaseRay _ s.source (((fiberToSection u).trans s.frame).rays (hirzebruchSectionRay 0)) c
  rw [ray]
  exact hit

/-- Replay the one-fiber block and return a plane of strictly smaller weighted degree. -/
def singleTrackedFiberExit {k : ℕ} (s : RuledPreparation input k)
    (marked : input.HasIdentityMarking) (valid : input.Admissible)
    (sections : ∀ u : Fin 4, u = 0 ∨ u = 2 → s.findHighCenterOnRay marked valid u = none)
    {u : Fin 4} {c : Fin s.source.edges.length ⊕ Fin s.synchronized.source.action.val.target.shape.labels.size}
    (singleton : s.highFiberCenters marked valid = [(u, c)]) :
    { out : PlanePreparation input //
      2 * planeDegree _ out.source (out.synchronized.goalClass marked out.target) < 3 * (s.coefficients marked).sectionCoeff } := by
  let w := s.synchronized
  let H := w.goalClass marked s.target
  have tracked : (u, c) ∈ s.highFiberCenters marked valid := by
    rw [singleton]
    exact List.mem_cons_self
  have fiber := ((mem_ruledHighFiberCenters _ s.frame s.source H
    (w.centerMultiplicity_nonnegative marked valid s.target s.source)
    (w.goalClass_boundary_bounds marked s.target) u c).mp tracked).1
  let reduced := s.reduceToSquare marked valid
  let square := reduced.val
  let found := s.trackedFiberAtSquare marked valid (sections 2 (.inr rfl)) tracked
  let swapped : RuledPreparation input 0 := {square with frame := (fiberToSection u).trans square.frame}
  let pivot := swapped.pivotAt (.negative 0) marked found.val found.property.1
    (fiberToSection_incidence square fiber found.property.2.1)
  let next : RuledPreparation input 1 := pivot.val
  let r := ruledOneToPlane next.frame next.source
  let out := normalizePlane next.synchronized r next.target
  have outDegree : planeDegree _ out.source (out.synchronized.goalClass marked out.target) =
      (next.coefficients marked).fiberCoeff := by
    rw [RuledPreparation.coefficients_def]
    exact (normalizePlane_degree next.synchronized marked r next.target).trans
      (ruledOneToPlane_pairing _ next.frame next.source (next.synchronized.goalClass marked next.target))
  let weight := centerMultiplicity _ square.source (square.synchronized.goalClass marked square.target)
  have changeDegree : (next.coefficients marked).fiberCoeff =
      (swapped.coefficients marked).fiberCoeff + (swapped.coefficients marked).sectionCoeff - weight found.val :=
    pivot.property.2.1
  have swappedDegrees : (swapped.coefficients marked).sectionCoeff = (square.coefficients marked).fiberCoeff ∧
      (swapped.coefficients marked).fiberCoeff = (square.coefficients marked).sectionCoeff := by
    simpa only [RuledPreparation.coefficients_def] using
      fiberToSection_coefficients _ square.frame square.source (square.synchronized.goalClass marked square.target) u
  have kept : (square.coefficients marked).sectionCoeff = (s.coefficients marked).sectionCoeff := reduced.property.1
  have lower := s.trackedSquareExitBound marked valid sections tracked
  dsimp only at lower
  rw [singleton] at lower
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Function.comp_apply,
    add_zero, List.length_cons, List.length_nil, Nat.zero_add, Nat.cast_one] at lower
  have carried : centerMultiplicity _ s.source H c ≤ weight found.val := found.property.2.2
  have one : (2 : ℤ) - 1 = 1 := by decide
  rw [one, one_mul, kept] at lower
  refine ⟨out, ?_⟩
  rw [outDegree, changeDegree, swappedDegrees.1, swappedDegrees.2, kept]
  change 2 * ((square.coefficients marked).fiberCoeff - centerMultiplicity _ s.source H c) <
    (s.coefficients marked).sectionCoeff at lower
  omega

private structure SquareOppositePivot (s : RuledPreparation input 0) (marked : input.HasIdentityMarking)
    (c d : Fin s.source.edges.length ⊕ Fin s.synchronized.source.action.val.target.shape.labels.size) where
  next : RuledPreparation input 1
  second : Fin next.source.edges.length ⊕ Fin next.synchronized.source.action.val.target.shape.labels.size
  secondProper : IsProperCenter _ next.source second
  secondOnSection : OnBaseRay _ next.source (next.frame.rays (HirzebruchSection.positive 0).ray) second
  secondWeight : centerMultiplicity _ next.source (next.synchronized.goalClass marked next.target) second =
    centerMultiplicity _ s.source (s.synchronized.goalClass marked s.target) d
  fiberCoeff_eq : (next.coefficients marked).fiberCoeff = (s.coefficients marked).fiberCoeff +
    (s.coefficients marked).sectionCoeff - centerMultiplicity _ s.source (s.synchronized.goalClass marked s.target) c

private def pivotAtWithOppositeCenter (s : RuledPreparation input 0)
    (marked : input.HasIdentityMarking) (valid : input.Admissible)
    (c d : Fin s.source.edges.length ⊕ Fin s.synchronized.source.action.val.target.shape.labels.size)
    (proper : IsProperCenter _ s.source c)
    (hit : OnBaseRay _ s.source (s.frame.rays (HirzebruchSection.negative 0).ray) c)
    (otherProper : IsProperCenter _ s.source d)
    (otherHit : OnBaseRay _ s.source (s.frame.rays (2 : Fin 4)) d)
    (excess : (s.coefficients marked).sectionCoeff <
      centerMultiplicity _ s.source (s.synchronized.goalClass marked s.target) c +
      centerMultiplicity _ s.source (s.synchronized.goalClass marked s.target) d) :
    SquareOppositePivot s marked c d := by
  let w := s.synchronized
  let p := w.source.action.val.target.shape
  let side := HirzebruchSection.negative 0
  let H := w.goalClass marked s.target
  cases c with
  | inr i =>
    let pivot := RuledInteriorMutation.compute p side s.frame s.source i hit.charge_eq
    let out := s.pivotAtInterior side marked i hit
    let second := pivot.replay_retainedCenterIndex s d
    have distinct := oppositeSections_distinct p s.frame s.source (.inr i) d proper hit otherHit
    have data := pivot.replay_retainedCenterData s marked 2 d otherProper otherHit distinct.symm
    exact ⟨out.val, second, data.1, data.2.1, data.2.2, out.property.2.1⟩
  | inl i =>
    let first := s.source.cornerFirst i ((isProperCenter_inl p s.source i).mp proper)
    let neighbor := side.neighborAt s.frame first ((onBaseRay_inl p s.source (s.frame.rays side.ray) i).mp hit)
    let r := side.rebaseCorner neighbor.val s.frame first neighbor.property
    let retained := oppositeCenterAfterCorner p s.frame first neighbor.val neighbor.property d
    let out := s.pivotAtCorner side marked i proper hit
    let second := normalizeRuled_centerIndex w r s.target retained
    rw [RuledPreparation.coefficients_def] at excess
    have a := oppositeCenterAfterCorner_data p s.frame H (w.centerMultiplicity_nonnegative marked valid s.target s.source)
      (w.goalClass_boundary_bounds marked s.target) first neighbor.val neighbor.property proper hit d otherProper otherHit excess
    have b := normalizeRuled_centerData w r s.target marked 2 retained a.1 a.2.1
    exact ⟨out.val, second, b.1, b.2.1, b.2.2.trans a.2.2, out.property.2.1⟩

/-- Replay the two-fiber block and return a square of strictly smaller fiber degree. -/
def doubleTrackedFiberExit {k : ℕ} (s : RuledPreparation input k)
    (marked : input.HasIdentityMarking) (valid : input.Admissible)
    (sections : ∀ u : Fin 4, u = 0 ∨ u = 2 → s.findHighCenterOnRay marked valid u = none)
    {c d : Fin s.source.edges.length ⊕ Fin s.synchronized.source.action.val.target.shape.labels.size}
    (two : s.highFiberCenters marked valid = [(1, c), (3, d)]) :
    { out : RuledPreparation input 0 // (out.coefficients marked).sectionCoeff < (s.coefficients marked).sectionCoeff } := by
  let w := s.synchronized
  let H := w.goalClass marked s.target
  let reduced := s.reduceToSquare marked valid
  let square := reduced.val
  let swapped : RuledPreparation input 0 := {square with frame := (fiberToSection 1).trans square.frame}
  have cTracked : ((1 : Fin 4), c) ∈ s.highFiberCenters marked valid := by
    rw [two]
    exact List.mem_cons_self
  have dTracked : ((3 : Fin 4), d) ∈ s.highFiberCenters marked valid := by
    rw [two]
    exact List.mem_cons_of_mem _ List.mem_cons_self
  let cSquare := s.trackedFiberAtSquare marked valid (sections 2 (.inr rfl)) cTracked
  let dSquare := s.trackedFiberAtSquare marked valid (sections 2 (.inr rfl)) dTracked
  have firstOn : OnBaseRay _ square.source (swapped.frame.rays (0 : Fin 4)) cSquare.val :=
    fiberToSection_incidence square (.inl rfl) cSquare.property.2.1
  have secondOn : OnBaseRay _ square.source (swapped.frame.rays (2 : Fin 4)) dSquare.val := by
    have h : swapped.frame.rays (2 : Fin 4) = square.frame.rays (3 : Fin 4) := by
      have composed : swapped.frame.rays (2 : Fin 4) =
          square.frame.rays ((fiberToSection 1).rays (2 : Fin 4)) :=
        Fan.FrameChange.trans_rays (fiberToSection 1) square.frame
          (show Fin (hirzebruchFan 0).rays.size from (2 : Fin 4))
      have rotated : (fiberToSection 1).rays (2 : Fin 4) = (3 : Fin 4) := by
        simp only [fiberToSection, ite_true]
        exact hirzebruchRulingSwap_rays (show Fin (hirzebruchFan 0).rays.size from (2 : Fin 4))
      exact composed.trans (congrArg square.frame.rays rotated)
    rw [h]
    exact dSquare.property.2.1
  have swappedDegrees : (swapped.coefficients marked).sectionCoeff = (square.coefficients marked).fiberCoeff ∧
      (swapped.coefficients marked).fiberCoeff = (square.coefficients marked).sectionCoeff := by
    simpa only [RuledPreparation.coefficients_def] using
      fiberToSection_coefficients _ square.frame square.source (square.synchronized.goalClass marked square.target) 1
  let weight := centerMultiplicity _ square.source (square.synchronized.goalClass marked square.target)
  have excess : (square.coefficients marked).fiberCoeff < weight cSquare.val + weight dSquare.val := by
    have bound := s.trackedSquareExitBound marked valid sections cTracked
    dsimp only at bound
    rw [two] at bound
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Function.comp_apply,
      add_zero, List.length_cons, List.length_nil, Nat.zero_add] at bound
    have zero : (2 : ℤ) - (((1 + 1 : ℕ)) : ℤ) = 0 := by decide
    rw [zero, zero_mul] at bound
    have lt : 2 * ((square.coefficients marked).fiberCoeff -
        (centerMultiplicity _ s.source H c + centerMultiplicity _ s.source H d)) < 0 := bound
    have cRetained : centerMultiplicity _ s.source H c ≤ weight cSquare.val := cSquare.property.2.2
    have dRetained : centerMultiplicity _ s.source H d ≤ weight dSquare.val := dSquare.property.2.2
    omega
  let first := swapped.pivotAtWithOppositeCenter marked valid cSquare.val dSquare.val
    cSquare.property.1 firstOn dSquare.property.1 secondOn (swappedDegrees.1.symm ▸ excess)
  let pivot := first.next.pivotAt (.positive 0) marked first.second first.secondProper first.secondOnSection
  let second : RuledPreparation input 0 := pivot.val
  let out : RuledPreparation input 0 := {second with frame := (fiberToSection 1).trans second.frame}
  have swappedBack : (out.coefficients marked).sectionCoeff = (second.coefficients marked).fiberCoeff := by
    simpa only [RuledPreparation.coefficients_def] using
      (fiberToSection_coefficients _ second.frame second.source (second.synchronized.goalClass marked second.target) 1).1
  have a : (first.next.coefficients marked).fiberCoeff =
      (swapped.coefficients marked).fiberCoeff + (swapped.coefficients marked).sectionCoeff - weight cSquare.val :=
    first.fiberCoeff_eq
  have b : (second.coefficients marked).fiberCoeff =
      (first.next.coefficients marked).fiberCoeff + 0 -
        centerMultiplicity _ first.next.source (first.next.synchronized.goalClass marked first.next.target) first.second :=
    pivot.property.2.1
  refine ⟨out, ?_⟩
  rw [swappedBack, b, first.secondWeight, a, swappedDegrees.1, swappedDegrees.2, reduced.property.1]
  change _ - weight dSquare.val < _
  omega

end RuledPreparation

end ClusterFactorization.Descent
