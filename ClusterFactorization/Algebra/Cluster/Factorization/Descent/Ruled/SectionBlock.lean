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

namespace RuledState

/-- Record the two replay words and the total multiplicity selected by the section pivots. -/
structure SectionBlock (k : ℕ) where
  next : RuledState k
  sourceWord : List Move
  targetWord : List Move
  selectedMultiplicity : ℤ

/-- Normalize a rebased corner and append the resulting frame moves. -/
@[expose] def SectionBlock.atCorner {s : Boundary.SynchronizedInput} {k : ℕ}
    (refinement : RuledRefinement k s.sourceSide.target.shape.fan)
    (target : Fan.StarPath planeFan s.targetSide.target.shape.fan)
    (sourceWord targetWord : List Move) (multiplicity : ℤ) : SectionBlock k :=
  let out := s.normalizeSource refinement.view.frame
  ⟨ofPullback out refinement.marking refinement.view.path target,
    sourceWord ++ Move.frameWord refinement.view.frame, targetWord, multiplicity⟩

/-- Execute a pivot at a specified proper center of a marked section. -/
def pivotAt {k : ℕ} (s : RuledState k) (side : HirzebruchSection k)
    (c : Fin s.source.edges.length ⊕ Fin s.synchronized.sourceSide.target.shape.labels.size)
    (proper : IsProperCenter s.synchronized.sourceSide.target.shape s.source c)
    (onSection : OnBaseRay s.synchronized.sourceSide.target.shape s.source (s.marking.rays side.ray) c) :
    SectionBlock side.nextIndex :=
  let w := s.synchronized
  let weight := centerMultiplicity w.sourceSide.target.shape s.source (w.goalClass s.target) c
  match c with
  | .inr i =>
    let selected := w.ruledInteriorPivot side s.marking s.source i onSection.charge_eq
    ⟨ofPullback selected.synchronized selected.sheared.marking (selected.sourcePath s.source).val s.target,
      [selected.move], [], weight⟩
  | .inl i =>
    let first := s.source.cornerFirst i proper
    let neighbor := side.neighborAt s.marking first onSection
    let next := side.rebaseCorner neighbor.val s.marking first neighbor.property
    .atCorner next s.target [] [] weight

theorem pivotAt_inr {k : ℕ} (s : RuledState k) (side : HirzebruchSection k)
    (i : Fin s.synchronized.sourceSide.target.shape.labels.size)
    (proper : IsProperCenter s.synchronized.sourceSide.target.shape s.source (.inr i))
    (onSection : OnBaseRay s.synchronized.sourceSide.target.shape s.source (s.marking.rays side.ray) (.inr i)) :
    let w := s.synchronized
    let selected := w.ruledInteriorPivot side s.marking s.source i onSection.charge_eq
    s.pivotAt side (.inr i) proper onSection =
      ⟨ofPullback selected.synchronized selected.sheared.marking (selected.sourcePath s.source).val s.target,
        [selected.move], [], centerMultiplicity w.sourceSide.target.shape s.source (w.goalClass s.target) (.inr i)⟩ :=
  (rfl)

theorem pivotAt_inl {k : ℕ} (s : RuledState k) (side : HirzebruchSection k)
    (i : Fin s.source.edges.length)
    (proper : IsProperCenter s.synchronized.sourceSide.target.shape s.source (.inl i))
    (onSection : OnBaseRay s.synchronized.sourceSide.target.shape s.source (s.marking.rays side.ray) (.inl i)) :
    let w := s.synchronized
    let first := s.source.cornerFirst i proper
    let neighbor := side.neighborAt s.marking first onSection
    let next := side.rebaseCorner neighbor.val s.marking first neighbor.property
    s.pivotAt side (.inl i) proper onSection =
      .atCorner next s.target [] [] (centerMultiplicity w.sourceSide.target.shape s.source (w.goalClass s.target) (.inl i)) :=
  (rfl)

/-- Pivot at the maximum center on the positive section, or insert and pivot
at a zero corner when that section has no centers. -/
def positivePivot {k : ℕ} (s : RuledState (k + 1)) : SectionBlock k :=
  let w := s.synchronized
  let side := HirzebruchSection.positive k
  let ray := s.marking.rays side.ray
  match w.findMaxCenterOnRay s.target s.source ray with
  | some ⟨.inr i, proper, incidence, _⟩ => s.pivotAt side (.inr i) proper incidence
  | some ⟨.inl i, proper, incidence, _⟩ => s.pivotAt side (.inl i) proper incidence
  | none =>
    let prepared := w.prepareRoot s.source s.target ray
    .atCorner (prepared.rebaseRuledCorner side s.marking) prepared.targetPath
      prepared.sourceWord prepared.targetWord 0

/-- Perform exactly one positive-section pivot per unit of the ruled index. -/
def reduceToSquare : {k : ℕ} → RuledState k → SectionBlock 0
  | 0, s => ⟨s, [], [], 0⟩
  | _ + 1, s =>
    let pivot := s.positivePivot
    let rest := pivot.next.reduceToSquare
    ⟨rest.next, pivot.sourceWord ++ rest.sourceWord, pivot.targetWord ++ rest.targetWord,
      pivot.selectedMultiplicity + rest.selectedMultiplicity⟩

private theorem SectionBlock.atCorner_advances {before s : Boundary.SynchronizedInput} {k : ℕ}
    (refinement : RuledRefinement k s.sourceSide.target.shape.fan)
    (target : Fan.StarPath planeFan s.targetSide.target.shape.fan)
    (sourceWord targetWord : List Move) (m : ℤ) (earlier : before.Advances sourceWord targetWord s) :
    let block := SectionBlock.atCorner refinement target sourceWord targetWord m
    before.Advances block.sourceWord block.targetWord block.next.synchronized := by
  have result := earlier.append (s.normalizeSource_advances refinement.view.frame)
  simpa only [atCorner, ofPullback, List.append_nil] using result

/-- The words recorded by a section pivot replay the exact synchronized update. -/
theorem pivotAt_advances {k : ℕ} (s : RuledState k) (side : HirzebruchSection k)
    (c : Fin s.source.edges.length ⊕ Fin s.synchronized.sourceSide.target.shape.labels.size)
    (proper : IsProperCenter s.synchronized.sourceSide.target.shape s.source c)
    (onSection : OnBaseRay s.synchronized.sourceSide.target.shape s.source (s.marking.rays side.ray) c) :
    let block := s.pivotAt side c proper onSection
    s.synchronized.Advances block.sourceWord block.targetWord block.next.synchronized := by
  cases c with
  | inr i =>
    rw [pivotAt_inr]
    exact (s.synchronized.ruledInteriorPivot side s.marking s.source i onSection.charge_eq).advances
  | inl i =>
    rw [pivotAt_inl]
    exact SectionBlock.atCorner_advances _ _ [] [] _ (.refl s.synchronized)

private theorem positivePivot_advances {k : ℕ} (s : RuledState (k + 1)) :
    let block := s.positivePivot
    s.synchronized.Advances block.sourceWord block.targetWord block.next.synchronized := by
  unfold positivePivot
  dsimp only
  split
  · exact s.pivotAt_advances _ _ _ _
  · exact s.pivotAt_advances _ _ _ _
  · let prepared := s.synchronized.prepareRoot s.source s.target (s.marking.rays (HirzebruchSection.positive k).ray)
    exact SectionBlock.atCorner_advances _ _ _ _ _ prepared.advances

/-- The positive-section block replays its consecutive pivots in order on both boundaries. -/
theorem reduceToSquare_advances {k : ℕ} (s : RuledState k) :
    let block := s.reduceToSquare
    s.synchronized.Advances block.sourceWord block.targetWord block.next.synchronized := by
  induction k with
  | zero => exact .refl s.synchronized
  | succ k ih => exact s.positivePivot_advances.append (ih s.positivePivot.next)

open Classical in
/-- Read the continued section in the actual fan before normalizing its frame. -/
private theorem normalized_sectionMultiplicities {s : Boundary.SynchronizedInput} {k : ℕ}
    (refinement : RuledRefinement k s.sourceSide.target.shape.fan)
    (target : Fan.StarPath planeFan s.targetSide.target.shape.fan) :
    let p := s.sourceSide.target.shape
    let e := refinement.view.frame
    let path := refinement.view.path
    let v := refinement.marking.rays (hirzebruchPositiveSectionRay k)
    let Q (c : Fin path.edges.length ⊕ Fin p.labels.size) :=
      Sum.elim (fun j => path.rayIncidence v j ≠ 0)
        (fun j => p.labels[j] = e.rays (path.rayPosition v)) c
    let B := (p.fan.gram p.labels.size).toBilin' (s.goalClass target)
    let M := Sum.elim (fun j => B (e.coordinates p.labels.size (path.cornerExceptional p.labels.size j)))
      (fun j => B (Pi.single (.inr j) 1))
    (ofPullback (s.normalizeSource e) refinement.marking path target).positiveSectionMultiplicities =
      (Finset.univ.filter Q).val.map M := by
  dsimp only
  let p := s.sourceSide.target.shape
  let e := refinement.view.frame
  let q := p.inFrame e
  let path : Fan.StarPath refinement.base q.fan := refinement.view.path
  let v := refinement.marking.rays (hirzebruchPositiveSectionRay k)
  let A := p.inFramePullback e
  let H := s.goalClass target
  let B := (p.fan.gram p.labels.size).toBilin' H
  let labelIndex := finCongr (p.inFrame_labelCount e)
  let E := (Equiv.refl (Fin path.edges.length)).sumCongr labelIndex
  let Q (c : Fin path.edges.length ⊕ Fin p.labels.size) :=
    Sum.elim (fun j => path.rayIncidence v j ≠ 0)
      (fun j => p.labels[j] = e.rays (path.rayPosition v)) c
  let M := Sum.elim (fun j => B (e.coordinates p.labels.size (path.cornerExceptional p.labels.size j)))
    (fun j => B (Pi.single (.inr j) 1))
  let P := OnBaseRay q path v
  let J := Finset.univ.filter P
  have mapped : J.map E.toEmbedding = Finset.univ.filter Q := by
    change (Finset.univ.filter P).map E.toEmbedding = _
    rw [Finset.map_filter, Finset.map_univ_equiv]
    apply Finset.filter_congr
    intro c _
    obtain ⟨c, rfl⟩ := E.surjective c
    rw [Function.comp_apply, Equiv.symm_apply_apply]
    exact onBaseRay_inFrame p e refinement.view.path v c
  refine (ofPullback_sectionMultiplicities (s.normalizeSource e) refinement.marking path target).trans ?_
  rw [LinearEquiv.trans_apply, ← Boundary.SynchronizedInput.goalClass]
  change centerMultiplicitiesOnRay q path (A.symm H) v = (Finset.univ.filter Q).val.map M
  unfold centerMultiplicitiesOnRay
  change J.val.map (centerMultiplicity q path (A.symm H)) = _
  rw [← mapped, Finset.map_val E.toEmbedding J, Multiset.map_map]
  apply Multiset.map_congr rfl
  intro c _
  exact centerMultiplicity_inFrame p e refinement.view.path H c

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
    cases c <;> simp [OnBaseRay]
  · intro c _
    cases c <;> simp only [Sum.elim_inl, Sum.elim_inr, centerMultiplicity_corner, centerMultiplicity_label]
    rfl

private theorem pivotAtCorner_sectionMultiplicities (s : Boundary.SynchronizedInput)
    {k : ℕ} {base : Fan} (frame : Fan.FrameChange (hirzebruchFan (k + 1)) base)
    (source : Fan.StarPath base s.sourceSide.target.shape.fan)
    (target : Fan.StarPath planeFan s.targetSide.target.shape.fan)
    (neighbor : SectionNeighbor) {i : Fin source.edges.length} (first : source.CornerFirst i)
    (edge : first.edge = frame.rays ((HirzebruchSection.positive k).cornerEdge neighbor))
    (incident : OnBaseRay s.sourceSide.target.shape source (frame.rays (hirzebruchPositiveSectionRay (k + 1)))
      (.inl i)) :
    let p := s.sourceSide.target.shape
    let H := s.goalClass target
    let u := frame.rays (hirzebruchPositiveSectionRay (k + 1))
    let next := (HirzebruchSection.positive k).rebaseCorner neighbor frame first edge
    (ofPullback (s.normalizeSource next.view.frame) next.marking next.view.path target).positiveSectionMultiplicities =
      (centerMultiplicitiesOnRay p source H u).erase (centerMultiplicity p source H (.inl i)) := by
  let side := HirzebruchSection.positive k
  let p := s.sourceSide.target.shape
  let H := s.goalClass target
  let u := frame.rays side.ray
  let next := side.rebaseCorner neighbor frame first edge
  have updated := side.rebaseCorner_sectionMultiplicities neighbor frame first edge p.labels.size
    (fun j => p.labels[j]) ((p.fan.gram p.labels.size).toBilin' H) incident
  dsimp only at updated
  have old := actual_sectionMultiplicities p source u H
  dsimp only at old
  rw [old] at updated
  simp only [Sum.elim_inl, ← centerMultiplicity_corner p source H i] at updated
  exact (normalized_sectionMultiplicities next target).trans updated

private theorem pivotAtLabel_sectionMultiplicities (s : Boundary.SynchronizedInput)
    {k : ℕ} {base : Fan} (frame : Fan.FrameChange (hirzebruchFan (k + 1)) base)
    (source : Fan.StarPath base s.sourceSide.target.shape.fan)
    (target : Fan.StarPath planeFan s.targetSide.target.shape.fan)
    (i : Fin s.sourceSide.target.shape.labels.size)
    (incident : OnBaseRay s.sourceSide.target.shape source (frame.rays (hirzebruchPositiveSectionRay (k + 1)))
      (.inr i)) :
    let p := s.sourceSide.target.shape
    let H := s.goalClass target
    let u := frame.rays (hirzebruchPositiveSectionRay (k + 1))
    let pivot := s.ruledInteriorPivot (.positive k) frame source i incident.charge_eq
    (ofPullback pivot.synchronized pivot.sheared.marking (pivot.sourcePath source).val target).positiveSectionMultiplicities =
      (centerMultiplicitiesOnRay p source H u).erase (centerMultiplicity p source H (.inr i)) := by
  let p := s.sourceSide.target.shape
  let side := HirzebruchSection.positive k
  let pivot := s.ruledInteriorPivot side frame source i incident.charge_eq
  let path := (pivot.sourcePath source).val
  let v := pivot.sheared.marking.rays (hirzebruchPositiveSectionRay k)
  let u := frame.rays (hirzebruchPositiveSectionRay (k + 1))
  let H := s.goalClass target
  let H' := pivot.goalClass target
  have transport := ofPullback_sectionMultiplicities pivot.synchronized pivot.sheared.marking path target
  have out :
      (ofPullback pivot.synchronized pivot.sheared.marking path target).positiveSectionMultiplicities =
        centerMultiplicitiesOnRay pivot.mutation.shape path H' v := by
    simpa only [H', Boundary.SynchronizedInput.RuledInteriorPivot.goalClass,
      Boundary.SynchronizedInput.sourceMutationPullback_apply, Boundary.SynchronizedInput.goalClass] using transport
  have updated := pivot.sectionMultiplicities_eq source target
  have old := hirzebruchPathCoefficients_centers p frame source H
  have new := hirzebruchPathCoefficients_centers pivot.mutation.shape pivot.sheared.marking path H'
  have chosen := s.ruledCoefficients_center frame source target (.inr i)
  dsimp only [Sum.elim_inr] at chosen
  dsimp only at updated old new
  rw [show Sum.elim (pivot.coefficients source target).cornerMultiplicity
      (pivot.coefficients source target).labelMultiplicity = _ from new,
    show Sum.elim (s.ruledCoefficients frame source target).cornerMultiplicity
      (s.ruledCoefficients frame source target).labelMultiplicity = _ from old, chosen] at updated
  exact out.trans updated

private theorem pivotAtZero_sectionMultiplicities (s : Boundary.SynchronizedInput)
    {k : ℕ} {base : Fan} (frame : Fan.FrameChange (hirzebruchFan (k + 1)) base)
    (source : Fan.StarPath base s.sourceSide.target.shape.fan)
    (target : Fan.StarPath planeFan s.targetSide.target.shape.fan)
    (empty : ∀ c, ¬ OnBaseRay s.sourceSide.target.shape source
      (frame.rays (hirzebruchPositiveSectionRay (k + 1))) c) :
    let side := HirzebruchSection.positive k
    let prepared := s.prepareRoot source target (frame.rays side.ray)
    (SectionBlock.atCorner (prepared.rebaseRuledCorner side frame) prepared.targetPath
      prepared.sourceWord prepared.targetWord 0).next.positiveSectionMultiplicities = 0 := by
  let side := HirzebruchSection.positive k
  let u := frame.rays side.ray
  let prepared := s.prepareRoot source target u
  let p := prepared.source
  let H := prepared.synchronized.goalClass prepared.targetPath
  let full := Fan.StarPath.cons u prepared.sourcePath
  let first := Fan.StarPath.CornerFirst.head u prepared.sourcePath
  let next := prepared.rebaseRuledCorner side frame
  have only := s.prepareRoot_only_center source target u empty
  have incident : full.rayIncidence u (0 : Fin (prepared.sourcePath.edges.length + 1)) ≠ 0 := by
    rw [Fan.StarPath.rayIncidence_cons_zero]
    exact (base.starEndpointCoefficient_ne_zero_iff u u).mpr (.inl rfl)
  have updated := side.rebaseCorner_sectionMultiplicities .after frame first
    (Fan.StarPath.CornerFirst.head_edge u prepared.sourcePath) p.labels.size (fun j => p.labels[j])
    ((p.fan.gram p.labels.size).toBilin' H) incident
  have before := actual_sectionMultiplicities p full u H
  dsimp only at updated before only
  rw [before, centerMultiplicitiesOnRay, only] at updated
  have out := normalized_sectionMultiplicities next prepared.targetPath
  refine out.trans (updated.trans ?_)
  simp only [Finset.singleton_val, Multiset.map_singleton, Sum.elim_inl]
  let j : Fin (prepared.sourcePath.edges.length + 1) := 0
  let m := (p.fan.gram p.labels.size).toBilin' H (full.cornerExceptional p.labels.size j)
  exact (congrArg (fun a : ℤ => ({a} : Multiset ℤ).erase m)
    (centerMultiplicity_corner p full H j)).trans (Multiset.erase_singleton m)

private theorem normalized_degrees {s : Boundary.SynchronizedInput} {k : ℕ}
    (refinement : RuledRefinement k s.sourceSide.target.shape.fan)
    (target : Fan.StarPath planeFan s.targetSide.target.shape.fan) :
    let p := s.sourceSide.target.shape
    let x := s.goalClass target
    let L := (p.fan.gram p.labels.size).toBilin' x
    let R (j : Fin (hirzebruchFan k).rays.size) :=
      L (refinement.view.frame.coordinates p.labels.size (refinement.view.path.pullback p.labels.size
        (refinement.base.toricBoundary p.labels.size (refinement.marking.rays j))))
    let next := (ofPullback (s.normalizeSource refinement.view.frame) refinement.marking
      refinement.view.path target).coefficients
    next.sectionCoeff = R (hirzebruchFiberRay k) ∧ next.fiberCoeff = R (hirzebruchPositiveSectionRay k) := by
  let p := s.sourceSide.target.shape
  let e := refinement.view.frame
  let q := p.inFrame e
  let H := s.goalClass target
  let A := p.inFramePullback e
  let y := hirzebruchPathCoefficients q k refinement.marking refinement.view.path (A.symm H)
  have coefficients := ofPullback_degrees (s.normalizeSource e) refinement.marking refinement.view.path target
  change _ = y.sectionCoeff ∧ _ = y.fiberCoeff at coefficients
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
  exact ⟨coefficients.1.trans (b.symm.trans (pair _)), coefficients.2.trans (a.symm.trans (pair _))⟩

/-- The specified pivot preserves the fiber degree and updates the section degree. -/
theorem pivotAt_degrees {k : ℕ} (s : RuledState k) (side : HirzebruchSection k)
    (c : Fin s.source.edges.length ⊕ Fin s.synchronized.sourceSide.target.shape.labels.size)
    (proper : IsProperCenter s.synchronized.sourceSide.target.shape s.source c)
    (onSection : OnBaseRay s.synchronized.sourceSide.target.shape s.source (s.marking.rays side.ray) c) :
    let out := s.pivotAt side c proper onSection
    out.next.coefficients.sectionCoeff = s.coefficients.sectionCoeff ∧
      out.next.coefficients.fiberCoeff =
        s.coefficients.fiberCoeff + (if k < side.nextIndex then s.coefficients.sectionCoeff else 0) -
          centerMultiplicity s.synchronized.sourceSide.target.shape s.source (s.synchronized.goalClass s.target) c := by
  let w := s.synchronized
  cases c with
  | inr i =>
    let chosen := w.ruledInteriorPivot side s.marking s.source i onSection.charge_eq
    have out := ofPullback_degrees chosen.synchronized chosen.sheared.marking
      (chosen.sourcePath s.source).val s.target
    have output :
        (ofPullback chosen.synchronized chosen.sheared.marking
          (chosen.sourcePath s.source).val s.target).coefficients.sectionCoeff =
            (chosen.coefficients s.source s.target).sectionCoeff ∧
        (ofPullback chosen.synchronized chosen.sheared.marking
          (chosen.sourcePath s.source).val s.target).coefficients.fiberCoeff =
            (chosen.coefficients s.source s.target).fiberCoeff := by
      simpa only [Boundary.SynchronizedInput.RuledInteriorPivot.coefficients,
        Boundary.SynchronizedInput.RuledInteriorPivot.goalClass,
        Boundary.SynchronizedInput.sourceMutationPullback_apply, Boundary.SynchronizedInput.goalClass] using out
    have step := chosen.fiberCoefficient_eq s.source s.target
    have center := w.ruledCoefficients_center s.marking s.source s.target (.inr i)
    dsimp only [Sum.elim_inr] at center step
    rw [center] at step
    exact ⟨output.1.trans (chosen.fiberDegree_eq s.source s.target), output.2.trans step⟩
  | inl i =>
    let first := s.source.cornerFirst i proper
    let neighbor := side.neighborAt s.marking first onSection
    let refined := side.rebaseCorner neighbor.val s.marking first neighbor.property
    have output := normalized_degrees refined s.target
    have step := w.ruledCorner_degrees side neighbor.val s.marking s.source s.target first neighbor.property
    have center := w.ruledCoefficients_center s.marking s.source s.target (.inl i)
    dsimp only [Sum.elim_inl] at step center
    rw [center] at step
    exact ⟨output.1.trans step.1, output.2.trans step.2⟩

private theorem normalized_totalMultiplicity {s : Boundary.SynchronizedInput} {k : ℕ}
    (refinement : RuledRefinement k s.sourceSide.target.shape.fan)
    (target : Fan.StarPath planeFan s.targetSide.target.shape.fan) :
    let next := ofPullback (s.normalizeSource refinement.view.frame) refinement.marking refinement.view.path target
    next.coefficients.totalMultiplicity = refinement.totalMultiplicity (s.goalClass target) := by
  let p := s.sourceSide.target.shape
  let e := refinement.view.frame
  let q := p.inFrame e
  let path : Fan.StarPath refinement.base q.fan := refinement.view.path
  let out := s.normalizeSource e
  let next := ofPullback out refinement.marking path target
  let H := s.goalClass target
  let H' := (p.inFramePullback e).symm H
  let B := (p.fan.gram p.labels.size).toBilin' H
  let M := Sum.elim (fun i => B (e.coordinates p.labels.size (path.cornerExceptional p.labels.size i)))
    (fun j => B (Pi.single (.inr j) 1))
  let indices := inFrameCenterIndex p e path
  have h := ofPullback_totalMultiplicity out refinement.marking path target
  rw [LinearEquiv.trans_apply, ← Boundary.SynchronizedInput.goalClass] at h
  change next.coefficients.totalMultiplicity = refinement.totalMultiplicity H
  rw [h]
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

/-- The total multiplicity changes by the inverse multiplicity minus the selected one. -/
theorem pivotAt_totalMultiplicity {k : ℕ} (s : RuledState k) (side : HirzebruchSection k)
    (c : Fin s.source.edges.length ⊕ Fin s.synchronized.sourceSide.target.shape.labels.size)
    (proper : IsProperCenter s.synchronized.sourceSide.target.shape s.source c)
    (onSection : OnBaseRay s.synchronized.sourceSide.target.shape s.source (s.marking.rays side.ray) c) :
    (s.pivotAt side c proper onSection).next.coefficients.totalMultiplicity =
      s.coefficients.totalMultiplicity + s.coefficients.sectionCoeff -
        2 * centerMultiplicity s.synchronized.sourceSide.target.shape s.source (s.synchronized.goalClass s.target) c := by
  let w := s.synchronized
  cases c with
  | inr i =>
    let pivot := w.ruledInteriorPivot side s.marking s.source i onSection.charge_eq
    let path := (pivot.sourcePath s.source).val
    let out := ofPullback pivot.synchronized pivot.sheared.marking path s.target
    have transported := ofPullback_totalMultiplicity pivot.synchronized pivot.sheared.marking path s.target
    have output : out.coefficients.totalMultiplicity = (pivot.coefficients s.source s.target).totalMultiplicity := by
      simpa only [Boundary.SynchronizedInput.RuledInteriorPivot.coefficients,
        Boundary.SynchronizedInput.RuledInteriorPivot.goalClass,
        Boundary.SynchronizedInput.sourceMutationPullback_apply, Boundary.SynchronizedInput.goalClass] using transported
    have step := pivot.totalMultiplicity_eq s.source s.target
    have center := w.ruledCoefficients_center s.marking s.source s.target (.inr i)
    dsimp only [Sum.elim_inr] at center step
    rw [center] at step
    exact output.trans step
  | inl i =>
    let first := s.source.cornerFirst i proper
    let neighbor := side.neighborAt s.marking first onSection
    let refined := side.rebaseCorner neighbor.val s.marking first neighbor.property
    have output := normalized_totalMultiplicity refined s.target
    have step := w.ruledCorner_totalMultiplicity side neighbor.val s.marking s.source s.target first neighbor.property
    have center := w.ruledCoefficients_center s.marking s.source s.target (.inl i)
    dsimp only [Sum.elim_inl] at step center
    rw [center] at step
    exact output.trans step

/-- The positive-section pivot preserves the fiber degree and subtracts the
selected multiplicity from the other degree. -/
theorem positivePivot_degrees {k : ℕ} (s : RuledState (k + 1)) :
    let block := s.positivePivot
    block.next.coefficients.sectionCoeff = s.coefficients.sectionCoeff ∧
      block.next.coefficients.fiberCoeff = s.coefficients.fiberCoeff - block.selectedMultiplicity := by
  let w := s.synchronized
  let side := HirzebruchSection.positive k
  let ray := s.marking.rays side.ray
  have nonincrease : ¬ (k + 1) < side.nextIndex := by
    change ¬ (k + 1) < k
    omega
  unfold positivePivot
  dsimp only
  split
  · rename_i i proper incidence best found
    have h := s.pivotAt_degrees side (.inr i) proper incidence
    rw [ite_eq_right nonincrease, add_zero] at h
    exact h
  · rename_i i proper incidence best found
    have h := s.pivotAt_degrees side (.inl i) proper incidence
    rw [ite_eq_right nonincrease, add_zero] at h
    exact h
  · rename_i missing
    have none := (w.findMaxCenterOnRay_none_iff s.target s.source ray).mp missing
    have absent (i : Fin s.source.edges.length) : s.source.rayIncidence ray i = 0 := by
      by_contra h
      exact none (.inl i) h
    let prepared := w.prepareRoot s.source s.target ray
    let refined := prepared.rebaseRuledCorner side s.marking
    have output := normalized_degrees refined prepared.targetPath
    have degrees := w.ruledZeroCorner_degrees side s.marking s.source s.target absent
    dsimp only at degrees
    rw [ite_eq_right nonincrease, add_zero] at degrees
    exact ⟨output.1.trans degrees.1, output.2.trans (degrees.2.trans (sub_zero _).symm)⟩

/-- The square reached after all pivots has the same fiber degree, and its
other degree has lost the sum of the selected multiplicities. -/
theorem reduceToSquare_degrees {k : ℕ} (s : RuledState k) :
    let block := s.reduceToSquare
    block.next.coefficients.sectionCoeff = s.coefficients.sectionCoeff ∧
      block.next.coefficients.fiberCoeff = s.coefficients.fiberCoeff - block.selectedMultiplicity := by
  induction k with
  | zero =>
    dsimp only [reduceToSquare]
    exact ⟨rfl, (sub_zero _).symm⟩
  | succ k ih =>
    let pivot := s.positivePivot
    have hp := s.positivePivot_degrees
    have hr := ih pivot.next
    dsimp only [reduceToSquare]
    change pivot.next.reduceToSquare.next.coefficients.sectionCoeff = s.coefficients.sectionCoeff ∧
      pivot.next.reduceToSquare.next.coefficients.fiberCoeff =
        s.coefficients.fiberCoeff - (pivot.selectedMultiplicity + pivot.next.reduceToSquare.selectedMultiplicity)
    constructor
    · exact hr.1.trans hp.1
    · rw [hr.2, hp.2, sub_sub]

private theorem selectedMultiplicity_max {k : ℕ} (s : RuledState (k + 1))
    (i : Fin s.source.edges.length ⊕ Fin s.synchronized.sourceSide.target.shape.labels.size)
    (incident : OnBaseRay s.synchronized.sourceSide.target.shape s.source
      (s.marking.rays (hirzebruchPositiveSectionRay (k + 1))) i)
    (maximum : ∀ c, OnBaseRay s.synchronized.sourceSide.target.shape s.source
        (s.marking.rays (hirzebruchPositiveSectionRay (k + 1))) c →
      centerMultiplicity s.synchronized.sourceSide.target.shape s.source (s.synchronized.goalClass s.target) c ≤
        centerMultiplicity s.synchronized.sourceSide.target.shape s.source (s.synchronized.goalClass s.target) i) :
    let m := centerMultiplicity s.synchronized.sourceSide.target.shape s.source (s.synchronized.goalClass s.target) i
    m ∈ s.positiveSectionMultiplicities ∧ ∀ x ∈ s.positiveSectionMultiplicities, x ≤ m := by
  unfold positiveSectionMultiplicities centerMultiplicitiesOnRay
  dsimp only
  constructor
  · exact Multiset.mem_map.mpr ⟨i, Finset.mem_def.mp
      (Finset.mem_filter.mpr ⟨Finset.mem_univ i, incident⟩), rfl⟩
  · intro x hx
    obtain ⟨j, hj, rfl⟩ := Multiset.mem_map.mp hx
    exact maximum j (Finset.mem_filter.mp (Finset.mem_def.mpr hj)).2

/-- Each positive pivot erases exactly one occurrence of the selected maximum.
On an empty section the padding corner contributes zero and leaves it empty. -/
theorem positivePivot_sectionMultiplicities {k : ℕ} (s : RuledState (k + 1)) :
    let step := s.positivePivot
    let J := s.positiveSectionMultiplicities
    let m := step.selectedMultiplicity
    step.next.positiveSectionMultiplicities = J.erase m ∧
      ((J = 0 ∧ m = 0) ∨ (m ∈ J ∧ ∀ x ∈ J, x ≤ m)) := by
  let w := s.synchronized
  let side := HirzebruchSection.positive k
  let ray := s.marking.rays side.ray
  unfold positivePivot
  dsimp only
  split
  · rename_i i proper incidence best found
    exact ⟨pivotAtLabel_sectionMultiplicities w s.marking s.source s.target i incidence,
      .inr (selectedMultiplicity_max s (.inr i) incidence best)⟩
  · rename_i i proper incidence best found
    let first := s.source.cornerFirst i proper
    let neighbor := side.neighborAt s.marking first incidence
    exact ⟨pivotAtCorner_sectionMultiplicities w s.marking s.source s.target neighbor.val
        first neighbor.property incidence,
      .inr (selectedMultiplicity_max s (.inl i) incidence best)⟩
  · rename_i missing
    have empty := (w.findMaxCenterOnRay_none_iff s.target s.source ray).mp missing
    have noCenters : s.positiveSectionMultiplicities = 0 :=
      (centerMultiplicitiesOnRay_eq_zero_iff _ _ _ _).mpr empty
    refine ⟨?_, .inl ⟨noCenters, rfl⟩⟩
    rw [noCenters, Multiset.erase_zero]
    exact pivotAtZero_sectionMultiplicities w s.marking s.source s.target empty

/-- The selected sum is exactly the sum of the top `k` initial terms, with
zeros supplied only when the initial multiset has fewer than `k` entries. -/
theorem reduceToSquare_selectedMultiplicity {k : ℕ} (s : RuledState k) :
    s.reduceToSquare.selectedMultiplicity = largestSum s.positiveSectionMultiplicities k := by
  induction k with
  | zero => simp [reduceToSquare]
  | succ k ih =>
    let pivot := s.positivePivot
    have choice := s.positivePivot_sectionMultiplicities
    change pivot.selectedMultiplicity + pivot.next.reduceToSquare.selectedMultiplicity = _
    rw [ih pivot.next, choice.1]
    rcases choice.2 with ⟨empty, zero⟩ | ⟨mem, upper⟩
    · change s.positiveSectionMultiplicities = 0 at empty
      change pivot.selectedMultiplicity = 0 at zero
      rw [empty, zero, Multiset.erase_zero, largestSum_empty, largestSum_empty, zero_add]
    · exact (largestSum_succ_of_max mem upper k).symm

/-- The multiplicities remaining on the marked section are the suffix after the top `k` terms. -/
theorem reduceToSquare_remainingSectionMultiplicities {k : ℕ} (s : RuledState k) :
    s.reduceToSquare.next.positiveSectionMultiplicities =
      (((s.positiveSectionMultiplicities.sort (· ≥ ·)).drop k : List ℤ) : Multiset ℤ) := by
  induction k with
  | zero => simp only [reduceToSquare, List.drop_zero, Multiset.sort_eq]
  | succ k ih =>
    let pivot := s.positivePivot
    have choice := s.positivePivot_sectionMultiplicities
    change pivot.next.reduceToSquare.next.positiveSectionMultiplicities = _
    rw [ih pivot.next, choice.1]
    rcases choice.2 with ⟨empty, _⟩ | ⟨mem, upper⟩
    · change s.positiveSectionMultiplicities = 0 at empty
      simp only [empty, Multiset.erase_zero, Multiset.sort_zero, List.drop_nil]
    · rw [sort_descending_eq_cons_erase_of_max mem upper, List.drop_succ_cons]

/-- The square obtained by exhausting the positive section satisfies the exit
inequality with the initial multiplicities of the high-fiber centers. -/
theorem reduceToSquare_highFiberExitBound {k : ℕ} (s : RuledState k)
    (sections : ∀ u : Fin 4, u = 0 ∨ u = 2 →
      s.synchronized.findRuledCenterOnRay s.marking s.source s.target u = none)
    (hasHigh : (s.synchronized.ruledHighCenters s.marking s.source s.target).Nonempty) :
    let w := s.synchronized
    let A := w.ruledHighCenters s.marking s.source s.target
    let m := centerMultiplicity w.sourceSide.target.shape s.source (w.goalClass s.target)
    let y := s.reduceToSquare.next.coefficients
    2 * (y.fiberCoeff - ∑ c ∈ A, m c) < (2 - (A.card : ℤ)) * y.sectionCoeff := by
  have degrees := s.reduceToSquare_degrees
  dsimp only at degrees ⊢
  rw [degrees.1, degrees.2, s.reduceToSquare_selectedMultiplicity]
  exact s.synchronized.ruledHighCenters_exit_bound s.marking s.source s.target sections hasHigh

/-- A proved lower bound for a proper center on the specified marked ray. -/
private def HasCenterOnRay {k : ℕ} (s : RuledState k) (u : Fin 4) (lower : ℤ) : Prop :=
  let w := s.synchronized
  let p := w.sourceSide.target.shape
  ∃ c, IsProperCenter p s.source c ∧ OnBaseRay p s.source (s.marking.rays u) c ∧
    lower ≤ centerMultiplicity p s.source (w.goalClass s.target) c

private theorem atCorner_hasCorner {s : Boundary.SynchronizedInput} {k : ℕ}
    (refinement : RuledRefinement k s.sourceSide.target.shape.fan)
    (target : Fan.StarPath planeFan s.targetSide.target.shape.fan)
    (sourceWord targetWord : List Move) (selected : ℤ)
    (u : Fin 4) (i : Fin refinement.view.path.edges.length) (lower : ℤ)
    (proper : ∀ a, refinement.view.path.cornerIncidence a i = 0)
    (onRay : refinement.view.path.rayIncidence (refinement.marking.rays u) i ≠ 0)
    (weight : let p := s.sourceSide.target.shape
      lower ≤ (p.fan.gram p.labels.size).toBilin' (s.goalClass target)
        (refinement.view.frame.coordinates p.labels.size (refinement.view.path.cornerExceptional p.labels.size i))) :
    (SectionBlock.atCorner refinement target sourceWord targetWord selected).next.HasCenterOnRay u lower := by
  let c := normalizedCenterIndex s refinement target (.inl i)
  have data := normalizedCenterData s refinement target u (.inl i) proper onRay
  exact ⟨c, data.1, data.2.1, weight.trans_eq data.2.2.symm⟩

private theorem atCorner_hasLabel {s : Boundary.SynchronizedInput} {k : ℕ}
    (refinement : RuledRefinement k s.sourceSide.target.shape.fan)
    (target : Fan.StarPath planeFan s.targetSide.target.shape.fan)
    (sourceWord targetWord : List Move) (selected : ℤ)
    (u : Fin 4) (i : Fin s.sourceSide.target.shape.labels.size) (lower : ℤ)
    (onRay : s.sourceSide.target.shape.labels[i] =
      refinement.view.frame.rays (refinement.view.path.rayPosition (refinement.marking.rays u)))
    (weight : let p := s.sourceSide.target.shape
      lower ≤ (p.fan.gram p.labels.size).toBilin' (s.goalClass target) (p.exceptional i)) :
    (SectionBlock.atCorner refinement target sourceWord targetWord selected).next.HasCenterOnRay u lower := by
  let c := normalizedCenterIndex s refinement target (.inr i)
  have data := normalizedCenterData s refinement target u (.inr i) True.intro onRay
  exact ⟨c, data.1, data.2.1, weight.trans_eq data.2.2.symm⟩

private theorem atInterior_hasFiber {s : Boundary.SynchronizedInput} {k : ℕ} {base : Fan}
    {side : HirzebruchSection k} {marking : Fan.FrameChange (hirzebruchFan k) base}
    {i : Fin s.sourceSide.target.shape.labels.size}
    (pivot : s.RuledInteriorPivot side marking i) (source : Fan.StarPath base s.sourceSide.target.shape.fan)
    (target : Fan.StarPath planeFan s.targetSide.target.shape.fan) (u : Fin 4) (fiber : u = 1 ∨ u = 3)
    (lower : ℤ)
    (tracked : (⟨s, base, marking, source, target⟩ : RuledState k).HasCenterOnRay u lower) :
    (ofPullback pivot.synchronized pivot.sheared.marking (pivot.sourcePath source).val target).HasCenterOnRay u lower := by
  let path := (pivot.sourcePath source).val
  obtain ⟨c, proper, onRay, weight⟩ := tracked
  have distinct : c ≠ .inr i := by
    intro eq
    subst c
    have mark : u = (side.ray : Fin 4) :=
      marking.rays.injective (base.ray_index_injective (onRay.charge_eq.symm.trans pivot.charge_eq))
    have hs := side.ray_isSection
    rcases fiber with rfl | rfl <;> rcases hs with hs | hs <;> rw [hs] at mark <;> contradiction
  let d := pivot.retainedCenterIndex source c
  let d' := ofPullback_centerIndex pivot.synchronized pivot.sheared.marking path target d
  have carried := pivot.retainedCenterData source target u c proper onRay distinct
  have data := ofPullback_centerData pivot.synchronized pivot.sheared.marking path target d u
  refine ⟨d', data.1.mpr carried.1, data.2.1.mpr carried.2.1, ?_⟩
  have goal_eq : s.sourceMutationPullback pivot.certificate
      (planePathClass s.targetSide.target.shape target 1 (fun _ => 0) (fun _ => 0)) = pivot.goalClass target := by
    simp only [Boundary.SynchronizedInput.sourceMutationPullback_apply, Boundary.SynchronizedInput.goalClass,
      Boundary.SynchronizedInput.RuledInteriorPivot.goalClass]
  have same := data.2.2
  dsimp only at same carried
  rw [goal_eq] at same
  exact weight.trans_eq (same.trans carried.2.2).symm

private theorem atExistingCorner_hasFiber {s : Boundary.SynchronizedInput} {k : ℕ} {base : Fan}
    (side : HirzebruchSection k) (marking : Fan.FrameChange (hirzebruchFan k) base)
    (source : Fan.StarPath base s.sourceSide.target.shape.fan)
    (target : Fan.StarPath planeFan s.targetSide.target.shape.fan)
    (neighbor : SectionNeighbor) {i : Fin source.edges.length}
    (first : source.CornerFirst i) (edge : first.edge = marking.rays (side.cornerEdge neighbor))
    (sourceWord targetWord : List Move) (selected : ℤ) (u : Fin 4) (fiber : u = 1 ∨ u = 3)
    (lower : ℤ) (tracked : (⟨s, base, marking, source, target⟩ : RuledState k).HasCenterOnRay u lower)
    (different : ∀ c, OnBaseRay s.sourceSide.target.shape source (marking.rays u) c →
      lower ≤ centerMultiplicity s.sourceSide.target.shape source (s.goalClass target) c → c ≠ .inl i) :
    (SectionBlock.atCorner (side.rebaseCorner neighbor marking first edge) target sourceWord targetWord
      selected).next.HasCenterOnRay u lower := by
  let p := s.sourceSide.target.shape
  let next := side.rebaseCorner neighbor marking first edge
  obtain ⟨c, proper, hit, weight⟩ := tracked
  have distinct := different c hit weight
  by_cases same : u = (side.cornerFiberRay neighbor : Fin 4)
  · subst u
    let inverse := side.rebaseCorner_inverseIndex neighbor marking first edge
    have inc := side.rebaseCorner_inverseFiberIncidence neighbor marking first edge
    change next.view.path.rayIncidence (next.marking.rays (side.cornerFiberRay neighbor : Fin 4)) inverse = 1 at inc
    exact atCorner_hasCorner next target sourceWord targetWord selected _ inverse lower
      (side.rebaseCorner_inverse_proper neighbor marking first edge) (by rw [inc]; decide)
      (weight.trans (s.ruledCorner_inverseMultiplicity_ge side neighbor marking source target first edge c distinct hit))
  · cases c with
    | inr j =>
      have pos := side.rebaseCorner_rayPosition neighbor marking first edge u same
      have onRay : p.labels[j] = next.view.frame.rays (next.view.path.rayPosition (next.marking.rays u)) :=
        (show p.labels[j] = source.rayPosition (marking.rays u) from hit).trans pos.symm
      exact atCorner_hasLabel next target sourceWord targetWord selected u j lower onRay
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
      refine atCorner_hasCorner next target sourceWord targetWord selected u keep lower
        (side.rebaseCorner_remainingFiberProper neighbor marking first edge u fiber same t hit proper)
        (fun hz => hit (inc.symm.trans hz)) ?_
      change lower ≤ (p.fan.gram p.labels.size).toBilin' (s.goalClass target)
        (next.view.frame.coordinates p.labels.size (next.view.path.cornerExceptional p.labels.size keep))
      rw [keepWeight]
      simpa only [centerMultiplicity_corner] using weight

private theorem atZeroCorner_hasFiber {s : Boundary.SynchronizedInput} {k : ℕ} {base : Fan}
    (side : HirzebruchSection k) (marking : Fan.FrameChange (hirzebruchFan k) base)
    (source : Fan.StarPath base s.sourceSide.target.shape.fan)
    (target : Fan.StarPath planeFan s.targetSide.target.shape.fan)
    (absent : ∀ i, source.rayIncidence (marking.rays side.ray) i = 0)
    (u : Fin 4) (fiber : u = 1 ∨ u = 3) (lower : ℤ) (positive : 0 < lower)
    (tracked : (⟨s, base, marking, source, target⟩ : RuledState k).HasCenterOnRay u lower) :
    let root := marking.rays side.ray
    let out := s.prepareRoot source target root
    (SectionBlock.atCorner (out.rebaseRuledCorner side marking) out.targetPath
      out.sourceWord out.targetWord 0).next.HasCenterOnRay u lower := by
  let p := s.sourceSide.target.shape
  let root := marking.rays side.ray
  let out := s.prepareRoot source target root
  let full := Fan.StarPath.cons root out.sourcePath
  let first := Fan.StarPath.CornerFirst.head root out.sourcePath
  let edge := Fan.StarPath.CornerFirst.head_edge root out.sourcePath
  let next := out.rebaseRuledCorner side marking
  obtain ⟨c, proper, hit, weight⟩ := tracked
  by_cases same : u = (side.cornerFiberRay .after : Fin 4)
  · subst u
    let inv := side.rebaseCorner_inverseIndex .after marking first edge
    have hinc := side.rebaseCorner_inverseFiberIncidence .after marking first edge
    change next.view.path.rayIncidence (next.marking.rays (side.cornerFiberRay .after : Fin 4)) inv = 1 at hinc
    have bound := s.ruledFiber_center_le_degree marking source target (side.cornerFiberRay .after) fiber c hit
    have inverse := s.ruledZeroCorner_inverseMultiplicity side marking source target absent
    refine atCorner_hasCorner next out.targetPath out.sourceWord out.targetWord 0 _ inv lower
      (side.rebaseCorner_inverse_proper .after marking first edge) (by rw [hinc]; decide) ?_
    exact (weight.trans bound).trans_eq inverse.symm
  · have tracked' : (⟨out.synchronized, base, marking, full, out.targetPath⟩ : RuledState k).HasCenterOnRay u lower := by
      cases c with
      | inr j =>
        let j' := out.labelIndex j
        have charged : out.source.charge j' = base.rays[marking.rays u] :=
          (out.preservesCharges j).trans hit.charge_eq
        have onRay : OnBaseRay out.source full (marking.rays u) (.inr j') :=
          out.source.fan.ray_index_injective (charged.trans (full.rayPosition_ray (marking.rays u)).symm)
        exact ⟨.inr j', onRay.label_proper, onRay,
          weight.trans_eq (s.prepareRoot_labelMultiplicity source target root j).symm⟩
      | inl j =>
        obtain ⟨e, corners, rays, classes⟩ := s.prepareRoot_retainedCorners source target root absent
        let j' := (e j).succ
        have onRay : full.rayIncidence (marking.rays u) j' ≠ 0 := by
          change full.rayIncidence (marking.rays u) (e j).succ ≠ 0
          rw [Fan.StarPath.rayIncidence_cons_succ, rays]
          exact hit
        let zero : Fin (out.sourcePath.edges.length + 1) := 0
        have off : full.rayIncidence (marking.rays u) zero = 0 := by
          change (Fan.StarPath.cons root out.sourcePath).rayIncidence (marking.rays u) 0 = 0
          rw [Fan.StarPath.rayIncidence_cons_zero]
          by_contra h
          rcases (base.starEndpointCoefficient_ne_zero_iff root (marking.rays u)).mp h with left | right
          · have mark : u = (side.ray : Fin 4) := marking.rays.injective left
            have hs := side.ray_isSection
            rcases fiber with rfl | rfl <;> rcases hs with hs | hs <;> rw [hs] at mark <;> contradiction
          · apply same
            rw [HirzebruchSection.cornerFiberRay_after]
            apply marking.rays.injective
            exact right.trans (marking.succ_eq side.ray).symm
        have proper' : IsProperCenter out.source full (.inl j') := by
          intro a
          refine Fin.cases ?_ (fun t => ?_) a
          · by_contra inc
            exact (full.rayIncidence_ne_zero_of_corner (marking.rays u) zero j' onRay inc) off
          · obtain ⟨i, rfl⟩ := e.surjective t
            change full.cornerIncidence (e i).succ (e j).succ = 0
            rw [Fan.StarPath.cornerIncidence_cons_succ_succ, corners]
            exact proper i
        let y (r : ℕ) := planeClass r 1 (fun _ => 0)
        have eq := classes j y
        dsimp only at eq
        rw [← planePathClass_line_eq_pullback, ← planePathClass_line_eq_pullback] at eq
        refine ⟨.inl j', proper', onRay, ?_⟩
        have old := centerMultiplicity_corner p source (s.goalClass target) j
        have new := centerMultiplicity_corner out.source full (out.synchronized.goalClass out.targetPath) j'
        have changeClass : full.cornerExceptional out.source.labels.size j' =
            out.sourcePath.cornerExceptional out.source.labels.size (e j) :=
          Fan.StarPath.cornerExceptional_cons_succ root out.sourcePath out.source.labels.size (e j)
        rw [changeClass] at new
        exact weight.trans_eq (old.trans (eq.symm.trans new.symm))
    have different (c) (_ : OnBaseRay out.source full (marking.rays u) c)
        (weight : lower ≤ centerMultiplicity out.source full (out.synchronized.goalClass out.targetPath) c) :
        c ≠ .inl (0 : Fin (out.sourcePath.edges.length + 1)) := by
      intro eq
      rw [eq] at weight
      have zero : centerMultiplicity out.source full (out.synchronized.goalClass out.targetPath)
          (.inl (0 : Fin (out.sourcePath.edges.length + 1))) = 0 :=
        s.prepareRoot_zero_corner source target root
          (s.prepareRoot_of_no_incidence source target root absent).1
      exact (not_le_of_gt positive) (weight.trans_eq zero)
    exact atExistingCorner_hasFiber side marking full out.targetPath .after first edge
      out.sourceWord out.targetWord 0 u fiber lower tracked' different

/-- A proper high center is carried through one positive pivot on a low section. -/
private theorem positivePivot_hasCenterOnFiber {k : ℕ} (s : RuledState (k + 1)) (u : Fin 4)
    (fiber : u = 1 ∨ u = 3) (lower : ℤ) (high : s.coefficients.sectionCoeff < 2 * lower)
    (low : ∀ m ∈ s.positiveSectionMultiplicities, 2 * m ≤ s.coefficients.sectionCoeff)
    (tracked : s.HasCenterOnRay u lower) :
    s.positivePivot.next.HasCenterOnRay u lower := by
  let w := s.synchronized
  let side := HirzebruchSection.positive k
  let ray := s.marking.rays side.ray
  unfold positivePivot
  dsimp only
  split
  · rename_i i proper incidence best found
    let pivot := w.ruledInteriorPivot side s.marking s.source i incidence.charge_eq
    exact atInterior_hasFiber pivot s.source s.target u fiber lower tracked
  · rename_i i proper incidence best found
    let first := s.source.cornerFirst i proper
    let neighbor := side.neighborAt s.marking first incidence
    apply atExistingCorner_hasFiber side s.marking s.source s.target neighbor.val first neighbor.property
      [] [] _ u fiber lower tracked
    intro c _ weight eq
    subst c
    have mem := (selectedMultiplicity_max s (.inl i) incidence best).1
    have bound := low _ mem
    omega
  · rename_i missing
    have empty := (w.findMaxCenterOnRay_none_iff s.target s.source ray).mp missing
    have absent (i : Fin s.source.edges.length) : s.source.rayIncidence ray i = 0 := by
      by_contra h
      exact empty (.inl i) h
    have positive : 0 < s.coefficients.sectionCoeff := (w.ruledCoefficients_bounds s.marking s.source s.target).1
    exact atZeroCorner_hasFiber side s.marking s.source s.target absent u fiber lower (by omega) tracked

/-- The same marked fiber still contains a proper center of at least the tracked
initial multiplicity in the final square. -/
private theorem reduceToSquare_hasCenterOnFiber {k : ℕ} (s : RuledState k) (u : Fin 4)
    (fiber : u = 1 ∨ u = 3) (lower : ℤ) (high : s.coefficients.sectionCoeff < 2 * lower)
    (low : ∀ m ∈ s.positiveSectionMultiplicities, 2 * m ≤ s.coefficients.sectionCoeff)
    (tracked : s.HasCenterOnRay u lower) :
    s.reduceToSquare.next.HasCenterOnRay u lower := by
  induction k with
  | zero => exact tracked
  | succ k ih =>
    let pivot := s.positivePivot
    have now := s.positivePivot_hasCenterOnFiber u fiber lower high low tracked
    have same := s.positivePivot_degrees.1
    have erased := s.positivePivot_sectionMultiplicities.1
    apply ih pivot.next (same ▸ high) _ now
    intro m hm
    rw [erased] at hm
    exact same ▸ low _ (Multiset.mem_of_mem_erase hm)

/-- Without a high proper center on the positive section, its incident
multiplicity sum differs from the section degree by at most one. -/
theorem positiveSection_bounds {k : ℕ} (s : RuledState k)
    (small : s.synchronized.findRuledCenterOnRay s.marking s.source s.target (2 : Fin 4) = none) :
    let w := s.synchronized
    let p := w.sourceSide.target.shape
    let y := s.coefficients
    let M := centerMultiplicity p s.source (w.goalClass s.target)
    let u := s.marking.rays (hirzebruchPositiveSectionRay k)
    let J := Finset.univ.filter (OnBaseRay p s.source u)
    y.fiberCoeff - 1 ≤ (∑ c ∈ J, M c) ∧ (∑ c ∈ J, M c) ≤ y.fiberCoeff ∧
      ∀ c ∈ J, 2 * M c ≤ y.sectionCoeff := by
  let w := s.synchronized
  let p := w.sourceSide.target.shape
  let u := s.marking.rays (hirzebruchPositiveSectionRay k)
  have degree := hirzebruchPathCoefficients_positive_pairing p k s.marking s.source
    (w.goalClass s.target)
  have bounds := w.onBaseRay_multiplicity_bounds s.target s.source u
  dsimp only at bounds ⊢
  change (p.fan.gram p.labels.size).toBilin' (w.goalClass s.target)
      (s.source.pullback p.labels.size (s.base.toricBoundary p.labels.size u)) =
    s.coefficients.fiberCoeff at degree
  rw [degree] at bounds
  refine ⟨bounds.1, bounds.2, ?_⟩
  intro c hc
  have incidence := (Finset.mem_filter.mp hc).2
  cases result : w.findMaxCenterOnRay s.target s.source u with
  | none => exact (((w.findMaxCenterOnRay_none_iff s.target s.source u).mp result) c incidence).elim
  | some center =>
    have limit := (w.findRuledCenterOnRay_none_iff s.marking s.source s.target (2 : Fin 4)).mp small
      center.val center.property.1 center.property.2.1
    exact (mul_le_mul_of_nonneg_left (center.property.2.2 c incidence) (by decide)).trans limit

/-- The existing fiber search finds the transported high center in the final square.
Its multiplicity is bounded below by that of the corresponding initial center. -/
theorem reduceToSquare_findTrackedFiber {k : ℕ} (s : RuledState k)
    (sections : ∀ u : Fin 4, u = 0 ∨ u = 2 →
      s.synchronized.findRuledCenterOnRay s.marking s.source s.target u = none)
    {u : Fin 4} {c : Fin s.source.edges.length ⊕ Fin s.synchronized.sourceSide.target.shape.labels.size}
    (tracked : (u, c) ∈ s.synchronized.ruledHighFiberCenters s.marking s.source s.target) :
    let initial := s.synchronized
    let next := s.reduceToSquare.next
    let final := next.synchronized
    ∃ d, (final.findRuledCenterOnRay next.marking next.source next.target u).map Subtype.val = some d ∧
      centerMultiplicity initial.sourceSide.target.shape s.source (initial.goalClass s.target) c ≤
        centerMultiplicity final.sourceSide.target.shape next.source (final.goalClass next.target) d := by
  let w := s.synchronized
  let p := w.sourceSide.target.shape
  let H := w.goalClass s.target
  let next := s.reduceToSquare.next
  let lower := centerMultiplicity p s.source H c
  have h := (w.mem_ruledHighFiberCenters s.marking s.source s.target u c).1 tracked
  have high : s.coefficients.sectionCoeff < 2 * lower :=
    (w.mem_ruledHighCenters s.marking s.source s.target c).1 h.2.2.2
  have low : ∀ m ∈ s.positiveSectionMultiplicities, 2 * m ≤ s.coefficients.sectionCoeff := by
    intro m hm
    unfold positiveSectionMultiplicities centerMultiplicitiesOnRay at hm
    obtain ⟨i, hi, rfl⟩ := Multiset.mem_map.mp hm
    exact (s.positiveSection_bounds (sections 2 (.inr rfl))).2.2 i (Finset.mem_def.mpr hi)
  obtain ⟨d, proper, onRay, weight⟩ := s.reduceToSquare_hasCenterOnFiber u h.1 lower high low
    ⟨c, h.2.1, h.2.2.1, le_rfl⟩
  have finalHigh : next.coefficients.sectionCoeff <
      2 * centerMultiplicity next.synchronized.sourceSide.target.shape next.source
        (next.synchronized.goalClass next.target) d := by
    have degree := s.reduceToSquare_degrees.1
    change next.coefficients.sectionCoeff = s.coefficients.sectionCoeff at degree
    rw [degree]
    change lower ≤ centerMultiplicity next.synchronized.sourceSide.target.shape next.source
      (next.synchronized.goalClass next.target) d at weight
    exact high.trans_le (mul_le_mul_of_nonneg_left weight (by decide))
  exact ⟨d, next.synchronized.findRuledCenterOnFiber_value next.marking next.source next.target u
    h.1 d proper onRay finalHigh, weight⟩

/-- Recover the transported center by searching its marked fiber in the final square. -/
def trackedFiberAtSquare {k : ℕ} (s : RuledState k)
    (sections : ∀ u : Fin 4, u = 0 ∨ u = 2 →
      s.synchronized.findRuledCenterOnRay s.marking s.source s.target u = none)
    {u : Fin 4} {c : Fin s.source.edges.length ⊕ Fin s.synchronized.sourceSide.target.shape.labels.size}
    (tracked : (u, c) ∈ s.synchronized.ruledHighFiberCenters s.marking s.source s.target) :
    let next := s.reduceToSquare.next
    let final := next.synchronized
    { d // IsProperCenter final.sourceSide.target.shape next.source d ∧
      OnBaseRay final.sourceSide.target.shape next.source (next.marking.rays u) d ∧
      centerMultiplicity s.synchronized.sourceSide.target.shape s.source (s.synchronized.goalClass s.target) c ≤
        centerMultiplicity final.sourceSide.target.shape next.source (final.goalClass next.target) d } :=
  let next := s.reduceToSquare.next
  let final := next.synchronized
  match found : final.findRuledCenterOnRay next.marking next.source next.target u with
  | none => False.elim (by
    obtain ⟨d, eq, _⟩ := s.reduceToSquare_findTrackedFiber sections tracked
    change (final.findRuledCenterOnRay next.marking next.source next.target u).map Subtype.val = some d at eq
    simp only [found, Option.map_none, reduceCtorEq] at eq)
  | some chosen =>
    ⟨chosen.val, chosen.property.1.1, chosen.property.2, by
      obtain ⟨d, eq, weight⟩ := s.reduceToSquare_findTrackedFiber sections tracked
      change (final.findRuledCenterOnRay next.marking next.source next.target u).map Subtype.val = some d at eq
      simp only [found, Option.map_some, Option.some.injEq] at eq
      exact eq.symm ▸ weight⟩

end RuledState
end ClusterFactorization.Descent
