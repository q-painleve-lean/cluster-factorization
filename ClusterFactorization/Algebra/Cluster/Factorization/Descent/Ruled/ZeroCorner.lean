/-
Copyright (c) 2026 The ClusterFactorization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ClusterFactorization contributors
-/

module

public import ClusterFactorization.Algebra.Cluster.Factorization.Boundary.PairedStar
public import ClusterFactorization.Algebra.Cluster.Factorization.Descent.Ruled.Corner

/-! # The zero corner used when a section has no centers -/

public section

namespace ClusterFactorization.Boundary.AlignedSynchronization

open Descent

/-- Pivot at the prepared root immediately after the marked section. -/
@[expose] def PreparedRoot.rebaseRuledCorner {input : StructuralInput} {s : AlignedSynchronization input} {k : ℕ} {base targetBase : Fan}
    (side : HirzebruchSection k) (marking : Fan.FrameChange (hirzebruchFan k) base)
    (out : s.PreparedRoot base targetBase (marking.rays side.ray)) :
    RuledRefinement side.nextIndex out.source.fan :=
  side.rebaseCorner .after marking
    (.head (marking.rays side.ray) out.sourcePath)
    (Fan.StarPath.CornerFirst.head_edge (marking.rays side.ray) out.sourcePath)

/-- The appended star, viewed as the first corner over the old ruled base, has
zero intersection with the target line. -/
theorem prepareRoot_zero_corner {input : StructuralInput} (s : AlignedSynchronization input)
    (marked : input.HasIdentityMarking) {base : Fan}
    (source : Fan.StarPath base s.source.action.val.target.shape.fan)
    (target : Fan.StarPath planeFan s.target.action.val.target.shape.fan)
    (root : Fin base.rays.size)
    (inserted : (s.prepareRoot source target root).insertedEdge.isSome) :
    let out := s.prepareRoot source target root
    let full := Fan.StarPath.cons root out.sourcePath
    centerMultiplicity out.source full (out.synchronized.goalClass marked out.targetPath) (.inl ⟨0, Nat.zero_lt_succ _⟩) = 0 := by
  let out := s.prepareRoot source target root
  let L (r : ℕ) := planeClass r 1 (fun _ => 0)
  let H := out.synchronized.goalClass marked out.targetPath
  have line : out.targetPath.pullback out.target.labels.size (L _) =
      planePathClass out.target out.targetPath 1 (fun _ => 0) (fun _ => 0) :=
    (planePathClass_line_eq_pullback out.target out.targetPath).symm
  have h := s.prepareRoot_pairing_coordinates marked source target root (fun _ => 0) L 1
  have corner : out.sourcePath.pullback out.source.labels.size
      (base.starCoordinatesEquiv root out.source.labels.size (0, 1)) =
      (Fan.StarPath.cons root out.sourcePath).cornerExceptional out.source.labels.size 0 := by
    rw [Fan.StarPath.cornerExceptional_cons_zero, base.starCoordinatesEquiv_exceptional]
  dsimp only at h ⊢
  rw [centerMultiplicity_corner]
  change (out.source.fan.gram out.source.labels.size).toBilin' H _ = 0
  rw [ite_eq_left inserted, line, corner, map_zero, LinearMap.map_zero] at h
  exact h

/-- On a previously empty section, preparation adds exactly one incident center. -/
theorem prepareRoot_only_center {input : StructuralInput} (s : AlignedSynchronization input) {base : Fan}
    (source : Fan.StarPath base s.source.action.val.target.shape.fan)
    (target : Fan.StarPath planeFan s.target.action.val.target.shape.fan)
    (root : Fin base.rays.size)
    (empty : ∀ c, ¬ OnBaseRay s.source.action.val.target.shape source root c) :
    let out := s.prepareRoot source target root
    let full := Fan.StarPath.cons root out.sourcePath
    Finset.univ.filter (OnBaseRay out.source full root) =
      {Sum.inl (0 : Fin (out.sourcePath.edges.length + 1))} := by
  let p := s.source.action.val.target.shape
  let out := s.prepareRoot source target root
  let full := Fan.StarPath.cons root out.sourcePath
  have absent (i : Fin source.edges.length) : source.rayIncidence root i = 0 := by
    by_contra h
    exact empty (.inl i) h
  have rest := (s.prepareRoot_of_no_incidence source target root absent).2
  change Finset.univ.filter (OnBaseRay out.source full root) = _
  ext c
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  cases c with
  | inl i =>
    refine Fin.cases ?_ (fun i => ?_) i
    · change full.rayIncidence root (0 : Fin (out.sourcePath.edges.length + 1)) ≠ 0 ↔ _
      rw [Fan.StarPath.rayIncidence_cons_zero]
      constructor
      · intro _
        rfl
      · intro _
        exact (base.starEndpointCoefficient_ne_zero_iff root root).mpr (.inl rfl)
    · change full.rayIncidence root i.succ ≠ 0 ↔ _
      rw [Fan.StarPath.rayIncidence_cons_succ, rest i]
      simp
  | inr i =>
    simp only [reduceCtorEq]
    refine iff_false_intro (fun hit => ?_)
    let j := out.labelIndex.symm i
    have charge : p.charge j = base.rays[root] :=
      (out.preservesCharges j).symm.trans
        ((congrArg out.source.charge (out.labelIndex.apply_symm_apply i)).trans hit.charge_eq)
    exact empty (.inr j) (p.fan.ray_index_injective (charge.trans (source.rayPosition_ray root).symm))

/-- A newly inserted zero corner changes the ruled index while preserving the
fiber degree. Its section degree is the same as for a pivot of multiplicity zero. -/
theorem ruledZeroCorner_degrees {input : StructuralInput} (s : AlignedSynchronization input)
    (marked : input.HasIdentityMarking) {k : ℕ} {base : Fan}
    (side : HirzebruchSection k) (marking : Fan.FrameChange (hirzebruchFan k) base)
    (source : Fan.StarPath base s.source.action.val.target.shape.fan)
    (target : Fan.StarPath planeFan s.target.action.val.target.shape.fan)
    (absent : ∀ c, source.rayIncidence (marking.rays side.ray) c = 0) :
    let out := s.prepareRoot source target (marking.rays side.ray)
    let new := out.rebaseRuledCorner side marking
    let y := hirzebruchPathCoefficients s.source.action.val.target.shape k marking source (s.goalClass marked target)
    let p := out.source
    let L := (p.fan.gram p.labels.size).toBilin' (out.synchronized.goalClass marked out.targetPath)
    let a := L (new.view.frame.coordinates p.labels.size (new.view.path.pullback p.labels.size
      (new.base.toricBoundary p.labels.size (new.marking.rays (hirzebruchPositiveSectionRay side.nextIndex)))))
    let b := L (new.view.frame.coordinates p.labels.size (new.view.path.pullback p.labels.size
      (new.base.toricBoundary p.labels.size (new.marking.rays (hirzebruchFiberRay side.nextIndex)))))
    b = y.sectionCoeff ∧ a = y.fiberCoeff + (if k < side.nextIndex then y.sectionCoeff else 0) := by
  let root := marking.rays side.ray
  let out := s.prepareRoot source target root
  let full := Fan.StarPath.cons root out.sourcePath
  let first := Fan.StarPath.CornerFirst.head root out.sourcePath
  let L (r : ℕ) := planeClass r 1 (fun _ => 0)
  let old := hirzebruchPathCoefficients s.source.action.val.target.shape k marking source (s.goalClass marked target)
  let mid := hirzebruchPathCoefficients out.source k marking full (out.synchronized.goalClass marked out.targetPath)
  have zero := s.prepareRoot_zero_corner marked source target root
    (s.prepareRoot_of_no_incidence source target root absent).1
  have midZero : mid.cornerMultiplicity (0 : Fin (out.sourcePath.edges.length + 1)) = 0 := by
    have h := congrFun (hirzebruchPathCoefficients_centers out.source marking full (out.synchronized.goalClass marked out.targetPath))
      (.inl (0 : Fin (out.sourcePath.edges.length + 1)))
    dsimp only at h zero
    exact h.trans zero
  have samePair (u : Fin (hirzebruchFan k).rays.size) :
      let p := s.source.action.val.target.shape
      let x (r : ℕ) := base.toricBoundary r (marking.rays u)
      (out.source.fan.gram out.source.labels.size).toBilin' (out.synchronized.goalClass marked out.targetPath)
        (full.pullback out.source.labels.size (x _)) =
      (p.fan.gram p.labels.size).toBilin' (s.goalClass marked target)
        (source.pullback p.labels.size (x _)) := by
    let x (r : ℕ) := base.toricBoundary r (marking.rays u)
    have h := s.prepareRoot_pairing marked source target root x L
    dsimp only at h ⊢
    rw [Fan.StarPath.pullback_cons, goalClass, goalClass, planeLinePullback, planeLinePullback,
      planePathClass_line_eq_pullback, planePathClass_line_eq_pullback]
    exact h
  have b_eq : mid.sectionCoeff = old.sectionCoeff :=
    (hirzebruchPathCoefficients_pairings out.source k marking full (out.synchronized.goalClass marked out.targetPath)).1.symm.trans
      ((samePair _).trans (hirzebruchPathCoefficients_pairings s.source.action.val.target.shape k marking source (s.goalClass marked target)).1)
  have a_eq : mid.fiberCoeff = old.fiberCoeff :=
    (hirzebruchPathCoefficients_positive_pairing _ k marking full _).symm.trans
      ((samePair _).trans (hirzebruchPathCoefficients_positive_pairing _ k marking source _))
  have degrees := ruledCorner_degrees out.source side .after marking full
    (out.synchronized.goalClass marked out.targetPath) first
    (Fan.StarPath.CornerFirst.head_edge root out.sourcePath)
  dsimp only at degrees ⊢
  change _ = mid.sectionCoeff ∧ _ =
    mid.fiberCoeff + (if k < side.nextIndex then mid.sectionCoeff else 0) - mid.cornerMultiplicity _ at degrees
  rw [midZero, sub_zero, b_eq, a_eq] at degrees
  exact degrees

/-- Paired padding leaves the multiplicity of every old label unchanged. -/
theorem prepareRoot_labelMultiplicity {input : StructuralInput} (s : AlignedSynchronization input)
    (marked : input.HasIdentityMarking) {base : Fan}
    (source : Fan.StarPath base s.source.action.val.target.shape.fan)
    (target : Fan.StarPath planeFan s.target.action.val.target.shape.fan)
    (root : Fin base.rays.size) (j : Fin s.source.action.val.target.shape.labels.size) :
    let out := s.prepareRoot source target root
    let full := Fan.StarPath.cons root out.sourcePath
    centerMultiplicity out.source full (out.synchronized.goalClass marked out.targetPath) (.inr (out.labelIndex j)) =
      centerMultiplicity s.source.action.val.target.shape source (s.goalClass marked target) (.inr j) := by
  let p := s.source.action.val.target.shape
  let out := s.prepareRoot source target root
  let x (r : ℕ) : base.Coordinates r :=
    if h : j.val < r then Pi.single (.inr ⟨j.val, h⟩) 1 else 0
  let y (r : ℕ) := planeClass r 1 (fun _ => 0)
  have hx : x p.labels.size = Pi.single (.inr j) 1 := by
    have hj : j.val < p.labels.size := j.isLt
    simp only [x, dite_eq_left hj, Fin.eta]
  have hx' : x out.source.labels.size = Pi.single (.inr (out.labelIndex j)) 1 := by
    have hj : j.val < out.source.labels.size := by
      simpa only [out.labelIndex_val] using (out.labelIndex j).isLt
    have eq : (⟨j.val, hj⟩ : Fin out.source.labels.size) = out.labelIndex j :=
      Fin.ext (out.labelIndex_val j).symm
    simp only [x, dite_eq_left hj, eq]
  have old : source.pullback p.labels.size (x _) = p.exceptional j := by
    rw [hx, source.pullback_label]
    rfl
  have new : out.sourcePath.pullback out.source.labels.size
      (base.starPullback root out.source.labels.size (x _)) = out.source.exceptional (out.labelIndex j) := by
    rw [hx', ← base.reduce_exceptional_unit out.source.labels.size (out.labelIndex j),
      base.starPullback_label, (base.starSubdivide root).reduce_exceptional_unit, out.sourcePath.pullback_label]
    rfl
  have pair := s.prepareRoot_pairing marked source target root x y
  dsimp only at pair
  rw [new, old, ← planePathClass_line_eq_pullback, ← planePathClass_line_eq_pullback] at pair
  have a := centerMultiplicity_label out.source (Fan.StarPath.cons root out.sourcePath)
    (out.synchronized.goalClass marked out.targetPath) (out.labelIndex j)
  have b := centerMultiplicity_label p source (s.goalClass marked target) j
  exact a.trans (pair.trans b.symm)

/-- A padded zero corner has inverse multiplicity equal to the original fiber degree. -/
theorem ruledZeroCorner_inverseMultiplicity {input : StructuralInput} (s : AlignedSynchronization input)
    (marked : input.HasIdentityMarking) {k : ℕ} {base : Fan}
    (side : HirzebruchSection k) (marking : Fan.FrameChange (hirzebruchFan k) base)
    (source : Fan.StarPath base s.source.action.val.target.shape.fan)
    (target : Fan.StarPath planeFan s.target.action.val.target.shape.fan)
    (absent : ∀ c, source.rayIncidence (marking.rays side.ray) c = 0) :
    let root := marking.rays side.ray
    let out := s.prepareRoot source target root
    let first := Fan.StarPath.CornerFirst.head root out.sourcePath
    let edge := Fan.StarPath.CornerFirst.head_edge root out.sourcePath
    let next := out.rebaseRuledCorner side marking
    let inverse := side.rebaseCorner_inverseIndex .after marking first edge
    let p := out.source
    (p.fan.gram p.labels.size).toBilin' (out.synchronized.goalClass marked out.targetPath)
      (next.view.frame.coordinates p.labels.size (next.view.path.cornerExceptional p.labels.size inverse)) =
      (hirzebruchPathCoefficients _ k marking source (s.goalClass marked target)).sectionCoeff := by
  let root := marking.rays side.ray
  let out := s.prepareRoot source target root
  let full := Fan.StarPath.cons root out.sourcePath
  let first := Fan.StarPath.CornerFirst.head root out.sourcePath
  let edge := Fan.StarPath.CornerFirst.head_edge root out.sourcePath
  let p := out.source
  let L := (p.fan.gram p.labels.size).toBilin' (out.synchronized.goalClass marked out.targetPath)
  have inv := side.rebaseCorner_inverse .after marking first edge p.labels.size
  have fiber := side.rebaseCorner_fiber .after marking first edge p.labels.size
  have zero := s.prepareRoot_zero_corner marked source target root
    (s.prepareRoot_of_no_incidence source target root absent).1
  have degree := (s.ruledZeroCorner_degrees marked side marking source target absent).1
  have hz : L (full.cornerExceptional p.labels.size (0 : Fin (out.sourcePath.edges.length + 1))) = 0 :=
    (centerMultiplicity_corner p full _ (0 : Fin (out.sourcePath.edges.length + 1))).symm.trans zero
  dsimp only at inv fiber ⊢
  have eq := congrArg L inv
  rw [map_sub, ← fiber, hz, sub_zero] at eq
  exact eq.trans degree

end ClusterFactorization.Boundary.AlignedSynchronization
