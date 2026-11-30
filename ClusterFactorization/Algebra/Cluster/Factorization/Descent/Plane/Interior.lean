/-
Copyright (c) 2026 The ClusterFactorization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ClusterFactorization contributors
-/

module

public import ClusterFactorization.Algebra.Cluster.Factorization.Boundary.Mutation
public import ClusterFactorization.Algebra.Cluster.Factorization.Boundary.PairedStar
public import ClusterFactorization.Algebra.Cluster.Factorization.Descent.Proximity
public import ClusterFactorization.Geometry.Toric.Algebraic.Lattice.Hirzebruch.Basic
public import ClusterFactorization.Geometry.Toric.Algebraic.Lattice.Plane.Subdivision
public import ClusterFactorization.Geometry.Toric.Algebraic.Lattice.StarSubdivision.Mutation

import Mathlib.Tactic.FinCases

/-! # Interior pivot from the plane base -/

public section

namespace ClusterFactorization.Descent

/-- The rays of the ruled base after the positive section pivot, in the indexing
of the subdivided plane and with no rotation of the actual boundary marking. -/
private def planePivotRays (axis : Fin planeFan.rays.size) : Array (ℤ × ℤ) :=
  ![#[(1, 0), (0, 1), (-1, 0), (0, -1)],
    #[(1, 1), (0, 1), (-1, -1), (0, -1)],
    #[(1, 0), (1, 1), (-1, 0), (-1, -1)]] axis

/-- The four-ray base after the interior plane pivot. -/
def planePivotBase (axis : Fin planeFan.rays.size) : Fan :=
  ⟨planePivotRays axis, by
    change Fin 3 at axis
    fin_cases axis <;> constructor <;> decide⟩

/-- The four-ray base is the shear of the plane with the opposite corner inserted. -/
theorem planePivotBase_rays (axis : Fin planeFan.rays.size) :
    (planePivotBase axis).rays =
      (planeFan.starSubdivide (planeOppositeEdge axis)).rays.map (shearRay planeFan.rays[axis]) := by
  change planePivotRays axis = _
  apply Array.toList_inj.mp
  rw [Array.toList_map, Fan.starSubdivide_toList]
  change Fin 3 at axis
  fin_cases axis <;> decide

private theorem planePivotBase_size (axis : Fin planeFan.rays.size) :
    (hirzebruchFan 0).rays.size = (planePivotBase axis).rays.size := by
  change Fin 3 at axis
  fin_cases axis <;> rfl

private def planePivotAxisRay (axis : Fin planeFan.rays.size) : Fin (planePivotBase axis).rays.size :=
  let e := finCongr (show (planeFan.starSubdivide (planeOppositeEdge axis)).rays.size =
      (planePivotBase axis).rays.size by rw [planePivotBase_rays, Array.size_map])
  e (planeFan.starSubdivideLift (planeOppositeEdge axis) axis)

/-- Mark the new ruling with the fiber represented by the selected ray. -/
def planePivotFrame (axis : Fin planeFan.rays.size) :
    Fan.FrameChange (hirzebruchFan 0) (planePivotBase axis) where
  rays := Fin.cycleIndices (planePivotBase_size axis) (finRotate _ (planePivotAxisRay axis))
  succ_eq := Fin.cycleIndices_succ _ _
  det_eq i j := by
    change Fin 4 at i j
    change Fin 3 at axis
    fin_cases axis <;> fin_cases i <;> fin_cases j <;> rfl

private theorem planePivotFrame_fiber (axis : Fin planeFan.rays.size) :
    (planePivotFrame axis).rays (hirzebruchFiberRay 0) = planePivotAxisRay axis := by
  have h : finRotate _ (hirzebruchFiberRay 0) = hirzebruchSectionRay 0 := by decide
  apply (finRotate _).injective
  rw [← (planePivotFrame axis).succ_eq, h]
  exact Fin.cycleIndices_first _ _ _ rfl

end ClusterFactorization.Descent

namespace ClusterFactorization.Boundary.SynchronizedInput

open Descent PresentationShape

/-- A successful interior pivot, with the refinement of its new ruled base
and the original synchronized pullback extended to the new pair of presentations. -/
structure PlaneInteriorPivot (s : SynchronizedInput) (axis : Fin planeFan.rays.size) where
  prepared : s.PreparedRoot planeFan planeFan (planeOppositeEdge axis)
  center : Fin prepared.source.labels.size
  charge_eq : prepared.source.charge center = planeFan.rays[axis]
  mutation : MutationResult prepared.source center
  mutation_eq : prepared.source.mutate center = .ok mutation

/-- The canonical auxiliary action of the checked mutation. -/
def PlaneInteriorPivot.certificate {s : SynchronizedInput} {axis : Fin planeFan.rays.size}
    (p : s.PlaneInteriorPivot axis) : MutationPullback p.mutation :=
  p.mutation.auxiliaryPullback

/-- The source refinement after the interior pivot. -/
def PlaneInteriorPivot.sourcePath {s : SynchronizedInput} {axis : Fin planeFan.rays.size}
    (p : s.PlaneInteriorPivot axis) :
    {path : Fan.StarPath (planePivotBase axis) p.mutation.shape.fan //
      path.edges = p.prepared.sourcePath.edges} :=
  p.mutation.transportRefinement p.prepared.sourcePath (planePivotBase axis)
    (by rw [p.charge_eq]; exact planePivotBase_rays axis)

/-- The residual map after composing with the inverse of the pivot pullback. -/
def PlaneInteriorPivot.pullback {s : SynchronizedInput} {axis : Fin planeFan.rays.size}
    (p : s.PlaneInteriorPivot axis) :
    p.prepared.target.LatticeCoordinates ≃ₗ[ℤ] p.mutation.shape.LatticeCoordinates :=
  p.prepared.synchronized.sourceMutationPullback p.certificate

/-- The next synchronized state, with the same original input and the mutated source. -/
def PlaneInteriorPivot.synchronized {s : SynchronizedInput} {axis : Fin planeFan.rays.size}
    (p : s.PlaneInteriorPivot axis) :
    SynchronizedInput.WithPullback s.input p.mutation.shape p.prepared.target p.pullback :=
  let result := p.prepared.synchronized.mutateSource p.certificate
  ⟨result.synchronized, result.input_eq.trans p.prepared.advances.input_eq, result.source_shape, result.target_shape,
    result.pullback_eq⟩

theorem PlaneInteriorPivot.preservesPairing {s : SynchronizedInput} {axis : Fin planeFan.rays.size}
    (p : s.PlaneInteriorPivot axis) (x y : p.prepared.target.LatticeCoordinates) :
    let q := p.mutation.shape
    let t := p.prepared.target
    (q.fan.gram q.labels.size).toBilin' (p.pullback x) (p.pullback y) =
      (t.fan.gram t.labels.size).toBilin' x y :=
  p.prepared.synchronized.sourceMutationPullback_pairing p.certificate x y

/-- The residual map identifies every strict boundary component in the directed marking. -/
theorem PlaneInteriorPivot.preservesBoundary {s : SynchronizedInput} {axis : Fin planeFan.rays.size}
    (p : s.PlaneInteriorPivot axis) (i : Fin p.prepared.target.cycle.vertices.length) :
    let t := p.prepared.target
    let q := p.mutation.shape
    let j : Fin q.cycle.vertices.length := finCongr (p.prepared.cycleSize.trans p.mutation.cycleSize_eq.symm) i
    p.pullback (t.boundaryClass (t.rayOfVertex i)) = q.boundaryClass (q.rayOfVertex j) :=
  p.prepared.synchronized.sourceMutationPullback_boundary p.certificate i

/-- The target line pulled back to the actual mutated presentation. -/
@[expose] def PlaneInteriorPivot.goalClass {s : SynchronizedInput} {axis : Fin planeFan.rays.size}
    (p : s.PlaneInteriorPivot axis) : p.mutation.shape.LatticeCoordinates :=
  p.pullback (planePathClass p.prepared.target p.prepared.targetPath 1 (fun _ => 0) (fun _ => 0))

/-- The next synchronized state's goal class agrees with the one used in the degree calculation. -/
theorem PlaneInteriorPivot.synchronized_goalClass {s : SynchronizedInput} {axis : Fin planeFan.rays.size}
    (p : s.PlaneInteriorPivot axis) :
    let next := p.synchronized
    (next.source_shape ▸ next.synchronized.goalClass
        ((congrArg PresentationShape.fan next.target_shape).symm ▸ p.prepared.targetPath) :
        p.mutation.shape.LatticeCoordinates) = p.goalClass :=
  p.synchronized.goalClass_eq p.prepared.targetPath

/-- The old line class on the prepared presentation. -/
def PlaneInteriorPivot.lineClass {s : SynchronizedInput} {axis : Fin planeFan.rays.size}
    (p : s.PlaneInteriorPivot axis) : p.prepared.source.LatticeCoordinates :=
  p.prepared.sourcePath.pullback _ (planeFan.starPullback (planeOppositeEdge axis) _
    (planeClass _ 1 (fun _ => 0)))

/-- The total-transform class of the opposite plane corner. -/
def PlaneInteriorPivot.oppositeCorner {s : SynchronizedInput} {axis : Fin planeFan.rays.size}
    (p : s.PlaneInteriorPivot axis) : p.prepared.source.LatticeCoordinates :=
  p.prepared.sourcePath.pullback _ ((planeFan.starSubdivide (planeOppositeEdge axis)).toricBoundary _
    (planeFan.starSubdivideInserted (planeOppositeEdge axis)))

/-- The new ruling represented by the selected base ray. -/
def PlaneInteriorPivot.rulingF {s : SynchronizedInput} {axis : Fin planeFan.rays.size}
    (p : s.PlaneInteriorPivot axis) : p.mutation.shape.LatticeCoordinates :=
  p.sourcePath.val.pullback _ ((planePivotBase axis).toricBoundary _
    ((planePivotFrame axis).rays (hirzebruchFiberRay 0)))

/-- The ruling coming from the original fiber of the shear axis. -/
def PlaneInteriorPivot.rulingB {s : SynchronizedInput} {axis : Fin planeFan.rays.size}
    (p : s.PlaneInteriorPivot axis) : p.mutation.shape.LatticeCoordinates :=
  p.mutation.shape.fan.fiber _ (p.prepared.source.charge p.center)

private theorem PlaneInteriorPivot.oldFiber_eq {s : SynchronizedInput} {axis : Fin planeFan.rays.size}
    (p : s.PlaneInteriorPivot axis) :
    p.prepared.source.fan.fiber _ (p.prepared.source.charge p.center) = p.lineClass - p.oppositeCorner := by
  let f := planeFan.starSubdivide (planeOppositeEdge axis)
  have h : (planePivotBase axis).rays = f.rays.map (shearRay (p.prepared.source.charge p.center)) := by
    rw [p.charge_eq]
    exact planePivotBase_rays axis
  rw [← p.prepared.sourcePath.pullback_fiber (planePivotBase axis) _ h, p.charge_eq,
    planeOpposite_fiber axis, map_sub]
  rfl

/-- Pullback of the new ruling from the selected base ray. -/
theorem PlaneInteriorPivot.rulingF_eq {s : SynchronizedInput} {axis : Fin planeFan.rays.size}
    (p : s.PlaneInteriorPivot axis) :
    p.certificate.equivalence p.rulingF = p.lineClass - p.prepared.source.exceptional p.center := by
  let f := planeFan.starSubdivide (planeOppositeEdge axis)
  let j := planeFan.starSubdivideLift (planeOppositeEdge axis) axis
  let pos := p.prepared.sourcePath.rayPosition j
  have hpos : p.prepared.source.fan.rays[pos] = p.prepared.source.charge p.center :=
    (p.prepared.sourcePath.rayPosition_ray j).trans
      ((planeFan.starSubdivide_get_lift (planeOppositeEdge axis) axis).trans p.charge_eq.symm)
  have heq : pos = p.prepared.source.labels[p.center] := by
    exact p.prepared.source.fan.ray_index_injective hpos
  have h : (planePivotBase axis).rays = f.rays.map (shearRay (p.prepared.source.charge p.center)) := by
    rw [p.charge_eq]
    exact planePivotBase_rays axis
  have hh := p.certificate.selectedToric_eq p.prepared.sourcePath (planePivotBase axis) h j heq
  dsimp only at hh
  rw [planeOpposite_line axis] at hh
  rw [PlaneInteriorPivot.rulingF, planePivotFrame_fiber]
  exact hh

/-- Pullback of the ruling from the old fiber. -/
theorem PlaneInteriorPivot.rulingB_eq {s : SynchronizedInput} {axis : Fin planeFan.rays.size}
    (p : s.PlaneInteriorPivot axis) :
    p.certificate.equivalence p.rulingB = p.lineClass - p.oppositeCorner :=
  p.certificate.fiber_eq.trans p.oldFiber_eq

/-- Pullback of the inverse label after the interior pivot. -/
theorem PlaneInteriorPivot.inverseExceptional_eq {s : SynchronizedInput} {axis : Fin planeFan.rays.size}
    (p : s.PlaneInteriorPivot axis) :
    p.certificate.equivalence (p.mutation.shape.exceptional (finCongr p.mutation.labels_size.symm p.center)) =
      p.lineClass - p.oppositeCorner - p.prepared.source.exceptional p.center := by
  rw [p.certificate.inverseExceptional_eq, p.oldFiber_eq]

/-- Intersections with the two new rulings and inverse label give the new
coefficients of any class expressed in the prepared plane coordinates. -/
theorem PlaneInteriorPivot.degreeUpdates {s : SynchronizedInput} {axis : Fin planeFan.rays.size}
    (p : s.PlaneInteriorPivot axis) (x : p.prepared.source.LatticeCoordinates) :
    let old := (p.prepared.source.fan.gram p.prepared.source.labels.size).toBilin' x
    let new := (p.mutation.shape.fan.gram p.mutation.shape.labels.size).toBilin'
      (p.certificate.equivalence.symm x)
    let d := old p.lineClass
    let c := old p.oppositeCorner
    let m := old (p.prepared.source.exceptional p.center)
    new p.rulingB = d - c ∧ new p.rulingF = d - m ∧
      new (p.mutation.shape.exceptional (finCongr p.mutation.labels_size.symm p.center)) = d - c - m := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · simpa only [LinearEquiv.apply_symm_apply, p.rulingB_eq, map_sub] using
      (p.certificate.pairing (p.certificate.equivalence.symm x) p.rulingB).symm
  · simpa only [LinearEquiv.apply_symm_apply, p.rulingF_eq, map_sub] using
      (p.certificate.pairing (p.certificate.equivalence.symm x) p.rulingF).symm
  · simpa only [LinearEquiv.apply_symm_apply, p.inverseExceptional_eq, map_sub] using
      (p.certificate.pairing (p.certificate.equivalence.symm x)
        (p.mutation.shape.exceptional (finCongr p.mutation.labels_size.symm p.center))).symm

/-- The coefficient of the marked section is the intersection with the new fiber. -/
private theorem PlaneInteriorPivot.ruledFiberDegree {s : SynchronizedInput} {axis : Fin planeFan.rays.size}
    (p : s.PlaneInteriorPivot axis) :
    (hirzebruchPathCoefficients p.mutation.shape 0 (planePivotFrame axis)
      p.sourcePath.val p.goalClass).sectionCoeff =
      (p.mutation.shape.fan.gram p.mutation.shape.labels.size).toBilin' p.goalClass p.rulingF :=
  (hirzebruchPathCoefficients_pairings p.mutation.shape 0 (planePivotFrame axis)
    p.sourcePath.val p.goalClass).1.symm

/-- A high center in the prepared plane coordinates gives a positive new
fiber degree, and strictly decreases the first component of the descent measure. -/
private theorem PlaneInteriorPivot.degreeDecreases {s : SynchronizedInput} {axis : Fin planeFan.rays.size}
    (p : s.PlaneInteriorPivot axis) :
    let t := p.prepared.target
    let x := p.prepared.pullback (planePathClass t p.prepared.targetPath 1 (fun _ => 0) (fun _ => 0))
    let old := (p.prepared.source.fan.gram p.prepared.source.labels.size).toBilin' x
    let d := old p.lineClass
    let m := old (p.prepared.source.exceptional p.center)
    let b := (hirzebruchPathCoefficients p.mutation.shape 0 (planePivotFrame axis)
      p.sourcePath.val p.goalClass).sectionCoeff
    1 < d → d < 3 * m → 0 < b ∧ 3 * b < 2 * d := by
  let t := p.prepared.target
  let line := planePathClass t p.prepared.targetPath 1 (fun _ => 0) (fun _ => 0)
  let src := p.prepared.source
  let x := p.prepared.pullback line
  let old := (src.fan.gram src.labels.size).toBilin' x
  let path := Fan.StarPath.cons (planeOppositeEdge axis) p.prepared.sourcePath
  have hLine : p.lineClass = planePathClass src path 1 (fun _ => 0) (fun _ => 0) := by
    unfold PlaneInteriorPivot.lineClass
    rw [← Fan.StarPath.pullback_cons, planePathClass_line_eq_pullback]
  have hdEq : planeDegree src path x = old p.lineClass := by
    rw [planeDegree_apply, hLine]
    exact (Matrix.isSymm_toBilin'_iff_isSymm.mpr (src.fan.gram_isSymm src.labels.size)).eq _ _
  have hlineSquare : (t.fan.gram t.labels.size).toBilin' line line = 1 := by
    unfold line
    rw [planePathClass_pairing]
    simp
  have hsq : (src.fan.gram src.labels.size).toBilin' x x = 1 :=
    (p.prepared.preservesPairing line line).trans hlineSquare
  change 1 < old p.lineClass → old p.lineClass < 3 * old (src.exceptional p.center) → _
  intro hd hm
  have hpos : 0 < planeDegree src path x := by
    rw [hdEq]
    omega
  have hlt := planeCenterMultiplicity_lt_degree src path x (.inr p.center) hpos hsq
  rw [centerMultiplicity_label, hdEq] at hlt
  change old (src.exceptional p.center) < old p.lineClass at hlt
  have hb := (p.degreeUpdates x).2.1
  have hGoal : p.goalClass = p.certificate.equivalence.symm x := by
    simp only [PlaneInteriorPivot.goalClass, PlaneInteriorPivot.pullback, sourceMutationPullback_apply]
    rfl
  rw [p.ruledFiberDegree, hGoal, hb]
  change 0 < old p.lineClass - old (src.exceptional p.center) ∧
    3 * (old p.lineClass - old (src.exceptional p.center)) < 2 * old p.lineClass
  omega

/-- The source word in replay order, including a star if the opposite corner was absent. -/
def PlaneInteriorPivot.sourceWord {s : SynchronizedInput} {axis : Fin planeFan.rays.size}
    (p : s.PlaneInteriorPivot axis) : List Move :=
  p.prepared.sourceWord ++ [.mutate p.center.val]

/-- The plane pivot replays its preparation and the certified interior mutation. -/
theorem PlaneInteriorPivot.advances {s : SynchronizedInput} {axis : Fin planeFan.rays.size}
    (p : s.PlaneInteriorPivot axis) :
    s.Advances p.sourceWord p.prepared.targetWord p.synchronized.synchronized := by
  have step := p.prepared.synchronized.mutateSource_advances p.mutation_eq
  have result := p.prepared.advances.append step
  change s.Advances (p.prepared.sourceWord ++ [.mutate p.center.val]) p.prepared.targetWord
    (p.prepared.synchronized.mutateSource p.mutation.auxiliaryPullback).synchronized
  simpa only [PreparedRoot.sourceWord, PreparedRoot.targetWord, List.append_nil] using result

/-- The opposite ray and the smooth sheared presentation follow from the prepared refinement. -/
def PreparedRoot.planeMutation {s : SynchronizedInput} {axis : Fin planeFan.rays.size}
    (p : s.PreparedRoot planeFan planeFan (planeOppositeEdge axis))
    (k : Fin p.source.labels.size) (hk : p.source.charge k = planeFan.rays[axis]) :
    {r : MutationResult p.source k // p.source.mutate k = .ok r} := by
  apply p.source.mutateCertified k
  · obtain ⟨j, hj⟩ := p.sourcePath.ray_survives (planeFan.starSubdivideInserted (planeOppositeEdge axis))
    exact ⟨j, hj.trans ((planeOppositeRay axis).trans (congrArg Neg.neg hk.symm))⟩
  · have h := planePivotBase_rays axis
    rw [← hk] at h
    let sheared := p.sourcePath.shear (planePivotBase axis) (p.source.charge k) h
    rw [← sheared.rays_eq]
    exact sheared.fan.smoothCycle

/-- Prepare the opposite corner and execute the certified mutation on the actual presentations. -/
def planeInteriorPivot (s : SynchronizedInput)
    (source : Fan.StarPath planeFan s.sourceSide.target.shape.fan)
    (target : Fan.StarPath planeFan s.targetSide.target.shape.fan)
    (axis : Fin planeFan.rays.size) (i : Fin s.sourceSide.target.shape.labels.size)
    (hi : s.sourceSide.target.shape.charge i = planeFan.rays[axis]) :
    s.PlaneInteriorPivot axis :=
  let prepared := s.prepareRoot source target (planeOppositeEdge axis)
  let k := prepared.labelIndex i
  let hk := (prepared.preservesCharges i).trans hi
  let r := prepared.planeMutation k hk
  ⟨prepared, k, hk, r.val, r.property⟩

private theorem labelFamily_eq (base : Fan) (n : ℕ) (r : ℕ) (i : Fin r) (h : i.val = n) :
    (Sum.elim (fun _ : base.RemainingRay => 0) (fun j : Fin r => if j.val = n then 1 else 0) :
      base.Coordinates r) = Pi.single (.inr i) 1 := by
  funext j
  cases j with
  | inl j => simp
  | inr j => simp only [Sum.elim_inr, Pi.single_apply, Sum.inr.injEq, ← h, Fin.val_inj]

/-- The interior pivot gives the same strict descent measured in the two input
paths, including when preparation inserts a missing opposite corner. -/
theorem planeInteriorPivot_decreases (s : SynchronizedInput)
    (source : Fan.StarPath planeFan s.sourceSide.target.shape.fan)
    (target : Fan.StarPath planeFan s.targetSide.target.shape.fan)
    (axis : Fin planeFan.rays.size) (i : Fin s.sourceSide.target.shape.labels.size)
    (hi : s.sourceSide.target.shape.charge i = planeFan.rays[axis])
    (large : 1 < planeDegree s.sourceSide.target.shape source (s.goalClass target))
    (high : planeDegree s.sourceSide.target.shape source (s.goalClass target) <
      3 * centerMultiplicity s.sourceSide.target.shape source (s.goalClass target) (.inr i)) :
    let pivot := s.planeInteriorPivot source target axis i hi
    let b := (hirzebruchPathCoefficients pivot.mutation.shape 0 (planePivotFrame axis)
      pivot.sourcePath.val pivot.goalClass).sectionCoeff
    0 < b ∧ 3 * b < 2 * planeDegree s.sourceSide.target.shape source (s.goalClass target) := by
  let edge := planeOppositeEdge axis
  let pivot := s.planeInteriorPivot source target axis i hi
  let prepared := pivot.prepared
  let p := s.sourceSide.target.shape
  let q := s.targetSide.target.shape
  let old := (p.fan.gram p.labels.size).toBilin' (s.goalClass target)
  let H := prepared.synchronized.goalClass prepared.targetPath
  let new := (prepared.source.fan.gram prepared.source.labels.size).toBilin' H
  let L (r : ℕ) := planeClass r 1 (fun _ => 0)
  have nextLine : prepared.targetPath.pullback prepared.target.labels.size (L _) =
      planePathClass prepared.target prepared.targetPath 1 (fun _ => 0) (fun _ => 0) :=
    (planePathClass_line_eq_pullback prepared.target prepared.targetPath).symm
  have targetLine : target.pullback s.targetSide.target.shape.labels.size (L _) =
      planePathClass s.targetSide.target.shape target 1 (fun _ => 0) (fun _ => 0) :=
    (planePathClass_line_eq_pullback s.targetSide.target.shape target).symm
  have sourceLine : source.pullback p.labels.size (L _) =
      planePathClass p source 1 (fun _ => 0) (fun _ => 0) :=
    (planePathClass_line_eq_pullback p source).symm
  have hd := s.prepareRoot_pairing source target edge L L
  change (prepared.source.fan.gram prepared.source.labels.size).toBilin'
      (prepared.pullback (prepared.targetPath.pullback prepared.target.labels.size (L _))) pivot.lineClass =
      (p.fan.gram p.labels.size).toBilin' (s.pullback (target.pullback q.labels.size (L _)))
        (source.pullback p.labels.size (L _)) at hd
  rw [nextLine, targetLine, sourceLine] at hd
  change new pivot.lineClass = old (planePathClass p source 1 (fun _ => 0) (fun _ => 0)) at hd
  have hsym := Matrix.isSymm_toBilin'_iff_isSymm.mpr (p.fan.gram_isSymm p.labels.size)
  have lineDegree : old (planePathClass p source 1 (fun _ => 0) (fun _ => 0)) =
      planeDegree p source (s.goalClass target) :=
    (hsym.eq _ _).trans (planeDegree_apply p source (s.goalClass target)).symm
  rw [lineDegree] at hd
  let lab (r : ℕ) : planeFan.Coordinates r :=
    Sum.elim (fun _ => 0) (fun j => if j.val = i.val then 1 else 0)
  have hm := s.prepareRoot_pairing source target edge lab L
  change (prepared.source.fan.gram prepared.source.labels.size).toBilin'
      (prepared.pullback (prepared.targetPath.pullback prepared.target.labels.size (L _)))
      (prepared.sourcePath.pullback _ (planeFan.starPullback edge _ (lab _))) =
      (p.fan.gram p.labels.size).toBilin' (s.pullback (target.pullback q.labels.size (L _)))
        (source.pullback p.labels.size (lab _)) at hm
  rw [nextLine, targetLine] at hm
  let j := prepared.labelIndex i
  have hr : j.val = i.val := prepared.labelIndex_val i
  change new (prepared.sourcePath.pullback prepared.source.labels.size
    (planeFan.starPullback edge prepared.source.labels.size (lab _))) =
      old (source.pullback p.labels.size (lab _)) at hm
  have preparedLabel : lab prepared.source.labels.size = Pi.single (.inr j) 1 :=
    labelFamily_eq _ _ _ j hr
  have originalLabel : lab p.labels.size = Pi.single (.inr i) 1 :=
    labelFamily_eq _ _ _ i rfl
  conv_lhs at hm => rw [preparedLabel, ← planeFan.reduce_exceptional_unit _ j,
    planeFan.starPullback_label, Fan.reduce_exceptional_unit, Fan.StarPath.pullback_label]
  conv_rhs at hm => rw [originalLabel, Fan.StarPath.pullback_label]
  change new (prepared.source.exceptional pivot.center) = old (p.exceptional i) at hm
  have hlt : new pivot.lineClass < 3 * new (prepared.source.exceptional pivot.center) := by
    rw [hd, hm]
    simpa only [centerMultiplicity_label] using high
  have hlarge : 1 < new pivot.lineClass := by rwa [hd]
  have h := pivot.degreeDecreases hlarge hlt
  let b := (hirzebruchPathCoefficients pivot.mutation.shape 0 (planePivotFrame axis)
    pivot.sourcePath.val pivot.goalClass).sectionCoeff
  change 0 < b ∧ 3 * b < 2 * new pivot.lineClass at h
  rwa [hd] at h

end ClusterFactorization.Boundary.SynchronizedInput
