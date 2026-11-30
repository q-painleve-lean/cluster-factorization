/-
Copyright (c) 2026 The ClusterFactorization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ClusterFactorization contributors
-/

module

public import ClusterFactorization.Algebra.Cluster.Factorization.Boundary.Mutation
public import ClusterFactorization.Algebra.Cluster.Factorization.Boundary.PairedStar
public import ClusterFactorization.Algebra.Cluster.Factorization.Descent.Proximity
public import ClusterFactorization.Geometry.Toric.Algebraic.Lattice.Plane.Shear
public import ClusterFactorization.Geometry.Toric.Algebraic.Lattice.StarSubdivision.Mutation

/-! # Interior pivot from the plane base -/

public section

namespace ClusterFactorization.Descent

open PresentationShape

/-- A mutation at a label of the plane with its opposite corner already inserted. -/
structure PlaneInteriorMutation (source : PresentationShape) (axis : Fin planeFan.rays.size)
    (path : Fan.StarPath (planeFan.starSubdivide (planeOppositeEdge axis)) source.fan) where
  center : Fin source.labels.size
  charge_eq : source.charge center = planeFan.rays[axis]
  mutation : MutationResult source center
  mutation_eq : source.mutate center = .ok mutation

namespace PlaneInteriorMutation

variable {source : PresentationShape} {axis : Fin planeFan.rays.size}
  {path : Fan.StarPath (planeFan.starSubdivide (planeOppositeEdge axis)) source.fan}
  (p : PlaneInteriorMutation source axis path)

/-- The canonical auxiliary action of the checked mutation. -/
def certificate : MutationPullback p.mutation :=
  p.mutation.auxiliaryPullback

/-- The source refinement after the interior pivot. -/
def sourcePath :
    {result : Fan.StarPath (planePivotBase axis) p.mutation.shape.fan //
      result.edges = path.edges} :=
  p.mutation.transportRefinement path (planePivotBase axis)
    (by rw [p.charge_eq]; exact planePivotBase_rays axis)

/-- The old line class on the prepared presentation. -/
def lineClass (axis : Fin planeFan.rays.size)
    (path : Fan.StarPath (planeFan.starSubdivide (planeOppositeEdge axis)) source.fan) :
    source.LatticeCoordinates :=
  path.pullback _ (planeFan.starPullback (planeOppositeEdge axis) _
    (planeClass _ 1 (fun _ => 0)))

/-- The total-transform class of the opposite plane corner. -/
def oppositeCorner (axis : Fin planeFan.rays.size)
    (path : Fan.StarPath (planeFan.starSubdivide (planeOppositeEdge axis)) source.fan) :
    source.LatticeCoordinates :=
  path.pullback _ ((planeFan.starSubdivide (planeOppositeEdge axis)).toricBoundary _
    (planeFan.starSubdivideInserted (planeOppositeEdge axis)))

/-- The new ruling represented by the selected base ray. -/
def rulingF : p.mutation.shape.LatticeCoordinates :=
  p.sourcePath.val.pullback _ ((planePivotBase axis).toricBoundary _
    ((planePivotFrame axis).rays (hirzebruchFiberRay 0)))

/-- The ruling coming from the original fiber of the shear axis. -/
def rulingB : p.mutation.shape.LatticeCoordinates :=
  p.mutation.shape.fan.fiber _ (source.charge p.center)

private theorem oldFiber_eq :
    source.fan.fiber _ (source.charge p.center) = (lineClass axis path) - (oppositeCorner axis path) := by
  let f := planeFan.starSubdivide (planeOppositeEdge axis)
  have h : (planePivotBase axis).rays = f.rays.map (shearRay (source.charge p.center)) := by
    rw [p.charge_eq]
    exact planePivotBase_rays axis
  rw [← path.pullback_fiber (planePivotBase axis) _ h, p.charge_eq,
    planeOpposite_fiber axis, map_sub]
  rfl

/-- Pullback of the new ruling from the selected base ray. -/
theorem rulingF_eq :
    p.certificate.equivalence p.rulingF = (lineClass axis path) - source.exceptional p.center := by
  let f := planeFan.starSubdivide (planeOppositeEdge axis)
  let j := planeFan.starSubdivideLift (planeOppositeEdge axis) axis
  let pos := path.rayPosition j
  have hpos : source.fan.rays[pos] = source.charge p.center :=
    (path.rayPosition_ray j).trans
      ((planeFan.starSubdivide_get_lift (planeOppositeEdge axis) axis).trans p.charge_eq.symm)
  have heq : pos = source.labels[p.center] := by
    exact source.fan.ray_index_injective hpos
  have h : (planePivotBase axis).rays = f.rays.map (shearRay (source.charge p.center)) := by
    rw [p.charge_eq]
    exact planePivotBase_rays axis
  have hh := p.certificate.selectedToric_eq path (planePivotBase axis) h j heq
  dsimp only at hh
  let e : Fin f.rays.size ≃ Fin (planePivotBase axis).rays.size := finCongr (by rw [h, Array.size_map])
  have axisRay : e j = planePivotAxisRay axis := Fin.ext (planePivotAxisRay_val axis).symm
  rw [axisRay, planeOpposite_line axis] at hh
  rw [rulingF, planePivotFrame_fiber]
  exact hh

/-- Pullback of the ruling from the old fiber. -/
theorem rulingB_eq :
    p.certificate.equivalence p.rulingB = (lineClass axis path) - (oppositeCorner axis path) :=
  p.certificate.fiber_eq.trans p.oldFiber_eq

/-- Pullback of the inverse label after the interior pivot. -/
theorem inverseExceptional_eq :
    p.certificate.equivalence (p.mutation.shape.exceptional (finCongr p.mutation.labels_size.symm p.center)) =
      (lineClass axis path) - (oppositeCorner axis path) - source.exceptional p.center := by
  rw [p.certificate.inverseExceptional_eq, p.oldFiber_eq]

/-- Intersections with the two new rulings and inverse label give the new
coefficients of any class expressed in the prepared plane coordinates. -/
theorem degreeUpdates (x : source.LatticeCoordinates) :
    let old := (source.fan.gram source.labels.size).toBilin' x
    let new := (p.mutation.shape.fan.gram p.mutation.shape.labels.size).toBilin'
      (p.certificate.equivalence.symm x)
    let d := old (lineClass axis path)
    let c := old (oppositeCorner axis path)
    let m := old (source.exceptional p.center)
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

/-- At square one a high interior multiplicity gives a smaller positive ruled degree. -/
theorem degreeDecreases (x : source.LatticeCoordinates) (square : (source.fan.gram source.labels.size).toBilin' x x = 1) :
    let old := (source.fan.gram source.labels.size).toBilin' x
    let d := old (lineClass axis path)
    let m := old (source.exceptional p.center)
    let b := (hirzebruchPathCoefficients p.mutation.shape 0 (planePivotFrame axis)
      p.sourcePath.val (p.certificate.equivalence.symm x)).sectionCoeff
    1 < d → d < 3 * m → 0 < b ∧ 3 * b < 2 * d := by
  let old := (source.fan.gram source.labels.size).toBilin' x
  let original := Fan.StarPath.cons (planeOppositeEdge axis) path
  have hLine : (lineClass axis path) = planePathClass source original 1 (fun _ => 0) (fun _ => 0) := by
    unfold lineClass
    rw [← Fan.StarPath.pullback_cons, planePathClass_line_eq_pullback]
  have hdEq : planeDegree source original x = old (lineClass axis path) := by
    rw [planeDegree_apply, hLine]
    exact (Matrix.isSymm_toBilin'_iff_isSymm.mpr (source.fan.gram_isSymm source.labels.size)).eq _ _
  dsimp only
  intro hd hm
  change 1 < old (lineClass axis path) at hd
  change old (lineClass axis path) < 3 * old (source.exceptional p.center) at hm
  have hpos : 0 < planeDegree source original x := by
    rw [hdEq]
    omega
  have hlt := planeCenterMultiplicity_lt_degree source original x (.inr p.center) hpos square
  rw [centerMultiplicity_label, hdEq] at hlt
  change old (source.exceptional p.center) < old (lineClass axis path) at hlt
  have fiber := (hirzebruchPathCoefficients_pairings _ 0 (planePivotFrame axis)
    p.sourcePath.val (p.certificate.equivalence.symm x)).1
  change (p.mutation.shape.fan.gram p.mutation.shape.labels.size).toBilin'
    (p.certificate.equivalence.symm x) p.rulingF = _ at fiber
  rw [← fiber, (p.degreeUpdates x).2.1]
  change 0 < old (lineClass axis path) - old (source.exceptional p.center) ∧
    3 * (old (lineClass axis path) - old (source.exceptional p.center)) < 2 * old (lineClass axis path)
  omega

/-- The opposite ray and the smooth sheared presentation follow from the prepared refinement. -/
def compute {source : PresentationShape} {axis : Fin planeFan.rays.size}
    (path : Fan.StarPath (planeFan.starSubdivide (planeOppositeEdge axis)) source.fan)
    (k : Fin source.labels.size) (hk : source.charge k = planeFan.rays[axis]) :
    PlaneInteriorMutation source axis path := by
  have existsRay : ∃ j : Fin source.fan.rays.size, source.fan.rays[j] = -source.charge k := by
    obtain ⟨j, hj⟩ := path.ray_survives (planeFan.starSubdivideInserted (planeOppositeEdge axis))
    exact ⟨j, hj.trans ((planeOppositeRay axis).trans (congrArg Neg.neg hk.symm))⟩
  have smooth : IsSmoothCycle (source.fan.rays.map (shearRay (source.charge k))) := by
    have h := planePivotBase_rays axis
    rw [← hk] at h
    let sheared := path.shear (planePivotBase axis) (source.charge k) h
    rw [← sheared.rays_eq]
    exact sheared.fan.smoothCycle
  let result := source.mutateCertified k existsRay smooth
  exact ⟨k, hk, result.val, result.property⟩

private theorem labelFamily_eq (base : Fan) (n : ℕ) (r : ℕ) (i : Fin r) (h : i.val = n) :
    (Sum.elim (fun _ : base.RemainingRay => 0) (fun j : Fin r => if j.val = n then 1 else 0) :
      base.Coordinates r) = Pi.single (.inr i) 1 := by
  funext j
  cases j with
  | inl j => simp
  | inr j => simp only [Sum.elim_inr, Pi.single_apply, Sum.inr.injEq, ← h, Fin.val_inj]

set_option maxHeartbeats 600000 in
private theorem degreeDecreases_of_basePairing
    {p source : PresentationShape} {axis : Fin planeFan.rays.size}
    {path : Fan.StarPath (planeFan.starSubdivide (planeOppositeEdge axis)) source.fan}
    (pivot : PlaneInteriorMutation source axis path)
    (before : Fan.StarPath planeFan p.fan) (H : p.LatticeCoordinates) (x : source.LatticeCoordinates)
    (i : Fin p.labels.size) (sameLabel : pivot.center.val = i.val)
    (square : (source.fan.gram source.labels.size).toBilin' x x = 1)
    (preserves : ∀ family : ∀ r, planeFan.Coordinates r,
      (source.fan.gram source.labels.size).toBilin' x
        (path.pullback _ (planeFan.starPullback (planeOppositeEdge axis) _ (family _))) =
      (p.fan.gram p.labels.size).toBilin' H (before.pullback _ (family _)))
    (large : 1 < planeDegree p before H)
    (high : planeDegree p before H < 3 * centerMultiplicity p before H (.inr i)) :
    let b := (hirzebruchPathCoefficients pivot.mutation.shape 0 (planePivotFrame axis)
      pivot.sourcePath.val (pivot.certificate.equivalence.symm x)).sectionCoeff
    0 < b ∧ 3 * b < 2 * planeDegree p before H := by
  let L (r : ℕ) := planeClass r 1 (fun _ => 0)
  let old := (p.fan.gram p.labels.size).toBilin' H
  let next := (source.fan.gram source.labels.size).toBilin' x
  have hd := preserves L
  change next (lineClass axis path) = old (before.pullback _ (L _)) at hd
  rw [← planePathClass_line_eq_pullback] at hd
  have hsym := Matrix.isSymm_toBilin'_iff_isSymm.mpr (p.fan.gram_isSymm p.labels.size)
  have oldDegree : old (planePathClass p before 1 (fun _ => 0) (fun _ => 0)) = planeDegree p before H :=
    (hsym.eq _ _).trans (planeDegree_apply p before H).symm
  rw [oldDegree] at hd
  let lab (r : ℕ) : planeFan.Coordinates r :=
    Sum.elim (fun _ => 0) (fun j => if j.val = i.val then 1 else 0)
  have hm := preserves lab
  have preparedLabel : lab source.labels.size = Pi.single (.inr pivot.center) 1 :=
    labelFamily_eq _ _ _ pivot.center sameLabel
  have originalLabel : lab p.labels.size = Pi.single (.inr i) 1 := labelFamily_eq _ _ _ i rfl
  change next (path.pullback _ (planeFan.starPullback (planeOppositeEdge axis) _ (lab _))) =
    old (before.pullback _ (lab _)) at hm
  conv_lhs at hm => rw [preparedLabel, ← planeFan.reduce_exceptional_unit _ pivot.center,
    planeFan.starPullback_label, Fan.reduce_exceptional_unit, Fan.StarPath.pullback_label]
  conv_rhs at hm => rw [originalLabel, Fan.StarPath.pullback_label]
  change next (source.exceptional pivot.center) = old (p.exceptional i) at hm
  have high' : next (lineClass axis path) < 3 * next (source.exceptional pivot.center) := by
    rw [hd, hm]
    simpa only [centerMultiplicity_label] using high
  have large' : 1 < next (lineClass axis path) := hd.symm ▸ large
  have decreases := pivot.degreeDecreases x square large' high'
  change _ ∧ _ < 2 * next (lineClass axis path) at decreases
  rw [hd] at decreases
  exact decreases

end PlaneInteriorMutation

end ClusterFactorization.Descent

namespace ClusterFactorization.Boundary.SynchronizedInput

open Descent PresentationShape

/-- A plane pivot with the boundary subdivisions and selected mutation. -/
structure PlaneInteriorPivot (s : SynchronizedInput) (axis : Fin planeFan.rays.size) where
  prepared : s.PreparedRoot planeFan planeFan (planeOppositeEdge axis)
  pivot : PlaneInteriorMutation prepared.source axis prepared.sourcePath

/-- The residual map after composing with the inverse of the pivot pullback. -/
def PlaneInteriorPivot.pullback {s : SynchronizedInput} {axis : Fin planeFan.rays.size}
    (p : s.PlaneInteriorPivot axis) :
    p.prepared.target.LatticeCoordinates ≃ₗ[ℤ] p.pivot.mutation.shape.LatticeCoordinates :=
  p.prepared.synchronized.sourceMutationPullback p.pivot.certificate

/-- The next synchronized state, with the same original input and the mutated source. -/
def PlaneInteriorPivot.synchronized {s : SynchronizedInput} {axis : Fin planeFan.rays.size}
    (p : s.PlaneInteriorPivot axis) :
    SynchronizedInput.WithPullback s.input p.pivot.mutation.shape p.prepared.target p.pullback :=
  let result := p.prepared.synchronized.mutateSource p.pivot.certificate
  ⟨result.synchronized, result.input_eq.trans p.prepared.advances.input_eq, result.source_shape, result.target_shape,
    result.pullback_eq⟩

/-- The source word in replay order, including a star if the opposite corner was absent. -/
def PlaneInteriorPivot.sourceWord {s : SynchronizedInput} {axis : Fin planeFan.rays.size}
    (p : s.PlaneInteriorPivot axis) : List Move :=
  p.prepared.sourceWord ++ [.mutate p.pivot.center.val]

/-- The plane pivot replays its preparation and the certified interior mutation. -/
theorem PlaneInteriorPivot.advances {s : SynchronizedInput} {axis : Fin planeFan.rays.size}
    (p : s.PlaneInteriorPivot axis) :
    s.Advances p.sourceWord p.prepared.targetWord p.synchronized.synchronized := by
  have step := p.prepared.synchronized.mutateSource_advances p.pivot.mutation_eq
  have result := p.prepared.advances.append step
  change s.Advances (p.prepared.sourceWord ++ [.mutate p.pivot.center.val]) p.prepared.targetWord
    (p.prepared.synchronized.mutateSource p.pivot.mutation.auxiliaryPullback).synchronized
  simpa only [PreparedRoot.sourceWord, PreparedRoot.targetWord, List.append_nil] using result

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
  ⟨prepared, PlaneInteriorMutation.compute prepared.sourcePath k hk⟩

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
    let goal := pivot.pullback (planePathClass pivot.prepared.target pivot.prepared.targetPath 1 (fun _ => 0) (fun _ => 0))
    let b := (hirzebruchPathCoefficients pivot.pivot.mutation.shape 0 (planePivotFrame axis)
      pivot.pivot.sourcePath.val goal).sectionCoeff
    0 < b ∧ 3 * b < 2 * planeDegree s.sourceSide.target.shape source (s.goalClass target) := by
  let pivot := s.planeInteriorPivot source target axis i hi
  let prepared := pivot.prepared
  let H := prepared.synchronized.goalClass prepared.targetPath
  have square := planeLinePullback_square prepared.pullback prepared.preservesPairing prepared.targetPath
  have preserved (family : ∀ r, planeFan.Coordinates r) :=
    s.prepareRoot_pairing source target (planeOppositeEdge axis) family (fun r => planeClass r 1 (fun _ => 0))
  have decrease := pivot.pivot.degreeDecreases_of_basePairing source (s.goalClass target) H i
    (prepared.labelIndex_val i) square (fun family => by
      have pair := preserved family
      dsimp only at pair
      rw [← planePathClass_line_eq_pullback, ← planePathClass_line_eq_pullback] at pair
      exact pair) large high
  dsimp only
  unfold PlaneInteriorPivot.pullback
  rw [sourceMutationPullback_apply]
  exact decrease

end ClusterFactorization.Boundary.SynchronizedInput

namespace ClusterFactorization.Boundary.AlignedSynchronization

open Descent

/-- The synchronized preparation and certified mutation of an interior plane pivot. -/
structure PlaneInteriorPivot {input : StructuralInput} (s : AlignedSynchronization input)
    (axis : Fin planeFan.rays.size) where
  prepared : s.PreparedRoot planeFan planeFan (planeOppositeEdge axis)
  pivot : PlaneInteriorMutation prepared.source axis prepared.sourcePath

namespace PlaneInteriorPivot

variable {input : StructuralInput} {s : AlignedSynchronization input} {axis : Fin planeFan.rays.size}
  (out : s.PlaneInteriorPivot axis)

/-- Replay the mutation after the opposite corner has been prepared. -/
def synchronized : AlignedSynchronization input :=
  out.prepared.synchronized.mutateSource out.pivot.mutation_eq

/-- The actual mutated source is the one computed by the certified mutation. -/
theorem source_shape : out.synchronized.source.action.val.target.shape = out.pivot.mutation.shape :=
  out.synchronized.source.shape

/-- The ruled refinement of the actual mutated source. -/
def sourcePath : Fan.StarPath (planePivotBase axis) out.synchronized.source.action.val.target.shape.fan :=
  (out.pivot.sourcePath.val.toEndpoint (congrArg PresentationShape.fan out.source_shape).symm).val

/-- The target remains a plane refinement after the paired preparation and the source mutation. -/
def targetPath : Fan.StarPath planeFan out.synchronized.target.action.val.target.shape.fan :=
  out.prepared.targetPath

/-- Read the new ruled degree in the synchronized presentation. -/
theorem sectionCoeff_eq (marking : input.HasIdentityMarking) :
    let s := out.synchronized
    (hirzebruchPathCoefficients _ 0 (planePivotFrame axis) out.sourcePath (s.goalClass marking out.targetPath)).sectionCoeff =
      (hirzebruchPathCoefficients _ 0 (planePivotFrame axis) out.pivot.sourcePath.val
        (out.pivot.certificate.equivalence.symm (out.prepared.synchronized.goalClass marking out.prepared.targetPath))).sectionCoeff := by
  have transport {p q : PresentationShape} (same : p = q)
      (path : Fan.StarPath (planePivotBase axis) q.fan) (x : p.LatticeCoordinates) :
      (hirzebruchPathCoefficients p 0 (planePivotFrame axis)
        (path.toEndpoint (congrArg PresentationShape.fan same).symm).val x).sectionCoeff =
      (hirzebruchPathCoefficients q 0 (planePivotFrame axis) path (same ▸ x)).sectionCoeff := by
    subst q
    rfl
  have goal := out.prepared.synchronized.goalClass_mutateSource marking out.pivot.mutation_eq out.prepared.targetPath
  have eq := transport out.source_shape out.pivot.sourcePath.val
    (out.synchronized.goalClass marking out.targetPath)
  exact eq.trans (congrArg (fun x =>
    (hirzebruchPathCoefficients _ 0 (planePivotFrame axis) out.pivot.sourcePath.val x).sectionCoeff) goal)

end PlaneInteriorPivot

/-- Prepare the opposite corner, then mutate at the retained plane label. -/
def planeInteriorPivot {input : StructuralInput} (s : AlignedSynchronization input)
    (source : Fan.StarPath planeFan s.source.action.val.target.shape.fan)
    (target : Fan.StarPath planeFan s.target.action.val.target.shape.fan)
    (axis : Fin planeFan.rays.size) (i : Fin s.source.action.val.target.shape.labels.size)
    (hi : s.source.action.val.target.shape.charge i = planeFan.rays[axis]) : s.PlaneInteriorPivot axis :=
  let prepared := s.prepareRoot source target (planeOppositeEdge axis)
  let k := prepared.labelIndex i
  ⟨prepared, PlaneInteriorMutation.compute prepared.sourcePath k ((prepared.preservesCharges i).trans hi)⟩

/-- The pivot strictly lowers the weighted degree on the actual synchronized state. -/
theorem planeInteriorPivot_decreases {input : StructuralInput} (s : AlignedSynchronization input)
    (marking : input.HasIdentityMarking)
    (source : Fan.StarPath planeFan s.source.action.val.target.shape.fan)
    (target : Fan.StarPath planeFan s.target.action.val.target.shape.fan)
    (axis : Fin planeFan.rays.size) (i : Fin s.source.action.val.target.shape.labels.size)
    (hi : s.source.action.val.target.shape.charge i = planeFan.rays[axis])
    (large : 1 < planeDegree _ source (s.goalClass marking target))
    (high : planeDegree _ source (s.goalClass marking target) <
      3 * centerMultiplicity _ source (s.goalClass marking target) (.inr i)) :
    let out := s.planeInteriorPivot source target axis i hi
    let current := out.synchronized
    let b := (hirzebruchPathCoefficients _ 0 (planePivotFrame axis) out.sourcePath
      (current.goalClass marking out.targetPath)).sectionCoeff
    0 < b ∧ 3 * b < 2 * planeDegree _ source (s.goalClass marking target) := by
  let out := s.planeInteriorPivot source target axis i hi
  let prepared := out.prepared
  let w := prepared.synchronized
  let H := w.goalClass marking prepared.targetPath
  have square := planeLinePullback_square _ (w.pullback_pairing marking) prepared.targetPath
  have preserved (family : ∀ r, planeFan.Coordinates r) :=
    s.prepareRoot_pairing marking source target (planeOppositeEdge axis) family (fun r => planeClass r 1 (fun _ => 0))
  have decrease := out.pivot.degreeDecreases_of_basePairing source (s.goalClass marking target) H i
    (prepared.labelIndex_val i) square (fun family => by
      have pair := preserved family
      dsimp only at pair
      rw [← planePathClass_line_eq_pullback, ← planePathClass_line_eq_pullback] at pair
      exact pair) large high
  dsimp only
  rw [out.sectionCoeff_eq marking]
  exact decrease

end ClusterFactorization.Boundary.AlignedSynchronization
