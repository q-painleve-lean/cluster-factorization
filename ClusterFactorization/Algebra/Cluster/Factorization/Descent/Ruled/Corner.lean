/-
Copyright (c) 2026 The ClusterFactorization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ClusterFactorization contributors
-/

module

public import ClusterFactorization.Algebra.Cluster.Factorization.Descent.Ruled.State
public import ClusterFactorization.Geometry.Toric.Algebraic.Lattice.StarSubdivision.Frame
public import ClusterFactorization.Geometry.Toric.Algebraic.Lattice.StarSubdivision.Order

import ClusterFactorization.Algebra.Cluster.Factorization.Descent.Ruled.Fiber
import Mathlib.Data.Multiset.MapFold

/-! # Changing a ruled base at a section corner -/

public section

namespace ClusterFactorization.Descent

/-- The neighboring fiber immediately before or after the chosen section. -/
inductive SectionNeighbor
  | before
  | after
  deriving DecidableEq

namespace HirzebruchSection

/-- The chosen corner in the old ruled base. -/
@[expose] def cornerEdge {k : ℕ} (side : HirzebruchSection k) : SectionNeighbor → Fin (hirzebruchFan k).rays.size
  | .before => (finRotate _).symm side.ray
  | .after => side.ray

/-- Read which neighboring fiber meets a selected proper corner of a given section. -/
def neighborAt {k : ℕ} (side : HirzebruchSection k) {base actual : Fan}
    (marking : Fan.FrameChange (hirzebruchFan k) base)
    {source : Fan.StarPath base actual} {i : Fin source.edges.length} (first : source.CornerFirst i)
    (incident : source.rayIncidence (marking.rays side.ray) i ≠ 0) :
    {n : SectionNeighbor // first.edge = marking.rays (side.cornerEdge n)} := by
  let u := marking.rays side.ray
  by_cases h : first.edge = u
  · exact ⟨.after, h⟩
  · rw [first.incidence_eq, base.starEndpointCoefficient_ne_zero_iff] at incident
    have front := incident.resolve_left (Ne.symm h)
    refine ⟨.before, ?_⟩
    change first.edge = marking.rays ((finRotate _).symm side.ray)
    rw [marking.pred_eq]
    exact (Equiv.eq_symm_apply _).mpr front.symm

/-- The corner that restores the old fiber in the new ruled base. -/
@[expose] def inverseCornerEdge {k : ℕ} (side : HirzebruchSection k) :
    SectionNeighbor → Fin (hirzebruchFan side.nextIndex).rays.size
  | .before => (finRotate 4).symm ((finRotate 4).symm (side.ray : Fin 4))
  | .after => finRotate 4 (side.ray : Fin 4)

/-- The marked new base and its common star with the old reference base. -/
structure CornerFrame {k : ℕ} (side : HirzebruchSection k) (neighbor : SectionNeighbor) where
  fan : Fan
  marking : Fan.FrameChange (hirzebruchFan side.nextIndex) fan
  common : fan.starSubdivide (marking.rays (side.inverseCornerEdge neighbor)) =
    (hirzebruchFan k).starSubdivide (side.cornerEdge neighbor)

/-- Replace a neighboring fiber by the sum that is inserted at the section. -/
def cornerFrame {k : ℕ} (side : HirzebruchSection k) (neighbor : SectionNeighbor) : side.CornerFrame neighbor := by
  cases side with
  | negative k =>
    cases neighbor with
    | before =>
      refine ⟨hirzebruchFan (k + 1), .refl _, ?_⟩
      apply Fan.ext
      apply Array.toList_inj.mp
      rw [Fan.starSubdivide_toList, Fan.starSubdivide_toList]
      rw [Fan.FrameChange.refl_rays]
      -- Evaluate both lists since the old star inserts across the cyclic wrap, and the inverse star does not.
      change [(1, 0), (0, 1), (-1, 0), (-1, 0) + (((k + 1 : ℕ) : ℤ), -1), (((k + 1 : ℕ) : ℤ), -1)] =
        [(1, 0), (0, 1), (-1, 0), ((k : ℤ), -1), ((k : ℤ), -1) + (1, 0)]
      simp [Nat.cast_add, Prod.add_def]
    | after =>
      let u : ℤ × ℤ := (1, 0)
      let v : ℤ × ℤ := (1, 1)
      have h : rayDet u v = 1 := by decide +revert
      refine ⟨hirzebruchFanFromBasis u v (k + 1) h, hirzebruchFrameFromBasis u v _ h, ?_⟩
      apply Fan.ext
      apply Array.toList_inj.mp
      rw [Fan.starSubdivide_toList, Fan.starSubdivide_toList]
      -- Evaluate the ordered rays in the chosen bases to compare the different insertion positions.
      change [(1, 0), (1, 1), (1, 1) + (-1, 0), (-1, 0), (((k + 1 : ℕ) : ℤ) • (1, 0) - (1, 1) : ℤ × ℤ)] =
        [(1, 0), (1, 0) + (0, 1), (0, 1), (-1, 0), ((k : ℤ), -1)]
      simp [Nat.cast_add, Prod.add_def]
  | positive k =>
    cases neighbor with
    | before =>
      let u : ℤ × ℤ := (1, 0)
      let v : ℤ × ℤ := (-1, 1)
      have h : rayDet u v = 1 := by decide +revert
      refine ⟨hirzebruchFanFromBasis u v k h, hirzebruchFrameFromBasis u v _ h, ?_⟩
      apply Fan.ext
      apply Array.toList_inj.mp
      rw [Fan.starSubdivide_toList, Fan.starSubdivide_toList]
      -- Evaluate the rays to express the new fiber and the inverse insertion in the old basis.
      change [(1, 0), (1, 0) + (-1, 1), (-1, 1), (-1, 0), ((k : ℤ) • (1, 0) - (-1, 1) : ℤ × ℤ)] =
        [(1, 0), (0, 1), (0, 1) + (-1, 0), (-1, 0), (((k + 1 : ℕ) : ℤ), -1)]
      simp [Nat.cast_add, Prod.add_def]
    | after =>
      refine ⟨hirzebruchFan k, .refl _, ?_⟩
      apply Fan.ext
      apply Array.toList_inj.mp
      rw [Fan.starSubdivide_toList, Fan.starSubdivide_toList]
      rw [Fan.FrameChange.refl_rays]
      -- Evaluate both lists since the inverse star inserts across the cyclic wrap, and the old star does not.
      change [(1, 0), (0, 1), (-1, 0), ((k : ℤ), -1), ((k : ℤ), -1) + (1, 0)] =
        [(1, 0), (0, 1), (-1, 0), (-1, 0) + (((k + 1 : ℕ) : ℤ), -1), (((k + 1 : ℕ) : ℤ), -1)]
      simp [Nat.cast_add, Prod.add_def]

private theorem cornerFrame_negative_before_rays (k : ℕ) :
    ((HirzebruchSection.negative k).cornerFrame .before).marking.rays =
      Equiv.refl (Fin (hirzebruchFan (k + 1)).rays.size) :=
  Fan.FrameChange.refl_rays _

private theorem cornerFrame_positive_after_rays (k : ℕ) :
    ((HirzebruchSection.positive k).cornerFrame .after).marking.rays =
      Equiv.refl (Fin (hirzebruchFan k).rays.size) :=
  Fan.FrameChange.refl_rays _

/-- The marked fiber incident with the selected corner. -/
def cornerFiberRay {k : ℕ} (side : HirzebruchSection k) :
    SectionNeighbor → Fin (hirzebruchFan k).rays.size
  | .before => side.cornerEdge .before
  | .after => finRotate _ side.ray

@[simp] theorem cornerFiberRay_after {k : ℕ} (side : HirzebruchSection k) :
    side.cornerFiberRay .after = finRotate _ side.ray := (rfl)

/-- The marked pivot fiber is one of the two fiber rays. -/
theorem cornerFiberRay_isFiber {k : ℕ} (side : HirzebruchSection k) (neighbor : SectionNeighbor) :
    side.cornerFiberRay neighbor = (1 : Fin 4) ∨ side.cornerFiberRay neighbor = (3 : Fin 4) := by
  cases side <;> cases neighbor
  · exact Or.inr rfl
  · exact Or.inl rfl
  · exact Or.inl rfl
  · exact Or.inr rfl

private theorem cornerFiberEndpoint_eq_one {k : ℕ} (side : HirzebruchSection k)
    (neighbor : SectionNeighbor) :
    (hirzebruchFan k).starEndpointCoefficient (side.cornerEdge neighbor) (side.cornerFiberRay neighbor) = 1 := by
  cases side <;> cases neighbor <;> rfl

private theorem section_ne_cornerFiber {k : ℕ} (side : HirzebruchSection k)
    (neighbor : SectionNeighbor) : (side.ray : Fin 4) ≠ side.cornerFiberRay neighbor := by
  cases side <;> cases neighbor <;>
    first | exact (by decide : (0 : Fin 4) ≠ 3) | exact (by decide : (0 : Fin 4) ≠ 1) |
      exact (by decide : (2 : Fin 4) ≠ 1) | exact (by decide : (2 : Fin 4) ≠ 3)

private theorem sectionInverseEndpoint_eq_zero {k : ℕ} (side : HirzebruchSection k) (neighbor : SectionNeighbor) :
    let model := side.cornerFrame neighbor
    let inv := model.marking.rays (side.inverseCornerEdge neighbor)
    model.fan.starEndpointCoefficient inv (model.marking.rays (side.ray : Fin 4)) = 0 := by
  dsimp only
  cases side <;> cases neighbor <;>
    first | rfl | (erw [cornerFrame_negative_before_rays]; rfl) |
      (erw [cornerFrame_positive_after_rays]; rfl)

private theorem cornerFiber_eq {k : ℕ} (side : HirzebruchSection k) (neighbor : SectionNeighbor) (r : ℕ) :
    (hirzebruchFan k).toricBoundary r (side.cornerFiberRay neighbor) =
      (hirzebruchFan k).toricBoundary r (hirzebruchFiberRay k) := by
  cases side <;> cases neighbor <;> first | rfl | apply hirzebruchFiber_eq_next

private theorem castToric {f g : Fan} (h : f = g) (r : ℕ) (i : Fin f.rays.size) :
    (h ▸ f.toricBoundary r i : g.Coordinates r) =
      g.toricBoundary r (finCongr (congrArg (fun fan : Fan => fan.rays.size) h) i) := by
  cases h
  rfl

private theorem inverseCornerPosition_eq {k : ℕ} (side : HirzebruchSection k) (neighbor : SectionNeighbor) :
    let f := hirzebruchFan k
    let model := side.cornerFrame neighbor
    let inv := model.marking.rays (side.inverseCornerEdge neighbor)
    finCongr (congrArg (fun fan : Fan => fan.rays.size) model.common)
      (model.fan.starSubdivideInserted inv) =
        f.starSubdivideLift (side.cornerEdge neighbor) (side.cornerFiberRay neighbor) := by
  dsimp only
  apply Fin.ext
  simp only [finCongr_apply, Fin.val_cast, Fan.starSubdivideInserted_val, Fan.starSubdivideLift_val]
  cases side <;> cases neighbor <;>
    first | rfl | (erw [cornerFrame_negative_before_rays]; rfl) |
      (erw [cornerFrame_positive_after_rays]; rfl)

private theorem inverseCornerBaseClass {k : ℕ} (side : HirzebruchSection k) (neighbor : SectionNeighbor) (r : ℕ) :
    let f := hirzebruchFan k
    let edge := side.cornerEdge neighbor
    let model := side.cornerFrame neighbor
    let inv := model.marking.rays (side.inverseCornerEdge neighbor)
    (model.common ▸ (model.fan.starSubdivide inv).toricBoundary r (model.fan.starSubdivideInserted inv) :
      (f.starSubdivide edge).Coordinates r) =
      f.starPullback edge r (f.toricBoundary r (hirzebruchFiberRay k)) -
        (f.starSubdivide edge).toricBoundary r (f.starSubdivideInserted edge) := by
  let f := hirzebruchFan k
  let edge := side.cornerEdge neighbor
  let model := side.cornerFrame neighbor
  let inv := model.marking.rays (side.inverseCornerEdge neighbor)
  let j := side.cornerFiberRay neighbor
  have atEnd : f.starEndpointCoefficient edge j = 1 := side.cornerFiberEndpoint_eq_one neighbor
  dsimp only
  rw [castToric, side.inverseCornerPosition_eq neighbor, ← side.cornerFiber_eq neighbor r,
    Fan.starPullback_toricBoundary]
  change _ = _ + f.starEndpointCoefficient edge j • _ - _
  rw [atEnd, one_smul, add_sub_cancel_right]

private theorem unchangedLift_eq {k : ℕ} (side : HirzebruchSection k) (neighbor : SectionNeighbor)
    (j : Fin 4) (hj : j ≠ side.cornerFiberRay neighbor) :
    let f := hirzebruchFan k
    let model := side.cornerFrame neighbor
    let inv := model.marking.rays (side.inverseCornerEdge neighbor)
    finCongr (congrArg (fun fan : Fan => fan.rays.size) model.common)
      (model.fan.starSubdivideLift inv (model.marking.rays j)) =
        f.starSubdivideLift (side.cornerEdge neighbor) j := by
  dsimp only
  apply Fin.ext
  simp only [finCongr_apply, Fin.val_cast, Fan.starSubdivideLift_val]
  cases side <;> cases neighbor <;> fin_cases j <;>
    (try first | erw [cornerFrame_negative_before_rays] | erw [cornerFrame_positive_after_rays]) <;>
    first | rfl | exact (hj rfl).elim

private theorem sectionBaseClass {k : ℕ} (side : HirzebruchSection k) (neighbor : SectionNeighbor) (r : ℕ) :
    let f := hirzebruchFan k
    let edge := side.cornerEdge neighbor
    let model := side.cornerFrame neighbor
    let inv := model.marking.rays (side.inverseCornerEdge neighbor)
    (model.common ▸ model.fan.starPullback inv r
      (model.fan.toricBoundary r (model.marking.rays (side.ray : Fin 4))) :
      (f.starSubdivide edge).Coordinates r) =
      f.starPullback edge r (f.toricBoundary r side.ray) -
        (f.starSubdivide edge).toricBoundary r (f.starSubdivideInserted edge) := by
  let f := hirzebruchFan k
  let edge := side.cornerEdge neighbor
  let model := side.cornerFrame neighbor
  let inv := model.marking.rays (side.inverseCornerEdge neighbor)
  let j : Fin 4 := side.ray
  have notFiber : j ≠ side.cornerFiberRay neighbor := side.section_ne_cornerFiber neighbor
  have oldCoeff : f.starEndpointCoefficient edge j = 1 := by
    cases side <;> cases neighbor <;> rfl
  have newCoeff : model.fan.starEndpointCoefficient inv (model.marking.rays j) = 0 :=
    side.sectionInverseEndpoint_eq_zero neighbor
  dsimp only
  rw [Fan.starPullback_toricBoundary, Fan.starPullback_toricBoundary]
  change (model.common ▸ (_ + model.fan.starEndpointCoefficient inv (model.marking.rays j) • _) :
      (f.starSubdivide edge).Coordinates r) = _ + f.starEndpointCoefficient edge j • _ - _
  rw [newCoeff, zero_smul, add_zero, castToric, side.unchangedLift_eq neighbor j notFiber,
    oldCoeff, one_smul, add_sub_cancel_right]

private def otherFiberRay {k : ℕ} (side : HirzebruchSection k) (neighbor : SectionNeighbor) : Fin 4 :=
  finRotate 4 (finRotate 4 (side.cornerFiberRay neighbor : Fin 4))

private theorem toricEitherFiber_eq (k r : ℕ) (j : Fin 4) (hj : j = 1 ∨ j = 3) :
    (hirzebruchFan k).toricBoundary r j = (hirzebruchFan k).toricBoundary r (hirzebruchFiberRay k) := by
  rcases hj with rfl | rfl
  · exact hirzebruchFiber_eq_next k r
  · rfl

private theorem fiberBaseClass {k : ℕ} (side : HirzebruchSection k) (neighbor : SectionNeighbor) (r : ℕ) :
    let f := hirzebruchFan k
    let edge := side.cornerEdge neighbor
    let model := side.cornerFrame neighbor
    let inv := model.marking.rays (side.inverseCornerEdge neighbor)
    (model.common ▸ model.fan.starPullback inv r
      (model.fan.toricBoundary r (model.marking.rays (hirzebruchFiberRay side.nextIndex))) :
      (f.starSubdivide edge).Coordinates r) =
      f.starPullback edge r (f.toricBoundary r (hirzebruchFiberRay k)) := by
  let f := hirzebruchFan k
  let edge := side.cornerEdge neighbor
  let model := side.cornerFrame neighbor
  let inv := model.marking.rays (side.inverseCornerEdge neighbor)
  let j := side.otherFiberRay neighbor
  have notChosen : j ≠ side.cornerFiberRay neighbor := by
    cases side <;> cases neighbor <;>
      first | exact (by decide : (1 : Fin 4) ≠ 3) | exact (by decide : (3 : Fin 4) ≠ 1)
  have either : j = 1 ∨ j = 3 := by
    cases side <;> cases neighbor <;> first | exact Or.inl rfl | exact Or.inr rfl
  have oldF := toricEitherFiber_eq k r j either
  have newF := congrArg (model.marking.coordinates r) (toricEitherFiber_eq side.nextIndex r j either)
  have nF : model.fan.toricBoundary r (model.marking.rays j) =
      model.fan.toricBoundary r (model.marking.rays (hirzebruchFiberRay side.nextIndex)) :=
    (model.marking.coordinates_toricBoundary r (show Fin (hirzebruchFan side.nextIndex).rays.size from j)).symm.trans
      (newF.trans (model.marking.coordinates_toricBoundary r _))
  have oldCoeff : f.starEndpointCoefficient edge j = 0 := by cases side <;> cases neighbor <;> rfl
  have newCoeff : model.fan.starEndpointCoefficient inv (model.marking.rays j) = 0 := by
    dsimp only [model, inv]
    cases side <;> cases neighbor <;>
      first | rfl | (erw [cornerFrame_negative_before_rays]; rfl) |
      (erw [cornerFrame_positive_after_rays]; rfl)
  dsimp only
  rw [← oldF, ← nF]
  change (model.common ▸ model.fan.starPullback inv r (model.fan.toricBoundary r (model.marking.rays j)) :
      (f.starSubdivide edge).Coordinates r) = f.starPullback edge r (f.toricBoundary r j)
  rw [model.fan.starPullback_toricBoundary inv (model.marking.rays j) r,
    f.starPullback_toricBoundary edge (show Fin f.rays.size from j) r]
  change (model.common ▸ (_ + model.fan.starEndpointCoefficient inv (model.marking.rays j) • _) :
      (f.starSubdivide edge).Coordinates r) = _ + f.starEndpointCoefficient edge j • _
  simp only [newCoeff, oldCoeff, zero_smul, add_zero]
  exact (castToric model.common r (model.fan.starSubdivideLift inv (model.marking.rays j))).trans
    (congrArg ((f.starSubdivide edge).toricBoundary r) (side.unchangedLift_eq neighbor j notChosen))

end HirzebruchSection

end ClusterFactorization.Descent

namespace ClusterFactorization.Descent

namespace HirzebruchSection

variable {k : ℕ} {base actual : Fan}
  (side : HirzebruchSection k) (neighbor : SectionNeighbor)
  (marking : Fan.FrameChange (hirzebruchFan k) base)
  {source : Fan.StarPath base actual} {i : Fin source.edges.length}
  (first : source.CornerFirst i)
  (edge : first.edge = marking.rays (side.cornerEdge neighbor))

private def commonFrame :
    Fan.FrameChange
      ((side.cornerFrame neighbor).fan.starSubdivide
        ((side.cornerFrame neighbor).marking.rays (side.inverseCornerEdge neighbor)))
      (base.starSubdivide first.edge) :=
  (side.cornerFrame neighbor).common.symm ▸
    (congrArg base.starSubdivide edge.symm ▸ marking.star (side.cornerEdge neighbor) :
      Fan.FrameChange ((hirzebruchFan k).starSubdivide (side.cornerEdge neighbor))
        (base.starSubdivide first.edge))

private theorem commonRayLift (u : Fin 4) (hu : u ≠ side.cornerFiberRay neighbor) :
    let model := side.cornerFrame neighbor
    let inv := model.marking.rays (side.inverseCornerEdge neighbor)
    (side.commonFrame neighbor marking first edge).rays
      (model.fan.starSubdivideLift inv (model.marking.rays u)) =
      base.starSubdivideLift first.edge (marking.rays u) := by
  let model := side.cornerFrame neighbor
  let inv := model.marking.rays (side.inverseCornerEdge neighbor)
  let ref := hirzebruchFan k
  let j := side.cornerEdge neighbor
  let old := marking.star j
  let left := model.fan.starSubdivideLift inv (model.marking.rays u)
  have move := old.rays_cast model.common (congrArg base.starSubdivide edge.symm) left
  have h := side.unchangedLift_eq neighbor u hu
  change finCongr (congrArg (fun fan : Fan => fan.rays.size) model.common) left =
    ref.starSubdivideLift j u at h
  have lift : old.rays (ref.starSubdivideLift j u) =
      base.starSubdivideLift (marking.rays j) (marking.rays u) :=
    marking.star_rays_lift j u
  rw [h, lift] at move
  have carry {a b : Fin base.rays.size} (eq : a = b) :
      finCongr (congrArg (fun fan : Fan => fan.rays.size) (congrArg base.starSubdivide eq))
        (base.starSubdivideLift a (marking.rays u)) =
      base.starSubdivideLift b (marking.rays u) := by
    cases eq
    rfl
  exact move.trans (carry edge.symm)

/-- Absorb the selected ruled corner and prepend the inverse corner.
The actual terminal fan has the same rays and labeling, in its original frame. -/
def rebaseCorner : RuledRefinement side.nextIndex actual :=
  let model := side.cornerFrame neighbor
  let e := side.commonFrame neighbor marking first edge
  let moved := first.remaining.reindexTo e.symm
  ⟨model.fan, model.marking,
    ⟨moved.fan, .cons (model.marking.rays (side.inverseCornerEdge neighbor)) moved.refinement, moved.frame.symm⟩⟩

/-- Every marked ray other than the pivot fiber keeps its strict transform in the original actual fan. -/
theorem rebaseCorner_rayPosition (j : Fin 4) (hj : j ≠ side.cornerFiberRay neighbor) :
    let next := side.rebaseCorner neighbor marking first edge
    next.view.frame.rays (next.view.path.rayPosition (next.marking.rays j)) =
      source.rayPosition (marking.rays j) := by
  let e := side.commonFrame neighbor marking first edge
  let moved := first.remaining.reindexTo e.symm
  let model := side.cornerFrame neighbor
  let inv := model.marking.rays (side.inverseCornerEdge neighbor)
  let u := model.fan.starSubdivideLift inv (model.marking.rays j)
  let v := base.starSubdivideLift first.edge (marking.rays j)
  have sameRay : e.rays u = v := side.commonRayLift neighbor marking first edge j hj
  have hv : e.symm.rays v = u := by
    rw [e.symm_rays, ← sameRay, e.rays.symm_apply_apply]
  have follow := first.remaining.reindexTo_rayPosition e.symm v
  change moved.frame.rays (first.remaining.rayPosition v) = moved.refinement.rayPosition (e.symm.rays v) at follow
  rw [hv] at follow
  have original : first.remaining.rayPosition v = source.rayPosition (marking.rays j) := by
    apply actual.ray_index_injective
    exact ((first.remaining.rayPosition_ray v).trans
      (base.starSubdivide_get_lift first.edge (marking.rays j))).trans
        (source.rayPosition_ray (marking.rays j)).symm
  dsimp only
  change moved.frame.symm.rays
    ((Fan.StarPath.cons inv moved.refinement).rayPosition (model.marking.rays j)) = _
  rw [Fan.StarPath.rayPosition_cons]
  change moved.frame.symm.rays (moved.refinement.rayPosition u) = _
  rw [moved.frame.symm_rays, ← follow, moved.frame.rays.symm_apply_apply]
  exact original

/-- Replacing the chosen center by its inverse preserves the number of corners. -/
theorem rebaseCorner_length :
    (side.rebaseCorner neighbor marking first edge).view.path.edges.length = source.edges.length :=
  let moved := first.remaining.reindexTo (side.commonFrame neighbor marking first edge).symm
  (congrArg Nat.succ moved.length_eq).trans first.length_eq

/-- Index of the prepended inverse corner. -/
def rebaseCorner_inverseIndex : Fin (side.rebaseCorner neighbor marking first edge).view.path.edges.length :=
  finCongr (side.rebaseCorner_length neighbor marking first edge).symm (finCongr first.length_eq 0)

/-- The inverse corner is proper because it is the first center of the rebased path. -/
theorem rebaseCorner_inverse_proper :
    let next := side.rebaseCorner neighbor marking first edge
    ∀ j : Fin next.view.path.edges.length,
      next.view.path.cornerIncidence j (side.rebaseCorner_inverseIndex neighbor marking first edge) = 0 := by
  intro next j
  exact next.view.path.cornerIncidence_eq_zero j _ (Nat.zero_le j.val)

include first edge in
/-- The selected old corner lies on the pivot fiber. -/
theorem rebaseCorner_selectedFiberIncidence :
    source.rayIncidence (marking.rays (side.cornerFiberRay neighbor)) i = 1 := by
  rw [first.incidence_eq, edge]
  simpa only [Fan.starEndpointCoefficient, ← marking.succ_eq, marking.rays.injective.eq_iff] using
    side.cornerFiberEndpoint_eq_one neighbor

/-- The first new corner lies on the marked fiber of the selected old corner. -/
theorem rebaseCorner_inverseFiberIncidence :
    let next := side.rebaseCorner neighbor marking first edge
    next.view.path.rayIncidence (next.marking.rays (side.cornerFiberRay neighbor : Fin 4))
      (side.rebaseCorner_inverseIndex neighbor marking first edge) = 1 := by
  let model := side.cornerFrame neighbor
  let inv := model.marking.rays (side.inverseCornerEdge neighbor)
  let moved := first.remaining.reindexTo (side.commonFrame neighbor marking first edge).symm
  have idx : side.rebaseCorner_inverseIndex neighbor marking first edge =
      (show Fin (moved.refinement.edges.length + 1) from 0) := Fin.ext rfl
  dsimp only
  change (Fan.StarPath.cons inv moved.refinement).rayIncidence
    (model.marking.rays (side.cornerFiberRay neighbor : Fin 4)) _ = 1
  rw [idx, Fan.StarPath.rayIncidence_cons_zero]
  dsimp only [model, inv]
  cases side <;> cases neighbor <;>
    first | rfl | (erw [cornerFrame_negative_before_rays]; rfl) |
      (erw [cornerFrame_positive_after_rays]; rfl)

/-- Each other corner retains its class at the corresponding tail position. -/
theorem rebaseCorner_oldCorner (r : ℕ) (j : Fin first.remaining.edges.length) :
    let next := side.rebaseCorner neighbor marking first edge
    let index := finCongr (side.rebaseCorner_length neighbor marking first edge).symm
      (finCongr first.length_eq j.succ)
    next.view.frame.coordinates r (next.view.path.cornerExceptional r index) =
      source.cornerExceptional r (first.remainingIndex j) := by
  let model := side.cornerFrame neighbor
  let e := side.commonFrame neighbor marking first edge
  let moved := first.remaining.reindexTo e.symm
  let inv := model.marking.rays (side.inverseCornerEdge neighbor)
  let path := Fan.StarPath.cons inv moved.refinement
  have idx : finCongr (side.rebaseCorner_length neighbor marking first edge).symm
      (finCongr first.length_eq j.succ) = (finCongr moved.length_eq.symm j).succ := by
    apply Fin.ext
    rfl
  have hh := first.remaining.reindexTo_corner e.symm r j
  change moved.frame.coordinates r (first.remaining.cornerExceptional r j) =
    moved.refinement.cornerExceptional r (finCongr moved.length_eq.symm j) at hh
  dsimp only
  rw [idx]
  change moved.frame.symm.coordinates r (path.cornerExceptional r _) = _
  rw [Fan.StarPath.cornerExceptional_cons_succ, ← hh, ← moved.frame.coordinates_symm,
    LinearEquiv.symm_apply_apply, first.remainingExceptional_eq]

/-- Retained corners keep their incidence with every unchanged marked ray. -/
theorem rebaseCorner_remainingRayIncidence (u : Fin 4) (hu : u ≠ side.cornerFiberRay neighbor)
    (j : Fin first.remaining.edges.length) :
    let next := side.rebaseCorner neighbor marking first edge
    let index := finCongr (side.rebaseCorner_length neighbor marking first edge).symm
      (finCongr first.length_eq j.succ)
    next.view.path.rayIncidence (next.marking.rays u) index =
      source.rayIncidence (marking.rays u) (first.remainingIndex j) := by
  let next := side.rebaseCorner neighbor marking first edge
  let index := finCongr (side.rebaseCorner_length neighbor marking first edge).symm
    (finCongr first.length_eq j.succ)
  let selected := next.marking.rays u
  let E := next.view.path.cornerExceptional 0 index
  let D := next.view.fan.toricBoundary 0 (next.view.path.rayPosition selected)
  have strict : next.view.frame.coordinates 0 D =
      actual.toricBoundary 0 (source.rayPosition (marking.rays u)) := by
    dsimp only [D]
    rw [next.view.frame.coordinates_toricBoundary]
    exact congrArg (actual.toricBoundary 0) (side.rebaseCorner_rayPosition neighbor marking first edge u hu)
  have h := next.view.frame.coordinates_pairing 0 E D
  change (actual.gram 0).toBilin' (next.view.frame.coordinates 0 E)
    (next.view.frame.coordinates 0 D) = (next.view.fan.gram 0).toBilin' E D at h
  have corner := side.rebaseCorner_oldCorner neighbor marking first edge 0 j
  change next.view.frame.coordinates 0 E = _ at corner
  rw [corner, strict] at h
  rw [source.pairing_corner_toric_ray] at h
  have hd := next.view.path.pairing_corner_toric_ray 0 selected index
  exact hd.symm.trans h.symm

/-- The inverse corner misses the fiber that was left in place by the pivot. -/
theorem rebaseCorner_inverseOffFiber (u : Fin 4) (fiber : u = 1 ∨ u = 3)
    (other : u ≠ side.cornerFiberRay neighbor) :
    let next := side.rebaseCorner neighbor marking first edge
    next.view.path.rayIncidence (next.marking.rays u)
      (side.rebaseCorner_inverseIndex neighbor marking first edge) = 0 := by
  let model := side.cornerFrame neighbor
  let inv := model.marking.rays (side.inverseCornerEdge neighbor)
  let moved := first.remaining.reindexTo (side.commonFrame neighbor marking first edge).symm
  have idx : side.rebaseCorner_inverseIndex neighbor marking first edge =
      (show Fin (moved.refinement.edges.length + 1) from 0) := Fin.ext rfl
  change (Fan.StarPath.cons inv moved.refinement).rayIncidence (model.marking.rays u) _ = 0
  rw [idx, Fan.StarPath.rayIncidence_cons_zero]
  dsimp only [model, inv]
  rcases fiber with rfl | rfl <;> cases side <;> cases neighbor <;>
    (try first | erw [cornerFrame_negative_before_rays] | erw [cornerFrame_positive_after_rays]) <;>
    first | rfl | exact (other (Fin.ext rfl)).elim

/-- Retained proper corners on the unchanged fiber remain proper after the pivot. -/
theorem rebaseCorner_remainingFiberProper (u : Fin 4) (fiber : u = 1 ∨ u = 3)
    (other : u ≠ side.cornerFiberRay neighbor) (j : Fin first.remaining.edges.length)
    (incident : source.rayIncidence (marking.rays u) (first.remainingIndex j) ≠ 0)
    (proper : ∀ a, source.cornerIncidence a (first.remainingIndex j) = 0) :
    let next := side.rebaseCorner neighbor marking first edge
    let index := finCongr (side.rebaseCorner_length neighbor marking first edge).symm
      (finCongr first.length_eq j.succ)
    ∀ a : Fin next.view.path.edges.length, next.view.path.cornerIncidence a index = 0 := by
  let model := side.cornerFrame neighbor
  let inv := model.marking.rays (side.inverseCornerEdge neighbor)
  let e := side.commonFrame neighbor marking first edge
  let moved := first.remaining.reindexTo e.symm
  let path := Fan.StarPath.cons inv moved.refinement
  let ci := finCongr moved.length_eq.symm
  have idx : finCongr (side.rebaseCorner_length neighbor marking first edge).symm
      (finCongr first.length_eq j.succ) = (ci j).succ := Fin.ext rfl
  have off := side.rebaseCorner_inverseOffFiber neighbor marking first edge u fiber other
  change path.rayIncidence (model.marking.rays u) (0 : Fin (moved.refinement.edges.length + 1)) = 0 at off
  have hit := side.rebaseCorner_remainingRayIncidence neighbor marking first edge u other j
  change path.rayIncidence (model.marking.rays u) _ = _ at hit
  change ∀ a : Fin path.edges.length, path.cornerIncidence a _ = 0
  rw [idx] at hit ⊢
  intro a
  refine Fin.cases ?_ (fun a => ?_) a
  · by_contra h
    have onRay := fun zero => incident (hit.symm.trans zero)
    exact (path.rayIncidence_ne_zero_of_corner (model.marking.rays u)
      (0 : Fin (moved.refinement.edges.length + 1)) (ci j).succ onRay h) off
  · obtain ⟨a, rfl⟩ := ci.surjective a
    rw [Fan.StarPath.cornerIncidence_cons_succ_succ, first.remaining.reindexTo_cornerIncidence e.symm]
    exact (first.remainingCornerIncidence a j).trans (proper (first.remainingIndex a))

/-- The inverse corner lies away from the continued section. -/
theorem rebaseCorner_inverseSectionIncidence :
    let next := side.rebaseCorner neighbor marking first edge
    next.view.path.rayIncidence (next.marking.rays (side.ray : Fin 4))
      (side.rebaseCorner_inverseIndex neighbor marking first edge) = 0 := by
  let model := side.cornerFrame neighbor
  let e := side.commonFrame neighbor marking first edge
  let moved := first.remaining.reindexTo e.symm
  let inv := model.marking.rays (side.inverseCornerEdge neighbor)
  have idx : side.rebaseCorner_inverseIndex neighbor marking first edge =
        (0 : Fin (moved.refinement.edges.length + 1)) := Fin.ext rfl
  change (Fan.StarPath.cons inv moved.refinement).rayIncidence
    (model.marking.rays (side.ray : Fin 4)) _ = 0
  rw [idx, Fan.StarPath.rayIncidence_cons_zero]
  exact side.sectionInverseEndpoint_eq_zero neighbor

private def rebaseCorner_index :
    Fin source.edges.length ≃ Fin (side.rebaseCorner neighbor marking first edge).view.path.edges.length :=
  first.headIndex.trans
    ((finCongr first.length_eq).trans (finCongr (side.rebaseCorner_length neighbor marking first edge).symm))

private theorem rebaseCorner_index_head :
    side.rebaseCorner_index neighbor marking first edge i =
      side.rebaseCorner_inverseIndex neighbor marking first edge := by
  simp only [rebaseCorner_index, rebaseCorner_inverseIndex, Equiv.trans_apply, first.headIndex_selected]

private theorem rebaseCorner_index_tail (j : Fin first.remaining.edges.length) :
    side.rebaseCorner_index neighbor marking first edge (first.remainingIndex j) =
      finCongr (side.rebaseCorner_length neighbor marking first edge).symm
        (finCongr first.length_eq j.succ) := by
  simp only [rebaseCorner_index, Equiv.trans_apply, first.headIndex_remaining]

open Classical in
private theorem rebaseCorner_section_filter (r : ℕ) (labels : Fin r → Fin actual.rays.size) :
    let next := side.rebaseCorner neighbor marking first edge
    let u := marking.rays side.ray
    let v := next.marking.rays (side.ray : Fin 4)
    let e := (side.rebaseCorner_index neighbor marking first edge).sumCongr (Equiv.refl (Fin r))
    let J := Finset.univ.filter (Sum.elim (fun j => source.rayIncidence u j ≠ 0)
      (fun j => labels j = source.rayPosition u))
    let J' := Finset.univ.filter (Sum.elim (fun j => next.view.path.rayIncidence v j ≠ 0)
      (fun j => labels j = next.view.frame.rays (next.view.path.rayPosition v)))
    J' = (J.erase (.inl i)).map e.toEmbedding := by
  intro next u v e J J'
  apply Finset.ext
  intro c
  obtain ⟨c, rfl⟩ := e.surjective c
  rw [Finset.mem_map_equiv, Equiv.symm_apply_apply, Finset.mem_erase]
  simp only [J, J', Finset.mem_filter, Finset.mem_univ, true_and]
  -- Labels follow the continued section. Its inverse corner has zero incidence.
  cases c with
  | inr j =>
    simp only [e, Equiv.sumCongr_apply, Sum.map_inr, Equiv.refl_apply, Sum.elim_inr, u, v, next]
    rw [side.rebaseCorner_rayPosition neighbor marking first edge side.ray (side.section_ne_cornerFiber neighbor)]
    exact ⟨fun h => ⟨Sum.inr_ne_inl, h⟩, And.right⟩
  | inl j =>
    simp only [e, Equiv.sumCongr_apply, Sum.map_inl, Sum.elim_inl, u, v, next]
    by_cases hj : j = i
    · subst j
      rw [rebaseCorner_index_head]
      have h := side.rebaseCorner_inverseSectionIncidence neighbor marking first edge
      dsimp only at h
      simp only [h, ne_eq, not_true_eq_false, false_and]
    · obtain ⟨j, rfl⟩ := first.exists_remainingIndex hj
      rw [rebaseCorner_index_tail]
      have h := side.rebaseCorner_remainingRayIncidence neighbor marking first edge side.ray
        (side.section_ne_cornerFiber neighbor) j
      dsimp only at h
      simp only [h, ne_eq, Sum.inl.injEq, hj, not_false_eq_true, true_and]

private theorem rebaseCorner_section_values (r : ℕ) (L : actual.Coordinates r →ₗ[ℤ] ℤ)
    (j : Fin source.edges.length ⊕ Fin r) (hj : j ≠ .inl i) :
    let next := side.rebaseCorner neighbor marking first edge
    let e := (side.rebaseCorner_index neighbor marking first edge).sumCongr (Equiv.refl (Fin r))
    Sum.elim (fun k => L (next.view.frame.coordinates r (next.view.path.cornerExceptional r k)))
      (fun k => L (Pi.single (.inr k) 1)) (e j) =
    Sum.elim (fun k => L (source.cornerExceptional r k)) (fun k => L (Pi.single (.inr k) 1)) j := by
  cases j with
  | inr j => rfl
  | inl j =>
    have other : j ≠ i := fun h => hj (congrArg Sum.inl h)
    obtain ⟨j, rfl⟩ := first.exists_remainingIndex other
    simp only [Equiv.sumCongr_apply, Sum.map_inl, Sum.elim_inl, rebaseCorner_index_tail]
    exact congrArg L (side.rebaseCorner_oldCorner neighbor marking first edge r j)

open Classical in
/-- At a corner pivot the continued section loses precisely the selected
multiplicity. All its other corners and labels are represented with their old weights. -/
theorem rebaseCorner_sectionMultiplicities (r : ℕ)
    (labels : Fin r → Fin actual.rays.size) (L : actual.Coordinates r →ₗ[ℤ] ℤ)
    (selected : source.rayIncidence (marking.rays side.ray) i ≠ 0) :
    let next := side.rebaseCorner neighbor marking first edge
    let u := marking.rays side.ray
    let v := next.marking.rays (side.ray : Fin 4)
    let a (c : Fin source.edges.length ⊕ Fin r) := Sum.elim
      (fun j => source.rayIncidence u j ≠ 0) (fun j => labels j = source.rayPosition u) c
    let b (c : Fin next.view.path.edges.length ⊕ Fin r) := Sum.elim
      (fun j => next.view.path.rayIncidence v j ≠ 0)
      (fun j => labels j = next.view.frame.rays (next.view.path.rayPosition v)) c
    let M := Sum.elim (fun j => L (source.cornerExceptional r j)) (fun j => L (Pi.single (.inr j) 1))
    let N := Sum.elim (fun j => L (next.view.frame.coordinates r (next.view.path.cornerExceptional r j)))
      (fun j => L (Pi.single (.inr j) 1))
    let J := Finset.univ.filter a
    let J' := Finset.univ.filter b
    J'.val.map N = (J.val.map M).erase (M (.inl i)) := by
  let next := side.rebaseCorner neighbor marking first edge
  let u := marking.rays side.ray
  let v := next.marking.rays (side.ray : Fin 4)
  let a (c : Fin source.edges.length ⊕ Fin r) := Sum.elim
    (fun j => source.rayIncidence u j ≠ 0) (fun j => labels j = source.rayPosition u) c
  let b (c : Fin next.view.path.edges.length ⊕ Fin r) := Sum.elim
    (fun j => next.view.path.rayIncidence v j ≠ 0)
    (fun j => labels j = next.view.frame.rays (next.view.path.rayPosition v)) c
  let M := Sum.elim (fun j => L (source.cornerExceptional r j)) (fun j => L (Pi.single (.inr j) 1))
  let N := Sum.elim (fun j => L (next.view.frame.coordinates r (next.view.path.cornerExceptional r j)))
    (fun j => L (Pi.single (.inr j) 1))
  let J := Finset.univ.filter a
  let J' := Finset.univ.filter b
  let e := (side.rebaseCorner_index neighbor marking first edge).sumCongr (Equiv.refl (Fin r))
  have hchosen : Sum.inl i ∈ J := Finset.mem_filter.mpr ⟨Finset.mem_univ _, selected⟩
  have sets : J' = (J.erase (.inl i)).map e.toEmbedding :=
    side.rebaseCorner_section_filter neighbor marking first edge r labels
  have vals : ∀ j ∈ (J.erase (.inl i)).val, N (e j) = M j := by
    intro j h
    exact side.rebaseCorner_section_values neighbor marking first edge r L j
      (Finset.mem_erase.mp (Finset.mem_def.mpr h)).1
  -- Transport the surviving centers and then erase the selected weight.
  change J'.val.map N = (J.val.map M).erase (M (.inl i))
  rw [sets, Finset.map_val, Multiset.map_map]
  exact (Multiset.map_congr rfl vals).trans (by
    rw [Finset.erase_val]
    exact Multiset.map_erase_of_mem _ _ (Finset.mem_def.mp hchosen))

private theorem commonCoordinates (r : ℕ)
    (x : ((side.cornerFrame neighbor).fan.starSubdivide
      ((side.cornerFrame neighbor).marking.rays (side.inverseCornerEdge neighbor))).Coordinates r) :
    (side.commonFrame neighbor marking first edge).coordinates r x =
      (congrArg base.starSubdivide edge.symm ▸
        (marking.star (side.cornerEdge neighbor)).coordinates r ((side.cornerFrame neighbor).common ▸ x) :
        (base.starSubdivide first.edge).Coordinates r) :=
  (marking.star (side.cornerEdge neighbor)).coordinates_cast (side.cornerFrame neighbor).common
    (congrArg base.starSubdivide edge.symm) r x

private theorem commonClass_eq (r : ℕ)
    (x : ((side.cornerFrame neighbor).fan.starSubdivide
      ((side.cornerFrame neighbor).marking.rays (side.inverseCornerEdge neighbor))).Coordinates r)
    (j : Fin (hirzebruchFan k).rays.size) (c : ℤ)
    (h : ((side.cornerFrame neighbor).common ▸ x :
      ((hirzebruchFan k).starSubdivide (side.cornerEdge neighbor)).Coordinates r) =
      (hirzebruchFan k).starPullback (side.cornerEdge neighbor) r ((hirzebruchFan k).toricBoundary r j) -
        c • ((hirzebruchFan k).starSubdivide (side.cornerEdge neighbor)).toricBoundary r
          ((hirzebruchFan k).starSubdivideInserted (side.cornerEdge neighbor))) :
    (side.commonFrame neighbor marking first edge).coordinates r x =
      base.starPullback first.edge r (base.toricBoundary r (marking.rays j)) -
        c • (base.starSubdivide first.edge).toricBoundary r (base.starSubdivideInserted first.edge) := by
  let star := marking.star (side.cornerEdge neighbor)
  rw [side.commonCoordinates neighbor marking first edge, h, map_sub, map_smul]
  rw [marking.star_pullback, marking.coordinates_toricBoundary, star.coordinates_toricBoundary,
    marking.star_rays_inserted]
  have hcast {a b : Fin base.rays.size} (h : a = b) (v : base.Coordinates r) :
      (congrArg base.starSubdivide h ▸ (base.starPullback a r v -
        c • (base.starSubdivide a).toricBoundary r (base.starSubdivideInserted a)) :
        (base.starSubdivide b).Coordinates r) =
      base.starPullback b r v - c • (base.starSubdivide b).toricBoundary r (base.starSubdivideInserted b) := by
    cases h
    rfl
  exact hcast edge.symm _

private theorem commonPullback (r : ℕ)
    (x : ((side.cornerFrame neighbor).fan.starSubdivide
      ((side.cornerFrame neighbor).marking.rays (side.inverseCornerEdge neighbor))).Coordinates r) :
    let e := side.commonFrame neighbor marking first edge
    let moved := first.remaining.reindexTo e.symm
    moved.frame.symm.coordinates r (moved.refinement.pullback r x) =
      first.remaining.pullback r (e.coordinates r x) := by
  let e := side.commonFrame neighbor marking first edge
  let moved := first.remaining.reindexTo e.symm
  have h := first.remaining.reindexTo_pullback e.symm r (e.coordinates r x)
  change moved.frame.coordinates r (first.remaining.pullback r (e.coordinates r x)) =
    moved.refinement.pullback r (e.symm.coordinates r (e.coordinates r x)) at h
  rw [← e.coordinates_symm, LinearEquiv.symm_apply_apply] at h
  change moved.frame.symm.coordinates r (moved.refinement.pullback r x) = _
  rw [← h, ← moved.frame.coordinates_symm, LinearEquiv.symm_apply_apply]

/-- The first new corner is the old fiber minus the selected exceptional class. -/
theorem rebaseCorner_inverse (r : ℕ) :
    let next := side.rebaseCorner neighbor marking first edge
    let inverse := side.rebaseCorner_inverseIndex neighbor marking first edge
    next.view.frame.coordinates r (next.view.path.cornerExceptional r inverse) =
      source.pullback r (base.toricBoundary r (marking.rays (hirzebruchFiberRay k))) -
        source.cornerExceptional r i := by
  let model := side.cornerFrame neighbor
  let inv := model.marking.rays (side.inverseCornerEdge neighbor)
  let e := side.commonFrame neighbor marking first edge
  let moved := first.remaining.reindexTo e.symm
  have idx : side.rebaseCorner_inverseIndex neighbor marking first edge =
        (0 : Fin (moved.refinement.edges.length + 1)) := by
    apply Fin.ext
    rfl
  dsimp only
  rw [idx]
  change moved.frame.symm.coordinates r ((Fan.StarPath.cons inv moved.refinement).cornerExceptional r 0) = _
  have hc := side.commonClass_eq neighbor marking first edge r
    ((model.fan.starSubdivide inv).toricBoundary r (model.fan.starSubdivideInserted inv))
    (hirzebruchFiberRay k) 1 (by simpa only [one_smul] using side.inverseCornerBaseClass neighbor r)
  rw [Fan.StarPath.cornerExceptional_cons_zero, side.commonPullback neighbor marking first edge,
    hc, one_smul, map_sub, ← first.pullback_eq, ← first.cornerExceptional_eq]

/-- The total transform of the marked fiber is unchanged by the rebase. -/
theorem rebaseCorner_fiber (r : ℕ) :
    let next := side.rebaseCorner neighbor marking first edge
    next.view.frame.coordinates r (next.view.path.pullback r
      (next.base.toricBoundary r (next.marking.rays (hirzebruchFiberRay side.nextIndex)))) =
      source.pullback r (base.toricBoundary r (marking.rays (hirzebruchFiberRay k))) := by
  let model := side.cornerFrame neighbor
  let inv := model.marking.rays (side.inverseCornerEdge neighbor)
  let e := side.commonFrame neighbor marking first edge
  let moved := first.remaining.reindexTo e.symm
  let F := model.fan.toricBoundary r (model.marking.rays (hirzebruchFiberRay side.nextIndex))
  have hc := side.commonClass_eq neighbor marking first edge r (model.fan.starPullback inv r F)
    (hirzebruchFiberRay k) 0 (by simpa only [zero_smul, sub_zero] using side.fiberBaseClass neighbor r)
  change moved.frame.symm.coordinates r ((Fan.StarPath.cons inv moved.refinement).pullback r F) = _
  rw [Fan.StarPath.pullback_cons, side.commonPullback neighbor marking first edge,
    hc, zero_smul, sub_zero, ← first.pullback_eq]

/-- The chosen section loses the selected corner class. -/
theorem rebaseCorner_section (r : ℕ) :
    let next := side.rebaseCorner neighbor marking first edge
    next.view.frame.coordinates r (next.view.path.pullback r
      (next.base.toricBoundary r (next.marking.rays (side.ray : Fin 4)))) =
      source.pullback r (base.toricBoundary r (marking.rays side.ray)) - source.cornerExceptional r i := by
  let model := side.cornerFrame neighbor
  let inv := model.marking.rays (side.inverseCornerEdge neighbor)
  let e := side.commonFrame neighbor marking first edge
  let moved := first.remaining.reindexTo e.symm
  let B := model.fan.toricBoundary r (model.marking.rays (side.ray : Fin 4))
  have hc := side.commonClass_eq neighbor marking first edge r (model.fan.starPullback inv r B)
    side.ray 1 (by simpa only [one_smul] using side.sectionBaseClass neighbor r)
  change moved.frame.symm.coordinates r ((Fan.StarPath.cons inv moved.refinement).pullback r B) = _
  rw [Fan.StarPath.pullback_cons, side.commonPullback neighbor marking first edge,
    hc, one_smul, map_sub, ← first.pullback_eq, ← first.cornerExceptional_eq]

end HirzebruchSection

end ClusterFactorization.Descent

namespace ClusterFactorization.Descent

variable (p : PresentationShape) {k : ℕ} {base : Fan}
    (side : HirzebruchSection k) (neighbor : SectionNeighbor)
    (marking : Fan.FrameChange (hirzebruchFan k) base)
    (source : Fan.StarPath base p.fan)
    (H : p.LatticeCoordinates)
    {i : Fin source.edges.length} (first : source.CornerFirst i)
    (edge : first.edge = marking.rays (side.cornerEdge neighbor))

/-- The two degrees after absorbing an existing section corner. The positive
section and fiber are read in the new frame on the actual source. -/
theorem ruledCorner_degrees :
    let new := side.rebaseCorner neighbor marking first edge
    let y := hirzebruchPathCoefficients p k marking source H
    let L := (p.fan.gram p.labels.size).toBilin' (H)
    let a := L (new.view.frame.coordinates p.labels.size (new.view.path.pullback p.labels.size
      (new.base.toricBoundary p.labels.size (new.marking.rays (hirzebruchPositiveSectionRay side.nextIndex)))))
    let b := L (new.view.frame.coordinates p.labels.size (new.view.path.pullback p.labels.size
      (new.base.toricBoundary p.labels.size (new.marking.rays (hirzebruchFiberRay side.nextIndex)))))
    b = y.sectionCoeff ∧
      a = y.fiberCoeff + (if k < side.nextIndex then y.sectionCoeff else 0) - y.cornerMultiplicity i := by
  let new := side.rebaseCorner neighbor marking first edge
  let y := hirzebruchPathCoefficients p k marking source H
  let L := (p.fan.gram p.labels.size).toBilin' (H)
  let T (j : Fin (hirzebruchFan side.nextIndex).rays.size) :=
    L (new.view.frame.coordinates p.labels.size (new.view.path.pullback p.labels.size
      (new.base.toricBoundary p.labels.size (new.marking.rays j))))
  have hFiber : T (hirzebruchFiberRay side.nextIndex) = y.sectionCoeff :=
    (congrArg L (side.rebaseCorner_fiber neighbor marking first edge p.labels.size)).trans
      (hirzebruchPathCoefficients_pairings p k marking source H).1
  have hCorner : y.cornerMultiplicity i = L (source.cornerExceptional p.labels.size i) := by
    simpa only [Sum.elim_inl, centerMultiplicity_corner] using congrFun (hirzebruchPathCoefficients_centers p marking source H) (.inl i)
  have hSection : T (side.ray : Fin 4) =
      L (source.pullback p.labels.size (base.toricBoundary p.labels.size (marking.rays side.ray))) -
        y.cornerMultiplicity i := by
    simpa only [T, map_sub, ← hCorner] using
      congrArg L (side.rebaseCorner_section neighbor marking first edge p.labels.size)
  have hPos : T (hirzebruchPositiveSectionRay side.nextIndex) =
      T (hirzebruchSectionRay side.nextIndex) + (side.nextIndex : ℤ) * y.sectionCoeff := by
    dsimp only [T]
    simp only [hirzebruchPositiveSection_frame_eq, map_add, map_smul, smul_eq_mul]
    exact congrArg (_ + (side.nextIndex : ℤ) * ·) hFiber
  refine ⟨hFiber, ?_⟩
  cases side with
  | negative k =>
    simp only [HirzebruchSection.ray_negative, HirzebruchSection.nextIndex_negative] at hSection hPos
    have hOld := (hirzebruchPathCoefficients_pairings p k marking source H).2
    have negativeSection : T (hirzebruchSectionRay (k + 1)) =
        y.fiberCoeff - (k : ℤ) * y.sectionCoeff - y.cornerMultiplicity i := by
      exact hSection.trans (congrArg (· - y.cornerMultiplicity i) hOld)
    simp only [HirzebruchSection.nextIndex_negative, Nat.lt_succ_self, ite_true]
    -- The goal's pairing is the positive-section value of T in the new frame.
    change T (hirzebruchPositiveSectionRay (k + 1)) = y.fiberCoeff + y.sectionCoeff - y.cornerMultiplicity i
    rw [hPos, negativeSection, Nat.cast_add, Nat.cast_one]
    ring
  | positive k =>
    simp only [HirzebruchSection.ray_positive] at hSection
    have hOld := hirzebruchPathCoefficients_positive_pairing p (k + 1) marking source (H)
    simp only [HirzebruchSection.nextIndex_positive, Nat.not_succ_lt_self, ite_false, add_zero]
    exact hSection.trans (congrArg (· - y.cornerMultiplicity i) hOld)

/-- The inverse corner has multiplicity equal to the fiber degree minus the selected multiplicity. -/
theorem ruledCorner_inverseMultiplicity :
    let new := side.rebaseCorner neighbor marking first edge
    let inverse := side.rebaseCorner_inverseIndex neighbor marking first edge
    (p.fan.gram p.labels.size).toBilin' (H)
      (new.view.frame.coordinates p.labels.size (new.view.path.cornerExceptional p.labels.size inverse)) =
      (hirzebruchPathCoefficients p k marking source H).sectionCoeff -
        (hirzebruchPathCoefficients p k marking source H).cornerMultiplicity i := by
  let L := (p.fan.gram p.labels.size).toBilin' (H)
  have h := congrArg L (side.rebaseCorner_inverse neighbor marking first edge p.labels.size)
  have old := congrFun (hirzebruchPathCoefficients_centers p marking source H) (.inl i)
  simp only [Sum.elim_inl, centerMultiplicity_corner] at old
  dsimp only at h ⊢
  rw [map_sub, (hirzebruchPathCoefficients_pairings p k marking source H).1, ← old] at h
  exact h

/-- The rebase replaces the selected multiplicity by the fiber degree minus that
multiplicity, preserving the multiplicities of all other centers. -/
theorem ruledCorner_totalMultiplicity :
    let new := side.rebaseCorner neighbor marking first edge
    let y := hirzebruchPathCoefficients p k marking source H
    new.totalMultiplicity (H) =
      y.totalMultiplicity + y.sectionCoeff - 2 * y.cornerMultiplicity i := by
  let x := H
  let new := side.rebaseCorner neighbor marking first edge
  let L := (p.fan.gram p.labels.size).toBilin' x
  let y := hirzebruchPathCoefficients p k marking source H
  let e := (finCongr first.length_eq).trans (finCongr (side.rebaseCorner_length neighbor marking first edge).symm)
  have oldCorner (j : Fin source.edges.length) :
      y.cornerMultiplicity j = L (source.cornerExceptional p.labels.size j) := by
    simpa only [Sum.elim_inl, centerMultiplicity_corner] using congrFun (hirzebruchPathCoefficients_centers p marking source H) (.inl j)
  have oldLabel (j : Fin p.labels.size) : y.labelMultiplicity j = L (p.exceptional j) := by
    simpa only [Sum.elim_inr, centerMultiplicity_label] using congrFun (hirzebruchPathCoefficients_centers p marking source H) (.inr j)
  have oldSplit := first.sum_remaining y.cornerMultiplicity
  let m (j : Fin new.view.path.edges.length) :=
    L (new.view.frame.coordinates p.labels.size (new.view.path.cornerExceptional p.labels.size j))
  have hInv : m (e 0) = y.sectionCoeff - y.cornerMultiplicity i :=
    ruledCorner_inverseMultiplicity p side neighbor marking source H first edge
  have hTail (j : Fin first.remaining.edges.length) : m (e j.succ) = y.cornerMultiplicity (first.remainingIndex j) := by
    have h := side.rebaseCorner_oldCorner neighbor marking first edge p.labels.size j
    exact (congrArg L h).trans (oldCorner _).symm
  have hNew : (∑ j, m j) = (y.sectionCoeff - y.cornerMultiplicity i) +
      ∑ j : Fin first.remaining.edges.length, y.cornerMultiplicity (first.remainingIndex j) := by
    rw [← Equiv.sum_comp e m, Fin.sum_univ_succ]
    simp only [hInv, hTail]
  -- Keep the local coordinate record so the label sum can be rewritten by oldLabel.
  change new.totalMultiplicity x = y.totalMultiplicity + y.sectionCoeff - 2 * y.cornerMultiplicity i
  rw [RuledRefinement.totalMultiplicity_def, HirzebruchCoordinates.totalMultiplicity_def]
  simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, oldLabel]
  have sums : (∑ j, m j) + (∑ j, L (p.exceptional j)) =
      ((∑ j, y.cornerMultiplicity j) + (∑ j, L (p.exceptional j))) +
        y.sectionCoeff - 2 * y.cornerMultiplicity i := by
    rw [oldSplit, hNew]
    ring
  exact sums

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
