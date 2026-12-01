/-
Copyright (c) 2026 The ClusterFactorization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ClusterFactorization contributors
-/

module

public import ClusterFactorization.Geometry.Toric.Algebraic.Fan.Hirzebruch.Frame
public import ClusterFactorization.Geometry.Toric.Algebraic.Fan.StarSubdivision.Order

import Mathlib.Tactic.FinCases

/-! # The common star subdivision at a Hirzebruch section -/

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

/-- The corner that restores the old fiber in the new ruled base. -/
@[expose] def inverseCornerEdge {k : ℕ} (side : HirzebruchSection k) :
    SectionNeighbor → Fin (hirzebruchFan side.nextIndex).rays.size
  | .before => (finRotate 4).symm ((finRotate 4).symm (side.ray : Fin 4))
  | .after => finRotate 4 (side.ray : Fin 4)

/-- The marked new base and its common star with the old reference base. -/
structure CornerFrame {k : ℕ} (side : HirzebruchSection k) (neighbor : SectionNeighbor) where
  /-- The ruled base obtained after absorbing the corner in the new frame. -/
  fan : Fan
  /-- The identification of the new ruled base with its standard Hirzebruch model. -/
  marking : Fan.FrameChange (hirzebruchFan side.nextIndex) fan
  common : fan.starSubdivide (marking.rays (side.inverseCornerEdge neighbor)) =
    (hirzebruchFan k).starSubdivide (side.cornerEdge neighbor)

/-- Replace a neighboring fiber by the sum that is inserted at the section. -/
@[expose] def cornerFrame {k : ℕ} (side : HirzebruchSection k) (neighbor : SectionNeighbor) : side.CornerFrame neighbor := by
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

theorem cornerFrame_negative_before_rays (k : ℕ) :
    ((HirzebruchSection.negative k).cornerFrame .before).marking.rays =
      Equiv.refl (Fin (hirzebruchFan (k + 1)).rays.size) :=
  Fan.FrameChange.refl_rays _

theorem cornerFrame_positive_after_rays (k : ℕ) :
    ((HirzebruchSection.positive k).cornerFrame .after).marking.rays =
      Equiv.refl (Fin (hirzebruchFan k).rays.size) :=
  Fan.FrameChange.refl_rays _

/-- The marked fiber incident with the selected corner. -/
@[expose] def cornerFiberRay {k : ℕ} (side : HirzebruchSection k) :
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

theorem cornerFiberEndpoint_eq_one {k : ℕ} (side : HirzebruchSection k)
    (neighbor : SectionNeighbor) :
    (hirzebruchFan k).starEndpointCoefficient (side.cornerEdge neighbor) (side.cornerFiberRay neighbor) = 1 := by
  cases side <;> cases neighbor <;> rfl

theorem section_ne_cornerFiber {k : ℕ} (side : HirzebruchSection k)
    (neighbor : SectionNeighbor) : (side.ray : Fin 4) ≠ side.cornerFiberRay neighbor := by
  cases side <;> cases neighbor <;>
    first | exact (by decide : (0 : Fin 4) ≠ 3) | exact (by decide : (0 : Fin 4) ≠ 1) |
      exact (by decide : (2 : Fin 4) ≠ 1) | exact (by decide : (2 : Fin 4) ≠ 3)

theorem sectionInverseEndpoint_eq_zero {k : ℕ} (side : HirzebruchSection k) (neighbor : SectionNeighbor) :
    let model := side.cornerFrame neighbor
    let inv := model.marking.rays (side.inverseCornerEdge neighbor)
    model.fan.starEndpointCoefficient inv (model.marking.rays (side.ray : Fin 4)) = 0 := by
  dsimp only
  cases side <;> cases neighbor <;>
    first | rfl | (erw [cornerFrame_negative_before_rays]; rfl) |
      (erw [cornerFrame_positive_after_rays]; rfl)

theorem inverseCornerPosition_eq {k : ℕ} (side : HirzebruchSection k) (neighbor : SectionNeighbor) :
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

theorem unchangedLift_eq {k : ℕ} (side : HirzebruchSection k) (neighbor : SectionNeighbor)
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

end HirzebruchSection

end ClusterFactorization.Descent
