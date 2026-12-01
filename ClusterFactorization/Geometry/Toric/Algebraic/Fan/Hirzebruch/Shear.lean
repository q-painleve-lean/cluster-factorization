/-
Copyright (c) 2026 The ClusterFactorization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ClusterFactorization contributors
-/

module

public import ClusterFactorization.Geometry.Toric.Algebraic.Fan.Hirzebruch.Frame

public import ClusterFactorization.Geometry.Toric.Algebraic.Fan.StarSubdivision.Shear
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! # Shears of a marked Hirzebruch fan along a section -/

public section

namespace ClusterFactorization.Descent

open Fan

namespace HirzebruchSection

variable {k : ℕ} {base : Fan}

private def secondShift : {k : ℕ} → HirzebruchSection k → ℤ
  | _, .negative _ => 0
  | _, .positive _ => -1

private theorem sheared_point (side : HirzebruchSection k) (frame : FrameChange (hirzebruchFan k) base)
    (i : Fin (hirzebruchFan k).rays.size) :
    let u := base.rays[frame.rays (hirzebruchFan k).first]
    let v := base.rays[frame.rays (hirzebruchFan k).second] + side.secondShift • u
    shearRay base.rays[frame.rays side.ray] base.rays[frame.rays i] =
      (![u, v, -u, (side.nextIndex : ℤ) • u - v] : Fin 4 → ℤ × ℤ) i := by
  dsimp only
  rw [shearRay_def, frame.det_eq i side.ray, hirzebruchFrame_ray frame i, hirzebruchFrame_ray frame side.ray]
  cases side <;> change Fin 4 at i <;> fin_cases i <;>
    apply Prod.ext <;>
    simp [ray, nextIndex, secondShift, hirzebruchFan, rayDet, Matrix.det_fin_two_of,
      Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub, Nat.cast_add] <;> ring

/-- The sheared base and its new section and fiber marking, retaining cyclic positions. -/
structure Sheared (side : HirzebruchSection k) (frame : FrameChange (hirzebruchFan k) base) where
  /-- The ruled base after applying the section shear in the current frame. -/
  fan : Fan
  /-- The identification from the standard Hirzebruch fan of the new index. -/
  marking : FrameChange (hirzebruchFan side.nextIndex) fan
  rays_eq : fan.rays = base.rays.map (shearRay base.rays[frame.rays side.ray])
  position_eq : ∀ i : Fin 4, (marking.rays i).val = (frame.rays i).val

/-- Execute the section shear in the actual ray order and certify the new ruled marking. -/
def shear (side : HirzebruchSection k) (frame : FrameChange (hirzebruchFan k) base) :
    side.Sheared frame := by
  let u := base.rays[frame.rays (hirzebruchFan k).first]
  let v := base.rays[frame.rays (hirzebruchFan k).second]
  let w := v + side.secondShift • u
  have hd : rayDet u v = 1 := (frame.det_eq _ _).trans (hirzebruchFan k).det_first_second
  have hw : rayDet u w = 1 := by
    change rayDet u (v + side.secondShift • u) = 1
    rw [rayDet_add_right, hd]
    simp [rayDet, Matrix.det_fin_two_of]
    ring
  let model := hirzebruchFanFromBasis u w side.nextIndex hw
  let rays := base.rays.map (shearRay base.rays[frame.rays side.ray])
  let size : base.rays.size = rays.size := Array.size_map.symm
  let order : Fin (hirzebruchFan side.nextIndex).rays.size ≃ Fin rays.size :=
    frame.rays.trans (finCongr size)
  have ordered (i : Fin (hirzebruchFan side.nextIndex).rays.size) :
      order (finRotate _ i) = finRotate _ (order i) := by
    exact (congrArg (finCongr size) (frame.succ_eq (show Fin (hirzebruchFan k).rays.size from i))).trans
      (Fin.finCongr_rotate size (frame.rays i))
  have point (i : Fin model.rays.size) : rays[order i] = model.rays[i] := by
    have he : rays[order i] = shearRay base.rays[frame.rays side.ray] base.rays[frame.rays i] := by
      exact Array.getElem_map _ (order i).isLt
    calc
      _ = _ := he
      _ = (![u, w, -u, (side.nextIndex : ℤ) • u - w] : Fin 4 → ℤ × ℤ) i :=
        side.sheared_point frame i
      _ = _ := by
        change Fin 4 at i
        fin_cases i <;> rfl
  let fan : Fan := ⟨rays, isSmoothCycle_of_reindex model rays order ordered point⟩
  let modelFrame := hirzebruchFrameFromBasis u w side.nextIndex hw
  let marking : FrameChange (hirzebruchFan side.nextIndex) fan :=
    ⟨order, ordered, fun i j => (congrArg₂ rayDet (point i) (point j)).trans (modelFrame.det_eq i j)⟩
  exact ⟨fan, marking, rfl, fun _ => rfl⟩

/-- The old opposite section remains the opposite section in the new marking. -/
theorem Sheared.oppositeRay_eq {side : HirzebruchSection k} {frame : FrameChange (hirzebruchFan k) base}
    (moved : side.Sheared frame) :
    moved.fan.rays[moved.marking.rays (side.opposite : Fin 4)] = -base.rays[frame.rays side.ray] := by
  let v := base.rays[frame.rays side.ray]
  let index : Fin base.rays.size ≃ Fin moved.fan.rays.size := finCongr (by rw [moved.rays_eq, Array.size_map])
  have he : moved.marking.rays (side.opposite : Fin 4) = index (frame.rays side.opposite) :=
    Fin.ext (moved.position_eq side.opposite)
  have h := base.shear_ray_at moved.fan v moved.rays_eq (frame.rays side.opposite)
  dsimp only at h
  rw [side.opposite_eq frame, shearRay_opposite] at h
  exact (congrArg (fun i : Fin moved.fan.rays.size => moved.fan.rays[i]) he).trans h

end HirzebruchSection

/-- Shearing along the negative section raises the index in the same ordered frame. -/
theorem hirzebruch_negative_shear (k : ℕ) :
    (hirzebruchFan k).rays.map (shearRay (1, 0)) = (hirzebruchFan (k + 1)).rays := by
  rw [← Array.toList_inj, Array.toList_map]
  change [shearRay (1, 0) (1, 0), shearRay (1, 0) (0, 1), shearRay (1, 0) (-1, 0),
      shearRay (1, 0) ((k : ℤ), -1)] = [(1, 0), (0, 1), (-1, 0), (↑(k + 1), -1)]
  have hl : shearRay (1, 0) ((k : ℤ), -1) = ((k : ℤ) + 1, -1) := by
    simp [shearRay_def, rayDet, Matrix.det_fin_two_of, Prod.add_def]
  rw [hl, Nat.cast_add, Nat.cast_one]
  simp [shearRay_def, rayDet, Matrix.det_fin_two_of]

/-- Shearing along the positive section lowers a positive index. The change of
frame `(x,y) ↦ (x+y,y)` puts the transformed fan back in the ordered reference frame. -/
theorem hirzebruch_positive_shear (k : ℕ) :
    (hirzebruchFan (k + 1)).rays.map (fun u =>
      let v := shearRay (-1, 0) u
      (v.1 + v.2, v.2)) = (hirzebruchFan k).rays := by
  let g (u : ℤ × ℤ) := let v := shearRay (-1, 0) u; (v.1 + v.2, v.2)
  rw [← Array.toList_inj, Array.toList_map]
  change [g (1, 0), g (0, 1), g (-1, 0), g (↑(k + 1), -1)] =
    [(1, 0), (0, 1), (-1, 0), ((k : ℤ), -1)]
  have hl : g ((↑(k + 1) : ℤ), -1) = ((k : ℤ), -1) := by
    simp [g, shearRay_def, rayDet, Matrix.det_fin_two_of, Prod.add_def]
  rw [hl]
  simp [g, shearRay_def, rayDet, Matrix.det_fin_two_of, Prod.add_def]

end ClusterFactorization.Descent
