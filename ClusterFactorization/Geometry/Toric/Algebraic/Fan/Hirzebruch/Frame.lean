/-
Copyright (c) 2026 The ClusterFactorization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ClusterFactorization contributors
-/

module

public import ClusterFactorization.Geometry.Toric.Algebraic.Fan.Hirzebruch.Basic
public import ClusterFactorization.Geometry.Toric.Algebraic.Fan.StarSubdivision.Frame

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

/-! # Hirzebruch sections and marked frames -/

public section

namespace ClusterFactorization.Descent

open Fan

/-- The two section pivots. At index zero either section may be marked as negative. -/
inductive HirzebruchSection : ℕ → Type
  | negative (k : ℕ) : HirzebruchSection k
  | positive (k : ℕ) : HirzebruchSection (k + 1)

namespace HirzebruchSection

/-- The index of the new ruled fan after the section pivot. -/
@[expose] def nextIndex {k : ℕ} : HirzebruchSection k → ℕ
  | .negative k => k + 1
  | .positive k => k

/-- The ray of the selected section in the ordered reference fan. -/
@[expose] def ray {k : ℕ} : HirzebruchSection k → Fin (hirzebruchFan k).rays.size
  | .negative _ => (0 : Fin 4)
  | .positive _ => (2 : Fin 4)

@[simp] theorem nextIndex_negative (k : ℕ) : (HirzebruchSection.negative k).nextIndex = k + 1 := rfl

@[simp] theorem nextIndex_positive (k : ℕ) : (HirzebruchSection.positive k).nextIndex = k := rfl

@[simp] theorem ray_negative (k : ℕ) : (HirzebruchSection.negative k).ray = (0 : Fin 4) := rfl

@[simp] theorem ray_positive (k : ℕ) : (HirzebruchSection.positive k).ray = (2 : Fin 4) := rfl

/-- The other section in the reference fan. -/
def opposite {k : ℕ} : HirzebruchSection k → Fin (hirzebruchFan k).rays.size
  | .negative _ => (2 : Fin 4)
  | .positive _ => (0 : Fin 4)

/-- The two marked sections have distinct ray positions. -/
theorem opposite_ne_ray {k : ℕ} (side : HirzebruchSection k) :
    side.opposite ≠ side.ray := by
  cases side with
  | negative n =>
    change (2 : Fin 4) ≠ 0
    decide
  | positive n =>
    change (0 : Fin 4) ≠ 2
    decide

end HirzebruchSection

private theorem winding_four (a b k : ℤ) (nonzero : a ≠ 0 ∨ b ≠ 0) :
    let v : Fin 4 → ℤ := ![a, b, -a, k * a - b]
    (Finset.univ.filter (fun i => v i < 0 ∧ 0 ≤ v (finRotate 4 i))).card = 1 := by
  dsimp only
  rw [Finset.card_filter]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
  change ((if a < 0 ∧ 0 ≤ b then 1 else 0) + ((if b < 0 ∧ 0 ≤ -a then 1 else 0) +
    ((if -a < 0 ∧ 0 ≤ k * a - b then 1 else 0) + (if k * a - b < 0 ∧ 0 ≤ a then 1 else 0))) : ℕ) = 1
  rcases lt_trichotomy a 0 with ha | rfl | ha
  · split_ifs <;> omega
  · simp only [neg_zero, mul_zero, zero_sub,
      le_refl, and_true]
    have hb : b ≠ 0 := nonzero.resolve_left (by simp)
    split_ifs <;> omega
  · split_ifs <;> omega

/-- Build the ordered ruled fan in any adjacent, positively oriented integer basis. -/
@[expose] def hirzebruchFanFromBasis (u v : ℤ × ℤ) (k : ℕ) (h : rayDet u v = 1) : Fan :=
  ⟨#[u, v, -u, (k : ℤ) • u - v], isSmoothCycle_of_det_winding _ (by change 3 ≤ 4; decide) (by
    intro i
    change Fin 4 at i
    fin_cases i
    · exact h
    · change rayDet v (-u) = 1
      simp only [rayDet, Matrix.det_fin_two_of, Prod.fst_neg, Prod.snd_neg] at h ⊢
      linear_combination h
    · change rayDet (-u) ((k : ℤ) • u - v) = 1
      simp only [rayDet, Matrix.det_fin_two_of, Prod.fst_neg, Prod.snd_neg,
        Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at h ⊢
      linear_combination h
    · change rayDet ((k : ℤ) • u - v) u = 1
      simp only [rayDet, Matrix.det_fin_two_of, Prod.fst_sub, Prod.snd_sub,
        Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at h ⊢
      linear_combination h) (by
    have hn : u.2 ≠ 0 ∨ v.2 ≠ 0 := by
      by_contra! hv
      simp [rayDet, Matrix.det_fin_two_of, hv.1, hv.2] at h
    exact winding_four u.2 v.2 k hn)⟩

/-- The ordered four rays are the image of the reference model in the chosen adjacent basis. -/
theorem hirzebruchFanFromBasis_rays (u v : ℤ × ℤ) (k : ℕ) (h : rayDet u v = 1) :
    (hirzebruchFanFromBasis u v k h).rays =
      (hirzebruchFan k).rays.map (Matrix.frameRay !![u.1, v.1; u.2, v.2]) := by
  let A : Matrix (Fin 2) (Fin 2) ℤ := !![u.1, v.1; u.2, v.2]
  have h0 : Matrix.frameRay A (1, 0) = u := by
    simp [A, Matrix.frameRay_apply, Matrix.mulVec_apply_eq_sum, Fin.sum_univ_two]
  have h1 : Matrix.frameRay A (0, 1) = v := by
    simp [A, Matrix.frameRay_apply, Matrix.mulVec_apply_eq_sum, Fin.sum_univ_two]
  have h2 : Matrix.frameRay A (-1, 0) = -u := by
    simp [A, Matrix.frameRay_apply, Matrix.mulVec_apply_eq_sum, Fin.sum_univ_two]
    rfl
  have h3 : Matrix.frameRay A ((k : ℤ), -1) = (k : ℤ) • u - v := by
    ext <;> simp [A, Matrix.frameRay_apply, Matrix.mulVec_apply_eq_sum, Fin.sum_univ_two, sub_eq_add_neg, mul_comm]
  rw [← Array.toList_inj, Array.toList_map]
  change [u, v, -u, (k : ℤ) • u - v] =
    [Matrix.frameRay A (1, 0), Matrix.frameRay A (0, 1), Matrix.frameRay A (-1, 0), Matrix.frameRay A ((k : ℤ), -1)]
  rw [h0, h1, h2, h3]

/-- Identify the indexed reference fan with the one in a specified adjacent frame. -/
@[expose] def hirzebruchFrameFromBasis (u v : ℤ × ℤ) (k : ℕ) (h : rayDet u v = 1) :
    Fan.FrameChange (hirzebruchFan k) (hirzebruchFanFromBasis u v k h) where
  rays := finCongr rfl
  succ_eq := Fin.finCongr_rotate rfl
  det_eq i j := by
    let f := hirzebruchFan k
    let g := hirzebruchFanFromBasis u v k h
    have point (i : Fin f.rays.size) :
        g.rays[(finCongr rfl : Fin f.rays.size ≃ Fin g.rays.size) i] =
          Matrix.frameRay !![u.1, v.1; u.2, v.2] f.rays[i] := by
      change g.rays[i.val]'_ = _
      simp [f, g, hirzebruchFanFromBasis_rays]
    change rayDet g.rays[(finCongr rfl : Fin f.rays.size ≃ Fin g.rays.size) i]
      g.rays[(finCongr rfl : Fin f.rays.size ≃ Fin g.rays.size) j] = _
    rw [point, point, Matrix.frameRay_det, show (!![u.1, v.1; u.2, v.2]).det = 1 from h, one_mul]

/-- Read each marked ray in the integer basis of the first two reference rays. -/
theorem hirzebruchFrame_ray {k : ℕ} {base : Fan} (frame : FrameChange (hirzebruchFan k) base)
    (i : Fin (hirzebruchFan k).rays.size) :
    let u := base.rays[frame.rays (hirzebruchFan k).first]
    let v := base.rays[frame.rays (hirzebruchFan k).second]
    base.rays[frame.rays i] = (![u, v, -u, (k : ℤ) • u - v] : Fin 4 → ℤ × ℤ) i := by
  let u := base.rays[frame.rays (hirzebruchFan k).first]
  let v := base.rays[frame.rays (hirzebruchFan k).second]
  have h := (frame.det_eq (hirzebruchFan k).first (hirzebruchFan k).second).trans
    (hirzebruchFan k).det_first_second
  let model := hirzebruchFrameFromBasis u v k h
  refine (frame.ray_eq_of_basis model rfl rfl i).trans ?_
  change Fin 4 at i
  fin_cases i <;> rfl

namespace HirzebruchSection

variable {k : ℕ} {base : Fan}

theorem opposite_eq (side : HirzebruchSection k) (frame : FrameChange (hirzebruchFan k) base) :
    base.rays[frame.rays side.opposite] = -base.rays[frame.rays side.ray] := by
  rw [hirzebruchFrame_ray frame side.opposite, hirzebruchFrame_ray frame side.ray]
  cases side
  · rfl
  · exact (neg_neg _).symm

theorem ray_isSection (side : HirzebruchSection k) : (side.ray : Fin 4) = (0 : Fin 4) ∨ (side.ray : Fin 4) = (2 : Fin 4) := by
  cases side
  · exact Or.inl rfl
  · exact Or.inr rfl

end HirzebruchSection

/-- A refinement from a marked ruled base, expressed in a frame of the actual fan. -/
structure RuledRefinement (k : ℕ) (actual : Fan) where
  /-- The Hirzebruch base of the refined fan. -/
  base : Fan
  /-- The frame from the standard Hirzebruch fan to the chosen base. -/
  marking : Fan.FrameChange (hirzebruchFan k) base
  /-- The subdivision path to the framed copy of the actual fan. -/
  view : Fan.FramedPath base actual

/-- The Hirzebruch fan of index zero has opposite rays at distance two. -/
theorem hirzebruchFan_zero_opposite (i : Fin (hirzebruchFan 0).rays.size) :
    (hirzebruchFan 0).rays[finRotate _ (finRotate _ i)] = -(hirzebruchFan 0).rays[i] := by
  change Fin 4 at i
  fin_cases i <;> decide

/-- On the square fan, rotating the ruled index exchanges the two rulings. -/
def hirzebruchRulingSwap : Fan.FrameChange (hirzebruchFan 0) (hirzebruchFan 0) where
  rays := finRotate _
  succ_eq _ := rfl
  det_eq := Fan.rayDet_eq_of_four_opposite_rays rfl _ (fun _ => rfl)
    hirzebruchFan_zero_opposite hirzebruchFan_zero_opposite

@[simp] theorem hirzebruchRulingSwap_rays (i : Fin (hirzebruchFan 0).rays.size) :
    hirzebruchRulingSwap.rays i = finRotate _ i := by
  rfl

end ClusterFactorization.Descent
