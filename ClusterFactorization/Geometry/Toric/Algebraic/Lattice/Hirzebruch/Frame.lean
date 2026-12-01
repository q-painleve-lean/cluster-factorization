/-
Copyright (c) 2026 The ClusterFactorization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ClusterFactorization contributors
-/

module

public import ClusterFactorization.Geometry.Toric.Algebraic.Lattice.Hirzebruch.Basic
public import ClusterFactorization.Geometry.Toric.Algebraic.Lattice.StarSubdivision.Centers
public import ClusterFactorization.Geometry.Toric.Algebraic.Fan.StarSubdivision.Frame

import ClusterFactorization.Geometry.Toric.Algebraic.Fan.Winding
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

/-! # Sections and integer frames of Hirzebruch fans -/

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
  base : Fan
  marking : Fan.FrameChange (hirzebruchFan k) base
  view : Fan.FramedPath base actual

/-- Compute the total of all center multiplicities on the actual presentation. -/
def RuledRefinement.totalMultiplicity {k : ℕ} {p : PresentationShape}
    (next : RuledRefinement k p.fan) (x : p.LatticeCoordinates) : ℤ :=
  ∑ c, framedCenterMultiplicity p next.view.frame next.view.path x c

theorem RuledRefinement.totalMultiplicity_def {k : ℕ} {p : PresentationShape}
    (next : RuledRefinement k p.fan) (x : p.LatticeCoordinates) :
    let L := (p.fan.gram p.labels.size).toBilin' x
    next.totalMultiplicity x =
      (∑ j : Fin next.view.path.edges.length, L (next.view.frame.coordinates p.labels.size
        (next.view.path.cornerExceptional p.labels.size j))) +
        ∑ i : Fin p.labels.size, L (p.exceptional i) := by
  rw [RuledRefinement.totalMultiplicity, Fintype.sum_sum_type]
  simp only [framedCenterMultiplicity_corner, framedCenterMultiplicity_label]

/-- The normalized degrees and total multiplicity read the same classes on the original presentation. -/
theorem RuledRefinement.coefficients_inFrame {k : ℕ} {p : PresentationShape}
    (refinement : RuledRefinement k p.fan) (H : p.LatticeCoordinates) :
    let e := refinement.view.frame
    let q := p.inFrame e
    let path := refinement.view.path
    let y := hirzebruchPathCoefficients q k refinement.marking path ((p.inFramePullback e).symm H)
    let L := (p.fan.gram p.labels.size).toBilin' H
    let R (j : Fin (hirzebruchFan k).rays.size) :=
      L (e.coordinates p.labels.size (path.pullback p.labels.size
        (refinement.base.toricBoundary p.labels.size (refinement.marking.rays j))))
    (y.sectionCoeff, y.fiberCoeff, y.totalMultiplicity) =
      (R (hirzebruchFiberRay k), R (hirzebruchPositiveSectionRay k), refinement.totalMultiplicity H) := by
  let e := refinement.view.frame
  let q := p.inFrame e
  let path : Fan.StarPath refinement.base q.fan := refinement.view.path
  let A := p.inFramePullback e
  let H' := A.symm H
  have pair (j : Fin (hirzebruchFan k).rays.size) :
      let x (r : ℕ) :=
        refinement.view.path.pullback r (refinement.base.toricBoundary r (refinement.marking.rays j))
      (q.fan.gram q.labels.size).toBilin' (A.symm H) (x _) =
        (p.fan.gram p.labels.size).toBilin' H (e.coordinates p.labels.size (x _)) := by
    let x (r : ℕ) :=
      refinement.view.path.pullback r (refinement.base.toricBoundary r (refinement.marking.rays j))
    have h : (refinement.view.fan.gram q.labels.size).toBilin' (A.symm H) (x q.labels.size) =
        (p.fan.gram p.labels.size).toBilin' H (A (x q.labels.size)) := by
      simpa only [A, LinearEquiv.apply_symm_apply] using
        (p.inFramePullback_pairing e (A.symm H) (x q.labels.size)).symm
    exact h.trans (congrArg ((p.fan.gram p.labels.size).toBilin' H) (p.inFramePullback_family e x))
  have b := (hirzebruchPathCoefficients_pairings q k refinement.marking refinement.view.path (A.symm H)).1
  have a := hirzebruchPathCoefficients_positive_pairing q k refinement.marking refinement.view.path (A.symm H)
  dsimp only
  apply Prod.ext (b.symm.trans (pair _))
  apply Prod.ext (a.symm.trans (pair _))
  let M := framedCenterMultiplicity p e path H
  let indices := inFrameCenterIndex p e path
  rw [HirzebruchCoordinates.totalMultiplicity_def (hirzebruchPathCoefficients q k refinement.marking path H')]
  rw [hirzebruchPathCoefficients_centers q refinement.marking path H']
  have eq (c : Fin path.edges.length ⊕ Fin q.labels.size) :
      centerMultiplicity q path H' c = M (indices c) :=
    centerMultiplicity_inFrame p e path H c
  calc
    _ = ∑ c, M (indices c) := Finset.sum_congr rfl (fun c _ => eq c)
    _ = refinement.totalMultiplicity H := Equiv.sum_comp indices M

end ClusterFactorization.Descent
