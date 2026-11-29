/-
Copyright (c) 2026 The ClusterFactorization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ClusterFactorization contributors
-/

module

public import ClusterFactorization.Fan.Basic
public import Mathlib.Order.Prod.Lex.Basic
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# The order of a validated ray cycle

Cut the circle at the nonnegative horizontal axis. Within each open
half-plane the slope `-x/y` increases in the positive direction. The two
horizontal rays have their own positions in the order.
-/

public section

open Prod.Lex

namespace ClusterFactorization.Fan

private def halfPlane {𝕜 : Type*} [Zero 𝕜] [LT 𝕜] [DecidableLT 𝕜]
    (u : 𝕜 × 𝕜) : ℕ :=
  if 0 < u.2 then 1 else if u.2 < 0 then 3 else if u.1 < 0 then 2 else 0

/-- A lexicographic coordinate for directions, ordered from the positive horizontal axis. -/
def directionKey {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜] (u : 𝕜 × 𝕜) : ℕ ×ₗ 𝕜 :=
  toLex (halfPlane u, -u.1 / u.2)

/-- Scaling a ray by a positive factor leaves its direction key unchanged. -/
theorem directionKey_scale {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    {t : 𝕜} (ht : 0 < t) (u : 𝕜 × 𝕜) :
    directionKey (t * u.1, t * u.2) = directionKey u := by
  unfold directionKey
  congr 2
  · have hneg (x : 𝕜) : t * x < 0 ↔ x < 0 := by
      simpa only [mul_zero] using (mul_lt_mul_iff_right₀ ht : t * x < t * 0 ↔ x < 0)
    simp [halfPlane, mul_pos_iff_of_pos_left ht, hneg]
  · by_cases hy : u.2 = 0
    · simp [hy]
    · change -(t * u.1) / (t * u.2) = -u.1 / u.2
      field_simp [ht.ne', hy]

/-- The keys with nonnegative second coordinate precede those with negative second coordinate. -/
theorem directionKey_lt_of_nonneg_of_neg {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜]
    (u v : 𝕜 × 𝕜) (hu : 0 ≤ u.2) (hv : v.2 < 0) : directionKey u < directionKey v := by
  simp only [directionKey, Prod.Lex.toLex_lt_toLex, halfPlane, not_lt_of_gt hv,
    not_lt.mpr hu, hv, ite_false, ite_true]
  split
  · exact .inl (by decide)
  · split <;> exact .inl (by decide)

/-- Among horizontal directions, the nonnegative first-coordinate key precedes the negative one. -/
theorem directionKey_le_of_horizontal_iff {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜]
    (u v : 𝕜 × 𝕜) (hu : u.2 = 0) (hv : v.2 = 0) :
    directionKey u ≤ directionKey v ↔ (u.1 < 0 → v.1 < 0) := by
  simp only [directionKey, Prod.Lex.toLex_le_toLex, halfPlane, hu, hv, lt_irrefl,
    ite_false, div_zero, le_refl, and_true]
  by_cases hu' : u.1 < 0 <;> by_cases hv' : v.1 < 0 <;> simp [hu', hv']

/-- When the determinant is positive, an adjacent step increases the key
exactly when the step does not cross the cut. -/
theorem directionKey_lt_iff {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    (u v : 𝕜 × 𝕜) (h : 0 < u.1 * v.2 - u.2 * v.1) :
    directionKey u < directionKey v ↔ ¬(u.2 < 0 ∧ 0 ≤ v.2) := by
  rcases lt_trichotomy u.2 0 with hu | hu | hu <;>
    rcases lt_trichotomy v.2 0 with hv | hv | hv
  · simp only [directionKey, Prod.Lex.toLex_lt_toLex, halfPlane, not_lt_of_gt hu,
      not_lt_of_gt hv, ite_false, hu, hv, ite_true, lt_self_iff_false, true_and, false_or,
      not_le_of_gt, and_false, not_false_eq_true, iff_true]
    rw [neg_div, neg_div, ← div_neg_eq_neg_div, ← div_neg_eq_neg_div,
      div_lt_div_iff₀ (neg_pos.mpr hu) (neg_pos.mpr hv)]
    linarith only [h]
  · have hx : 0 < v.1 := by
      rw [hv, mul_zero, zero_sub, neg_pos] at h
      exact pos_of_mul_neg_right h (le_of_lt hu)
    simp [directionKey, Prod.Lex.toLex_lt_toLex, halfPlane, hu, hv,
      not_lt_of_gt hu, not_lt_of_gt hx]
  · simp [directionKey, Prod.Lex.toLex_lt_toLex, halfPlane, hu, hv, not_lt_of_gt hu,
      hv.le]
  · have hx : u.1 < 0 := by
      rw [hu, zero_mul, sub_zero] at h
      exact neg_of_mul_pos_left h (le_of_lt hv)
    simp [directionKey, Prod.Lex.toLex_lt_toLex, halfPlane, hu, hv,
      not_lt_of_gt hv, hx]
  · simp [hu, hv] at h
  · have hx : 0 < u.1 := by
      rw [hu, zero_mul, sub_zero] at h
      exact pos_of_mul_pos_left h hv.le
    simp [directionKey, Prod.Lex.toLex_lt_toLex, halfPlane, hu, hv,
      not_lt_of_gt hx]
  · simp [directionKey, Prod.Lex.toLex_lt_toLex, halfPlane, hu, hv, not_lt_of_gt hv]
  · have hx : v.1 < 0 := by
      rw [hv, mul_zero, zero_sub, neg_pos] at h
      exact neg_of_mul_neg_right h hu.le
    simp [directionKey, Prod.Lex.toLex_lt_toLex, halfPlane, hu, hv, hx, hu.le]
  · simp only [directionKey, Prod.Lex.toLex_lt_toLex, halfPlane, hu, hv, ite_true,
      lt_self_iff_false, true_and, false_or, not_lt_of_gt hu, false_and,
      not_false_eq_true, iff_true]
    rw [div_lt_div_iff₀ hu hv]
    linarith only [h]

/-- The input edge that crosses the nonnegative horizontal axis is unique. -/
theorem existsUnique_windingCut (f : Fan) :
    ∃! i : Fin f.rays.size, f.rays[i].2 < 0 ∧ 0 ≤ f.rays[finRotate _ i].2 := by
  simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using
    Finset.card_eq_one_iff_existsUnique.mp f.smoothCycle.winding

private theorem rotate_strictMono {α : Type*} [Preorder α] {n : ℕ} (g : Fin n → α)
    (h : ∀ i : Fin n, (i : ℕ) + 1 < n → g i < g (finRotate n i)) : StrictMono g := by
  cases n with
  | zero => exact fun {i} => i.elim0
  | succ n =>
    apply Fin.strictMono_iff_lt_succ.mpr
    intro i
    have heq : finRotate (n + 1) i.castSucc = i.succ := by
      apply Fin.val_injective
      rw [coe_finRotate_of_ne_last (by simpa [Fin.ext_iff] using i.isLt.ne)]
      rfl
    simpa only [heq] using h i.castSucc (Nat.succ_lt_succ i.isLt)

/-- Rotating the integer ray list to start just after its winding cut makes
the direction keys strictly increasing in ordinary array order. -/
theorem exists_strictMono_direction (f : Fan) (𝕜 : Type*)
    [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] :
    ∃ cut : Fin f.rays.size,
      StrictMono (fun i : Fin f.rays.size =>
        let u := f.rays[finCycle (finRotate _ cut) i]
        directionKey ((u.1 : 𝕜), (u.2 : 𝕜))) := by
  obtain ⟨cut, _, unique⟩ := f.existsUnique_windingCut
  refine ⟨cut, rotate_strictMono _ fun i hi => ?_⟩
  have := cut.neZero
  let j := finCycle (finRotate _ cut) i
  have hj : j ≠ cut := by
    intro heq
    have hlast : i + 1 = 0 := by
      have hcancel := congrArg (· - cut) heq
      simpa [j, finCycle_apply, finRotate_apply, add_left_comm, add_comm 1 cut, add_assoc] using
        hcancel
    have hval := congrArg Fin.val hlast
    simp [Fin.add_def, Nat.mod_eq_of_lt hi] at hval
  have hnext : finCycle (finRotate _ cut) (finRotate _ i) = finRotate _ j := by
    simp [j, add_right_comm]
  have hd := f.smoothCycle.det_succ j
  simp only [rayDet, Matrix.det_fin_two_of] at hd
  let key (k : Fin f.rays.size) := directionKey ((f.rays[k].1 : 𝕜), (f.rays[k].2 : 𝕜))
  change key j < key (finCycle (finRotate _ cut) (finRotate _ i))
  rw [hnext]
  apply (directionKey_lt_iff _ _ ?_).2
  · intro h
    change (f.rays[j].2 : 𝕜) < 0 ∧ 0 ≤ (f.rays[finRotate _ j].2 : 𝕜) at h
    apply hj (unique j ⟨?_, ?_⟩)
    · exact_mod_cast h.1
    · exact_mod_cast h.2
  · change (0 : 𝕜) < (f.rays[j].1 : 𝕜) * (f.rays[finRotate _ j].2 : 𝕜) -
      (f.rays[j].2 : 𝕜) * (f.rays[finRotate _ j].1 : 𝕜)
    exact_mod_cast (show 0 < f.rays[j].1 * f.rays[finRotate _ j].2 -
      f.rays[j].2 * f.rays[finRotate _ j].1 by linarith only [hd])

/-- Strict order along the rotated cycle leaves no ray in the interior of
any interval between successive rays, excluding the winding cut itself. -/
theorem no_direction_between_successors (f : Fan) (𝕜 : Type*)
    [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] (cut : Fin f.rays.size) :
    let key (i : Fin f.rays.size) :=
      let u := f.rays[finCycle (finRotate _ cut) i]
      directionKey ((u.1 : 𝕜), (u.2 : 𝕜))
    StrictMono key → ∀ i j : Fin f.rays.size, (i : ℕ) + 1 < f.rays.size →
      ¬ (key i < key j ∧ key j < key (finRotate _ i)) := by
  intro key ordered i j hi hbetween
  have hleft : (i : ℕ) < j := ordered.lt_iff_lt.mp hbetween.1
  have hright : (j : ℕ) < (finRotate _ i : Fin f.rays.size) :=
    ordered.lt_iff_lt.mp hbetween.2
  have := i.neZero
  have hone : 1 < f.rays.size := by have := f.smoothCycle.three_le; omega
  simp [finRotate_apply, Fin.add_def, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hone] at hright
  omega

end ClusterFactorization.Fan
