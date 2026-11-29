/-
Copyright (c) 2026 The ClusterFactorization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ClusterFactorization contributors
-/

module

public import ClusterFactorization.Fan.Winding
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Planar sectors in the order of the ray cycle -/

public section

namespace ClusterFactorization.Fan

variable {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]

/-- A key in the positively oriented closed interval from `u` to `v`. The
interval may cross the cut at the positive horizontal ray. -/
def InDirectionInterval (u v x : 𝕜 × 𝕜) : Prop :=
  if u.2 < 0 ∧ 0 ≤ v.2 then
    directionKey u ≤ directionKey x ∨ directionKey x ≤ directionKey v
  else
    directionKey u ≤ directionKey x ∧ directionKey x ≤ directionKey v

private abbrev signedArea (u v : 𝕜 × 𝕜) := u.1 * v.2 - u.2 * v.1

omit [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] in
private theorem area_combination_y (u v x : 𝕜 × 𝕜) :
    signedArea u v * x.2 = signedArea x v * u.2 + signedArea u x * v.2 := by
  dsimp [signedArea]
  ring

/-- For positively oriented endpoints the direction keys determine whether the interval wraps. -/
theorem inDirectionInterval_iff (u v x : 𝕜 × 𝕜) (h : 0 < u.1 * v.2 - u.2 * v.1) :
    InDirectionInterval u v x ↔
      if directionKey u < directionKey v then
        directionKey u ≤ directionKey x ∧ directionKey x ≤ directionKey v
      else directionKey u ≤ directionKey x ∨ directionKey x ≤ directionKey v := by
  unfold InDirectionInterval
  by_cases cut : u.2 < 0 ∧ 0 ≤ v.2
  · rw [ite_eq_left cut, ite_eq_right fun hlt => (directionKey_lt_iff u v h).mp hlt cut]
  · rw [ite_eq_right cut, ite_eq_left ((directionKey_lt_iff u v h).mpr cut)]

private theorem interval_of_positive_areas (u v x : 𝕜 × 𝕜) (huv : 0 < signedArea u v)
    (hux : 0 < signedArea u x) (hxv : 0 < signedArea x v) : InDirectionInterval u v x := by
  have before := directionKey_lt_iff u x hux
  have after := directionKey_lt_iff x v hxv
  have hy := area_combination_y u v x
  unfold InDirectionInterval
  by_cases cut : u.2 < 0 ∧ 0 ≤ v.2
  · rw [ite_eq_left cut]
    by_cases hx : x.2 < 0
    · exact .inl (before.mpr (fun h => hx.not_ge h.2)).le
    · exact .inr (after.mpr (fun h => hx h.1)).le
  · rw [ite_eq_right cut]
    by_cases hu : u.2 < 0
    · have hv : v.2 < 0 := lt_of_not_ge fun hv => cut ⟨hu, hv⟩
      have neg : signedArea u v * x.2 < 0 := by
        rw [hy]
        exact add_neg (mul_neg_of_pos_of_neg hxv hu) (mul_neg_of_pos_of_neg hux hv)
      have hx := neg_of_mul_neg_right neg huv.le
      exact ⟨(before.mpr (fun h => hx.not_ge h.2)).le,
        (after.mpr (fun h => hv.not_ge h.2)).le⟩
    · refine ⟨(before.mpr (fun h => hu h.1)).le, (after.mpr ?_).le⟩
      intro h
      have nonneg : 0 ≤ signedArea u v * x.2 := by
        rw [hy]
        exact add_nonneg (mul_nonneg hxv.le (le_of_not_gt hu)) (mul_nonneg hux.le h.2)
      exact (mul_neg_of_pos_of_neg huv h.1).not_ge nonneg

/-- Every nonzero nonnegative combination of two positively oriented rays has
a direction in the closed interval of the two generating rays. -/
theorem inDirectionInterval_of_combination (u v : 𝕜 × 𝕜) (h : 0 < u.1 * v.2 - u.2 * v.1)
    {a b : 𝕜} (ha : 0 ≤ a) (hb : 0 ≤ b) (hne : 0 < a ∨ 0 < b) :
    InDirectionInterval u v (a * u.1 + b * v.1, a * u.2 + b * v.2) := by
  obtain hpos | rfl := ha.lt_or_eq
  · obtain hpos' | rfl := hb.lt_or_eq
    · apply interval_of_positive_areas u v _ h
      · calc
          0 < b * signedArea u v := mul_pos hpos' h
          _ = _ := by dsimp [signedArea]; ring
      · calc
          0 < a * signedArea u v := mul_pos hpos h
          _ = _ := by dsimp [signedArea]; ring
    · simp only [zero_mul, add_zero, InDirectionInterval, directionKey_scale hpos]
      split
      · exact .inl le_rfl
      · rename_i hcut
        exact ⟨le_rfl, ((directionKey_lt_iff u v h).mpr hcut).le⟩
  · have hpos := hne.resolve_left (lt_irrefl _)
    simp only [zero_mul, zero_add, InDirectionInterval, directionKey_scale hpos]
    split
    · exact .inr le_rfl
    · rename_i hcut
      exact ⟨((directionKey_lt_iff u v h).mpr hcut).le, le_rfl⟩

private theorem area_nonneg_of_key_le (u v : 𝕜 × 𝕜) (h : directionKey u ≤ directionKey v)
    (hs : ¬ (v.2 < 0 ∧ 0 ≤ u.2)) : 0 ≤ signedArea u v := by
  by_contra! hneg
  have hpos : 0 < v.1 * u.2 - v.2 * u.1 := by
    dsimp [signedArea] at hneg
    linarith only [hneg]
  exact (not_lt_of_ge h) ((directionKey_lt_iff v u hpos).mpr hs)

private theorem left_area_nonneg (u v x : 𝕜 × 𝕜) (hd : 0 < signedArea u v)
    (hu : u.2 < 0) (hx : 0 ≤ x.2) (hxv : directionKey x ≤ directionKey v)
    (hr : 0 ≤ signedArea x v) (hvy : 0 ≤ v.2) : 0 ≤ signedArea u x := by
  by_contra! hn
  have y := area_combination_y u v x
  have a := mul_nonpos_of_nonneg_of_nonpos hr hu.le
  have b := mul_nonpos_of_nonpos_of_nonneg hn.le hvy
  have c := mul_nonneg hd.le hx
  have ha : signedArea x v * u.2 = 0 := by linarith
  have hb : signedArea u x * v.2 = 0 := by linarith
  have hv₀ := (mul_eq_zero.mp hb).resolve_left hn.ne
  have hx₀ : x.2 = 0 := by
    rw [ha, hb, zero_add] at y
    exact (mul_eq_zero.mp y).resolve_left hd.ne'
  have hv₁ : 0 < v.1 := by
    dsimp [signedArea] at hd
    rw [hv₀, mul_zero, zero_sub, neg_pos] at hd
    exact pos_of_mul_neg_right hd hu.le
  have hx₁ : 0 ≤ x.1 := le_of_not_gt fun hn₁ => by
    exact hv₁.not_gt ((directionKey_le_of_horizontal_iff x v hx₀ hv₀).mp hxv hn₁)
  have := mul_nonpos_of_nonpos_of_nonneg hu.le hx₁
  dsimp [signedArea] at hn
  rw [hx₀, mul_zero] at hn
  linarith

/-- A direction in the closed interval has nonnegative areas with both bounding rays. -/
theorem areas_nonneg_of_inDirectionInterval (u v x : 𝕜 × 𝕜)
    (hd : 0 < u.1 * v.2 - u.2 * v.1) (h : InDirectionInterval u v x) :
    0 ≤ u.1 * x.2 - u.2 * x.1 ∧ 0 ≤ x.1 * v.2 - x.2 * v.1 := by
  change 0 ≤ signedArea u x ∧ 0 ≤ signedArea x v
  have y := area_combination_y u v x
  unfold InDirectionInterval at h
  by_cases cut : u.2 < 0 ∧ 0 ≤ v.2
  · rw [ite_eq_left cut] at h
    by_cases hx : x.2 < 0
    · have hux := h.resolve_right (not_le_of_gt (directionKey_lt_of_nonneg_of_neg v x cut.2 hx))
      have hl := area_nonneg_of_key_le u x hux (fun h => cut.1.not_ge h.2)
      refine ⟨hl, ?_⟩
      by_contra! hn
      have a := mul_pos_of_neg_of_neg hn cut.1
      have b := mul_nonneg hl cut.2
      have c := mul_neg_of_pos_of_neg hd hx
      linarith
    · have hxv := h.resolve_left (not_le_of_gt (directionKey_lt_of_nonneg_of_neg x u
        (le_of_not_gt hx) cut.1))
      have hr := area_nonneg_of_key_le x v hxv (fun h => cut.2.not_gt h.1)
      exact ⟨left_area_nonneg u v x hd cut.1 (le_of_not_gt hx) hxv hr cut.2, hr⟩
  · rw [ite_eq_right cut] at h
    by_cases hx : x.2 < 0
    · have hv : v.2 < 0 := lt_of_not_ge fun hv =>
        (not_le_of_gt (directionKey_lt_of_nonneg_of_neg v x hv hx)) h.2
      have hr := area_nonneg_of_key_le x v h.2 (fun h => hx.not_ge h.2)
      by_cases hu : u.2 < 0
      · exact ⟨area_nonneg_of_key_le u x h.1 (fun h => hu.not_ge h.2), hr⟩
      · refine ⟨?_, hr⟩
        by_contra! hn
        have a := mul_nonneg hr (le_of_not_gt hu)
        have b := mul_pos_of_neg_of_neg hn hv
        have c := mul_neg_of_pos_of_neg hd hx
        linarith
    · have hu : 0 ≤ u.2 := le_of_not_gt fun hu =>
        (not_le_of_gt (directionKey_lt_of_nonneg_of_neg x u (le_of_not_gt hx) hu)) h.1
      have hl := area_nonneg_of_key_le u x h.1 (fun h => hx h.1)
      by_cases hv : v.2 < 0
      · refine ⟨hl, ?_⟩
        by_contra! hn
        have a := mul_nonpos_of_nonpos_of_nonneg hn.le hu
        have b := mul_nonpos_of_nonneg_of_nonpos hl hv.le
        have c := mul_nonneg hd.le (le_of_not_gt hx)
        have ha : signedArea x v * u.2 = 0 := by linarith
        have hb : signedArea u x * v.2 = 0 := by linarith
        have hu₀ := (mul_eq_zero.mp ha).resolve_left hn.ne
        have hx₀ : x.2 = 0 := by
          rw [ha, hb, zero_add] at y
          exact (mul_eq_zero.mp y).resolve_left hd.ne'
        have hu₁ : u.1 < 0 := by
          have hprod : 0 < u.1 * v.2 := by simpa only [hu₀, zero_mul, sub_zero] using hd
          exact neg_of_mul_pos_left hprod hv.le
        have hx₁ := (directionKey_le_of_horizontal_iff u x hu₀ hx₀).mp h.1 hu₁
        have := mul_pos_of_neg_of_neg hx₁ hv
        dsimp [signedArea] at hn
        rw [hx₀, zero_mul, sub_zero] at hn
        linarith
      · exact ⟨hl, area_nonneg_of_key_le x v h.2 (fun h => hv h.1)⟩

end ClusterFactorization.Fan
