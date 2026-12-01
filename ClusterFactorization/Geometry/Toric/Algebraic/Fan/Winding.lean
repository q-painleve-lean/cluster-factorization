/-
Copyright (c) 2026 The ClusterFactorization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ClusterFactorization contributors
-/

module

public import ClusterFactorization.Geometry.Toric.Algebraic.Fan.Basic
public import Mathlib.Order.Prod.Lex.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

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

/-- A sequence with adjacent determinant one and a single winding can be
rotated at its cut to put the direction keys in strict order. -/
theorem exists_strictMono_direction_of_det_winding (rays : Array (ℤ × ℤ))
    (det : ∀ j : Fin rays.size, rayDet rays[j] rays[finRotate _ j] = 1)
    (winding : (Finset.univ.filter fun j : Fin rays.size =>
      rays[j].2 < 0 ∧ 0 ≤ rays[finRotate _ j].2).card = 1) (𝕜 : Type*)
    [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] :
    ∃ cut : Fin rays.size,
      StrictMono (fun i : Fin rays.size =>
        let u := rays[finCycle (finRotate _ cut) i]
        directionKey ((u.1 : 𝕜), (u.2 : 𝕜))) := by
  obtain ⟨cut, _, unique⟩ := Finset.card_eq_one_iff_existsUnique.mp winding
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
  have hd := det j
  simp only [rayDet, Matrix.det_fin_two_of] at hd
  let key (k : Fin rays.size) := directionKey ((rays[k].1 : 𝕜), (rays[k].2 : 𝕜))
  change key j < key (finCycle (finRotate _ cut) (finRotate _ i))
  rw [hnext]
  apply (directionKey_lt_iff _ _ ?_).2
  · intro h
    change (rays[j].2 : 𝕜) < 0 ∧ 0 ≤ (rays[finRotate _ j].2 : 𝕜) at h
    apply hj (unique j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩))
    · exact_mod_cast h.1
    · exact_mod_cast h.2
  · change (0 : 𝕜) < (rays[j].1 : 𝕜) * (rays[finRotate _ j].2 : 𝕜) -
      (rays[j].2 : 𝕜) * (rays[finRotate _ j].1 : 𝕜)
    exact_mod_cast (show 0 < rays[j].1 * rays[finRotate _ j].2 -
      rays[j].2 * rays[finRotate _ j].1 by linarith only [hd])

/-- Rotating the integer ray list to start just after its winding cut makes
the direction keys strictly increasing in ordinary array order. -/
theorem exists_strictMono_direction (f : Fan) (𝕜 : Type*)
    [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] :
    ∃ cut : Fin f.rays.size,
      StrictMono (fun i : Fin f.rays.size =>
        let u := f.rays[finCycle (finRotate _ cut) i]
        directionKey ((u.1 : 𝕜), (u.2 : 𝕜))) :=
  exists_strictMono_direction_of_det_winding f.rays f.smoothCycle.det_succ f.smoothCycle.winding 𝕜

/-- Adjacent determinant one forces primitivity, and a single winding forces distinct rays. -/
theorem isSmoothCycle_of_det_winding (rays : Array (ℤ × ℤ)) (size : 3 ≤ rays.size)
    (det : ∀ j : Fin rays.size, rayDet rays[j] rays[finRotate _ j] = 1)
    (winding : (Finset.univ.filter fun j : Fin rays.size =>
      rays[j].2 < 0 ∧ 0 ≤ rays[finRotate _ j].2).card = 1) : IsSmoothCycle rays := by
  refine ⟨size, ?_, ?_, det, winding⟩
  · intro j
    let u := rays[j]
    let v := rays[finRotate rays.size j]
    have hd := det j
    change rayDet u v = 1 at hd
    simp only [rayDet, Matrix.det_fin_two_of] at hd
    apply Nat.dvd_one.mp
    apply Int.natCast_dvd_natCast.mp
    change (u.1.gcd u.2 : ℤ) ∣ (1 : ℤ)
    rw [← hd]
    exact dvd_sub (dvd_mul_of_dvd_left (Int.gcd_dvd_left ..) _)
      (dvd_mul_of_dvd_right (Int.gcd_dvd_right ..) _)
  · obtain ⟨cut, sorted⟩ := exists_strictMono_direction_of_det_winding rays det winding ℚ
    let e := finCycle (finRotate _ cut)
    let key (k : Fin rays.size) := directionKey ((rays[k].1 : ℚ), (rays[k].2 : ℚ))
    apply List.nodup_iff_injective_get.mpr
    intro i j h
    change rays[(i : Fin rays.size)] = rays[(j : Fin rays.size)] at h
    apply e.symm.injective
    apply sorted.injective
    change key (e (e.symm i)) = key (e (e.symm j))
    rw [e.apply_symm_apply, e.apply_symm_apply]
    simp only [key, h]

/-- Strict order along the rotated cycle leaves no ray in the interior of
any interval between successive rays, excluding the winding cut itself. -/
theorem no_direction_between_successors (f : Fan) (𝕜 : Type*)
    [Field 𝕜] [LinearOrder 𝕜] (cut : Fin f.rays.size) :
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

/-- Cyclic reindexing of a validated ray list preserves its smooth-cycle certificate. -/
theorem isSmoothCycle_of_reindex (f : Fan) (out : Array (ℤ × ℤ))
    (e : Fin f.rays.size ≃ Fin out.size)
    (succ : ∀ i, e (finRotate _ i) = finRotate _ (e i))
    (point : ∀ i, out[e i] = f.rays[i]) : IsSmoothCycle out := by
  have size : f.rays.size = out.size := by simpa only [Fintype.card_fin] using Fintype.card_congr e
  apply isSmoothCycle_of_det_winding out (size ▸ f.smoothCycle.three_le)
  · intro j
    obtain ⟨i, rfl⟩ := e.surjective j
    have head : out[finRotate _ (e i)] = out[e (finRotate _ i)] :=
      congrArg (fun j : Fin out.size => out[j]) (succ i).symm
    rw [head, point, point]
    exact f.smoothCycle.det_succ i
  · let crossing (i : Fin out.size) : ℕ := if out[i].2 < 0 ∧ 0 ≤ out[finRotate _ i].2 then 1 else 0
    rw [Finset.card_filter]
    change (∑ i, crossing i) = 1
    rw [← Equiv.sum_comp e crossing]
    simp only [crossing, ← succ, point, ← Finset.card_filter]
    exact f.smoothCycle.winding

private theorem winding_nonpositive (f : Fan) :
    (Finset.univ.filter fun j : Fin f.rays.size =>
      f.rays[j].2 ≤ 0 ∧ 0 < f.rays[finRotate _ j].2).card = 1 := by
  let turn := finRotate f.rays.size
  let y (i : Fin f.rays.size) := f.rays[i].2
  let weak (i : Fin f.rays.size) : ℕ := if y i ≤ 0 ∧ 0 < y (turn i) then 1 else 0
  let strict (i : Fin f.rays.size) : ℕ := if y i < 0 ∧ 0 ≤ y (turn i) then 1 else 0
  let atZero (i : Fin f.rays.size) : ℕ := if y i = 0 ∧ 0 < y (turn i) then 1 else 0
  have signAtZero (i : Fin f.rays.size) (zero : y (turn i) = 0) : y (turn (turn i)) = -y i := by
    let x := f.rays[turn i].1
    have before := f.smoothCycle.det_succ i
    have after := f.smoothCycle.det_succ (turn i)
    simp only [rayDet, Matrix.det_fin_two_of] at before after
    change f.rays[i].1 * y (turn i) - x * y i = 1 at before
    change x * y (turn (turn i)) - f.rays[turn (turn i)].1 * y (turn i) = 1 at after
    rw [zero, mul_zero, zero_sub] at before
    rw [zero, mul_zero, sub_zero] at after
    have nonzero : x ≠ 0 := by
      intro eq
      rw [eq, zero_mul] at after
      omega
    have value : x * (y (turn (turn i)) + y i) = 0 := by linear_combination after - before
    have cancel := (mul_eq_zero.mp value).resolve_left nonzero
    omega
  have localBalance (i : Fin f.rays.size) : strict i + atZero i = weak i + atZero (turn i) := by
    have test : (y (turn i) = 0 ∧ 0 < y (turn (turn i))) ↔ (y (turn i) = 0 ∧ y i < 0) := by
      constructor <;> rintro ⟨zero, sign⟩
      · have eq := signAtZero i zero
        exact ⟨zero, by omega⟩
      · rw [signAtZero i zero]
        exact ⟨zero, by omega⟩
    simp only [strict, atZero, weak, test]
    split_ifs <;> omega
  have sums := Finset.sum_congr
    (rfl : (Finset.univ : Finset (Fin f.rays.size)) = Finset.univ)
    (fun i _ => localBalance i)
  simp only [Finset.sum_add_distrib, Equiv.sum_comp turn atZero] at sums
  have count : (∑ i, strict i) = 1 := by
    simpa only [Finset.card_filter] using f.smoothCycle.winding
  rw [Finset.card_filter]
  change ∑ i, weak i = 1
  omega

/-- A reindexing which reverses the successor, combined with reflection across the
horizontal axis, preserves the smooth-cycle conditions. -/
theorem isSmoothCycle_of_reflected (f : Fan) (out : Array (ℤ × ℤ))
    (e : Fin out.size ≃ Fin f.rays.size)
    (succ : ∀ i, finRotate _ (e (finRotate _ i)) = e i)
    (rays : ∀ i, out[i] = reflectRay f.rays[e i]) : IsSmoothCycle out := by
  have size : out.size = f.rays.size := by simpa only [Fintype.card_fin] using Fintype.card_congr e
  refine isSmoothCycle_of_det_winding out (size.symm ▸ f.smoothCycle.three_le) ?_ ?_
  · intro i
    have before := f.smoothCycle.det_succ (e (finRotate _ i))
    have endpoint : f.rays[finRotate _ (e (finRotate _ i))] = f.rays[e i] :=
      congrArg (fun k : Fin f.rays.size => f.rays[k]) (succ i)
    rw [endpoint] at before
    rw [rays, rays, rayDet_reflectRay, rayDet_flip, neg_neg, before]
  · let index := (finRotate out.size).trans e
    let crossing (j : Fin f.rays.size) : ℕ := if f.rays[j].2 ≤ 0 ∧ 0 < f.rays[finRotate _ j].2 then 1 else 0
    have one : (∑ j, crossing j) = 1 := by
      simpa only [Finset.card_filter] using f.winding_nonpositive
    rw [← Equiv.sum_comp index crossing] at one
    rw [Finset.card_filter]
    have terms (i : Fin out.size) :
        (if out[i].2 < 0 ∧ 0 ≤ out[finRotate _ i].2 then (1 : ℕ) else 0) = crossing (index i) := by
      change _ = if f.rays[e (finRotate _ i)].2 ≤ 0 ∧ 0 < f.rays[finRotate _ (e (finRotate _ i))].2 then 1 else 0
      have endpoint : f.rays[finRotate _ (e (finRotate _ i))].2 = f.rays[e i].2 :=
        congrArg (fun k : Fin f.rays.size => f.rays[k].2) (succ i)
      simp only [rays i, rays (finRotate _ i), reflectRay, endpoint, neg_lt_zero, neg_nonneg, and_comm]
    simp only [terms]
    exact one

/-- Reflect each ray and reverse the cyclic order while fixing its first position. -/
def reflectedRays (p : Fan) : Array (ℤ × ℤ) :=
  haveI := p.first.neZero
  Array.ofFn fun i : Fin p.rays.size => Fan.reflectRay p.rays[(Fin.reflectIndices rfl) i]

/-- The reflected array contains the same number of rays. -/
@[simp] theorem reflectedRays_size (f : Fan) : f.reflectedRays.size = f.rays.size := by
  unfold reflectedRays
  exact Array.size_ofFn

/-- Reflection accompanied by reversal preserves smoothness and completeness. -/
theorem reflectedRays_smooth (p : Fan) : IsSmoothCycle p.reflectedRays := by
  have := p.first.neZero
  let size := p.reflectedRays_size
  have : NeZero p.reflectedRays.size := size.symm ▸ p.first.neZero
  let e := Fin.reflectIndices size
  apply p.isSmoothCycle_of_reflected _ e
  · intro i
    rw [Fin.reflectIndices_succ, Equiv.apply_symm_apply]
  · intro i
    -- Reading the array constructed by `ofFn` uses the reflected index with the same value.
    change (Array.ofFn fun j : Fin p.rays.size => Fan.reflectRay p.rays[(Fin.reflectIndices rfl) j])[i.val] = _
    exact (Array.getElem_ofFn _).trans
      (congrArg (fun j : Fin p.rays.size => Fan.reflectRay p.rays[j]) (Fin.reflectIndices_finCongr size i))

/-- Read the ray corresponding to an original ray after reflection. -/
theorem reflectedRays_at (p : Fan) {f : Fan} (size : p.rays.size = f.rays.size)
    (rays : f.rays = p.reflectedRays) (i : Fin p.rays.size) :
    have := p.first.neZero
    f.rays[Fin.reflectIndices size i] = Fan.reflectRay p.rays[i] := by
  have := p.first.neZero
  let j := Fin.reflectIndices rfl i
  have bound : j.val < p.reflectedRays.size := by
    rw [reflectedRays, Array.size_ofFn]
    exact j.isLt
  have h := congrArg (fun a : Array (ℤ × ℤ) => a[j.val]?) rays
  rw [← Array.some_getElem_eq_getElem? _ _ (size ▸ j.isLt),
    ← Array.some_getElem_eq_getElem? _ _ bound] at h
  apply (Option.some.inj h).trans
  simp only [reflectedRays, Array.getElem_ofFn]
  have eq : (⟨j.val, j.isLt⟩ : Fin p.rays.size) = j := rfl
  rw [eq]
  -- The array lookup reflects the already reflected index.
  change Fan.reflectRay p.rays[-(-i)] = _
  exact congrArg (fun k : Fin p.rays.size => Fan.reflectRay p.rays[k]) (neg_neg i)

/-- Read an original ray by the reflected ray index. -/
theorem reflectedRays_back (p : Fan) (f : Fan)
    (size : p.rays.size = f.rays.size) (rays : f.rays = p.reflectedRays) (i : Fin f.rays.size) :
    haveI := p.first.neZero
    p.rays[(Fin.reflectIndices size).symm i] = Fan.reflectRay f.rays[i] := by
  have := p.first.neZero
  let forward := Fin.reflectIndices size
  have h := congrArg Fan.reflectRay (p.reflectedRays_at size rays (forward.symm i))
  have index := congrArg (fun j : Fin f.rays.size => f.rays[j]) (forward.apply_symm_apply i)
  rw [index] at h
  simpa [Fan.reflectRay] using h.symm

/-- Applying the ray reflection twice recovers the original ray array. -/
theorem reflectedRays_twice (p : Fan) {f : Fan} (size : p.rays.size = f.rays.size)
    (rays : f.rays = p.reflectedRays) : f.reflectedRays = p.rays := by
  have := p.first.neZero
  have : NeZero f.rays.size := size ▸ p.first.neZero
  apply Array.ext (by simp only [reflectedRays, Array.size_ofFn]; exact size.symm)
  intro j _ hj
  let i : Fin p.rays.size := ⟨j, hj⟩
  have h := p.reflectedRays_at size rays i
  simp only [reflectedRays, Array.getElem_ofFn]
  -- The second reflection uses the index obtained by transporting `i` to the new size.
  change Fan.reflectRay f.rays[Fin.reflectIndices rfl (finCongr size i)] = _
  have eq := congrArg (fun k : Fin f.rays.size => Fan.reflectRay f.rays[k]) (Fin.reflectIndices_finCongr size i)
  refine eq.trans (congrArg Fan.reflectRay h |>.trans ?_)
  simp [Fan.reflectRay, i]

end ClusterFactorization.Fan
