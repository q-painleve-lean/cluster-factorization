/-
Copyright (c) 2026 The ClusterFactorization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ClusterFactorization contributors
-/

module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Multiset.Sort

import Mathlib.Data.Finset.Max
import Mathlib.Data.Multiset.AddSub
import Mathlib.Data.Multiset.MapFold
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Numerical comparisons in the degree descent

These estimates concern the multiplicities after the lattice identities and
nonnegativity have been supplied by the marked presentations.
-/

public section

namespace ClusterFactorization.Descent

/-- Sum the largest `k` terms of a finite multiset. Missing terms contribute zero. -/
def largestSum (s : Multiset ℤ) (k : ℕ) : ℤ :=
  ((s.sort (· ≥ ·)).take k).sum

@[simp] theorem largestSum_zero (s : Multiset ℤ) : largestSum s 0 = 0 := by
  unfold largestSum
  rfl

@[simp] theorem largestSum_empty (k : ℕ) : largestSum (0 : Multiset ℤ) k = 0 := by
  simp [largestSum]

/-- Removing one occurrence of a maximum removes the head of the descending sort. -/
theorem sort_descending_eq_cons_erase_of_max {s : Multiset ℤ} {a : ℤ} (h : a ∈ s)
    (maximum : ∀ b ∈ s, b ≤ a) : s.sort (· ≥ ·) = a :: (s.erase a).sort (· ≥ ·) := by
  have order : ∀ b ∈ s.erase a, a ≥ b := fun b hb => maximum b (Multiset.mem_of_mem_erase hb)
  exact (congrArg (fun v : Multiset ℤ => v.sort (· ≥ ·)) (Multiset.cons_erase h)).symm.trans
    (Multiset.sort_cons a (s.erase a) (· ≥ ·) order)

theorem largestSum_succ_of_max {s : Multiset ℤ} {a : ℤ} (h : a ∈ s)
    (maximum : ∀ b ∈ s, b ≤ a) (k : ℕ) :
    largestSum s (k + 1) = a + largestSum (s.erase a) k := by
  simp only [largestSum, sort_descending_eq_cons_erase_of_max h maximum, List.take_succ_cons, List.sum_cons]

/-- Some subset of the given size realizes the largest terms with their repetitions. -/
private theorem exists_topSelection {I : Type*} [DecidableEq I] (J : Finset I) (m : I → ℤ) (k : ℕ) :
    ∃ U ⊆ J, U.card = min k J.card ∧ (∑ i ∈ U, m i) = largestSum (J.val.map m) k ∧
      ∀ i ∈ U, ∀ j ∈ J, j ∉ U → m j ≤ m i := by
  induction k generalizing J with
  | zero =>
    exact ⟨∅, Finset.empty_subset _, by simp, by simp, by simp⟩
  | succ k ih =>
    rcases J.eq_empty_or_nonempty with rfl | hJ
    · exact ⟨∅, le_rfl, by simp, by simp, by simp⟩
    obtain ⟨i, hi, hmax⟩ := J.exists_max_image m hJ
    obtain ⟨U, hU, hcard, hsum, hOrder⟩ := ih (J.erase i)
    have hiU : i ∉ U := fun h => (Finset.mem_erase.mp (hU h)).1 rfl
    have hiM : m i ∈ J.val.map m := Multiset.mem_map.mpr ⟨i, Finset.mem_def.mp hi, rfl⟩
    have hmaxM : ∀ x ∈ J.val.map m, x ≤ m i := by
      intro x hx
      obtain ⟨j, hj, rfl⟩ := Multiset.mem_map.mp hx
      exact hmax j (Finset.mem_def.mpr hj)
    have herase : (J.erase i).val.map m = (J.val.map m).erase (m i) := by
      rw [Finset.erase_val]
      exact Multiset.map_erase_of_mem m J.val (Finset.mem_def.mp hi)
    refine ⟨insert i U, Finset.insert_subset hi (hU.trans (Finset.erase_subset i J)), ?_, ?_, ?_⟩
    · rw [Finset.card_insert_of_notMem hiU, hcard]
      change Nat.succ (min k (J.erase i).card) = min (Nat.succ k) (J.card)
      rw [← Nat.succ_min_succ]
      exact congrArg (min (k + 1)) (Finset.card_erase_add_one hi)
    · rw [Finset.sum_insert hiU, hsum, herase, largestSum_succ_of_max hiM hmaxM]
    · intro x hx j hj no
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact hmax j hj
      · apply hOrder x hx j
        · exact Finset.mem_erase.mpr ⟨fun eq => no (eq ▸ Finset.mem_insert_self i U), hj⟩
        · exact fun h => no (Finset.mem_insert_of_mem h)

/-- A cut separating the top terms. Its correction uses `k` even when the
selection has fewer entries, since that case uses the cut zero. -/
private theorem exists_topSelection_cut {I : Type*} [DecidableEq I] (J : Finset I) (m : I → ℤ) (k : ℕ) (b : ℤ)
    (hb : 0 ≤ b) (nonneg : ∀ i ∈ J, 0 ≤ m i) (low : ∀ i ∈ J, 2 * m i ≤ b) :
    ∃ U ⊆ J, ∃ t : ℤ, 0 ≤ t ∧ 2 * t ≤ b ∧
      (∑ i ∈ U, m i) = largestSum (J.val.map m) k ∧ (U.card : ℤ) * t = (k : ℤ) * t ∧
      (∀ i ∈ U, t ≤ m i) ∧ ∀ i ∈ J, i ∉ U → m i ≤ t := by
  obtain ⟨U, hU, card, sum, order⟩ := exists_topSelection J m k
  by_cases shortage : J.card < k
  · have all : U = J := Finset.eq_of_subset_of_card_le hU (by rw [card, min_eq_right shortage.le])
    refine ⟨U, hU, 0, le_rfl, by simpa using hb, sum, by simp, fun i hi => nonneg i (hU hi), ?_⟩
    intro i hi outside
    exact False.elim (outside (all ▸ hi))
  have full : U.card = k := card.trans (min_eq_left (Nat.le_of_not_gt shortage))
  refine ⟨U, hU, ?_⟩
  rcases U.eq_empty_or_nonempty with h | h
  · refine ⟨b / 2, by omega, by omega, sum, by rw [full], ?_, ?_⟩
    · simp [h]
    · intro i hi _
      have := low i hi
      omega
  · obtain ⟨i, hi, hmin⟩ := U.exists_min_image m h
    exact ⟨m i, nonneg i (hU hi), low i (hU hi), sum, by rw [full], hmin, fun j hj hjU => order i hi j hj hjU⟩

private theorem sum_mul_bound {I : Type*} [Fintype I] (m : I → ℤ) (c b : ℤ)
    (nonneg : ∀ i, 0 ≤ m i) (h : ∀ i, c * m i ≤ b) :
    c * (∑ i, m i ^ 2) ≤ b * (∑ i, m i) := by
  rw [Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  have bound := mul_le_mul_of_nonneg_right (h i) (nonneg i)
  simpa only [pow_two, mul_assoc] using bound

/-- A plane degree greater than one has a center of multiplicity greater than one third
of the degree. The proper-center reduction uses incidence separately. -/
theorem exists_plane_high {I : Type*} [Fintype I] (m : I → ℤ) (d : ℤ)
    (hd : 1 < d) (nonneg : ∀ i, 0 ≤ m i)
    (hsq : ∑ i, m i ^ 2 = d ^ 2 - 1) (hsum : ∑ i, m i = 3 * d - 3) :
    ∃ i, d < 3 * m i := by
  by_contra! h
  have bound := sum_mul_bound m 3 d nonneg h
  rw [hsq, hsum] at bound
  nlinarith

/-- Choose the first high plane multiplicity in the fixed order of its integer data. -/
def firstPlaneHigh {n : ℕ} (m : Fin n → ℤ) (d : ℤ)
    (hd : 1 < d) (nonneg : ∀ i, 0 ≤ m i)
    (hsq : ∑ i, m i ^ 2 = d ^ 2 - 1) (hsum : ∑ i, m i = 3 * d - 3) :
    { i : Fin n // d < 3 * m i } :=
  let high (i : Fin n) := decide (d < 3 * m i)
  match h : (List.finRange n).find? high with
  | some i =>
    have hi : high i = true := List.find?_some h
    ⟨i, of_decide_eq_true hi⟩
  | none => False.elim (by
    obtain ⟨i, hi⟩ := exists_plane_high m d hd nonneg hsq hsum
    exact List.find?_eq_none.mp h i (List.mem_finRange i) (decide_eq_true hi))

/-- If all multiplicities are at most half the fiber degree, the Hirzebruch index
can only be zero or one, and the corresponding exit degree satisfies a strict bound. -/
theorem hirzebruch_no_high {I : Type*} [Fintype I] (m : I → ℤ) (a b k : ℤ)
    (hb : 0 < b) (hk : 0 ≤ k) (hsection : k * b ≤ a)
    (nonneg : ∀ i, 0 ≤ m i) (low : ∀ i, 2 * m i ≤ b)
    (hsq : ∑ i, m i ^ 2 = 2 * a * b - k * b ^ 2 - 1)
    (hsum : ∑ i, m i = 2 * a + (2 - k) * b - 3) :
    (k = 0 ∧ a < b) ∨ (k = 1 ∧ 2 * a < 3 * b) := by
  have bound := sum_mul_bound m 2 b nonneg low
  rw [hsq, hsum] at bound
  have hb1 : 1 ≤ b := by omega
  have hcorrection : -3 * b + 2 < 0 := by omega
  have hprod : (2 * a) * b < ((k + 2) * b) * b := by nlinarith
  have hlin := lt_of_mul_lt_mul_right hprod hb.le
  have hklt : k < 2 := by
    by_contra! h
    have hmul := mul_le_mul_of_nonneg_right h hb.le
    nlinarith
  have hcase : k = 0 ∨ k = 1 := by omega
  rcases hcase with rfl | rfl
  · left
    constructor <;> omega
  · right
    constructor <;> omega

/-- An unused low multiplicity at or below the cut contributes to the deficit. -/
theorem low_deficit (b t m : ℤ) (hm : 0 ≤ m) (hcut : m ≤ t) :
    (b - 2 * t) * m ≤ m * (b - 2 * m) := by
  have h := mul_nonneg hm (sub_nonneg.mpr hcut)
  nlinarith

/-- A selected low multiplicity contributes the deficit with the explicit correction
for exceeding the cut. -/
theorem selected_deficit (b t m : ℤ) (hm : 0 ≤ m) (hcut : t ≤ m) (hlow : 2 * m ≤ b) :
    (b - 2 * t) * m - 2 * b * (m - t) ≤ m * (b - 2 * m) := by
  have h := mul_nonneg (sub_nonneg.mpr hcut) (show 0 ≤ b - m by omega)
  nlinarith

/-- Sum the deficit across the positive section, using the cut separating the
selected centers from all others. -/
theorem sum_section_deficit {I : Type*} [DecidableEq I] (J U : Finset I) (m : I → ℤ) (b t : ℤ)
    (subset : U ⊆ J) (nonneg : ∀ i ∈ J, 0 ≤ m i)
    (low : ∀ i ∈ J, 2 * m i ≤ b)
    (selected : ∀ i ∈ U, t ≤ m i) (unselected : ∀ i ∈ J, i ∉ U → m i ≤ t) :
    (b - 2 * t) * (∑ i ∈ J, m i) -
      2 * b * ((∑ i ∈ U, m i) - U.card * t) ≤ ∑ i ∈ J, m i * (b - 2 * m i) := by
  let discount (i : I) := if i ∈ U then 2 * b * (m i - t) else 0
  have hpoint : ∀ i ∈ J, (b - 2 * t) * m i - discount i ≤ m i * (b - 2 * m i) := by
    intro i hi
    by_cases h : i ∈ U
    · simpa [discount, h] using selected_deficit b t (m i) (nonneg i hi) (selected i h) (low i hi)
    · simpa [discount, h] using low_deficit b t (m i) (nonneg i hi) (unselected i hi h)
  have hfilter : J.filter (fun i => i ∈ U) = U := by
    ext i
    exact (Finset.mem_filter.trans ⟨And.right, fun h => ⟨subset h, h⟩⟩)
  have hdiscount : ∑ i ∈ J, discount i = 2 * b * ((∑ i ∈ U, m i) - U.card * t) := by
    unfold discount
    rw [← Finset.sum_filter, hfilter, ← Finset.mul_sum, Finset.sum_sub_distrib,
      Finset.sum_const, nsmul_eq_mul]
  have h := Finset.sum_le_sum hpoint
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hdiscount] at h
  exact h

/-- The positive contribution of a high center is bounded by its multiplicity and
the upper bound given by the fiber incidence. -/
theorem high_contribution (b m : ℤ) (hhigh : b < 2 * m) (hfiber : m ≤ b) :
    m * (2 * m - b) ≤ 2 * b * m - b ^ 2 := by
  have h := mul_nonneg (sub_nonneg.mpr hfiber) (sub_nonneg.mpr hhigh.le)
  nlinarith

/-- Combine the deficit on the positive section with the high-center bound. -/
theorem hirzebruch_exit_from_deficit (a b k W H Δ r t : ℤ)
    (hb : 2 ≤ b) (ht : 0 ≤ t)
    (high : 2 * (2 * a * b - k * b ^ 2 - 1) ≤
      b * (2 * a + (2 - k) * b - 3) + 2 * b * H - r * b ^ 2 - Δ)
    (deficit : b * (k * b - 2 * W) - (b - 2 * t) ≤ Δ) :
    2 * (a - W - H) < (2 - r) * b := by
  have hbound : 2 * b * (a - W - H) ≤ (2 - r) * b ^ 2 - 2 * b + 2 - 2 * t := by
    linear_combination high + deficit
  have correction : -2 * b + 2 - 2 * t < 0 := by omega
  have hstrict : (2 * (a - W - H)) * b < ((2 - r) * b) * b := by nlinarith
  exact lt_of_mul_lt_mul_right hstrict (by omega)

/-- For unit fiber degree with some high center, the integer equalities force one
high center and Hirzebruch index zero. -/
theorem hirzebruch_unit_fiber (a k h : ℤ) (ha : a ≤ 1) (hk : 0 ≤ k)
    (high : 0 < h) (hsq : h = 2 * a - k - 1) : a = 1 ∧ k = 0 ∧ h = 1 := by
  omega

/-- The upper bound on the sum of squares after charging the deficit of the section. -/
private theorem square_le_of_sections {I : Type*} [Fintype I] [DecidableEq I]
    (J A : Finset I) (m : I → ℤ) (b : ℤ) (apart : Disjoint J A)
    (nonneg : ∀ i, 0 ≤ m i) (low : ∀ i ∉ A, 2 * m i ≤ b)
    (high : ∀ i ∈ A, b < 2 * m i ∧ m i ≤ b) :
    2 * (∑ i, m i ^ 2) ≤ b * (∑ i, m i) + 2 * b * (∑ i ∈ A, m i) -
      (A.card : ℤ) * b ^ 2 - ∑ i ∈ J, m i * (b - 2 * m i) := by
  have each (i : I) (_ : i ∈ (Finset.univ : Finset I)) :
      2 * m i ^ 2 ≤ b * m i + (if i ∈ A then 2 * b * m i - b ^ 2 else 0) -
        (if i ∈ J then m i * (b - 2 * m i) else 0) := by
    by_cases hi : i ∈ A
    · have hj : i ∉ J := fun h => Finset.disjoint_left.mp apart h hi
      rw [ite_eq_left hi, ite_eq_right hj, sub_zero]
      have h := high_contribution b (m i) (high i hi).1 (high i hi).2
      nlinarith only [h]
    · rw [ite_eq_right hi, add_zero]
      by_cases hj : i ∈ J
      · rw [ite_eq_left hj]
        ring_nf
        exact le_rfl
      · rw [ite_eq_right hj, sub_zero]
        have h := mul_le_mul_of_nonneg_right (low i hi) (nonneg i)
        nlinarith only [h]
  have total := Finset.sum_le_sum each
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_filter,
    Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul] at total
  simpa only [add_sub_assoc] using total

/-- The initial high fibers and the top section centers force the strict exit inequality. -/
theorem hirzebruch_exit_topSection {I : Type*} [Fintype I] [DecidableEq I]
    (J A : Finset I) (m : I → ℤ) (a b : ℤ) (k : ℕ)
    (hb : 0 < b) (hindex : (k : ℤ) * b ≤ a) (apart : Disjoint J A) (hasHigh : A.Nonempty)
    (nonneg : ∀ i, 0 ≤ m i) (low : ∀ i ∉ A, 2 * m i ≤ b)
    (high : ∀ i ∈ A, b < 2 * m i ∧ m i ≤ b)
    (sectionSum : a - 1 ≤ ∑ i ∈ J, m i)
    (hsq : ∑ i, m i ^ 2 = 2 * a * b - (k : ℤ) * b ^ 2 - 1)
    (hsum : ∑ i, m i = 2 * a + (2 - (k : ℤ)) * b - 3) :
    2 * (a - largestSum (J.val.map m) k - ∑ i ∈ A, m i) < (2 - (A.card : ℤ)) * b := by
  have lowJ (i : I) (hi : i ∈ J) : 2 * m i ≤ b := low i (Finset.disjoint_left.mp apart hi)
  by_cases hb2 : 2 ≤ b
  · obtain ⟨U, hU, t, ht, htcut, hsumU, hcard, hselected, hremainder⟩ :=
      exists_topSelection_cut J m k b hb.le (fun i _ => nonneg i) lowJ
    have deficit := sum_section_deficit J U m b t hU (fun i _ => nonneg i) lowJ hselected hremainder
    rw [hsumU, hcard] at deficit
    have hmon := mul_le_mul_of_nonneg_left (show (k : ℤ) * b - 1 ≤ ∑ i ∈ J, m i by omega)
      (sub_nonneg.mpr htcut)
    have Δ : b * ((k : ℤ) * b - 2 * largestSum (J.val.map m) k) - (b - 2 * t) ≤
        ∑ i ∈ J, m i * (b - 2 * m i) := by
      calc
        _ = (b - 2 * t) * ((k : ℤ) * b - 1) -
            2 * b * (largestSum (J.val.map m) k - (k : ℤ) * t) := by ring
        _ ≤ _ := (sub_le_sub_right hmon _).trans deficit
    have h := square_le_of_sections J A m b apart nonneg low high
    rw [hsq, hsum] at h
    exact hirzebruch_exit_from_deficit a b k _ _ _ A.card t hb2 ht h Δ
  · have hb1 : b = 1 := by omega
    subst b
    have values (i : I) : m i = if i ∈ A then 1 else 0 := by
      by_cases hi : i ∈ A
      · rw [ite_eq_left hi]
        obtain ⟨h₁, h₂⟩ := high i hi
        omega
      · rw [ite_eq_right hi]
        have h₁ := nonneg i
        have h₂ := low i hi
        omega
    have sumJ : (∑ i ∈ J, m i) = 0 := Finset.sum_eq_zero (fun i hi => by
      rw [values, ite_eq_right (Finset.disjoint_left.mp apart hi)])
    have sumA : (∑ i ∈ A, m i) = (A.card : ℤ) := by
      calc
        _ = ∑ i ∈ A, (1 : ℤ) := Finset.sum_congr rfl (fun i hi => by rw [values, ite_eq_left hi])
        _ = _ := by simp
    have squares : (∑ i, m i ^ 2) = A.card := by
      calc
        _ = ∑ i, if i ∈ A then (1 : ℤ) else 0 := by
          apply Finset.sum_congr rfl
          intro i _
          rw [values]
          split <;> simp
        _ = _ := by simp
    have count_pos : (0 : ℤ) < A.card := by exact_mod_cast Finset.card_pos.mpr hasHigh
    rw [sumJ] at sectionSum
    rw [squares] at hsq
    have unit := hirzebruch_unit_fiber a k A.card (by omega) (by omega) count_pos (by simpa using hsq)
    have hk : k = 0 := by exact_mod_cast unit.2.1
    rw [hk, largestSum_zero, unit.1, sumA, unit.2.2]
    decide

end ClusterFactorization.Descent
