/-
Copyright (c) 2026 The ClusterFactorization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ClusterFactorization contributors
-/

module

public import ClusterFactorization.Geometry.Toric.Algebraic.Fan.Winding
public import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.SplitIfs

/-!
# The integer ray insertion for star subdivision

Insert the sum of two consecutive rays immediately after the first one, also
when the subdivided edge was the one returning to the start of the cycle.
-/

public section

namespace ClusterFactorization.Fan

/-- A nonnegative horizontal-axis crossing counts one positive turn when summed around a cycle. -/
private def crosses (u v : ℤ × ℤ) : ℕ := if u.2 < 0 ∧ 0 ≤ v.2 then 1 else 0

private theorem crosses_add (u v : ℤ × ℤ) :
    crosses u (u + v) + crosses (u + v) v = crosses u v := by
  rcases u with ⟨ux, uy⟩
  rcases v with ⟨vx, vy⟩
  by_cases hu : uy < 0 <;> by_cases hv : vy < 0 <;> by_cases hm : uy + vy < 0 <;>
    simp [crosses, hu, hv, hm, not_le.mpr, le_of_not_gt] <;> omega

/-- The new ray tuple. The inserted index is `j.succ`; `j.succ.succAbove`
maps all old ray positions to their positions after the insertion. -/
def starRayTuple (f : Fan) (j : Fin f.rays.size) : Fin (f.rays.size + 1) → ℤ × ℤ :=
  Fin.insertNth j.succ (f.rays[j] + f.rays[finRotate _ j]) (fun k => f.rays[k])

/-- The inserted ray is the sum of the two rays bounding the edge. -/
theorem starRayTuple_at_inserted (f : Fan) (j : Fin f.rays.size) :
    f.starRayTuple j j.succ = f.rays[j] + f.rays[finRotate _ j] := by
  simp [starRayTuple]

/-- The insertion carries each old ray to its image under `succAbove`. -/
theorem starRayTuple_at_old (f : Fan) (j k : Fin f.rays.size) :
    f.starRayTuple j (j.succ.succAbove k) = f.rays[k] := by
  simp [starRayTuple]

/-- A star insertion preserves determinant one on all adjacent pairs. -/
theorem starRayTuple_det (f : Fan) (j : Fin f.rays.size) (k : Fin (f.rays.size + 1)) :
    rayDet (f.starRayTuple j k) (f.starRayTuple j (finRotate _ k)) = 1 := by
  induction k using Fin.succAboveCases j.succ with
  | x =>
    rw [Fin.rotate_inserted_succ, f.starRayTuple_at_inserted, f.starRayTuple_at_old]
    have hd := f.smoothCycle.det_succ j
    simp only [rayDet, Matrix.det_fin_two_of, Prod.fst_add, Prod.snd_add] at hd ⊢
    linear_combination hd
  | p k =>
    by_cases h : k = j
    · subst k
      rw [Fin.rotate_succAbove_self, f.starRayTuple_at_old, f.starRayTuple_at_inserted]
      have hd := f.smoothCycle.det_succ j
      simp only [rayDet, Matrix.det_fin_two_of, Prod.fst_add, Prod.snd_add] at hd ⊢
      linear_combination hd
    · rw [Fin.rotate_succAbove_of_ne h, f.starRayTuple_at_old, f.starRayTuple_at_old]
      exact f.smoothCycle.det_succ k

/-- Ray insertion preserves the winding count, including across the cyclic wrap. -/
theorem starRayTuple_winding (f : Fan) (j : Fin f.rays.size) :
    (Finset.univ.filter fun k : Fin (f.rays.size + 1) =>
      (f.starRayTuple j k).2 < 0 ∧ 0 ≤ (f.starRayTuple j (finRotate _ k)).2).card = 1 := by
  rw [Finset.card_filter]
  let crossing (k : Fin (f.rays.size + 1)) := crosses (f.starRayTuple j k)
    (f.starRayTuple j (finRotate _ k))
  let original (k : Fin f.rays.size) := crosses f.rays[k] f.rays[finRotate _ k]
  change ∑ k, crossing k = 1
  rw [Fin.sum_univ_succAbove crossing j.succ]
  have hone : ∑ k, original k = 1 := by
    simpa [original, crosses, ← Finset.card_filter] using f.smoothCycle.winding
  have hsingle : (∑ k : Fin f.rays.size, if k = j then crossing j.succ else 0) = crossing j.succ := by
    simp
  calc
    _ = ∑ k : Fin f.rays.size,
        (crossing (j.succ.succAbove k) + if k = j then crossing j.succ else 0) := by
      rw [Finset.sum_add_distrib, hsingle, add_comm]
    _ = ∑ k, original k := by
      apply Finset.sum_congr rfl
      intro k _
      by_cases h : k = j
      · subst k
        simp only [crossing, original, Fin.rotate_succAbove_self, Fin.rotate_inserted_succ,
          f.starRayTuple_at_old, f.starRayTuple_at_inserted]
        exact crosses_add _ _
      · simp only [crossing, original, ite_eq_right h, add_zero, Fin.rotate_succAbove_of_ne h,
          f.starRayTuple_at_old]
    _ = 1 := hone

/-- Subdivide the cone at edge `j`, keeping the original start and inserting
the new ray immediately after `j`. -/
def starSubdivide (f : Fan) (j : Fin f.rays.size) : Fan :=
  let rays := Array.ofFn (f.starRayTuple j)
  have hsize : rays.size = f.rays.size + 1 := Array.size_ofFn
  let e := finCongr hsize
  have hget (k : Fin rays.size) : rays[k] = f.starRayTuple j (e k) := by
    change (Array.ofFn (f.starRayTuple j))[k.val] = _
    rw [Array.getElem_ofFn]
    rfl
  have hrotate (k : Fin rays.size) : e (finRotate _ k) = finRotate _ (e k) :=
    Fin.finCongr_rotate hsize k
  ⟨rays, isSmoothCycle_of_det_winding rays (hsize ▸ f.smoothCycle.three_le.step)
    (by
      intro k
      rw [hget, hget, hrotate]
      exact f.starRayTuple_det j (e k))
    (by
      rw [Finset.card_filter]
      simp only [hget, hrotate]
      let crossing (k : Fin (f.rays.size + 1)) := crosses (f.starRayTuple j k)
        (f.starRayTuple j (finRotate _ k))
      change (∑ k, crossing (e k)) = 1
      rw [Equiv.sum_comp e crossing]
      simpa [crossing, crosses, ← Finset.card_filter] using f.starRayTuple_winding j)⟩

/-- The star subdivision uses exactly the computed ray tuple. -/
theorem starSubdivide_rays (f : Fan) (j : Fin f.rays.size) :
    (f.starSubdivide j).rays = Array.ofFn (f.starRayTuple j) := by
  unfold starSubdivide
  rfl

/-- A star subdivision increases the size of the ray array by one. -/
theorem starSubdivide_size (f : Fan) (j : Fin f.rays.size) :
    (f.starSubdivide j).rays.size = f.rays.size + 1 := by
  rw [f.starSubdivide_rays j, Array.size_ofFn]

/-- The position of an old ray after subdividing the edge at `j`. -/
@[expose] def starSubdivideLift (f : Fan) (j k : Fin f.rays.size) : Fin (f.starSubdivide j).rays.size :=
  finCongr (f.starSubdivide_size j).symm (j.succ.succAbove k)

/-- The position of the new ray in the subdivided cycle. -/
@[expose] def starSubdivideInserted (f : Fan) (j : Fin f.rays.size) : Fin (f.starSubdivide j).rays.size :=
  finCongr (f.starSubdivide_size j).symm j.succ

private theorem starSubdivide_get (f : Fan) (j : Fin f.rays.size)
    (k : Fin (f.starSubdivide j).rays.size) :
    (f.starSubdivide j).rays[k] = f.starRayTuple j (finCongr (f.starSubdivide_size j) k) :=
  Array.getElem_ofFn _

/-- Old ray vectors are carried unchanged to their lifted positions. -/
theorem starSubdivide_get_lift (f : Fan) (j k : Fin f.rays.size) :
    (f.starSubdivide j).rays[f.starSubdivideLift j k] = f.rays[k] := by
  rw [starSubdivide_get]
  exact f.starRayTuple_at_old j k

/-- The inserted vector is the sum of the endpoints of the subdivided cone. -/
theorem starSubdivide_get_inserted (f : Fan) (j : Fin f.rays.size) :
    (f.starSubdivide j).rays[f.starSubdivideInserted j] = f.rays[j] + f.rays[finRotate _ j] := by
  rw [starSubdivide_get]
  exact f.starRayTuple_at_inserted j

/-- An edge away from the inserted ray retains its successor. -/
theorem starSubdivide_succ_lift (f : Fan) (j k : Fin f.rays.size) (h : k ≠ j) :
    finRotate _ (f.starSubdivideLift j k) = f.starSubdivideLift j (finRotate _ k) := by
  simp only [starSubdivideLift, ← Fin.finCongr_rotate, Fin.rotate_succAbove_of_ne h]

/-- In the subdivided cycle the first endpoint is followed by the new ray. -/
theorem starSubdivide_succ_edge (f : Fan) (j : Fin f.rays.size) :
    finRotate _ (f.starSubdivideLift j j) = f.starSubdivideInserted j := by
  simp only [starSubdivideLift, starSubdivideInserted, ← Fin.finCongr_rotate, Fin.rotate_succAbove_self]

/-- In the subdivided cycle the new ray is followed by the second endpoint. -/
theorem starSubdivide_succ_inserted (f : Fan) (j : Fin f.rays.size) :
    finRotate _ (f.starSubdivideInserted j) = f.starSubdivideLift j (finRotate _ j) := by
  simp only [starSubdivideInserted, starSubdivideLift, ← Fin.finCongr_rotate, Fin.rotate_inserted_succ]

/-- Lifting ray positions is injective. -/
theorem starSubdivideLift_injective (f : Fan) (j : Fin f.rays.size) :
    Function.Injective (f.starSubdivideLift j) :=
  (finCongr (f.starSubdivide_size j).symm).injective.comp Fin.succAbove_right_injective

/-- An old ray position stays distinct from the inserted ray. -/
theorem starSubdivideLift_ne_inserted (f : Fan) (j k : Fin f.rays.size) :
    f.starSubdivideLift j k ≠ f.starSubdivideInserted j :=
  (finCongr (f.starSubdivide_size j).symm).injective.ne (Fin.succAbove_ne _ _)

/-- The position of an old ray after a star depends only on its position and the edge position. -/
theorem starSubdivideLift_val (f : Fan) (j k : Fin f.rays.size) :
    (f.starSubdivideLift j k).val = if k.val ≤ j.val then k.val else k.val + 1 := by
  simp only [starSubdivideLift, finCongr_apply, Fin.val_cast, Fin.succAbove_succ_val]

/-- The new ray is immediately after the tail of the subdivided edge. -/
theorem starSubdivideInserted_val (f : Fan) (j : Fin f.rays.size) :
    (f.starSubdivideInserted j).val = j.val + 1 := by
  simp only [starSubdivideInserted, finCongr_apply, Fin.val_cast, Fin.val_succ]

/-- The inserted ray follows the lifted first endpoint. -/
theorem starSubdivide_pred_inserted (f : Fan) (j : Fin f.rays.size) :
    (finRotate _).symm (f.starSubdivideInserted j) = f.starSubdivideLift j j :=
  (Equiv.symm_apply_eq _).mpr (f.starSubdivide_succ_edge j).symm

/-- The lifted second endpoint follows the inserted ray. -/
theorem starSubdivide_pred_edge (f : Fan) (j : Fin f.rays.size) :
    (finRotate _).symm (f.starSubdivideLift j (finRotate _ j)) = f.starSubdivideInserted j :=
  (Equiv.symm_apply_eq _).mpr (f.starSubdivide_succ_inserted j).symm

/-- An edge away from the inserted ray retains its predecessor. -/
theorem starSubdivide_pred_lift (f : Fan) (j k : Fin f.rays.size) (h : k ≠ finRotate _ j) :
    (finRotate _).symm (f.starSubdivideLift j k) =
      f.starSubdivideLift j ((finRotate _).symm k) := by
  have hprev : (finRotate _).symm k ≠ j := fun hprev =>
    h ((Equiv.symm_apply_eq _).mp hprev)
  apply (Equiv.symm_apply_eq _).mpr
  rw [f.starSubdivide_succ_lift j _ hprev, Equiv.apply_symm_apply]

/-- A position in the new cycle is the inserted position or lifts an old position. -/
theorem starSubdivide_eq_inserted_or_lift (f : Fan) (j : Fin f.rays.size)
    (k : Fin (f.starSubdivide j).rays.size) :
    k = f.starSubdivideInserted j ∨ ∃ l, k = f.starSubdivideLift j l := by
  let e := finCongr (f.starSubdivide_size j)
  suffices e k = j.succ ∨ ∃ l, e k = j.succ.succAbove l by
    rcases this with h | ⟨l, h⟩
    · exact .inl (e.eq_symm_apply.mpr h)
    · exact .inr ⟨l, e.eq_symm_apply.mpr h⟩
  induction e k using Fin.succAboveCases j.succ with
  | x => exact .inl rfl
  | p l => exact .inr ⟨l, rfl⟩

private theorem eraseStarRayTuple (f : Fan) (j : Fin f.rays.size) :
    (Array.ofFn (f.starRayTuple j)).eraseIdx (j.val + 1)
      (by simp) = f.rays := by
  apply Array.ext
  · simp [Array.size_eraseIdx]
  · intro k hleft hright
    rw [Array.getElem_eraseIdx]
    have hk : f.starRayTuple j (j.succ.succAbove ⟨k, hright⟩) = f.rays[k] :=
      f.starRayTuple_at_old j ⟨k, hright⟩
    by_cases h : k ≤ j.val
    · rw [dite_eq_left (by omega), Array.getElem_ofFn]
      convert hk using 2
      apply Fin.val_injective
      simp [Fin.succAbove_succ_val, h]
    · rw [dite_eq_right (by omega), Array.getElem_ofFn]
      convert hk using 2
      apply Fin.val_injective
      simp [Fin.succAbove_succ_val, h]

/-- Erasing the inserted ray restores the original array, including its starting ray. -/
theorem starSubdivide_erase (f : Fan) (j : Fin f.rays.size) :
    (f.starSubdivide j).rays.eraseIdx (j.val + 1)
      (by rw [f.starSubdivide_size j]; omega) = f.rays := by
  exact eraseStarRayTuple f j

/-- A ray can be removed only when it is the sum of its neighbors and the
remaining cyclic sequence still validates. -/
inductive UnstarError
  | notNeighborSum
  | invalidFan (error : InputError)
  deriving DecidableEq, Repr

/-- Remove a star ray at the fan level. The decorated operation additionally
checks interior labels and the boundary subdivision history. -/
def unstarSubdivide (f : Fan) (q : Fin f.rays.size) : Except UnstarError Fan :=
  let next := finRotate f.rays.size
  if f.rays[q] = f.rays[next.symm q] + f.rays[next q] then
    (Fan.validate (f.rays.eraseIdx q.val)).mapError .invalidFan
  else .error .notNeighborSum

/-- A successful inverse star step deletes the specified ray and that ray
was the sum of its two neighbors. -/
theorem unstarSubdivide_sound {f : Fan} {q : Fin f.rays.size} {g : Fan}
    (h : f.unstarSubdivide q = .ok g) :
    g.rays = f.rays.eraseIdx q.val ∧
      f.rays[q] = f.rays[(finRotate _).symm q] + f.rays[finRotate _ q] := by
  unfold unstarSubdivide at h
  dsimp only at h
  split at h
  · rename_i hsum
    cases checked : Fan.validate (f.rays.eraseIdx q.val) with
    | error error => simp [checked, Except.mapError] at h
    | ok valid =>
      have eq : valid = g := by simpa [checked, Except.mapError] using h
      subst valid
      exact ⟨Fan.validate_rays checked, hsum⟩
  · cases h

/-- The surviving ray array has one fewer entry. -/
theorem unstarSubdivide_size {f g : Fan} {q : Fin f.rays.size}
    (h : f.unstarSubdivide q = .ok g) : g.rays.size = f.rays.size - 1 := by
  rw [(unstarSubdivide_sound h).1, Array.size_eraseIdx]

/-- The position of a surviving old ray in the shortened ray array. -/
def unstarSubdivideIndex {f g : Fan} (q : Fin f.rays.size)
    (h : f.unstarSubdivide q = .ok g) (i : Fin f.rays.size) (hne : i ≠ q) :
    Fin g.rays.size :=
  let e := finCongr (show f.rays.size = g.rays.size + 1 from by
    have hs := unstarSubdivide_size h
    have hq := q.isLt
    omega)
  (finSuccAboveEquiv (e q)).symm ⟨e i, e.injective.ne hne⟩

/-- Removing the inserted ray of a forward star step succeeds and restores the original fan. -/
theorem unstarSubdivide_starSubdivide (f : Fan) (j : Fin f.rays.size) :
    (f.starSubdivide j).unstarSubdivide (finCongr (f.starSubdivide_size j).symm j.succ) = .ok f := by
  let g := f.starSubdivide j
  change g.unstarSubdivide (f.starSubdivideInserted j) = .ok f
  have hsum : g.rays[f.starSubdivideInserted j] =
      g.rays[(finRotate _).symm (f.starSubdivideInserted j)] +
      g.rays[finRotate _ (f.starSubdivideInserted j)] := by
    dsimp only [g]
    simp only [f.starSubdivide_pred_inserted j, f.starSubdivide_succ_inserted j,
      f.starSubdivide_get_inserted j, f.starSubdivide_get_lift]
  have herase : g.rays.eraseIdx (f.starSubdivideInserted j).val = f.rays := f.starSubdivide_erase j
  unfold unstarSubdivide
  dsimp only
  rw [ite_eq_left hsum, herase, validate_complete f.smoothCycle]
  rfl

/-- The shortened index of a lifted ray is its original index. -/
theorem unstarSubdivideIndex_lift (f : Fan) (edge i : Fin f.rays.size) :
    unstarSubdivideIndex (f.starSubdivideInserted edge) (f.unstarSubdivide_starSubdivide edge)
      (f.starSubdivideLift edge i) (f.starSubdivideLift_ne_inserted edge i) = i := by
  change (finSuccAboveEquiv edge.succ).symm ⟨edge.succ.succAbove i, Fin.succAbove_ne _ _⟩ = i
  apply (finSuccAboveEquiv edge.succ).injective
  rw [Equiv.apply_symm_apply]
  exact Subtype.ext rfl

end ClusterFactorization.Fan
