/-
Copyright (c) 2026 The ClusterFactorization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ClusterFactorization contributors
-/

module

public import Mathlib.Algebra.Group.Equiv.Basic
public import Mathlib.Data.Fin.SuccPred
public import Mathlib.Logic.Equiv.Fin.Rotate

import Mathlib.Data.Fin.Rev
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.SplitIfs
import ClusterFactorization.Data.Nat.Mod

/-! # Inserting into a finite cyclic order -/

public section

namespace Fin

/-- The cyclic successor wraps exactly at the last index. -/
theorem val_finRotate {n : ℕ} (i : Fin n) :
    (finRotate n i).val = if i.val + 1 < n then i.val + 1 else 0 := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero i.pos.ne'
  rw [coe_finRotate]
  by_cases hi : i = Fin.last n
  · simp [hi]
  · simp [hi, Nat.succ_lt_succ (Fin.val_lt_last hi)]

/-- Inserting after `j` increases precisely the positions strictly after it. -/
theorem succAbove_succ_val {n : ℕ} (j k : Fin n) :
    (j.succ.succAbove k).val = if k.val ≤ j.val then k.val else k.val + 1 := by
  by_cases h : k.val ≤ j.val
  · rw [Fin.succAbove_of_castSucc_lt _ _ (by exact Fin.lt_def.mpr (Nat.lt_succ_of_le h))]
    simp [h]
  · rw [Fin.succAbove_of_le_castSucc _ _ (by exact Fin.le_def.mpr (Nat.lt_of_not_ge h))]
    simp [h]

/-- A change of size proof preserves the cyclic successor. -/
theorem finCongr_rotate {n m : ℕ} (h : n = m) (k : Fin n) :
    finCongr h (finRotate _ k) = finRotate _ (finCongr h k) := by
  subst m
  rfl

/-- The lifted tail of a split edge is followed by the inserted position. -/
theorem rotate_succAbove_self {n : ℕ} (j : Fin n) :
    finRotate (n + 1) (j.succ.succAbove j) = j.succ := by
  apply Fin.val_injective
  simp only [val_finRotate, succAbove_succ_val, le_rfl, ite_true, Fin.val_succ]
  simp [Nat.succ_lt_succ j.isLt]

/-- The inserted position is followed by the lifted head of the split edge. -/
theorem rotate_inserted_succ {n : ℕ} (j : Fin n) :
    finRotate (n + 1) j.succ = j.succ.succAbove (finRotate n j) := by
  apply Fin.val_injective
  simp only [val_finRotate, succAbove_succ_val, Fin.val_succ]
  split <;> split <;> simp_all

/-- Away from the split edge the lifted position keeps its successor. -/
theorem rotate_succAbove_of_ne {n : ℕ} {j k : Fin n} (h : k ≠ j) :
    finRotate (n + 1) (j.succ.succAbove k) = j.succ.succAbove (finRotate n k) := by
  have hval : k.val ≠ j.val := fun heq => h (Fin.val_injective heq)
  apply Fin.val_injective
  simp only [val_finRotate, succAbove_succ_val]
  split <;> split <;> split <;> simp_all <;> omega

/-- Match two cyclic index types, sending zero to the chosen origin. -/
@[expose] def cycleIndices {n m : ℕ} (size : n = m) (origin : Fin m) : Fin n ≃ Fin m :=
  (finCongr size).trans (finCycle origin)

theorem cycleIndices_apply {n m : ℕ} (size : n = m) (origin : Fin m) (i : Fin n) :
    cycleIndices size origin i = (haveI := origin.neZero; finCongr size i + origin) := by
  rfl

theorem cycleIndices_succ {n m : ℕ} (size : n = m) (origin : Fin m) (i : Fin n) :
    cycleIndices size origin (finRotate n i) = finRotate m (cycleIndices size origin i) := by
  let _ := origin.neZero
  rw [cycleIndices_apply, cycleIndices_apply, Fin.finCongr_rotate]
  simp only [finRotate_apply]
  exact add_right_comm _ _ _

theorem cycleIndices_first {n m : ℕ} (size : n = m) (origin : Fin m) (i : Fin n)
    (hi : i.val = 0) : cycleIndices size origin i = origin := by
  let _ := origin.neZero
  rw [cycleIndices_apply]
  have hz : finCongr size i = 0 := by
    apply Fin.ext
    change i.val = 0 % m
    simpa only [Nat.zero_mod] using hi
  rw [hz, zero_add]

end Fin

namespace ClusterFactorization.Fan

/-- A successor-preserving map between finite cycles is determined by its first value. -/
theorem eq_cycleIndices {n m : ℕ} (e : Fin n ≃ Fin m) (first : Fin n) (hfirst : first.val = 0)
    (succ : ∀ i, e (finRotate _ i) = finRotate _ (e i)) :
    let size : n = m := by simpa only [Fintype.card_fin] using Fintype.card_congr e
    e = Fin.cycleIndices size (e first) := by
  let size : n = m := by simpa only [Fintype.card_fin] using Fintype.card_congr e
  let r := Fin.cycleIndices size (e first)
  have hs (i : Fin n) : r (finRotate _ i) = finRotate _ (r i) :=
    Fin.cycleIndices_succ size (e first) i
  change e = r
  apply Equiv.ext
  intro i
  induction i using (measure (Fin.val : Fin n → ℕ)).wf.induction with
  | h i ih =>
    by_cases hi : i.val = 0
    · have eq : i = first := Fin.ext (hi.trans hfirst.symm)
      subst i
      exact (Fin.cycleIndices_first size (e first) first hfirst).symm
    · let pred : Fin n := ⟨i.val - 1, by omega⟩
      have prev : pred.val < i.val := by dsimp [pred]; omega
      have rotate : finRotate n pred = i := by
        have := i.neZero
        apply Fin.val_injective
        rw [finRotate_apply, Fin.val_add]
        have one : (1 : Fin n).val = 1 := by
          have hn : 1 < n := by omega
          exact Nat.mod_eq_of_lt hn
        rw [one, Nat.mod_eq_of_lt]
        · dsimp [pred]
          omega
        · dsimp [pred]
          omega
      have ep := ih pred prev
      rw [← rotate, succ, hs, ep]

end ClusterFactorization.Fan

namespace Fin

/-- Inserting the same edge in two cyclically aligned lists preserves the alignment of old
positions. The new offset is the lifted position of the original start. -/
theorem finCycle_succAbove_insert {n : ℕ} (edge k offset : Fin n) :
    finCycle ((finCycle offset edge).succ.succAbove offset) (edge.succ.succAbove k) =
      (finCycle offset edge).succ.succAbove (finCycle offset k) := by
  let j := finCycle offset edge
  have h₁ := (edge.succ.succAbove k).isLt
  have h₂ := (j.succ.succAbove offset).isLt
  apply Fin.ext
  change ((edge.succ.succAbove k).val + (j.succ.succAbove offset).val) % (n + 1) =
    (j.succ.succAbove (finCycle offset k)).val
  rw [Nat.add_mod_eq_if_lt_of_lt h₁ h₂]
  simp only [Fin.succAbove_succ_val, j, finCycle_apply, Fin.val_add,
    Nat.add_mod_eq_if_lt_of_lt edge.isLt offset.isLt, Nat.add_mod_eq_if_lt_of_lt k.isLt offset.isLt]
  have hi := edge.isLt
  have hk := k.isLt
  have ho := offset.isLt
  split_ifs <;> omega

/-- Cyclic alignment carries the inserted position to the other inserted position. -/
theorem finCycle_inserted {n : ℕ} (edge offset : Fin n) :
    finCycle ((finCycle offset edge).succ.succAbove offset) edge.succ =
      (finCycle offset edge).succ := by
  let j := finCycle offset edge
  have h₁ := edge.succ.isLt
  have h₂ := (j.succ.succAbove offset).isLt
  apply Fin.ext
  change (edge.succ.val + (j.succ.succAbove offset).val) % (n + 1) = j.succ.val
  rw [Nat.add_mod_eq_if_lt_of_lt h₁ h₂]
  simp only [Fin.succAbove_succ_val, j, finCycle_apply, Fin.val_add, Fin.val_succ,
    Nat.add_mod_eq_if_lt_of_lt edge.isLt offset.isLt]
  have hi := edge.isLt
  have ho := offset.isLt
  split_ifs <;> omega

/-- Resizing both index types commutes with a cyclic identification. -/
theorem finCongr_cycleIndices {n m n' m' : ℕ} (hn : n = n') (hm : m = m') (size : n = m)
    (origin : Fin m) (i : Fin n) :
    finCongr hm (cycleIndices size origin i) =
      cycleIndices (hn.symm.trans (size.trans hm)) (finCongr hm origin) (finCongr hn i) := by
  subst n' m'
  rfl

/-- Corresponding old positions still correspond when the same edge is split. -/
theorem cycleIndices_subdivide_lift {n m : ℕ} (size : n = m) (origin : Fin m) (edge i : Fin n) :
    let j := cycleIndices size origin edge
    cycleIndices (congrArg (· + 1) size) (j.succ.succAbove origin) (edge.succ.succAbove i) =
      j.succ.succAbove (cycleIndices size origin i) := by
  subst m
  exact finCycle_succAbove_insert edge i origin

/-- The inserted positions also correspond after a simultaneous split. -/
theorem cycleIndices_subdivide_inserted {n m : ℕ} (size : n = m) (origin : Fin m) (edge : Fin n) :
    let j := cycleIndices size origin edge
    cycleIndices (congrArg (· + 1) size) (j.succ.succAbove origin) edge.succ = j.succ := by
  subst m
  exact finCycle_inserted edge origin

/-- An edge reflected about vertex zero has the old head as its new tail. -/
theorem neg_rotate_eq_rev {n : ℕ} [NeZero n] (j : Fin n) :
    -(finRotate _ j) = j.rev := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero j.pos.ne'
  apply neg_eq_iff_eq_neg.mpr
  apply Fin.ext
  simp only [finRotate_apply, Fin.val_add_one, Fin.val_neg, Fin.val_rev]
  by_cases last : j = Fin.last n
  · simp [last]
  · have nonzero : j.rev ≠ 0 := fun eq => last (by rw [← j.rev_rev, eq, Fin.rev_zero])
    rw [ite_eq_right last, ite_eq_right nonzero]
    have bound := j.isLt
    omega

/-- A cyclic reflection maps a newly inserted position to the new position on the reflected edge. -/
theorem neg_reflected_inserted {n : ℕ} (j : Fin n) : (-j.rev.succ : Fin (n + 1)) = j.succ := by
  apply Fin.ext
  simp only [Fin.val_neg, Fin.succ_ne_zero, ite_false, Fin.val_succ, Fin.val_rev]
  have := j.isLt
  omega

/-- Transport an old vertex through reflected insertions at a pair of corresponding edges. -/
theorem neg_reflected_succAbove {n : ℕ} [NeZero n] (j i : Fin n) :
    -(j.rev.succ.succAbove (-i)) = j.succ.succAbove i := by
  by_cases zero : i = 0
  · subst i
    simp only [neg_zero]
    have first : j.rev.succ.succAbove 0 = 0 := Fin.ext (by simp)
    have second : j.succ.succAbove 0 = 0 := Fin.ext (by simp)
    rw [first, second, neg_zero]
  · have pos : 0 < (-i).val := Fin.pos_iff_ne_zero.mpr (neg_ne_zero.mpr zero)
    have nonzero : j.rev.succ.succAbove (-i) ≠ 0 := by
      apply Fin.val_ne_zero_iff.mp
      rw [Fin.succAbove_succ_val]
      split <;> omega
    apply Fin.ext
    have bound := i.isLt
    have edgebound := j.isLt
    have iPos : 0 < i.val := Fin.pos_iff_ne_zero.mpr zero
    simp only [Fin.val_neg, ite_eq_right nonzero, Fin.succAbove_succ_val, ite_eq_right zero, Fin.val_rev]
    split <;> split <;> omega

/-- Reverse an indexed cycle while fixing the origin. -/
@[expose] def reflectIndices {n m : ℕ} (size : n = m) [NeZero n] : Fin n ≃ Fin m :=
  (Equiv.neg (Fin n)).trans (finCongr size)

theorem finCongr_neg {n m : ℕ} [NeZero n] [NeZero m] (size : n = m) (i : Fin n) :
    finCongr size (-i) = -(finCongr size i) := by
  subst m
  rfl

theorem reflectIndices_apply {n m : ℕ} (size : n = m) [NeZero n] [NeZero m] (i : Fin n) :
    reflectIndices size i = -(finCongr size i) :=
  finCongr_neg size i

theorem val_reflectIndices {n m : ℕ} [NeZero n] (size : n = m) (i : Fin n) :
    (reflectIndices size i).val = if i.val = 0 then 0 else n - i.val := by
  subst m
  change (-i).val = _
  rw [Fin.val_neg]
  by_cases zero : i.val = 0
  · rw [ite_eq_left zero, ite_eq_left (Fin.ext zero)]
  · rw [ite_eq_right zero, ite_eq_right (fun h => zero (congrArg Fin.val h))]

/-- Cast to the target size before reflecting, or reflect directly across the size equality. -/
theorem reflectIndices_finCongr {n m : ℕ} [NeZero n] [NeZero m] (size : n = m) (i : Fin n) :
    reflectIndices rfl (finCongr size i) = reflectIndices size i := by
  subst m
  rfl

theorem reflectIndices_succ {n m : ℕ} (size : n = m) [NeZero n] [NeZero m] (i : Fin n) :
    reflectIndices size (finRotate _ i) = (finRotate _).symm (reflectIndices size i) := by
  subst m
  change -(finRotate n i) = (finRotate n).symm (-i)
  apply (finRotate n).injective
  rw [Equiv.apply_symm_apply, finRotate_apply, finRotate_apply, neg_add, add_assoc, neg_add_cancel, add_zero]

theorem reflectIndices_rev {n m : ℕ} (size : n = m) [NeZero n] [NeZero m] (i : Fin m) :
    reflectIndices size (finCongr size.symm i.rev) = finRotate _ i := by
  subst m
  change -i.rev = finRotate n i
  rw [← neg_rotate_eq_rev i, neg_neg]

theorem reflectIndices_succAbove {n m : ℕ} (size : n = m) [NeZero n] [NeZero m]
    (j : Fin m) (i : Fin n) :
    reflectIndices (congrArg (· + 1) size) ((finCongr size.symm j.rev).succ.succAbove i) =
      j.succ.succAbove (reflectIndices size i) := by
  subst m
  change -(j.rev.succ.succAbove i) = j.succ.succAbove (-i)
  simpa only [neg_neg] using neg_reflected_succAbove j (-i)

theorem reflectIndices_inserted {n m : ℕ} (size : n = m) (j : Fin m) :
    reflectIndices (congrArg (· + 1) size) (finCongr size.symm j.rev).succ = j.succ := by
  subst m
  exact neg_reflected_inserted j

theorem reflectIndices_cast {n m n' m' : ℕ} [NeZero n] [NeZero n']
    (s : n = m) (e : n = n') (f : m = m') (i : Fin n) :
    finCongr f (reflectIndices s i) = reflectIndices (e.symm.trans (s.trans f)) (finCongr e i) := by
  subst m n' m'
  rfl

/-- A reflection from one cyclic index type to another has the reflected inverse. -/
theorem reflectIndices_symm {n m : ℕ} [NeZero n] [NeZero m] (size : n = m) :
    (reflectIndices size).symm = reflectIndices size.symm := by
  subst m
  ext i
  rfl

/-- Reflecting an origin and translating is equivalent to reflecting the translated
original position. -/
theorem reflectIndices_cycleIndices {a b c d : ℕ} [NeZero b] [NeZero c]
    (src : a = b) (tgt : c = d) (rays : b = d) (vertices : c = a) (u : Fin b) (i : Fin c) :
    cycleIndices tgt (reflectIndices rays u) i =
      reflectIndices rays (cycleIndices src u (reflectIndices vertices i)) := by
  subst a c d
  simp only [cycleIndices_apply, reflectIndices_apply, finCongr_refl, Equiv.refl_apply, neg_add, neg_neg]

/-- Strict increase at every successor before the cyclic wrap implies strict monotonicity. -/
theorem strictMono_of_lt_finRotate {α : Type*} [Preorder α] {n : ℕ} (g : Fin n → α)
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

/-- Two lifted positions are consecutive precisely when their original edge was not split. -/
theorem succAbove_eq_finRotate_succAbove_iff {n : ℕ} (edge i j : Fin n) :
    edge.succ.succAbove j = finRotate (n + 1) (edge.succ.succAbove i) ↔
      i ≠ edge ∧ j = finRotate n i := by
  by_cases same : i = edge
  · subst i
    rw [Fin.rotate_succAbove_self]
    simp only [Fin.succAbove_ne, ne_eq, not_true_eq_false, false_and]
  · rw [Fin.rotate_succAbove_of_ne same, Fin.succAbove_right_inj]
    simp only [same, ne_eq, not_false_eq_true, true_and]

end Fin
