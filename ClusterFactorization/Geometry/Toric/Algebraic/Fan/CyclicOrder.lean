/-
Copyright (c) 2026 The QPainleve contributors, The ClusterFactorization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors, The ClusterFactorization contributors
-/

module

public import ClusterFactorization.Geometry.Toric.Algebraic.Fan.Winding
public import Mathlib.Data.ZMod.Basic

/-! # From the challenge's cyclic fan to the validated integer ray array

The two declarations `det` and `IsSmoothCompleteFan` retain the original challenge's
types in `challenge-draft/SignedClusterModularGroup.lean`. The conversion uses the
same winding criterion as the finite presentation validator.
-/

public section

namespace QPainleveChallenge.Toric

open ClusterFactorization

/-- The determinant in the original challenge statement. -/
@[expose] def det (a b : ℤ × ℤ) : ℤ := a.1 * b.2 - a.2 * b.1

theorem det_eq_rayDet (a b : ℤ × ℤ) : det a b = rayDet a b := by
  simp only [det, rayDet, Matrix.det_fin_two_of, mul_comm a.2 b.1]

variable {r : ℕ} [NeZero r] {u : ZMod r → ℤ × ℤ}

/-- The fan hypothesis of the original challenge. -/
structure IsSmoothCompleteFan (u : ZMod r → ℤ × ℤ) : Prop where
  three_le : 3 ≤ r
  det_succ : ∀ j, det (u j) (u (j + 1)) = 1
  winding : (Finset.univ.filter fun j => (u j).2 < 0 ∧ 0 ≤ (u (j + 1)).2).card = 1

private theorem finEquiv_rotate (j : Fin r) : ZMod.finEquiv r (finRotate r j) = ZMod.finEquiv r j + 1 := by
  rw [finRotate_apply, map_add, map_one]

/-- The finite fan of the challenge, keeping residue zero as its initial ray. -/
def IsSmoothCompleteFan.toFan (hu : IsSmoothCompleteFan u) : Fan := by
  let rays := Array.ofFn (u ∘ ZMod.finEquiv r)
  let size : rays.size = r := Array.size_ofFn
  have point (i : Fin rays.size) : rays[i] = u (ZMod.finEquiv r (Fin.cast size i)) :=
    Array.getElem_ofFn (f := u ∘ ZMod.finEquiv r) i.isLt
  have next (i : Fin rays.size) : rays[finRotate _ i] = u (ZMod.finEquiv r (Fin.cast size i) + 1) := by
    rw [point, show Fin.cast size (finRotate _ i) = finRotate _ (Fin.cast size i) from
      Fin.finCongr_rotate size i, finEquiv_rotate]
  refine ⟨rays, Fan.isSmoothCycle_of_det_winding rays (size.symm ▸ hu.three_le) ?_ ?_⟩
  · intro i
    rw [point i, next]
    simpa only [det_eq_rayDet] using hu.det_succ (ZMod.finEquiv r (Fin.cast size i))
  · have := hu.winding
    rw [Finset.card_filter] at this ⊢
    rw [← Equiv.sum_comp ((finCongr size).trans (ZMod.finEquiv r).toEquiv)] at this
    change (∑ i : Fin rays.size, if (u (ZMod.finEquiv r (Fin.cast size i))).2 < 0 ∧
      0 ≤ (u (ZMod.finEquiv r (Fin.cast size i) + 1)).2 then 1 else 0) = 1 at this
    simpa only [next, point] using this

@[simp] theorem IsSmoothCompleteFan.toFan_size (hu : IsSmoothCompleteFan u) : hu.toFan.rays.size = r :=
  Array.size_ofFn

/-- The ray indices of the array and the residues of the statement in the same cyclic order. -/
def IsSmoothCompleteFan.rayIndex (hu : IsSmoothCompleteFan u) : Fin hu.toFan.rays.size ≃ ZMod r :=
  (finCongr hu.toFan_size).trans (ZMod.finEquiv r).toEquiv

@[simp] theorem IsSmoothCompleteFan.rayIndex_val (hu : IsSmoothCompleteFan u)
    (i : Fin hu.toFan.rays.size) : (hu.rayIndex i).val = i.val := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne r)
  rfl

@[simp] theorem IsSmoothCompleteFan.rayIndex_rotate (hu : IsSmoothCompleteFan u)
    (j : Fin hu.toFan.rays.size) : hu.rayIndex (finRotate _ j) = hu.rayIndex j + 1 := by
  change ZMod.finEquiv r (finCongr hu.toFan_size (finRotate _ j)) =
    ZMod.finEquiv r (finCongr hu.toFan_size j) + 1
  rw [Fin.finCongr_rotate, finEquiv_rotate]

@[simp] theorem IsSmoothCompleteFan.rayIndex_rotate_symm (hu : IsSmoothCompleteFan u)
    (j : Fin hu.toFan.rays.size) : hu.rayIndex ((finRotate _).symm j) = hu.rayIndex j - 1 := by
  rw [eq_sub_iff_add_eq, ← hu.rayIndex_rotate, Equiv.apply_symm_apply]

@[simp] theorem IsSmoothCompleteFan.toFan_ray (hu : IsSmoothCompleteFan u)
    (j : Fin hu.toFan.rays.size) : hu.toFan.rays[j] = u (hu.rayIndex j) :=
  Array.getElem_ofFn (f := u ∘ ZMod.finEquiv r) j.isLt

end QPainleveChallenge.Toric
