/-
Copyright (c) 2026 The ClusterFactorization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ClusterFactorization contributors
-/

module

public import ClusterFactorization.Geometry.Toric.Algebraic.Fan.Winding
public import Mathlib.LinearAlgebra.Prod

import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Tactic.FinCases

/-! # Changes of frame and cyclic origin of a fan -/

public section

namespace ClusterFactorization.Fan

/-- Pair with the first ray in the standard alternating form. -/
def rayDetLinear (u : ℤ × ℤ) : (ℤ × ℤ) →ₗ[ℤ] ℤ :=
  u.1 • LinearMap.snd ℤ ℤ ℤ - u.2 • LinearMap.fst ℤ ℤ ℤ

@[simp] theorem rayDetLinear_apply (u v : ℤ × ℤ) : rayDetLinear u v = rayDet u v := by
  simp [rayDetLinear, rayDet, Matrix.det_fin_two_of, mul_comm]

/-- Read coordinates in an oriented pair of determinant-one rays. -/
def rayBasisCoordinates (u v : ℤ × ℤ) (det : rayDet u v = 1) : (ℤ × ℤ) ≃ₗ[ℤ] ℤ × ℤ where
  toLinearMap := (-rayDetLinear v).prod (rayDetLinear u)
  invFun x := x.1 • u + x.2 • v
  left_inv x := by
    change (-rayDetLinear v x) • u + rayDetLinear u x • v = x
    rw [rayDetLinear_apply, rayDetLinear_apply, ← rayDet_flip x v]
    exact determinant_coordinates u v x det
  right_inv x := by
    apply Prod.ext
    · change -rayDetLinear v (x.1 • u + x.2 • v) = x.1
      rw [rayDetLinear_apply, ← rayDet_flip (x.1 • u + x.2 • v) v]
      simp only [rayDet_add_left, rayDet_smul_left, det, rayDet_self, mul_one, mul_zero, add_zero]
    · change rayDetLinear u (x.1 • u + x.2 • v) = x.2
      simp only [rayDetLinear_apply, rayDet_add_right, rayDet_smul_right, det, rayDet_self,
        mul_one, mul_zero, zero_add]

theorem rayBasisCoordinates_apply (u v : ℤ × ℤ) (det : rayDet u v = 1) (x : ℤ × ℤ) :
    rayBasisCoordinates u v det x = (rayDet x v, rayDet u x) := by
  change (-rayDetLinear v x, rayDetLinear u x) = _
  rw [rayDetLinear_apply, rayDetLinear_apply, rayDet_flip x v]

theorem rayBasisCoordinates_symm_apply (u v : ℤ × ℤ) (det : rayDet u v = 1) (x : ℤ × ℤ) :
    (rayBasisCoordinates u v det).symm x = x.1 • u + x.2 • v := by
  unfold rayBasisCoordinates
  rfl

theorem rayBasisCoordinates_preserves_det (u v : ℤ × ℤ) (det : rayDet u v = 1) (x y : ℤ × ℤ) :
    rayDet (rayBasisCoordinates u v det x) (rayBasisCoordinates u v det y) = rayDet x y := by
  rw [rayBasisCoordinates_apply, rayBasisCoordinates_apply, rayDet_basis_coordinates u v x y det]
  simp [rayDet, Matrix.det_fin_two_of, mul_comm]

/-- Apply an integer matrix to a ray expressed as a pair. -/
@[expose] def frameRay (A : Matrix (Fin 2) (Fin 2) ℤ) (v : ℤ × ℤ) : ℤ × ℤ :=
  let w := A.mulVec ![v.1, v.2]
  (w 0, w 1)

theorem frameRay_det (A : Matrix (Fin 2) (Fin 2) ℤ) (v w : ℤ × ℤ) :
    rayDet (frameRay A v) (frameRay A w) = A.det * rayDet v w := by
  have h : !![(frameRay A v).1, (frameRay A w).1; (frameRay A v).2, (frameRay A w).2] =
      A * !![v.1, w.1; v.2, w.2] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [frameRay, Matrix.mulVec_apply_eq_sum, Matrix.mul_apply, Fin.sum_univ_two]
  rw [rayDet, h, Matrix.det_mul]

/-- An oriented identification of the ray cycles. Pairwise determinants record
the unimodular frame change independently of a choice of matrix representation. -/
structure FrameChange (f g : Fan) where
  rays : Fin f.rays.size ≃ Fin g.rays.size
  succ_eq : ∀ i, rays (finRotate _ i) = finRotate _ (rays i)
  det_eq : ∀ i j, rayDet g.rays[rays i] g.rays[rays j] = rayDet f.rays[i] f.rays[j]

namespace FrameChange

/-- Keep the current frame and numbering. -/
@[expose] def refl (f : Fan) : FrameChange f f := ⟨Equiv.refl _, fun _ => rfl, fun _ _ => rfl⟩

private def findMatchingRay (f : Fan) (v : ℤ × ℤ) (existsRay : ∃ i : Fin f.rays.size, f.rays[i] = v) :
    { i : Fin f.rays.size // f.rays[i] = v } :=
  match h : (List.finRange f.rays.size).find? (fun i => f.rays[i] == v) with
  | some i => ⟨i, by simpa using List.find?_some h⟩
  | none => False.elim (by
    obtain ⟨i, hi⟩ := existsRay
    have no := List.find?_eq_none.mp h i (List.mem_finRange i)
    exact no (by simp [hi]))

/-- Match two ray cycles with the same adjacent pairs, retaining the vectors themselves.
Ray positions are found by finite search. -/
def ofAdjacentPairs (f g : Fan)
    (pairs : ∀ i : Fin f.rays.size, ∃ j : Fin g.rays.size,
      f.rays[i] = g.rays[j] ∧ f.rays[finRotate _ i] = g.rays[finRotate _ j]) : FrameChange f g := by
  let lookup (i : Fin f.rays.size) := findMatchingRay g f.rays[i] (by
    obtain ⟨j, same, _⟩ := pairs i
    exact ⟨j, same.symm⟩)
  let forward (i : Fin f.rays.size) := (lookup i).val
  have values (i : Fin f.rays.size) : g.rays[forward i] = f.rays[i] := (lookup i).property
  have successor : Function.Semiconj forward (finRotate f.rays.size) (finRotate g.rays.size) := by
    intro i
    obtain ⟨j, first, next⟩ := pairs i
    have same : forward i = j := g.ray_index_injective ((values i).trans first)
    apply g.ray_index_injective
    have target : g.rays[finRotate _ (forward i)] = g.rays[finRotate _ j] :=
      congrArg (fun k : Fin g.rays.size => g.rays[finRotate _ k]) same
    exact (values (finRotate _ i)).trans (next.trans target.symm)
  have onto : Function.Surjective forward := by
    intro j
    have := j.neZero
    let shift := j - forward f.first
    refine ⟨(finRotate f.rays.size)^[shift.val] f.first, ?_⟩
    rw [successor.iterate_right shift.val, ← finCycle_eq_finRotate_iterate (k := shift),
      finCycle_apply, add_comm, sub_add_cancel]
  let backward (j : Fin g.rays.size) := (findMatchingRay f g.rays[j] (by
    obtain ⟨i, hi⟩ := onto j
    exact ⟨i, hi ▸ (values i).symm⟩)).val
  have back (j : Fin g.rays.size) : f.rays[backward j] = g.rays[j] :=
    (findMatchingRay f g.rays[j] _).property
  refine ⟨⟨forward, backward, ?_, ?_⟩, successor, ?_⟩
  · intro i
    exact f.ray_index_injective ((back (forward i)).trans (values i))
  · intro j
    exact g.ray_index_injective ((values (backward j)).trans (back j))
  · intro i j
    change rayDet g.rays[forward i] g.rays[forward j] = _
    rw [values, values]

variable {f g : Fan} (e : FrameChange f g)

theorem ext_rays {a b : FrameChange f g} (rays : a.rays = b.rays) : a = b := by
  cases a
  cases b
  cases rays
  rfl

theorem pred_eq (i : Fin f.rays.size) :
    e.rays ((finRotate _).symm i) = (finRotate _).symm (e.rays i) := by
  apply (finRotate _).injective
  rw [Equiv.apply_symm_apply, ← e.succ_eq, Equiv.apply_symm_apply]

/-- Read the same identification in reverse. -/
def symm : FrameChange g f where
  rays := e.rays.symm
  succ_eq i := by
    apply e.rays.injective
    rw [Equiv.apply_symm_apply, e.succ_eq, Equiv.apply_symm_apply]
  det_eq i j := by
    simpa only [Equiv.apply_symm_apply] using (e.det_eq (e.rays.symm i) (e.rays.symm j)).symm

@[simp] theorem symm_rays : e.symm.rays = e.rays.symm := by
  rfl

@[simp] theorem symm_symm : e.symm.symm = e := by
  cases e
  rfl

/-- Compose oriented identifications of cyclic rays. -/
def trans {h : Fan} (d : FrameChange g h) : FrameChange f h where
  rays := e.rays.trans d.rays
  succ_eq i := by
    change d.rays (e.rays (finRotate _ i)) = _
    rw [e.succ_eq, d.succ_eq]
    rfl
  det_eq i j := (d.det_eq (e.rays i) (e.rays j)).trans (e.det_eq i j)

@[simp] theorem trans_rays {h : Fan} (d : FrameChange g h) (i : Fin f.rays.size) :
    (e.trans d).rays i = d.rays (e.rays i) := by
  rfl

@[simp] theorem trans_rays_symm {h : Fan} (d : FrameChange g h) (i : Fin h.rays.size) :
    (e.trans d).rays.symm i = e.rays.symm (d.rays.symm i) := by
  apply (e.trans d).rays.injective
  rw [Equiv.apply_symm_apply, trans_rays, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

@[simp] theorem symm_trans_self : e.symm.trans e = FrameChange.refl g := by
  apply FrameChange.ext_rays
  ext i
  rw [trans_rays, symm_rays, Equiv.apply_symm_apply]
  rfl

/-- Two marked cycles agree on every ray when their vectors at the first two
reference positions agree. -/
theorem ray_eq_of_basis {ref f g : Fan} (a : FrameChange ref f) (b : FrameChange ref g)
    (h₀ : f.rays[a.rays ref.first] = g.rays[b.rays ref.first])
    (h₁ : f.rays[a.rays ref.second] = g.rays[b.rays ref.second]) (i : Fin ref.rays.size) :
    f.rays[a.rays i] = g.rays[b.rays i] := by
  have pa := (a.det_eq ref.first ref.second).trans ref.det_first_second
  have pb := (b.det_eq ref.first ref.second).trans ref.det_first_second
  calc
    _ = rayDet f.rays[a.rays i] f.rays[a.rays ref.second] • f.rays[a.rays ref.first] +
        rayDet f.rays[a.rays ref.first] f.rays[a.rays i] • f.rays[a.rays ref.second] :=
      (determinant_coordinates _ _ _ pa).symm
    _ = rayDet g.rays[b.rays i] g.rays[b.rays ref.second] • g.rays[b.rays ref.first] +
        rayDet g.rays[b.rays ref.first] g.rays[b.rays i] • g.rays[b.rays ref.second] := by
      rw [a.det_eq, a.det_eq, b.det_eq, b.det_eq, h₀, h₁]
    _ = _ := determinant_coordinates _ _ _ pb

private def rayBasis (u v : ℤ × ℤ) : Matrix (Fin 2) (Fin 2) ℤ :=
  !![u.1, v.1; u.2, v.2]

private theorem rayBasis_det (u v : ℤ × ℤ) : (rayBasis u v).det = rayDet u v := rfl

/-- Recover the unimodular matrix for the frame change from the two basis rays. -/
def matrix {f g : Fan} (e : FrameChange f g) : Matrix (Fin 2) (Fin 2) ℤ :=
  rayBasis g.rays[e.rays f.first] g.rays[e.rays f.second] *
    (rayBasis f.rays[f.first] f.rays[f.second]).adjugate

theorem matrix_det {f g : Fan} (e : FrameChange f g) : e.matrix.det = 1 := by
  rw [matrix, Matrix.det_mul, Matrix.det_adjugate, rayBasis_det, rayBasis_det,
    e.det_eq, f.det_first_second, one_pow, one_mul]

private theorem matrix_mul_basis {f g : Fan} (e : FrameChange f g) :
    e.matrix * rayBasis f.rays[f.first] f.rays[f.second] =
      rayBasis g.rays[e.rays f.first] g.rays[e.rays f.second] := by
  rw [matrix, Matrix.mul_assoc, Matrix.adjugate_mul, rayBasis_det, f.det_first_second, one_smul, mul_one]

private theorem matrix_basis_apply {f g : Fan} (e : FrameChange f g) :
    frameRay e.matrix f.rays[f.first] = g.rays[e.rays f.first] ∧
      frameRay e.matrix f.rays[f.second] = g.rays[e.rays f.second] := by
  let left := f.rays[f.first]
  let right := f.rays[f.second]
  let qleft := g.rays[e.rays f.first]
  let qright := g.rays[e.rays f.second]
  have col (j : Fin 2) : (fun i => (e.matrix * rayBasis left right) i j) =
      fun i => rayBasis qleft qright i j :=
    congrArg (fun A i => A i j) e.matrix_mul_basis
  constructor
  · apply Prod.ext
    · exact congrFun (col 0) 0
    · exact congrFun (col 0) 1
  · apply Prod.ext
    · exact congrFun (col 1) 0
    · exact congrFun (col 1) 1

/-- The recovered matrix maps each marked ray to its corresponding ray. -/
theorem matrix_ray {f g : Fan} (e : FrameChange f g) (i : Fin f.rays.size) :
    frameRay e.matrix f.rays[i] = g.rays[e.rays i] := by
  let a := rayDet f.rays[i] f.rays[f.second]
  let b := rayDet f.rays[f.first] f.rays[i]
  have src : a • f.rays[f.first] + b • f.rays[f.second] = f.rays[i] :=
    determinant_coordinates _ _ _ f.det_first_second
  have dst : a • g.rays[e.rays f.first] + b • g.rays[e.rays f.second] = g.rays[e.rays i] := by
    have h := determinant_coordinates g.rays[e.rays f.first] g.rays[e.rays f.second] g.rays[e.rays i]
      ((e.det_eq _ _).trans f.det_first_second)
    simpa only [e.det_eq] using h
  obtain ⟨first, second⟩ := e.matrix_basis_apply
  rw [← src, ← dst, ← first, ← second]
  unfold frameRay
  have sumVec (u v : ℤ × ℤ) :
      ![(a • u + b • v).1, (a • u + b • v).2] =
        a • (![u.1, u.2] : Fin 2 → ℤ) + b • ![v.1, v.2] := by
    ext j
    fin_cases j <;> rfl
  rw [sumVec, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]
  rfl

theorem rays_cast {f g f' g' : Fan} (e : Fan.FrameChange f g) (hf : f' = f) (hg : g = g')
    (u : Fin f'.rays.size) :
    (hf.symm ▸ (hg ▸ e : Fan.FrameChange f g') : Fan.FrameChange f' g').rays u =
      finCongr (congrArg (fun fan : Fan => fan.rays.size) hg)
        (e.rays (finCongr (congrArg (fun fan : Fan => fan.rays.size) hf) u)) := by
  cases hf
  cases hg
  rfl

end FrameChange

/-- Reindex a fan by placing the ray at the given cyclic position first. -/
@[expose] def rotateRays (f : Fan) (origin : Fin f.rays.size) : Fan :=
  let rays := Array.ofFn fun i => f.rays[finCycle origin i]
  let size : f.rays.size = rays.size := Array.size_ofFn.symm
  let e := (finCongr size.symm).trans (finCycle origin)
  ⟨rays, isSmoothCycle_of_reindex f rays e.symm
    (fun i => by
      apply e.injective
      have he (j : Fin rays.size) : e (finRotate _ j) = finRotate _ (e j) :=
        Fin.cycleIndices_succ size.symm origin j
      rw [e.apply_symm_apply, he, e.apply_symm_apply])
    (fun i => by
      have h (j : Fin rays.size) : rays[j] = f.rays[e j] :=
        Array.getElem_ofFn j.isLt
      exact (h (e.symm i)).trans (congrArg (fun k : Fin f.rays.size => f.rays[k]) (e.apply_symm_apply i)))⟩

/-- Identify the rays of the rotated fan with the same vectors in the old cyclic order. -/
def rotateRaysFrame (f : Fan) (origin : Fin f.rays.size) : FrameChange (f.rotateRays origin) f :=
  let size : (f.rotateRays origin).rays.size = f.rays.size := Array.size_ofFn
  ⟨Fin.cycleIndices size origin, Fin.cycleIndices_succ size origin, fun i j => by
    have h (k : Fin (f.rotateRays origin).rays.size) :
        (f.rotateRays origin).rays[k] = f.rays[Fin.cycleIndices size origin k] :=
      Array.getElem_ofFn k.isLt
    rw [h, h]⟩

theorem rotateRaysFrame_ray (f : Fan) (origin : Fin f.rays.size)
    (i : Fin (f.rotateRays origin).rays.size) :
    (f.rotateRays origin).rays[i] = f.rays[(f.rotateRaysFrame origin).rays i] := by
  exact Array.getElem_ofFn i.isLt

/-- A unimodular matrix with a known output ray array identifies both cyclic orders. -/
def frameChangeOfMap (f g : Fan) (A : Matrix (Fin 2) (Fin 2) ℤ) (unit : A.det = 1)
    (h : g.rays = f.rays.map (frameRay A)) : FrameChange g f := by
  have size : g.rays.size = f.rays.size := (congrArg Array.size h).trans Array.size_map
  refine ⟨finCongr size, Fin.finCongr_rotate size, ?_⟩
  intro i j
  have get (k : Fin g.rays.size) :
      g.rays[k] = frameRay A f.rays[finCongr size k] := by
    have hk : k.val < (f.rays.map (frameRay A)).size := (congrArg Array.size h) ▸ k.isLt
    exact (getElem_congr h rfl k.isLt).trans (Array.getElem_map _ hk)
  rw [get, get, frameRay_det, unit, one_mul]

theorem frameChangeOfMap_rays (f g : Fan) (A : Matrix (Fin 2) (Fin 2) ℤ) (unit : A.det = 1)
    (h : g.rays = f.rays.map (frameRay A)) :
    (f.frameChangeOfMap g A unit h).rays = finCongr ((congrArg Array.size h).trans Array.size_map) := by
  unfold frameChangeOfMap
  rfl

/-- The rotated actual numbering agrees with the reference frame's ray identification. -/
theorem FrameChange.rotated_rays_eq {f g : Fan} (e : FrameChange f g)
    (size : (g.rotateRays (e.rays f.first)).rays.size = f.rays.size)
    (i : Fin (g.rotateRays (e.rays f.first)).rays.size) :
    (g.rotateRaysFrame (e.rays f.first)).rays i = e.rays (finCongr size i) := by
  let origin := e.rays f.first
  let r := g.rotateRays origin
  have eq := Fan.eq_cycleIndices e.rays f.first rfl e.succ_eq
  change e.rays = Fin.cycleIndices _ origin at eq
  have point := congrArg (fun t : Fin f.rays.size ≃ Fin g.rays.size => t (finCongr size i)) eq
  rw [point]
  let firstSize : r.rays.size = g.rays.size := Array.size_ofFn
  exact (Fin.cycleIndices_apply firstSize origin i).trans (by rfl)

/-- Rotating to the corresponding first ray puts the mapped array in the reference order. -/
theorem FrameChange.rotated_map_eq {f g : Fan} (e : FrameChange f g) :
    (g.rotateRays (e.rays f.first)).rays.map (frameRay e.symm.matrix) = f.rays := by
  let origin := e.rays f.first
  let r := g.rotateRays origin
  let back := g.rotateRaysFrame origin
  have size : r.rays.size = f.rays.size :=
    (show r.rays.size = g.rays.size from Array.size_ofFn).trans
      (by simpa only [Fintype.card_fin] using Fintype.card_congr e.rays.symm)
  apply Array.ext (Array.size_map.trans size)
  intro i hi hj
  have hr : i < r.rays.size := by simpa only [Array.size_map] using hi
  have hx : r.rays[i] = g.rays[back.rays ⟨i, hr⟩] := g.rotateRaysFrame_ray origin ⟨i, hr⟩
  have hm := Array.getElem_map (frameRay e.symm.matrix) (xs := r.rays) hi
  let get (j : Fin g.rays.size) := frameRay e.symm.matrix g.rays[j]
  have h := e.symm.matrix_ray (e.rays (finCongr size ⟨i, hr⟩))
  have hidx : e.symm.rays (e.rays (finCongr size ⟨i, hr⟩)) = (⟨i, hj⟩ : Fin f.rays.size) := by
    rw [e.symm_rays, e.rays.symm_apply_apply]
    rfl
  calc
    _ = frameRay e.symm.matrix r.rays[i] := hm
    _ = get (back.rays ⟨i, hr⟩) := congrArg (frameRay e.symm.matrix) hx
    _ = get (e.rays (finCongr size ⟨i, hr⟩)) :=
      congrArg get (e.rotated_rays_eq size ⟨i, hr⟩)
    _ = f.rays[i] := h.trans (congrArg (fun j : Fin f.rays.size => f.rays[j]) hidx)

/-- The rotation followed by the integer change of frame recovers the original identification. -/
theorem FrameChange.rotated_map_frame_eq {f g : Fan} (e : FrameChange f g) :
    let r := g.rotateRays (e.rays f.first)
    let first := g.rotateRaysFrame (e.rays f.first)
    let second := r.frameChangeOfMap f e.symm.matrix e.symm.matrix_det e.rotated_map_eq.symm
    second.trans first = e := by
  dsimp only
  apply FrameChange.ext_rays
  apply Equiv.ext
  intro i
  rw [FrameChange.trans_rays, frameChangeOfMap_rays]
  have sz : (g.rotateRays (e.rays f.first)).rays.size = f.rays.size :=
    ((congrArg Array.size e.rotated_map_eq.symm).trans Array.size_map).symm
  rw [e.rotated_rays_eq sz]
  rfl

end ClusterFactorization.Fan
