/-
Copyright (c) 2026 The ClusterFactorization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ClusterFactorization contributors
-/

module

public import ClusterFactorization.Geometry.Toric.Algebraic.Fan.Winding

import Mathlib.LinearAlgebra.Matrix.Adjugate

/-! # Changes of frame and cyclic origin of a fan -/

public section

namespace ClusterFactorization.Fan

/-- An oriented identification of the ray cycles. Pairwise determinants record
the unimodular frame change independently of a choice of matrix representation. -/
structure FrameChange (f g : Fan) where
  /-- The correspondence of rays from the source fan to the target fan. -/
  rays : Fin f.rays.size ≃ Fin g.rays.size
  succ_eq : ∀ i, rays (finRotate _ i) = finRotate _ (rays i)
  det_eq : ∀ i j, rayDet g.rays[rays i] g.rays[rays j] = rayDet f.rays[i] f.rays[j]

/-- In a centrally symmetric four-ray fan, the determinants at offsets zero through
three are `0, 1, 0, -1`. A map preserving the cyclic successor preserves these offsets. -/
theorem rayDet_eq_of_four_opposite_rays {f g : Fan} (size : f.rays.size = 4)
    (e : Fin f.rays.size → Fin g.rays.size)
    (successor : Function.Semiconj e (finRotate f.rays.size) (finRotate g.rays.size))
    (hf : ∀ i : Fin f.rays.size, f.rays[finRotate _ (finRotate _ i)] = -f.rays[i])
    (hg : ∀ i : Fin g.rays.size, g.rays[finRotate _ (finRotate _ i)] = -g.rays[i])
    (i j : Fin f.rays.size) : rayDet g.rays[e i] g.rays[e j] = rayDet f.rays[i] f.rays[j] := by
  have := i.neZero
  let d := j - i
  have hj : (finRotate f.rays.size)^[d.val] i = j := by
    rw [← finCycle_eq_finRotate_iterate (k := d), finCycle_apply, add_comm, sub_add_cancel]
  have bound : d.val < 4 := size ▸ d.isLt
  have offset : d.val = 0 ∨ d.val = 1 ∨ d.val = 2 ∨ d.val = 3 := by omega
  simp only [← hj, successor.iterate_right d.val i]
  rcases offset with h | h | h | h
  · simp only [h, Function.iterate_zero_apply, rayDet_self]
  · simp only [h, Function.iterate_one, f.smoothCycle.det_succ, g.smoothCycle.det_succ]
  · simp only [h, Function.iterate_succ_apply', Function.iterate_zero_apply, hf, hg,
      rayDet_neg_right, rayDet_self]
  · simp only [h, Function.iterate_succ_apply', Function.iterate_zero_apply, hf, hg,
      rayDet_neg_right, f.smoothCycle.det_succ, g.smoothCycle.det_succ]

namespace FrameChange

/-- Keep the current frame and numbering. -/
def refl (f : Fan) : FrameChange f f := ⟨Equiv.refl _, fun _ => rfl, fun _ _ => rfl⟩

@[simp] theorem refl_rays (f : Fan) : (refl f).rays = Equiv.refl _ := by
  unfold refl
  rfl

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

section

variable {f g : Fan} (e : FrameChange f g)

/-- The oriented lattice equivalence determined by the two marked ray bases. -/
def rayEquiv : (ℤ × ℤ) ≃ₗ[ℤ] ℤ × ℤ :=
  (rayBasisCoordinates f.rays[f.first] f.rays[f.second] f.det_first_second).trans
    (rayBasisCoordinates g.rays[e.rays f.first] g.rays[e.rays f.second]
      ((e.det_eq f.first f.second).trans f.det_first_second)).symm

theorem rayEquiv_ray (i : Fin f.rays.size) : e.rayEquiv f.rays[i] = g.rays[e.rays i] := by
  let G := rayBasisCoordinates g.rays[e.rays f.first] g.rays[e.rays f.second]
    ((e.det_eq f.first f.second).trans f.det_first_second)
  apply G.injective
  change G (G.symm (rayBasisCoordinates f.rays[f.first] f.rays[f.second] f.det_first_second f.rays[i])) = _
  rw [G.apply_symm_apply]
  simp only [G, rayBasisCoordinates_apply, e.det_eq]

theorem rayEquiv_det (x y : ℤ × ℤ) :
    rayDet (e.rayEquiv x) (e.rayEquiv y) = rayDet x y := by
  let G := rayBasisCoordinates g.rays[e.rays f.first] g.rays[e.rays f.second]
    ((e.det_eq f.first f.second).trans f.det_first_second)
  rw [← rayBasisCoordinates_preserves_det _ _ _ (e.rayEquiv x) (e.rayEquiv y)]
  change rayDet (G (e.rayEquiv x)) (G (e.rayEquiv y)) = _
  let F := rayBasisCoordinates f.rays[f.first] f.rays[f.second] f.det_first_second
  change rayDet (G (G.symm (F x))) (G (G.symm (F y))) = _
  rw [G.apply_symm_apply, G.apply_symm_apply, rayBasisCoordinates_preserves_det]

/-- Write the exponent equivalence as an integer matrix for replay. -/
def matrix : Matrix (Fin 2) (Fin 2) ℤ :=
  let v := e.rayEquiv (1, 0)
  let w := e.rayEquiv (0, 1)
  !![v.1, w.1; v.2, w.2]

theorem frameRay_matrix (v : ℤ × ℤ) :
    Matrix.frameRay e.matrix v = e.rayEquiv v := by
  have split : v.1 • ((1, 0) : ℤ × ℤ) + v.2 • ((0, 1) : ℤ × ℤ) = v := by
    ext <;> simp
  calc
    _ = v.1 • e.rayEquiv (1, 0) + v.2 • e.rayEquiv (0, 1) := by
      ext <;> simp [Matrix.frameRay_apply, matrix, Matrix.mulVec_apply_eq_sum, Fin.sum_univ_two, mul_comm]
    _ = e.rayEquiv v := by rw [← map_smul, ← map_smul, ← map_add, split]

theorem matrix_det : e.matrix.det = 1 := by
  have preserved := e.rayEquiv_det (1, 0) (0, 1)
  rw [← e.frameRay_matrix, ← e.frameRay_matrix, Matrix.frameRay_det] at preserved
  have unit : rayDet (1, 0) (0, 1) = 1 := by decide
  simpa only [unit, mul_one] using preserved

/-- The recovered matrix maps each marked ray to its corresponding ray. -/
theorem matrix_ray (i : Fin f.rays.size) : Matrix.frameRay e.matrix f.rays[i] = g.rays[e.rays i] :=
  (e.frameRay_matrix _).trans (e.rayEquiv_ray i)

end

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
def rotateRays (f : Fan) (origin : Fin f.rays.size) : Fan :=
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

theorem rotateRays_rays (f : Fan) (origin : Fin f.rays.size) :
    (f.rotateRays origin).rays = Array.ofFn (fun i => f.rays[finCycle origin i]) := by
  unfold rotateRays
  rfl

@[simp] theorem rotateRays_size (f : Fan) (origin : Fin f.rays.size) :
    (f.rotateRays origin).rays.size = f.rays.size :=
  (congrArg Array.size (f.rotateRays_rays origin)).trans Array.size_ofFn

theorem rotateRays_ray (f : Fan) (origin : Fin f.rays.size) (i : Fin (f.rotateRays origin).rays.size) :
    (f.rotateRays origin).rays[i] = f.rays[Fin.cycleIndices (f.rotateRays_size origin) origin i] :=
  (getElem_congr (f.rotateRays_rays origin) rfl i.isLt).trans (Array.getElem_ofFn _)

/-- Identify the rays of the rotated fan with the same vectors in the old cyclic order. -/
def rotateRaysFrame (f : Fan) (origin : Fin f.rays.size) : FrameChange (f.rotateRays origin) f :=
  let size := f.rotateRays_size origin
  ⟨Fin.cycleIndices size origin, Fin.cycleIndices_succ size origin, fun i j => by
    rw [f.rotateRays_ray origin i, f.rotateRays_ray origin j]⟩

theorem rotateRaysFrame_rays (f : Fan) (origin : Fin f.rays.size) :
    (f.rotateRaysFrame origin).rays = Fin.cycleIndices (f.rotateRays_size origin) origin := by
  unfold rotateRaysFrame
  rfl

theorem rotateRaysFrame_ray (f : Fan) (origin : Fin f.rays.size)
    (i : Fin (f.rotateRays origin).rays.size) :
    (f.rotateRays origin).rays[i] = f.rays[(f.rotateRaysFrame origin).rays i] := by
  let ray (e : Fin (f.rotateRays origin).rays.size ≃ Fin f.rays.size) := f.rays[e i]
  exact (f.rotateRays_ray origin i).trans (congrArg ray (f.rotateRaysFrame_rays origin)).symm

/-- A unimodular matrix with a known output ray array identifies both cyclic orders. -/
def frameChangeOfMap (f g : Fan) (A : Matrix (Fin 2) (Fin 2) ℤ) (unit : A.det = 1)
    (h : g.rays = f.rays.map (Matrix.frameRay A)) : FrameChange g f := by
  have size : g.rays.size = f.rays.size := (congrArg Array.size h).trans Array.size_map
  refine ⟨finCongr size, Fin.finCongr_rotate size, ?_⟩
  intro i j
  have get (k : Fin g.rays.size) :
      g.rays[k] = Matrix.frameRay A f.rays[finCongr size k] := by
    have hk : k.val < (f.rays.map (Matrix.frameRay A)).size := (congrArg Array.size h) ▸ k.isLt
    exact (getElem_congr h rfl k.isLt).trans (Array.getElem_map _ hk)
  rw [get, get, Matrix.frameRay_det, unit, one_mul]

theorem frameChangeOfMap_rays (f g : Fan) (A : Matrix (Fin 2) (Fin 2) ℤ) (unit : A.det = 1)
    (h : g.rays = f.rays.map (Matrix.frameRay A)) :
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
  have eq := Equiv.eq_cycleIndices e.rays f.first rfl e.succ_eq
  change e.rays = Fin.cycleIndices _ origin at eq
  have point := congrArg (fun t : Fin f.rays.size ≃ Fin g.rays.size => t (finCongr size i)) eq
  rw [point, rotateRaysFrame_rays]
  let firstSize := g.rotateRays_size origin
  exact (Fin.cycleIndices_apply firstSize origin i).trans (by rfl)

/-- Rotating to the corresponding first ray puts the mapped array in the reference order. -/
theorem FrameChange.rotated_map_eq {f g : Fan} (e : FrameChange f g) :
    (g.rotateRays (e.rays f.first)).rays.map (Matrix.frameRay e.symm.matrix) = f.rays := by
  let origin := e.rays f.first
  let r := g.rotateRays origin
  let back := g.rotateRaysFrame origin
  have size : r.rays.size = f.rays.size :=
    (g.rotateRays_size origin).trans
      (by simpa only [Fintype.card_fin] using Fintype.card_congr e.rays.symm)
  apply Array.ext (Array.size_map.trans size)
  intro i hi hj
  have hr : i < r.rays.size := by simpa only [Array.size_map] using hi
  have hx : r.rays[i] = g.rays[back.rays ⟨i, hr⟩] := g.rotateRaysFrame_ray origin ⟨i, hr⟩
  have hm := Array.getElem_map (Matrix.frameRay e.symm.matrix) (xs := r.rays) hi
  let get (j : Fin g.rays.size) := Matrix.frameRay e.symm.matrix g.rays[j]
  have h := e.symm.matrix_ray (e.rays (finCongr size ⟨i, hr⟩))
  have hidx : e.symm.rays (e.rays (finCongr size ⟨i, hr⟩)) = (⟨i, hj⟩ : Fin f.rays.size) := by
    rw [e.symm_rays, e.rays.symm_apply_apply]
    rfl
  calc
    _ = Matrix.frameRay e.symm.matrix r.rays[i] := hm
    _ = get (back.rays ⟨i, hr⟩) := congrArg (Matrix.frameRay e.symm.matrix) hx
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
