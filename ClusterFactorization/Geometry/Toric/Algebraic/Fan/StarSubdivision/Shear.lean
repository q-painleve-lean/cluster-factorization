/-
Copyright (c) 2026 The ClusterFactorization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ClusterFactorization contributors
-/

module

public import ClusterFactorization.LinearAlgebra.IntegralLattice.Plane.Shear
public import ClusterFactorization.Geometry.Toric.Algebraic.Fan.Refinement

/-! # Transporting a star path by a piecewise-linear shear -/

public section

namespace ClusterFactorization.Fan

/-- A sheared ray is at the same cyclic position as its original ray. -/
theorem shear_ray_at (f g : Fan) (v : ℤ × ℤ)
    (h : g.rays = f.rays.map (shearRay v)) (i : Fin f.rays.size) :
    let e : Fin f.rays.size ≃ Fin g.rays.size := finCongr (by rw [h, Array.size_map])
    g.rays[e i] = shearRay v f.rays[i] := by
  change g.rays[i.val]'_ = _
  simp [h]

/-- The common cyclic indexing identifies the endpoint determinants before and after shear. -/
theorem shear_adjacent_det (f g : Fan) (v : ℤ × ℤ)
    (h : g.rays = f.rays.map (shearRay v)) (j : Fin f.rays.size) :
    rayDet (shearRay v f.rays[j]) (shearRay v f.rays[finRotate _ j]) =
      rayDet f.rays[j] f.rays[finRotate _ j] := by
  have hs : f.rays.size = g.rays.size := by rw [h, Array.size_map]
  let e := finCongr hs
  let j' := e j
  have hhead : g.rays[finRotate _ j'] = shearRay v f.rays[finRotate _ j] := by
    have he := congrArg (fun i : Fin g.rays.size => g.rays[i.val]'i.isLt) (Fin.finCongr_rotate hs j)
    exact he.symm.trans (f.shear_ray_at g v h (finRotate _ j))
  rw [← f.shear_ray_at g v h j, ← hhead, f.smoothCycle.det_succ]
  exact g.smoothCycle.det_succ j'

private theorem opposite_posParts_zero {a b : ℤ} (hs : a + b = 0) (hp : 0 = a⁺ + b⁺) :
    a = 0 ∧ b = 0 := by
  simp only [posPart_def] at hp
  have ha := le_max_left a (0 : ℤ)
  have hb := le_max_left b (0 : ℤ)
  have hna := le_max_right a (0 : ℤ)
  have hnb := le_max_right b (0 : ℤ)
  omega

/-- An inserted ray stays off a nonzero shear axis when the base edge admits the shear. -/
theorem starSubdivide_inserted_off_axis (f : Fan) (v : ℤ × ℤ) (hv : v ≠ 0)
    (j : Fin f.rays.size)
    (det : rayDet (shearRay v f.rays[j]) (shearRay v f.rays[finRotate _ j]) =
      rayDet f.rays[j] f.rays[finRotate _ j]) :
    rayDet (f.starSubdivide j).rays[f.starSubdivideInserted j] v ≠ 0 := by
  intro hz
  rw [f.starSubdivide_get_inserted, rayDet_add_left] at hz
  let u := f.rays[j]
  let w := f.rays[finRotate _ j]
  change rayDet u v + rayDet w v = 0 at hz
  have hp := shear_fiber_coefficient_add v u w det
  rw [rayDet_add_left, hz, posPart_zero] at hp
  obtain ⟨hu, hw⟩ := opposite_posParts_zero hz hp
  have hc := determinant_coordinates u w v (f.smoothCycle.det_succ j)
  apply hv
  simpa only [rayDet_flip v w, hw, hu, neg_zero, zero_smul, add_zero] using hc.symm

/-- A sheared ray cycle that is already a smooth fan has the same edge indexing.
Its star at the corresponding edge has exactly the sheared subdivided rays. -/
theorem starSubdivide_shear_rays (f g : Fan) (v : ℤ × ℤ)
    (h : g.rays = f.rays.map (shearRay v)) (j : Fin f.rays.size) :
    let e : Fin f.rays.size ≃ Fin g.rays.size :=
      finCongr (by rw [h, Array.size_map])
    (g.starSubdivide (e j)).rays = (f.starSubdivide j).rays.map (shearRay v) := by
  have hs : f.rays.size = g.rays.size := by rw [h, Array.size_map]
  let e := finCongr hs
  let j' := e j
  have hstar : (f.starSubdivide j).rays.size = (g.starSubdivide j').rays.size := by
    rw [f.starSubdivide_size, g.starSubdivide_size, hs]
  let es := finCongr hstar
  change (g.starSubdivide j').rays = _
  have hray (i : Fin f.rays.size) : g.rays[e i] = shearRay v f.rays[i] :=
    f.shear_ray_at g v h i
  have hnext : e (finRotate _ j) = finRotate _ j' := Fin.finCongr_rotate hs j
  have hhead : g.rays[finRotate _ j'] = shearRay v f.rays[finRotate _ j] := by
    have he := congrArg (fun i : Fin g.rays.size => g.rays[i.val]'i.isLt) hnext
    exact he.symm.trans (hray (finRotate _ j))
  have hdet := f.shear_adjacent_det g v h j
  have hinsert : es (f.starSubdivideInserted j) = g.starSubdivideInserted j' := by
    apply Fin.val_injective
    simp only [es, j', e, starSubdivideInserted, finCongr_apply, Fin.val_cast, Fin.val_succ]
  have hlift (i : Fin f.rays.size) :
      es (f.starSubdivideLift j i) = g.starSubdivideLift j' (e i) := by
    apply Fin.val_injective
    simp only [es, j', e, starSubdivideLift, finCongr_apply, Fin.val_cast,
      Fin.succAbove_succ_val]
  have hpoint (k : Fin (f.starSubdivide j).rays.size) :
      (g.starSubdivide j').rays[es k] = shearRay v (f.starSubdivide j).rays[k] := by
    rcases f.starSubdivide_eq_inserted_or_lift j k with hk | ⟨l, hk⟩
    · simp only [hk, hinsert, g.starSubdivide_get_inserted, f.starSubdivide_get_inserted]
      rw [hray j, hhead, shearRay_add_of_det_eq v _ _ hdet]
    · simp only [hk, hlift, g.starSubdivide_get_lift, f.starSubdivide_get_lift, hray]
  apply Array.ext
  · rw [Array.size_map, hstar]
  · intro i _ hr
    rw [Array.getElem_map]
    exact hpoint ⟨i, by simpa only [Array.size_map] using hr⟩

/-- A transported refinement and its original list of edge positions. -/
structure StarPath.Sheared {f g : Fan} (path : StarPath f g) (base : Fan) (v : ℤ × ℤ) where
  fan : Fan
  refinement : StarPath base fan
  rays_eq : fan.rays = g.rays.map (shearRay v)
  edges_eq : refinement.edges = path.edges

/-- Extend an already transported tail with its first star. -/
@[expose] def StarPath.Sheared.cons {f g : Fan} (j : Fin f.rays.size)
    {tail : StarPath (f.starSubdivide j) g} {base : Fan} {v : ℤ × ℤ}
    (h : base.rays = f.rays.map (shearRay v))
    (data : Sheared tail (base.starSubdivide (finCongr (by rw [h, Array.size_map]) j)) v) :
    Sheared (.cons j tail) base v :=
  let j' : Fin base.rays.size := finCongr (by rw [h, Array.size_map]) j
  ⟨data.fan, .cons j' data.refinement, data.rays_eq, by
    simp only [StarPath.edges, data.edges_eq, j', finCongr_apply, Fin.val_cast]⟩

/-- Transport every star in order starting with a certified sheared base fan.
The recursion constructs each new intermediate fan by the ordinary star operation. -/
def StarPath.shear {f g : Fan} (path : StarPath f g) (base : Fan) (v : ℤ × ℤ)
    (h : base.rays = f.rays.map (shearRay v)) : StarPath.Sheared path base v :=
  match path with
  | .nil _ => ⟨base, .nil base, h, rfl⟩
  | @cons f _ j tail =>
    let j' : Fin base.rays.size := finCongr (by rw [h, Array.size_map]) j
    let next := base.starSubdivide j'
    have hr : next.rays = (f.starSubdivide j).rays.map (shearRay v) :=
      f.starSubdivide_shear_rays base v h j
    Sheared.cons j h (tail.shear next v hr)

theorem StarPath.shear_nil (f base : Fan) (v : ℤ × ℤ)
    (h : base.rays = f.rays.map (shearRay v)) :
    (StarPath.nil f).shear base v h = ⟨base, .nil base, h, rfl⟩ := by
  rfl

theorem StarPath.shear_cons {f g : Fan} (j : Fin f.rays.size)
    (tail : StarPath (f.starSubdivide j) g) (base : Fan) (v : ℤ × ℤ)
    (h : base.rays = f.rays.map (shearRay v)) :
    let next := base.starSubdivide (finCongr (by rw [h, Array.size_map]) j)
    (StarPath.cons j tail).shear base v h =
      Sheared.cons j h (tail.shear next v (f.starSubdivide_shear_rays base v h j)) := by
  rfl

end ClusterFactorization.Fan
