/-
Copyright (c) 2026 The ClusterFactorization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ClusterFactorization contributors
-/

module

public import ClusterFactorization.Geometry.Toric.Algebraic.Lattice.Mutation.Basic

/-! # Corner classes along a sheared refinement -/

public section

namespace ClusterFactorization.Fan.StarPath

/-- The terminal ray indices of a star path and its shear have the same positions. -/
@[expose] def Sheared.rayIndex {f g : Fan} {path : StarPath f g} {base : Fan} {v : ℤ × ℤ}
    (data : Sheared path base v) : Fin g.rays.size ≃ Fin data.fan.rays.size :=
  finCongr (by rw [data.rays_eq, Array.size_map])

/-- Each corner keeps its chronological index under shear. -/
@[expose] def Sheared.cornerIndex {f g : Fan} {path : StarPath f g} {base : Fan} {v : ℤ × ℤ}
    (data : Sheared path base v) : Fin path.edges.length ≃ Fin data.refinement.edges.length :=
  finCongr (congrArg List.length data.edges_eq.symm)

/-- Corrections supported on the shear axis commute with total transform.
Every inserted corner is off the axis, so only the terminal strict ray contributes. -/
theorem shear_pullback_toric_add {f g : Fan} (path : StarPath f g) (base : Fan) (v : ℤ × ℤ)
    (hv : v ≠ 0) (h : base.rays = f.rays.map (shearRay v)) (r s : ℕ)
    (data : Sheared path base v) (hdata : data = path.shear base v h)
    (I : data.fan.Coordinates s →ₗ[ℤ] g.Coordinates r)
    (C : Fin g.rays.size → g.Coordinates r)
    (hC : ∀ i : Fin g.rays.size, rayDet g.rays[i] v ≠ 0 → C i = 0)
    (hI : ∀ i : Fin g.rays.size,
      I (data.fan.toricBoundary s (data.rayIndex i)) = g.toricBoundary r i + C i)
    (u : Fin f.rays.size) :
    let e : Fin f.rays.size ≃ Fin base.rays.size := finCongr (by rw [h, Array.size_map])
    I (data.refinement.pullback s (base.toricBoundary s (e u))) =
      path.pullback r (f.toricBoundary r u) + C (path.rayPosition u) := by
  induction path generalizing base with
  | nil f =>
    have hd := hdata.trans (shear_nil f base v h)
    clear hdata
    subst data
    simpa only [pullback_nil, rayPosition_nil, Sheared.rayIndex] using hI u
  | @cons f g j tail ih =>
    have hd := hdata.trans (shear_cons j tail base v h)
    clear hdata
    subst data
    let e : Fin f.rays.size ≃ Fin base.rays.size := finCongr (by rw [h, Array.size_map])
    let j' := e j
    let next := base.starSubdivide j'
    have hr : next.rays = (f.starSubdivide j).rays.map (shearRay v) :=
      f.starSubdivide_shear_rays base v h j
    let nextIndex : Fin (f.starSubdivide j).rays.size ≃ Fin next.rays.size :=
      finCongr (by rw [hr, Array.size_map])
    let data := tail.shear next v hr
    change data.fan.Coordinates s →ₗ[ℤ] g.Coordinates r at I
    have hI' : ∀ i : Fin g.rays.size,
        I (data.fan.toricBoundary s (data.rayIndex i)) = g.toricBoundary r i + C i := hI
    have hlift : nextIndex (f.starSubdivideLift j u) = base.starSubdivideLift j' (e u) := by
      apply Fin.val_injective
      simp only [nextIndex, e, j', finCongr_apply, Fin.val_cast, Fan.starSubdivideLift_val]
    have hins : nextIndex (f.starSubdivideInserted j) = base.starSubdivideInserted j' := by
      apply Fin.val_injective
      simp only [nextIndex, e, j', finCongr_apply, Fin.val_cast, Fan.starSubdivideInserted_val]
    have hleft : (e u = j' ↔ u = j) := e.apply_eq_iff_eq
    have hright : (e u = finRotate _ j' ↔ u = finRotate _ j) := by
      rw [← Fin.finCongr_rotate (show f.rays.size = base.rays.size by rw [h, Array.size_map]) j]
      exact e.apply_eq_iff_eq
    have hq := f.starSubdivide_inserted_off_axis v hv j (f.shear_adjacent_det base v h j)
    have hl := ih next hr data rfl I C hC hI' (f.starSubdivideLift j u)
    have hq' := ih next hr data rfl I C hC hI' (f.starSubdivideInserted j)
    have hzero : C (tail.rayPosition (f.starSubdivideInserted j)) = 0 :=
      hC _ (by rw [tail.rayPosition_ray]; exact hq)
    rw [hzero, add_zero] at hq'
    change I ((StarPath.cons j' data.refinement).pullback s (base.toricBoundary s (e u))) =
      (StarPath.cons j tail).pullback r (f.toricBoundary r u) + C ((StarPath.cons j tail).rayPosition u)
    rw [pullback_cons, pullback_cons, base.starPullback_toricBoundary, f.starPullback_toricBoundary,
      rayPosition_cons]
    simp only [map_add, map_smul, hleft, hright, ← hlift, ← hins]
    rw [hl, hq']
    exact add_right_comm _ _ _

/-- Total transform of a ray off the axis is preserved when the corresponding
terminal toric classes off the axis are preserved. -/
theorem shear_pullback_toric {f g : Fan} (path : StarPath f g) (base : Fan) (v : ℤ × ℤ)
    (hv : v ≠ 0) (h : base.rays = f.rays.map (shearRay v)) (r s : ℕ)
    (data : Sheared path base v) (hdata : data = path.shear base v h)
    (I : data.fan.Coordinates s →ₗ[ℤ] g.Coordinates r)
    (hI : ∀ i : Fin g.rays.size, rayDet g.rays[i] v ≠ 0 →
      I (data.fan.toricBoundary s (data.rayIndex i)) = g.toricBoundary r i)
    (u : Fin f.rays.size) (hu : rayDet f.rays[u] v ≠ 0) :
    let e : Fin f.rays.size ≃ Fin base.rays.size := finCongr (by rw [h, Array.size_map])
    I (data.refinement.pullback s (base.toricBoundary s (e u))) =
      path.pullback r (f.toricBoundary r u) := by
  let C i := I (data.fan.toricBoundary s (data.rayIndex i)) - g.toricBoundary r i
  have hC : ∀ i : Fin g.rays.size, rayDet g.rays[i] v ≠ 0 → C i = 0 := fun i hi =>
    sub_eq_zero.mpr (hI i hi)
  have hc := path.shear_pullback_toric_add base v hv h r s data hdata I C hC
    (fun i => by dsimp only [C]; rw [add_comm (g.toricBoundary r i), sub_add_cancel]) u
  rw [hC _ (by rw [path.rayPosition_ray]; exact hu), add_zero] at hc
  exact hc

/-- Corner exceptional classes are preserved along an entire sheared star path. -/
theorem shear_cornerExceptional {f g : Fan} (path : StarPath f g) (base : Fan) (v : ℤ × ℤ)
    (hv : v ≠ 0) (h : base.rays = f.rays.map (shearRay v)) (r s : ℕ)
    (data : Sheared path base v) (hdata : data = path.shear base v h)
    (I : data.fan.Coordinates s →ₗ[ℤ] g.Coordinates r)
    (hI : ∀ i : Fin g.rays.size, rayDet g.rays[i] v ≠ 0 →
      I (data.fan.toricBoundary s (data.rayIndex i)) = g.toricBoundary r i)
    (i : Fin path.edges.length) :
    I (data.refinement.cornerExceptional s (data.cornerIndex i)) =
      path.cornerExceptional r i := by
  induction path generalizing base with
  | nil => exact i.elim0
  | @cons f g j tail ih =>
    have hd := hdata.trans (shear_cons j tail base v h)
    clear hdata
    subst data
    let j' : Fin base.rays.size := finCongr (by rw [h, Array.size_map]) j
    let next := base.starSubdivide j'
    have hr : next.rays = (f.starSubdivide j).rays.map (shearRay v) :=
      f.starSubdivide_shear_rays base v h j
    let data := tail.shear next v hr
    change data.fan.Coordinates s →ₗ[ℤ] g.Coordinates r at I
    have hI' : ∀ u : Fin g.rays.size, rayDet g.rays[u] v ≠ 0 →
        I (data.fan.toricBoundary s (data.rayIndex u)) = g.toricBoundary r u := hI
    refine Fin.cases ?_ (fun i' => ?_) i
    · have hi : (Sheared.cons j h data).cornerIndex 0 =
          (0 : Fin ((StarPath.cons j' data.refinement).edges.length)) := by
        apply Fin.ext
        rfl
      rw [hi]
      change I ((StarPath.cons j' data.refinement).cornerExceptional s 0) =
        (StarPath.cons j tail).cornerExceptional r 0
      rw [cornerExceptional_cons_zero, cornerExceptional_cons_zero]
      have hq := f.starSubdivide_inserted_off_axis v hv j (f.shear_adjacent_det base v h j)
      have he := tail.shear_pullback_toric next v hv hr r s data rfl I hI' (f.starSubdivideInserted j) hq
      have hins :
          (finCongr (show (f.starSubdivide j).rays.size = next.rays.size by rw [hr, Array.size_map]))
            (f.starSubdivideInserted j) = base.starSubdivideInserted j' := by
        apply Fin.val_injective
        simp only [j', finCongr_apply, Fin.val_cast, Fan.starSubdivideInserted_val]
      dsimp only at he
      rw [hins] at he
      exact he
    · have hi : (Sheared.cons j h data).cornerIndex i'.succ =
          (data.cornerIndex i').succ := by
        apply Fin.ext
        rfl
      rw [hi]
      change I ((StarPath.cons j' data.refinement).cornerExceptional s (data.cornerIndex i').succ) =
        (StarPath.cons j tail).cornerExceptional r i'.succ
      rw [cornerExceptional_cons_succ, cornerExceptional_cons_succ]
      exact ih next hr data rfl I hI' i'

end ClusterFactorization.Fan.StarPath

namespace ClusterFactorization.PresentationShape

private def endpointEquiv {g g' : Fan} (e : g = g') (r : ℕ) : g.Coordinates r ≃ₗ[ℤ] g'.Coordinates r :=
  e ▸ LinearEquiv.refl ℤ (g.Coordinates r)

private theorem endpointEquiv_toric {g g' : Fan} (e : g = g') (r : ℕ) (i : Fin g.rays.size) :
    endpointEquiv e r (g.toricBoundary r i) =
      g'.toricBoundary r (finCongr (congrArg (fun f : Fan => f.rays.size) e) i) := by
  cases e
  rfl

private theorem endpointEquiv_corner {f g g' : Fan} (e : g = g') (path : Fan.StarPath f g)
    (r : ℕ) (i : Fin path.edges.length) :
    endpointEquiv e r (path.cornerExceptional r i) =
      (path.toEndpoint e).val.cornerExceptional r
        (finCongr (congrArg List.length (path.toEndpoint e).property.symm) i) := by
  cases e
  rfl

private theorem endpointEquiv_pullback {f g g' : Fan} (e : g = g') (path : Fan.StarPath f g)
    (r : ℕ) (x : f.Coordinates r) :
    endpointEquiv e r (path.pullback r x) = (path.toEndpoint e).val.pullback r x := by
  cases e
  rfl

private theorem MutationPullback.toricPullback_correction {p : PresentationShape} {k : Fin p.labels.size}
    {r : MutationResult p k} (I : MutationPullback r)
    {f : Fan} (path : Fan.StarPath f p.fan) (base : Fan)
    (h : base.rays = f.rays.map (shearRay (p.charge k))) (u : Fin f.rays.size) :
    let e : Fin f.rays.size ≃ Fin base.rays.size := finCongr (by rw [h, Array.size_map])
    let index : Fin p.fan.rays.size ≃ Fin r.shape.fan.rays.size := finCongr (by rw [r.rays_eq, Array.size_map])
    let moved := r.transportRefinement path base h
    let j := path.rayPosition u
    I.equivalence (moved.val.pullback r.shape.labels.size (base.toricBoundary r.shape.labels.size (e u))) =
      path.pullback p.labels.size (f.toricBoundary p.labels.size u) +
        (I.equivalence (r.shape.fan.toricBoundary r.shape.labels.size (index j)) -
          p.fan.toricBoundary p.labels.size j) := by
  let v := p.charge k
  let data := path.shear base v h
  have endpoint : data.fan = r.shape.fan := Fan.ext (data.rays_eq.trans r.rays_eq.symm)
  let e := endpointEquiv endpoint r.shape.labels.size
  let J := I.equivalence.toLinearMap.comp e.toLinearMap
  let C (i : Fin p.fan.rays.size) :=
    J (data.fan.toricBoundary r.shape.labels.size (data.rayIndex i)) - p.fan.toricBoundary p.labels.size i
  have hcast (i : Fin p.fan.rays.size) :
      e (data.fan.toricBoundary r.shape.labels.size (data.rayIndex i)) =
        r.shape.fan.toricBoundary r.shape.labels.size (finCongr (by rw [r.rays_eq, Array.size_map]) i) := by
    have he := endpointEquiv_toric endpoint r.shape.labels.size (data.rayIndex i)
    rw [he]
    congr 1
  have hC (i : Fin p.fan.rays.size) (hi : rayDet p.fan.rays[i] v ≠ 0) : C i = 0 := by
    change I.equivalence (e _) - _ = 0
    rw [hcast, I.offAxis_toric_eq i hi, sub_self]
  have hI (i : Fin p.fan.rays.size) :
      J (data.fan.toricBoundary r.shape.labels.size (data.rayIndex i)) =
        p.fan.toricBoundary p.labels.size i + C i := by
    dsimp only [C]
    rw [add_comm (p.fan.toricBoundary p.labels.size i), sub_add_cancel]
  have hc := path.shear_pullback_toric_add base v (p.charge_ne_zero k) h p.labels.size
    r.shape.labels.size data rfl J C hC hI u
  let index : Fin f.rays.size ≃ Fin base.rays.size := finCongr (by rw [h, Array.size_map])
  change I.equivalence (e (data.refinement.pullback r.shape.labels.size
    (base.toricBoundary r.shape.labels.size (index u)))) = _ at hc
  rw [endpointEquiv_pullback] at hc
  change _ = _ + (I.equivalence (e (data.fan.toricBoundary r.shape.labels.size
    (data.rayIndex (path.rayPosition u)))) - _) at hc
  rw [hcast] at hc
  exact hc

/-- The total transform at the selected base ray loses the chosen exceptional class. -/
theorem MutationPullback.selectedToric_eq {p : PresentationShape} {k : Fin p.labels.size}
    {r : MutationResult p k} (I : MutationPullback r)
    {f : Fan} (path : Fan.StarPath f p.fan) (base : Fan)
    (h : base.rays = f.rays.map (shearRay (p.charge k)))
    (u : Fin f.rays.size) (hu : path.rayPosition u = p.labels[k]) :
    let e : Fin f.rays.size ≃ Fin base.rays.size := finCongr (by rw [h, Array.size_map])
    let moved := r.transportRefinement path base h
    I.equivalence (moved.val.pullback r.shape.labels.size (base.toricBoundary r.shape.labels.size (e u))) =
      path.pullback p.labels.size (f.toricBoundary p.labels.size u) - p.exceptional k := by
  have he := I.toricPullback_correction path base h u
  dsimp only at he
  rw [hu, I.selected_toric_eq] at he
  dsimp only
  exact he.trans (by abel)

/-- The total transform of an off-axis base ray is unchanged by mutation. -/
theorem MutationPullback.offAxisToric_eq {p : PresentationShape} {k : Fin p.labels.size}
    {r : MutationResult p k} (I : MutationPullback r)
    {f : Fan} (path : Fan.StarPath f p.fan) (base : Fan)
    (h : base.rays = f.rays.map (shearRay (p.charge k))) (u : Fin f.rays.size)
    (hu : rayDet f.rays[u] (p.charge k) ≠ 0) :
    let e : Fin f.rays.size ≃ Fin base.rays.size := finCongr (by rw [h, Array.size_map])
    let moved := r.transportRefinement path base h
    I.equivalence (moved.val.pullback r.shape.labels.size (base.toricBoundary r.shape.labels.size (e u))) =
      path.pullback p.labels.size (f.toricBoundary p.labels.size u) := by
  have off : rayDet p.fan.rays[path.rayPosition u] (p.charge k) ≠ 0 := by
    rw [path.rayPosition_ray]
    exact hu
  have he := I.toricPullback_correction path base h u
  dsimp only at he
  rw [I.offAxis_toric_eq _ off, sub_self, add_zero] at he
  exact he

/-- In the actual mutated presentation every corner of the transported refinement
pulls back to its original total-transform exceptional class. -/
theorem MutationPullback.cornerExceptional_eq {p : PresentationShape} {k : Fin p.labels.size}
    {r : MutationResult p k} (I : MutationPullback r)
    {f : Fan} (path : Fan.StarPath f p.fan) (base : Fan)
    (h : base.rays = f.rays.map (shearRay (p.charge k))) (i : Fin path.edges.length) :
    let moved := r.transportRefinement path base h
    I.equivalence (moved.val.cornerExceptional r.shape.labels.size
      (finCongr (congrArg List.length moved.property.symm) i)) = path.cornerExceptional p.labels.size i := by
  let v := p.charge k
  let data := path.shear base v h
  have endpoint : data.fan = r.shape.fan := Fan.ext (data.rays_eq.trans r.rays_eq.symm)
  let e := endpointEquiv endpoint r.shape.labels.size
  let J := I.equivalence.toLinearMap.comp e.toLinearMap
  have hv : v ≠ 0 := p.charge_ne_zero k
  have hJ (j : Fin p.fan.rays.size) (hj : rayDet p.fan.rays[j] v ≠ 0) :
      J (data.fan.toricBoundary r.shape.labels.size (data.rayIndex j)) =
        p.fan.toricBoundary p.labels.size j := by
    change I.equivalence (e (data.fan.toricBoundary r.shape.labels.size (data.rayIndex j))) = _
    have hit := endpointEquiv_toric endpoint r.shape.labels.size (data.rayIndex j)
    change e (data.fan.toricBoundary r.shape.labels.size (data.rayIndex j)) = _ at hit
    rw [hit]
    exact I.offAxis_toric_eq j hj
  have hc := path.shear_cornerExceptional base v hv h p.labels.size r.shape.labels.size
    data rfl J hJ i
  change I.equivalence (e (data.refinement.cornerExceptional r.shape.labels.size (data.cornerIndex i))) =
    path.cornerExceptional p.labels.size i at hc
  have hcorner := endpointEquiv_corner endpoint data.refinement r.shape.labels.size (data.cornerIndex i)
  change e (data.refinement.cornerExceptional r.shape.labels.size (data.cornerIndex i)) = _ at hcorner
  rw [hcorner] at hc
  exact hc

end ClusterFactorization.PresentationShape
