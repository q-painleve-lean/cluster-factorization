/-
Copyright (c) 2026 The ClusterFactorization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ClusterFactorization contributors
-/

module

public import ClusterFactorization.Geometry.Toric.Algebraic.Lattice.Boundary.Coordinates.Contraction
public import ClusterFactorization.Geometry.Toric.Algebraic.Lattice.Frame
public import ClusterFactorization.Geometry.Toric.Algebraic.Fan.Marked.Contraction

/-! # Transport of a decorated presentation between marked fan frames -/

public section

namespace ClusterFactorization.PresentationShape

/-- Write a decorated presentation in any corresponding oriented fan frame,
retaining the marked cycle and all the label identities. -/
@[expose] def inFrame (p : PresentationShape) {f : Fan} (e : Fan.FrameChange f p.fan) : PresentationShape where
  fan := f
  labels := p.labels.map e.rays.symm
  n := p.n
  cycle := p.cycle
  history := p.history
  cycle_length := p.cycle_length.trans (by simpa only [Fintype.card_fin] using Fintype.card_congr e.rays.symm)
  offset := e.rays.symm p.offset

@[simp] theorem inFrame_rayOfVertex (p : PresentationShape) {f : Fan} (e : Fan.FrameChange f p.fan)
    (i : Fin p.cycle.vertices.length) :
    e.rays ((p.inFrame e).rayOfVertex i) = p.rayOfVertex i := by
  let mapped : Fin p.cycle.vertices.length ≃ Fin p.fan.rays.size := (p.inFrame e).rayOfVertex.trans e.rays
  let z : Fin p.cycle.vertices.length := ⟨0, by have := p.history.minimal_le; have := p.history.base_pos; omega⟩
  have hs (i : Fin p.cycle.vertices.length) :
      mapped (finRotate _ i) = finRotate _ (mapped i) :=
    (congrArg e.rays ((p.inFrame e).rayOfVertex_succ i)).trans (e.succ_eq ((p.inFrame e).rayOfVertex i))
  have start : (p.inFrame e).rayOfVertex z = e.rays.symm p.offset := by
    apply Fin.val_injective
    have h := (p.inFrame e).rayOfVertex_val z
    change _ = (0 + (e.rays.symm p.offset).val) % f.rays.size at h
    exact h.trans (by rw [zero_add, Nat.mod_eq_of_lt (e.rays.symm p.offset).isLt])
  have base : mapped z = p.offset :=
    (congrArg e.rays start).trans (e.rays.apply_symm_apply p.offset)
  have eq := Equiv.eq_cycleIndices mapped z rfl hs
  dsimp only at eq
  rw [base] at eq
  have heq : mapped i = Fin.cycleIndices p.cycle_length p.offset i :=
    congrArg (fun t : Fin p.cycle.vertices.length ≃ Fin p.fan.rays.size => t i) eq
  apply Fin.val_injective
  rw [p.rayOfVertex_val]
  exact congrArg Fin.val heq

/-- Reframing transports the ordered contraction rays by the inverse frame equivalence. -/
theorem inFrame_contractionRays (p : PresentationShape) {f : Fan} (e : Fan.FrameChange f p.fan) :
    (p.inFrame e).contractionRays = p.contractionRays.map e.rayEquiv.symm := by
  apply contractionRays_map_of_history (p := p) (q := p.inFrame e) rfl rfl HEq.rfl e.rayEquiv.symm
  intro i
  apply e.rayEquiv.injective
  exact ((e.rayEquiv_ray ((p.inFrame e).rayOfVertex i)).trans
    (congrArg (fun j : Fin p.fan.rays.size => p.fan.rays[j]) (p.inFrame_rayOfVertex e i))).trans
    (e.rayEquiv.apply_symm_apply _).symm

@[simp] theorem inFrame_labelCount (p : PresentationShape) {f : Fan} (e : Fan.FrameChange f p.fan) :
    (p.inFrame e).labels.size = p.labels.size := Array.size_map

/-- A frame change preserves the number of auxiliary coordinates. -/
theorem inFrame_coordinateCount (p : PresentationShape) {f : Fan} (e : Fan.FrameChange f p.fan) :
    f.rays.size - 2 + (p.inFrame e).labels.size = p.fan.rays.size - 2 + p.labels.size := by
  have rays : f.rays.size = p.fan.rays.size := by
    simpa only [Fintype.card_fin] using Fintype.card_congr e.rays
  exact congrArg₂ (fun m n : ℕ => m - 2 + n) rays (p.inFrame_labelCount e)

@[simp] theorem inFrame_label (p : PresentationShape) {f : Fan} (e : Fan.FrameChange f p.fan)
    (i : Fin (p.inFrame e).labels.size) :
    e.rays ((p.inFrame e).labels[i.val]'i.isLt) = p.labels[finCongr (p.inFrame_labelCount e) i] := by
  change e.rays ((p.labels.map e.rays.symm)[i.val]'i.isLt) =
    p.labels[i.val]'(p.inFrame_labelCount e ▸ i.isLt)
  have h := Array.getElem_map e.rays.symm (xs := p.labels) (i := i.val) i.isLt
  exact (congrArg e.rays h).trans (e.rays.apply_symm_apply _)

/-- Reframing preserves the nonzero minors of the charge matrix. -/
theorem inFrame_hasRankTwoCharges (p : PresentationShape) {f : Fan} (e : Fan.FrameChange f p.fan)
    (charges : p.HasRankTwoCharges) : (p.inFrame e).HasRankTwoCharges := by
  obtain ⟨i, j, independent⟩ := (p.hasRankTwoCharges_iff).mp charges
  let q := p.inFrame e
  let index := finCongr (p.inFrame_labelCount e)
  let a := index.symm i
  let b := index.symm j
  have ha : e.rays q.labels[a] = p.labels[i] :=
    (p.inFrame_label e a).trans (congrArg (fun k : Fin p.labels.size => p.labels[k]) (index.apply_symm_apply i))
  have hb : e.rays q.labels[b] = p.labels[j] :=
    (p.inFrame_label e b).trans (congrArg (fun k : Fin p.labels.size => p.labels[k]) (index.apply_symm_apply j))
  apply q.hasRankTwoCharges_iff.mpr
  refine ⟨a, b, ?_⟩
  have h := e.det_eq q.labels[a] q.labels[b]
  change rayDet p.fan.rays[e.rays q.labels[a]] p.fan.rays[e.rays q.labels[b]] =
    rayDet (q.charge a) (q.charge b) at h
  have pair := congrArg₂ (fun i j : Fin p.fan.rays.size => rayDet p.fan.rays[i] p.fan.rays[j]) ha hb
  exact (pair.symm.trans h) ▸ independent

/-- A fan frame change induces the corresponding pullback on the auxiliary lattice. -/
def inFramePullback (p : PresentationShape) {f : Fan} (e : Fan.FrameChange f p.fan) :
    (p.inFrame e).LatticeCoordinates ≃ₗ[ℤ] p.LatticeCoordinates :=
  (e.coordinates (p.inFrame e).labels.size).trans
    (LinearEquiv.cast (R := ℤ) (M := p.fan.Coordinates) (p.inFrame_labelCount e))

theorem inFramePullback_apply (p : PresentationShape) {f : Fan} (e : Fan.FrameChange f p.fan)
    (x : (p.inFrame e).LatticeCoordinates) :
    p.inFramePullback e x =
      LinearEquiv.cast (R := ℤ) (M := p.fan.Coordinates) (p.inFrame_labelCount e)
        (e.coordinates (p.inFrame e).labels.size x) := by rfl

/-- A family of auxiliary classes defined at every label count transports
at the common cardinality. -/
theorem inFramePullback_family (p : PresentationShape) {f : Fan} (e : Fan.FrameChange f p.fan)
    (x : (r : ℕ) → f.Coordinates r) :
    p.inFramePullback e (x (p.inFrame e).labels.size) =
      e.coordinates p.labels.size (x p.labels.size) := by
  have commute {i j : ℕ} (h : i = j) :
      LinearEquiv.cast (R := ℤ) (M := p.fan.Coordinates) h (e.coordinates i (x i)) =
        e.coordinates j (x j) := by
    subst j
    rfl
  exact commute (p.inFrame_labelCount e)

theorem inFramePullback_pairing (p : PresentationShape) {f : Fan} (e : Fan.FrameChange f p.fan)
    (x y : (p.inFrame e).LatticeCoordinates) :
    (p.fan.gram p.labels.size).toBilin' (p.inFramePullback e x) (p.inFramePullback e y) =
      (f.gram (p.inFrame e).labels.size).toBilin' x y := by
  rw [inFramePullback_apply, inFramePullback_apply]
  exact (p.fan.castCoordinates_pairing (p.inFrame_labelCount e) _ _).trans (e.coordinates_pairing _ x y)

/-- Compute the pairing with a family in the new frame at the original label count. -/
theorem inFramePullback_symm_pairing_family (p : PresentationShape) {f : Fan}
    (e : Fan.FrameChange f p.fan) (x : p.LatticeCoordinates) (y : (r : ℕ) → f.Coordinates r) :
    (f.gram (p.inFrame e).labels.size).toBilin' ((p.inFramePullback e).symm x) (y _) =
      (p.fan.gram p.labels.size).toBilin' x (e.coordinates p.labels.size (y _)) := by
  have pair := p.inFramePullback_pairing e ((p.inFramePullback e).symm x) (y (p.inFrame e).labels.size)
  rw [LinearEquiv.apply_symm_apply, p.inFramePullback_family e y] at pair
  exact pair.symm

private theorem castCoordinates_reduce_coefficients {f g : Fan} (e : Fan.FrameChange f g)
    {r t : ℕ} (size : r = t) (a : Fin g.rays.size → ℤ) (b : Fin t → ℤ) :
    LinearEquiv.cast (R := ℤ) (M := g.Coordinates) size
      (e.coordinates r (f.reduce r (Sum.elim (a ∘ e.rays) (b ∘ finCongr size)))) =
        g.reduce t (Sum.elim a b) := by
  subst t
  exact e.coordinates_reduce_coefficients r a b

/-- An auxiliary frame change commutes with reduction of the transported generators. -/
theorem inFramePullback_reduce_coefficients (p : PresentationShape) {f : Fan} (e : Fan.FrameChange f p.fan)
    (a : Fin p.fan.rays.size → ℤ) (b : Fin p.labels.size → ℤ) :
    p.inFramePullback e
      (f.reduce (p.inFrame e).labels.size (Sum.elim (a ∘ e.rays) (b ∘ finCongr (p.inFrame_labelCount e)))) =
      p.fan.reduce p.labels.size (Sum.elim a b) :=
  castCoordinates_reduce_coefficients e (p.inFrame_labelCount e) a b

/-- The auxiliary frame map carries every label class to its original index. -/
theorem inFramePullback_exceptional (p : PresentationShape) {f : Fan} (e : Fan.FrameChange f p.fan)
    (i : Fin (p.inFrame e).labels.size) :
    p.inFramePullback e ((p.inFrame e).exceptional i) =
      p.exceptional (finCongr (p.inFrame_labelCount e) i) := by
  -- The reframed presentation has the given fan, so its label coordinate has the same index type.
  erw [inFramePullback_apply, exceptional, e.coordinates_label]
  exact p.fan.castCoordinates_label (p.inFrame_labelCount e) i

theorem inFramePullback_toric (p : PresentationShape) {f : Fan} (e : Fan.FrameChange f p.fan)
    (u : Fin f.rays.size) :
    p.inFramePullback e (f.toricBoundary (p.inFrame e).labels.size u) = p.fan.toricBoundary p.labels.size (e.rays u) := by
  -- Match the toric class indexed by the reframed fan before transporting the label count.
  erw [inFramePullback_apply, e.coordinates_toricBoundary]
  exact p.fan.castCoordinates_toric (p.inFrame_labelCount e) (e.rays u)

theorem inFramePullback_boundary (p : PresentationShape) {f : Fan} (e : Fan.FrameChange f p.fan)
    (u : Fin f.rays.size) :
    p.inFramePullback e ((p.inFrame e).boundaryClass u) = p.boundaryClass (e.rays u) := by
  exact map_boundaryClass_of_reindex (p.inFramePullback e).toLinearMap e.rays
    (finCongr (p.inFrame_labelCount e)) (p.inFrame_label e) (p.inFramePullback_toric e)
    (p.inFramePullback_exceptional e) u

theorem inFramePullback_marked (p : PresentationShape) {f : Fan} (e : Fan.FrameChange f p.fan)
    (i : Fin p.cycle.vertices.length) :
    p.inFramePullback e ((p.inFrame e).boundaryClass ((p.inFrame e).rayOfVertex i)) =
      p.boundaryClass (p.rayOfVertex i) :=
  (p.inFramePullback_boundary e ((p.inFrame e).rayOfVertex i)).trans
    (congrArg p.boundaryClass (p.inFrame_rayOfVertex e i))

theorem inFramePullback_canonical (p : PresentationShape) {f : Fan} (e : Fan.FrameChange f p.fan) :
    p.inFramePullback e (p.inFrame e).canonicalClass = p.canonicalClass := by
  simp only [canonicalClass, map_neg, map_sum]
  apply congrArg Neg.neg
  exact Fintype.sum_equiv e.rays _ _ (p.inFramePullback_boundary e)

theorem inFramePullback_weighted (p : PresentationShape) {f : Fan} (e : Fan.FrameChange f p.fan) :
    p.inFramePullback e (p.inFrame e).weightedBoundary = p.weightedBoundary := by
  simp only [weightedBoundary, map_sum, map_smul]
  apply Finset.sum_congr rfl
  intro i _
  exact congrArg ((p.cycle.vertices[i].weight : ℤ) • ·) (p.inFramePullback_marked e i)

/-- Consecutive frame changes act on the same presentation as the composite identification. -/
theorem inFrame_trans (p : PresentationShape) {f g : Fan} (e : Fan.FrameChange f p.fan)
    (d : Fan.FrameChange g f) :
    (p.inFrame e).inFrame d = p.inFrame (d.trans e) := by
  have reindex : (⇑(d.trans e).rays.symm : Fin p.fan.rays.size → Fin g.rays.size) =
      fun i => d.rays.symm (e.rays.symm i) := funext (d.trans_rays_symm e)
  simp only [inFrame, Array.map_map, Function.comp_def, reindex, Fan.FrameChange.trans_rays_symm]
  rfl

theorem coordinates_castShape {p q : PresentationShape} (h : p = q) (x : p.LatticeCoordinates) :
    (h ▸ x : q.LatticeCoordinates) =
      Eq.ndrec (motive := fun f : Fan => f.Coordinates q.labels.size)
        (LinearEquiv.cast (R := ℤ) (M := p.fan.Coordinates)
          (congrArg (fun s : PresentationShape => s.labels.size) h) x)
        (congrArg PresentationShape.fan h) := by
  cases h
  rfl

@[simp] theorem inFrame_refl (p : PresentationShape) : p.inFrame (Fan.FrameChange.refl p.fan) = p := by
  cases p
  simp [inFrame]

theorem inFramePullback_refl (p : PresentationShape) (x : (p.inFrame (Fan.FrameChange.refl p.fan)).LatticeCoordinates) :
    p.inFramePullback (Fan.FrameChange.refl p.fan) x = (p.inFrame_refl ▸ x : p.LatticeCoordinates) := by
  have fan : congrArg PresentationShape.fan p.inFrame_refl = (rfl : p.fan = p.fan) := Subsingleton.elim _ _
  rw [coordinates_castShape p.inFrame_refl, fan]
  unfold inFramePullback
  rw [Fan.FrameChange.coordinates_refl]
  rfl

private theorem coordinates_cast_comp {f g h : Fan} (d : Fan.FrameChange f g) (e : Fan.FrameChange g h)
    {a b c a' : ℕ} (ab : a = b) (bc : b = c) (aa' : a = a') (a'c : a' = c) (x : f.Coordinates a) :
    LinearEquiv.cast (R := ℤ) (M := h.Coordinates) a'c
        ((d.trans e).coordinates a' (LinearEquiv.cast (R := ℤ) (M := f.Coordinates) aa' x)) =
      LinearEquiv.cast (R := ℤ) (M := h.Coordinates) bc (e.coordinates b
        (LinearEquiv.cast (R := ℤ) (M := g.Coordinates) ab (d.coordinates a x))) := by
  subst b c a'
  change (d.trans e).coordinates a x = e.coordinates a (d.coordinates a x)
  rw [d.coordinates_trans, LinearEquiv.trans_apply]

/-- The auxiliary pullback of a consecutive frame change is the same composite. -/
theorem inFramePullback_trans (p : PresentationShape) {f g : Fan} (e : Fan.FrameChange f p.fan)
    (d : Fan.FrameChange g f) (x : ((p.inFrame e).inFrame d).LatticeCoordinates) :
    p.inFramePullback (d.trans e) (p.inFrame_trans e d ▸ x) =
      p.inFramePullback e ((p.inFrame e).inFramePullback d x) := by
  let q := p.inFrame e
  let a := q.inFrame d
  let a' := p.inFrame (d.trans e)
  let same : a = a' := p.inFrame_trans e d
  have fan : congrArg PresentationShape.fan same = (rfl : a.fan = a'.fan) := Subsingleton.elim _ _
  have hx := coordinates_castShape same x
  rw [fan] at hx
  change p.inFramePullback (d.trans e)
    (show a'.LatticeCoordinates from same ▸ (show a.LatticeCoordinates from x)) = _
  rw [hx]
  exact coordinates_cast_comp d e (q.inFrame_labelCount d) (p.inFrame_labelCount e)
    (congrArg (fun s : PresentationShape => s.labels.size) same) (p.inFrame_labelCount (d.trans e)) x

/-- Returning to the original fan frame restores the full decorated presentation. -/
theorem inFrame_cancel (p : PresentationShape) {f : Fan} (e : Fan.FrameChange f p.fan) :
    (p.inFrame e).inFrame e.symm = p :=
  (p.inFrame_trans e e.symm).trans ((congrArg p.inFrame e.symm_trans_self).trans p.inFrame_refl)

/-- Returning to the original frame acts by the identity on the auxiliary lattice. -/
theorem inFramePullback_cancel (p : PresentationShape) {f : Fan} (e : Fan.FrameChange f p.fan)
    (x : ((p.inFrame e).inFrame e.symm).LatticeCoordinates) :
    p.inFramePullback e ((p.inFrame e).inFramePullback e.symm x) =
      (p.inFrame_cancel e ▸ x : p.LatticeCoordinates) := by
  rw [← p.inFramePullback_trans]
  have identity (d : Fan.FrameChange p.fan p.fan) (h : d = Fan.FrameChange.refl p.fan)
      (y : (p.inFrame d).LatticeCoordinates) :
      p.inFramePullback d y = ((congrArg p.inFrame h).trans p.inFrame_refl ▸ y : p.LatticeCoordinates) := by
    subst d
    exact p.inFramePullback_refl y
  rw [identity _ e.symm_trans_self]
  have casts {a b c : PresentationShape} (ab : a = b) (bc : b = c) (y : a.LatticeCoordinates) :
      (bc ▸ (ab ▸ y : b.LatticeCoordinates) : c.LatticeCoordinates) = (ab.trans bc ▸ y : c.LatticeCoordinates) := by
    subst b c
    rfl
  exact casts _ _ _

end ClusterFactorization.PresentationShape
