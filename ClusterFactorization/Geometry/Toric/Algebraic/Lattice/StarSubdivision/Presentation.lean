/-
Copyright (c) 2026 The ClusterFactorization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ClusterFactorization contributors
-/

module

public import ClusterFactorization.Geometry.Toric.Algebraic.Lattice.Boundary.Basic
public import ClusterFactorization.Geometry.Toric.Algebraic.Lattice.StarSubdivision.Intersection

/-! # Pullbacks on the minimal lattice along star moves -/

public section

namespace ClusterFactorization.PresentationShape

private def reindexLabels (f : Fan) {r s : ℕ} (h : r = s) :
    f.Coordinates r ≃ₗ[ℤ] f.Coordinates s :=
  LinearEquiv.piCongrLeft' ℤ (fun _ => ℤ)
    (Equiv.sumCongr (Equiv.refl f.RemainingRay) (finCongr h))

private theorem reindexLabels_refl (f : Fan) (r : ℕ) (x : f.Coordinates r) :
    reindexLabels f rfl x = x := by
  funext i
  cases i <;> rfl

private theorem reindexLabels_pairing (f : Fan) {r s : ℕ} (h : r = s)
    (x y : f.Coordinates r) :
    (f.gram s).toBilin' (reindexLabels f h x) (reindexLabels f h y) =
      (f.gram r).toBilin' x y := by
  subst s
  simp only [reindexLabels_refl]

private theorem reindexLabels_toric (f : Fan) {r s : ℕ} (h : r = s) (u : Fin f.rays.size) :
    reindexLabels f h (f.toricBoundary r u) = f.toricBoundary s u := by
  subst s
  exact reindexLabels_refl f r _

private theorem reindexLabels_single (f : Fan) {r s : ℕ} (h : r = s) (i : Fin r) :
    reindexLabels f h (Pi.single (.inr i) 1) = Pi.single (.inr (finCongr h i)) 1 := by
  subst s
  exact reindexLabels_refl f r _

/-- The lattice after an actual decorated star splits into the old lattice and the new corner. -/
def starSplitting (p : PresentationShape) (edge : Fin p.cycle.vertices.length) :
    (p.LatticeCoordinates × ℤ) ≃ₗ[ℤ] (p.starSubdivide edge).LatticeCoordinates :=
  let j := p.rayOfVertex edge
  (p.fan.starCoordinatesEquiv j p.labels.size).trans
    (reindexLabels (p.fan.starSubdivide j) (p.starSubdivide_labelCount edge)).symm

/-- The decorated star uses the orthogonal splitting with square minus one on its new direction. -/
theorem starSplitting_pairing (p : PresentationShape) (edge : Fin p.cycle.vertices.length)
    (x y : p.LatticeCoordinates × ℤ) :
    ((p.starSubdivide edge).fan.gram (p.starSubdivide edge).labels.size).toBilin'
      (p.starSplitting edge x) (p.starSplitting edge y) =
      (p.fan.gram p.labels.size).toBilin' x.1 y.1 - x.2 * y.2 := by
  let j := p.rayOfVertex edge
  let f := p.fan.starSubdivide j
  let h := p.starSubdivide_labelCount edge
  let e := reindexLabels f h
  let s := p.fan.starCoordinatesEquiv j p.labels.size
  change (f.gram (p.starSubdivide edge).labels.size).toBilin' (e.symm (s x)) (e.symm (s y)) = _
  rw [← reindexLabels_pairing f h]
  change (f.gram p.labels.size).toBilin' (e (e.symm (s x))) (e (e.symm (s y))) = _
  rw [e.apply_symm_apply, e.apply_symm_apply, Fan.starCoordinatesEquiv_pairing]

set_option backward.isDefEq.respectTransparency false in
/-- The new strict boundary at the inserted ray is the new corner direction. -/
theorem starSplitting_inserted_boundary (p : PresentationShape) (edge : Fin p.cycle.vertices.length) :
    p.starSplitting edge (0, 1) =
      (p.starSubdivide edge).boundaryClass (p.fan.starSubdivideInserted (p.rayOfVertex edge)) := by
  let j := p.rayOfVertex edge
  let q := p.starSubdivide edge
  let f := q.fan
  let e := reindexLabels f (p.starSubdivide_labelCount edge)
  let inserted : Fin q.fan.rays.size := p.fan.starSubdivideInserted j
  have noLabels : (Finset.univ.filter
      (fun i : Fin q.labels.size => q.labels[i] = inserted)) = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro i hi
    exact p.starSubdivide_label_ne_inserted edge i (Finset.mem_filter.mp hi).2
  change p.starSplitting edge (0, 1) = q.boundaryClass inserted
  rw [boundaryClass, noLabels, Finset.sum_empty, sub_zero]
  apply e.injective
  change e (e.symm (p.fan.starCoordinatesEquiv j p.labels.size (0, 1))) =
    e (f.toricBoundary q.labels.size inserted)
  rw [e.apply_symm_apply, Fan.starCoordinatesEquiv_exceptional, reindexLabels_toric]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- A strict boundary on an old ray has its old class and the negative of its incidence
with the new corner in the decorated star splitting. -/
theorem starSplitting_old_boundary (p : PresentationShape) (edge : Fin p.cycle.vertices.length)
    (u : Fin p.fan.rays.size) :
    p.starSplitting edge (p.boundaryClass u, -p.fan.starEndpointCoefficient (p.rayOfVertex edge) u) =
      (p.starSubdivide edge).boundaryClass (p.fan.starSubdivideLift (p.rayOfVertex edge) u) := by
  let j := p.rayOfVertex edge
  let q := p.starSubdivide edge
  let f := q.fan
  let h := p.starSubdivide_labelCount edge
  let e := reindexLabels f h
  let index : Fin q.labels.size ≃ Fin p.labels.size := finCongr h
  let lift : Fin p.fan.rays.size → Fin q.fan.rays.size := p.fan.starSubdivideLift j
  let L := ∑ i with p.labels[i] = u, p.exceptional i
  have labels : e.toLinearMap (∑ i with q.labels[i] = lift u, q.exceptional i) =
      ∑ i with p.labels[i] = u, (Pi.single (.inr i) (1 : ℤ) : f.Coordinates p.labels.size) := by
    simp only [map_sum, Finset.sum_filter]
    apply Fintype.sum_equiv index
    intro i
    have hlabel : q.labels[i] = lift p.labels[index i] := by
      have he := p.starSubdivide_label edge (index i)
      change q.labels[index.symm (index i)] = _ at he
      exact (congrArg (fun k : Fin q.labels.size => q.labels[k.val]'k.isLt)
        (index.symm_apply_apply i)).symm.trans he
    by_cases hi : p.labels[index i] = u
    · have he : q.labels[i] = lift u := hlabel.trans (congrArg lift hi)
      rw [ite_eq_left he, ite_eq_left hi]
      exact reindexLabels_single f h i
    · have he : q.labels[i] ≠ lift u := by
        intro he
        exact hi ((p.fan.starSubdivideLift_injective j) (hlabel.symm.trans he))
      rw [ite_eq_right he, ite_eq_right hi, map_zero]
  have pullLabels :
      p.fan.starCoordinatesEquiv j p.labels.size (L, 0) =
        ∑ i with p.labels[i] = u, (Pi.single (.inr i) (1 : ℤ) : f.Coordinates p.labels.size) := by
    rw [← p.fan.starPullback_apply, map_sum]
    apply Finset.sum_congr rfl
    intro i _
    simp only [exceptional]
    rw [← p.fan.reduce_exceptional_unit p.labels.size i, p.fan.starPullback_label]
    exact (p.fan.starSubdivide j).reduce_exceptional_unit p.labels.size i
  apply e.injective
  change e (e.symm (p.fan.starCoordinatesEquiv j p.labels.size (_, _))) =
    e (q.boundaryClass (lift u))
  rw [e.apply_symm_apply]
  change _ = e.toLinearMap (f.toricBoundary q.labels.size (lift u) -
    ∑ i with q.labels[i] = lift u, q.exceptional i)
  rw [map_sub, labels]
  change _ = e (f.toricBoundary q.labels.size (lift u)) - _
  rw [reindexLabels_toric]
  have split :
      (p.boundaryClass u, -p.fan.starEndpointCoefficient j u) =
        (p.fan.toricBoundary p.labels.size u, -p.fan.starEndpointCoefficient j u) - (L, 0) := by
    ext <;> simp [boundaryClass, L]
  rw [split, map_sub, p.fan.starCoordinatesEquiv_strictToricBoundary, pullLabels]
  rfl

/-- Express an old strict boundary at its marked position after subdivision. -/
theorem starSplitting_marked_old (p : PresentationShape) (edge i : Fin p.cycle.vertices.length) :
    let d : ℤ := (if i = edge then 1 else 0) + (if i = finRotate _ edge then 1 else 0)
    p.starSplitting edge (p.boundaryClass (p.rayOfVertex i), -d) =
      (p.starSubdivide edge).boundaryClass ((p.starSubdivide edge).rayOfVertex
        (p.cycle.subdivideLift p.history.minimal_le edge i)) := by
  dsimp only
  rw [p.starSubdivide_rayOfVertex]
  have he : p.fan.starEndpointCoefficient (p.rayOfVertex edge) (p.rayOfVertex i) =
      (if i = edge then (1 : ℤ) else 0) + (if i = finRotate _ edge then 1 else 0) := by
    simp only [Fan.starEndpointCoefficient, ← p.rayOfVertex_succ, Equiv.apply_eq_iff_eq]
  rw [← he]
  exact p.starSplitting_old_boundary edge (p.rayOfVertex i)

/-- The new corner direction is the inserted marked boundary class. -/
theorem starSplitting_marked_inserted (p : PresentationShape) (edge : Fin p.cycle.vertices.length) :
    p.starSplitting edge (0, 1) =
      (p.starSubdivide edge).boundaryClass ((p.starSubdivide edge).rayOfVertex
        (p.cycle.subdivideInserted p.history.minimal_le edge)) := by
  rw [p.starSubdivide_rayOfInsertedVertex]
  exact p.starSplitting_inserted_boundary edge

/-- Embed the original auxiliary lattice through the star splitting. -/
def starInclusion (p : PresentationShape) (edge : Fin p.cycle.vertices.length) :
    p.LatticeCoordinates →ₗ[ℤ] (p.starSubdivide edge).LatticeCoordinates :=
  (p.starSplitting edge).toLinearMap.comp (LinearMap.inl ℤ p.LatticeCoordinates ℤ)

theorem starInclusion_apply (p : PresentationShape) (edge : Fin p.cycle.vertices.length)
    (x : p.LatticeCoordinates) : p.starInclusion edge x = p.starSplitting edge (x, 0) := by
  rw [starInclusion]
  rfl

/-- The inclusion into refined coordinates preserves the intersection form. -/
theorem starInclusion_pairing (p : PresentationShape) (edge : Fin p.cycle.vertices.length)
    (x y : p.LatticeCoordinates) :
    let q := p.starSubdivide edge
    (q.fan.gram q.labels.size).toBilin' (p.starInclusion edge x) (p.starInclusion edge y) =
      (p.fan.gram p.labels.size).toBilin' x y := by
  dsimp only
  rw [p.starInclusion_apply, p.starInclusion_apply, p.starSplitting_pairing]
  simp

/-- The new exceptional class is orthogonal to the included lattice. -/
theorem starInclusion_orthogonal (p : PresentationShape) (edge : Fin p.cycle.vertices.length)
    (x : p.LatticeCoordinates) :
    let q := p.starSubdivide edge
    (q.fan.gram q.labels.size).toBilin' (p.starInclusion edge x) (p.starSplitting edge (0, 1)) = 0 := by
  let q := p.starSubdivide edge
  change (q.fan.gram q.labels.size).toBilin' (p.starInclusion edge x) (p.starSplitting edge (0, 1)) = 0
  rw [p.starInclusion_apply, p.starSplitting_pairing]
  simp

/-- Transport the split coordinates with the unchanged label count. -/
theorem starSplitting_family (p : PresentationShape) (edge : Fin p.cycle.vertices.length)
    (x : (r : ℕ) → p.fan.Coordinates r) (a : ℤ) :
    p.starSplitting edge (x p.labels.size, a) =
      p.fan.starCoordinatesEquiv (p.rayOfVertex edge) (p.starSubdivide edge).labels.size (x _, a) := by
  let f := p.fan.starSubdivide (p.rayOfVertex edge)
  have href {r s : ℕ} (h : r = s) (v : (n : ℕ) → f.Coordinates n) :
      (reindexLabels f h).symm (v s) = v r := by
    cases h
    exact (LinearEquiv.symm_apply_eq _).mpr (reindexLabels_refl f r _).symm
  exact href (p.starSubdivide_labelCount edge)
    (fun r => p.fan.starCoordinatesEquiv (p.rayOfVertex edge) r (x r, a))

/-- Project the new auxiliary lattice through the star splitting. -/
def starProjection (p : PresentationShape) (edge : Fin p.cycle.vertices.length) :
    (p.starSubdivide edge).LatticeCoordinates →ₗ[ℤ] p.LatticeCoordinates :=
  (LinearMap.fst ℤ p.LatticeCoordinates ℤ).comp (p.starSplitting edge).symm.toLinearMap

@[simp] theorem starProjection_starInclusion (p : PresentationShape) (edge : Fin p.cycle.vertices.length)
    (x : p.LatticeCoordinates) : p.starProjection edge (p.starInclusion edge x) = x := by
  rw [p.starInclusion_apply, starProjection]
  change ((p.starSplitting edge).symm (p.starSplitting edge (x, 0))).1 = x
  rw [LinearEquiv.symm_apply_apply]

private theorem subdivide_sum {n : ℕ} (c : Boundary.Cycle n) (hn : n ≤ c.vertices.length)
    (edge : Fin c.vertices.length) {A : Type*} [AddCommMonoid A]
    (f : Fin (c.subdivide hn edge).vertices.length → A) :
    (∑ i, f i) = f (c.subdivideInserted hn edge) + ∑ i, f (c.subdivideLift hn edge i) := by
  let e := finCongr (c.length_subdivide hn edge).symm
  rw [← e.sum_comp f, Fin.sum_univ_succAbove _ edge.succ]
  rfl

private theorem starSplitting_boundarySum (p : PresentationShape) (edge : Fin p.cycle.vertices.length)
    (weights : Fin (p.starSubdivide edge).cycle.vertices.length → ℤ) :
    let old i := weights (p.cycle.subdivideLift p.history.minimal_le edge i)
    let node := weights (p.cycle.subdivideInserted p.history.minimal_le edge)
    p.starSplitting edge (∑ i, old i • p.boundaryClass (p.rayOfVertex i),
      node - (old edge + old (finRotate _ edge))) =
        ∑ i, weights i • (p.starSubdivide edge).boundaryClass ((p.starSubdivide edge).rayOfVertex i) := by
  let q := p.starSubdivide edge
  let lift := p.cycle.subdivideLift p.history.minimal_le edge
  let inserted := p.cycle.subdivideInserted p.history.minimal_le edge
  let a (i : Fin p.cycle.vertices.length) : ℤ :=
    (if i = edge then 1 else 0) + (if i = finRotate _ edge then 1 else 0)
  let term (i : Fin q.cycle.vertices.length) := weights i • q.boundaryClass (q.rayOfVertex i)
  let old (i : Fin p.cycle.vertices.length) := weights (lift i) • (p.boundaryClass (p.rayOfVertex i), -a i)
  let new := weights inserted • ((0 : p.LatticeCoordinates), (1 : ℤ))
  have ho (i : Fin p.cycle.vertices.length) : term (lift i) = p.starSplitting edge (old i) := by
    unfold term old
    rw [map_smul, p.starSplitting_marked_old]
  have hn : term inserted = p.starSplitting edge new := by
    unfold term new
    rw [map_smul, p.starSplitting_marked_inserted]
  have hs := subdivide_sum p.cycle p.history.minimal_le edge term
  change (∑ i : Fin q.cycle.vertices.length, term i) = term inserted + ∑ i, term (lift i) at hs
  change p.starSplitting edge (∑ i, weights (lift i) • p.boundaryClass (p.rayOfVertex i),
    weights inserted - (weights (lift edge) + weights (lift (finRotate _ edge)))) = ∑ i, term i
  rw [hs, hn]
  simp only [ho, ← map_sum, ← map_add]
  suffices h : (∑ i, weights (lift i) • p.boundaryClass (p.rayOfVertex i),
      weights inserted - (weights (lift edge) + weights (lift (finRotate _ edge)))) =
      new + ∑ i, old i by
    exact congrArg (p.starSplitting edge) h
  apply Prod.ext
  · simp [new, old, Prod.fst_sum]
  · simp only [new, old, Prod.snd_add, Prod.smul_snd, Prod.snd_sum, smul_eq_mul, mul_one]
    simp only [a, neg_add, mul_add, mul_neg, Finset.sum_add_distrib, Finset.sum_neg_distrib,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    ring

/-- The total transform of the weighted boundary has no new exceptional component. -/
theorem starSplitting_weightedBoundary (p : PresentationShape) (edge : Fin p.cycle.vertices.length) :
    p.starSplitting edge (p.weightedBoundary, 0) = (p.starSubdivide edge).weightedBoundary := by
  let q := p.starSubdivide edge
  let c := p.cycle
  let hn := p.history.minimal_le
  let w (i : Fin q.cycle.vertices.length) : ℤ := q.cycle.vertices[i].weight
  have ho (i : Fin c.vertices.length) : w (c.subdivideLift hn edge i) = c.vertices[i].weight := by
    change ((c.subdivide hn edge).vertices[c.subdivideLift hn edge i].weight : ℤ) = _
    rw [c.subdivide_get_lift]
  have hnw : w (c.subdivideInserted hn edge) = (c.vertices[edge].weight : ℤ) +
      c.vertices[finRotate _ edge].weight := by
    change ((c.subdivide hn edge).vertices[c.subdivideInserted hn edge].weight : ℤ) = _
    rw [c.subdivide_get_inserted, c.insertedVertex_eq]
    exact Nat.cast_add _ _
  have hs := p.starSplitting_boundarySum edge w
  dsimp only at hs
  have ht : p.starSplitting edge (∑ i, w (c.subdivideLift hn edge i) • p.boundaryClass (p.rayOfVertex i),
    w (c.subdivideInserted hn edge) - (w (c.subdivideLift hn edge edge) +
      w (c.subdivideLift hn edge (finRotate _ edge)))) = q.weightedBoundary := hs
  simp only [ho, hnw] at ht
  let a : ℤ := (c.vertices[edge].weight : ℤ) + c.vertices[finRotate c.vertices.length edge].weight
  change p.starSplitting edge (p.weightedBoundary, a - a) = q.weightedBoundary at ht
  rw [sub_self] at ht
  exact ht

private theorem canonicalClass_marked (p : PresentationShape) :
    p.canonicalClass = ∑ i : Fin p.cycle.vertices.length, (-1 : ℤ) • p.boundaryClass (p.rayOfVertex i) := by
  simp only [canonicalClass, neg_one_smul, Finset.sum_neg_distrib]
  exact congrArg Neg.neg (p.rayOfVertex.sum_comp p.boundaryClass).symm

/-- The canonical class gains the new exceptional component. -/
theorem starSplitting_canonicalClass (p : PresentationShape) (edge : Fin p.cycle.vertices.length) :
    p.starSplitting edge (p.canonicalClass, 1) = (p.starSubdivide edge).canonicalClass := by
  rw [canonicalClass_marked p, canonicalClass_marked (p.starSubdivide edge)]
  exact p.starSplitting_boundarySum edge (fun _ => -1)

private def unstarInclusion (p coarse : PresentationShape) (q : Fin p.fan.rays.size)
    (hsize : coarse.fan.rays.size + 1 = p.fan.rays.size) (labels : coarse.labels.size = p.labels.size) :
    coarse.LatticeCoordinates →ₗ[ℤ] p.LatticeCoordinates :=
  let oldIndex (i : Fin coarse.fan.rays.size) :=
    finCongr hsize ((finCongr hsize.symm q).succAbove i)
  let toric := p.fan.toricBoundary p.labels.size
  let Q := toric q
  let generator (i : coarse.fan.RemainingRay ⊕ Fin coarse.labels.size) := match i with
    | .inl i =>
      let j := oldIndex i.val
      toric j + (if j = (finRotate _).symm q ∨ j = finRotate _ q then Q else 0)
    | .inr i => p.exceptional (finCongr labels i)
  (LinearEquiv.piRing ℤ _ _ ℤ).symm generator

/-- Pull back a surviving generator through an actual inverse star. The two neighboring
toric generators gain the removed ray's class, and the labeled generators are transported. -/
def UnstarResult.inclusion {p : PresentationShape} {q : Fin p.fan.rays.size}
    (r : UnstarResult p q) : r.shape.LatticeCoordinates →ₗ[ℤ] p.LatticeCoordinates :=
  unstarInclusion p r.shape q (by
    have h := Fan.unstarSubdivide_size r.fan_ok
    have := p.fan.smoothCycle.three_le
    omega) r.labels_size

private theorem unstarInclusion_of_star (p : PresentationShape) (edge : Fin p.cycle.vertices.length) :
    let q := p.fan.starSubdivideInserted (p.rayOfVertex edge)
    unstarInclusion (p.starSubdivide edge) p q (p.fan.starSubdivide_size (p.rayOfVertex edge)).symm
      (p.starSubdivide_labelCount edge).symm = p.starInclusion edge := by
  classical
  let f := p.fan
  let j := p.rayOfVertex edge
  let x := p.starSubdivide edge
  let q := f.starSubdivideInserted j
  let count := p.starSubdivide_labelCount edge
  let old := f.starSubdivideLift j
  let size := f.starSubdivide_size j
  let T : Fin (f.starSubdivide j).rays.size → x.LatticeCoordinates :=
    (f.starSubdivide j).toricBoundary x.labels.size
  let generator (i : f.RemainingRay ⊕ Fin p.labels.size) : x.LatticeCoordinates := match i with
    | .inl k => T (old k.val) + (if k.val = j ∨ k.val = finRotate _ j then T q else 0)
    | .inr k => x.exceptional (finCongr count.symm k)
  have definition :
      unstarInclusion x p q (f.starSubdivide_size j).symm count.symm =
        (LinearEquiv.piRing ℤ _ _ ℤ).symm generator := by
    unfold unstarInclusion
    dsimp only
    congr 1
    funext i
    cases i with
    | inr k => rfl
    | inl k =>
      let index := finCongr size.symm ((finCongr size q).succAbove k.val)
      let n := (f.starSubdivide j).rays.size
      change T index + (if index = (finRotate n).symm q ∨
          index = finRotate n q then T q else 0) = T (old k.val) +
        (if k.val = j ∨ k.val = finRotate _ j then T q else 0)
      have lifted : index = old k.val := by
        unfold index
        rw [show finCongr size q = j.succ from Fin.ext rfl]
        rfl
      rw [lifted, show (finRotate n).symm q = old j from f.starSubdivide_pred_inserted j,
        show finRotate n q = old (finRotate _ j) from f.starSubdivide_succ_inserted j]
      apply congrArg (fun y => T (old k.val) + y)
      have injective : Function.Injective old := f.starSubdivideLift_injective j
      exact if_congr (or_congr injective.eq_iff injective.eq_iff) rfl rfl
  change unstarInclusion x p q (f.starSubdivide_size j).symm count.symm = _
  rw [definition]
  apply (Pi.basisFun ℤ (f.RemainingRay ⊕ Fin p.labels.size)).ext
  intro i
  rw [Pi.basisFun_apply, ← LinearEquiv.piRing_apply (S := ℤ), LinearEquiv.apply_symm_apply,
    p.starInclusion_apply]
  cases i with
  | inl k =>
    rw [← f.toricBoundary_remaining p.labels.size k, p.starSplitting_family edge (fun r => f.toricBoundary r k.val),
      ← f.starPullback_apply, f.starPullback_toricBoundary]
    let lastRay := finRotate f.rays.size j
    change T (old k.val) + (if k.val = j ∨ k.val = lastRay then T q else 0) =
      T (old k.val) + ((if k.val = j then 1 else 0) + (if k.val = lastRay then 1 else 0) : ℤ) • T q
    have different : j ≠ lastRay := (f.finRotate_ne_self j).symm
    by_cases first : k.val = j
    · simp only [first, different, true_or, ite_true, ite_false, add_zero, one_smul]
    · by_cases last : k.val = lastRay
      · simp only [last, different.symm, or_true, ite_false, ite_true, zero_add, one_smul]
      · simp only [first, last, or_self, ite_false, add_zero, zero_smul]
  | inr k =>
    let g := f.starSubdivide j
    let e := reindexLabels g count
    change x.exceptional (finCongr count.symm k) = e.symm (f.starCoordinatesEquiv j p.labels.size
      (Pi.single (.inr k) 1, 0))
    apply e.injective
    rw [LinearEquiv.apply_symm_apply]
    change reindexLabels g count (Pi.single (.inr (finCongr count.symm k)) 1) = _
    rw [reindexLabels_single]
    have same : finCongr count (finCongr count.symm k) = k := (finCongr count).apply_symm_apply k
    rw [same, ← f.starPullback_apply, ← f.reduce_exceptional_unit, f.starPullback_label,
      g.reduce_exceptional_unit]

/-- The computed inverse-star inclusion agrees with the forward star inclusion
when the result restores the preceding presentation. -/
theorem UnstarResult.inclusion_of_star (p : PresentationShape) (edge : Fin p.cycle.vertices.length)
    (r : UnstarResult (p.starSubdivide edge) (p.fan.starSubdivideInserted (p.rayOfVertex edge)))
    (restores : r.shape = p) :
    Eq.ndrec (motive := fun s : PresentationShape =>
      s.LatticeCoordinates →ₗ[ℤ] (p.starSubdivide edge).LatticeCoordinates) r.inclusion restores =
      p.starInclusion edge := by
  let x := p.starSubdivide edge
  let q := p.fan.starSubdivideInserted (p.rayOfVertex edge)
  have cast (s : PresentationShape) (hs : s = p) (size : s.fan.rays.size + 1 = x.fan.rays.size)
      (labels : s.labels.size = x.labels.size) :
      Eq.ndrec (motive := fun s : PresentationShape => s.LatticeCoordinates →ₗ[ℤ] x.LatticeCoordinates)
        (unstarInclusion x s q size labels) hs =
        p.starInclusion edge := by
    subst s
    exact unstarInclusion_of_star p edge
  exact cast r.shape restores _ r.labels_size

end ClusterFactorization.PresentationShape
