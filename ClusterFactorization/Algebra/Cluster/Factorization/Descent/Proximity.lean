/-
Copyright (c) 2026 The ClusterFactorization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ClusterFactorization contributors
-/

module

public import ClusterFactorization.Algebra.Cluster.Factorization.Descent.Arithmetic
public import ClusterFactorization.Algebra.Cluster.Factorization.Descent.Degree

import Mathlib.Data.List.MinMax
import Mathlib.Order.Prod.Lex.Basic
import Mathlib.Tactic.Ring

/-! # Boundary incidences and the proximity inequalities -/

public section

namespace ClusterFactorization.PresentationShape

/-- Intersection with a strict boundary ray created by a corner is its original
multiplicity minus the multiplicities of corners and labels incident to it. -/
theorem pairing_boundary_at_corner (p : PresentationShape) {f : Fan} (path : Fan.StarPath f p.fan)
    (x : p.LatticeCoordinates) (i : Fin path.edges.length) :
    let B := (p.fan.gram p.labels.size).toBilin'
    let m (j : Fin path.edges.length) := B x (path.cornerExceptional p.labels.size j)
    B x (p.boundaryClass (path.cornerPosition i)) =
      m i - (∑ j, m j * path.cornerIncidence i j) -
        ∑ k with p.labels[k] = path.cornerPosition i, B x (p.exceptional k) := by
  let B := (p.fan.gram p.labels.size).toBilin'
  let m (j : Fin path.edges.length) := B x (path.cornerExceptional p.labels.size j)
  let y := (path.coordinates p.labels.size).symm x
  have hx : path.coordinates p.labels.size y = x := (path.coordinates p.labels.size).apply_symm_apply x
  have hm (j : Fin path.edges.length) : m j = -y.2 j :=
    path.pairing_cornerExceptional p.labels.size x j
  have ht : B x (p.fan.toricBoundary p.labels.size (path.cornerPosition i)) =
      m i - ∑ j, m j * path.cornerIncidence i j := by
    simp only [hm]
    rw [← path.coordinates_toric_corner p.labels.size i, ← hx, Fan.StarPath.coordinates_pairing]
    simp only [map_zero, zero_sub, mul_sub, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true, neg_mul, Finset.sum_neg_distrib]
    ring
  dsimp only
  rw [boundaryClass, map_sub, map_sum]
  exact congrArg (· - _) ht

/-- The strict transform of a base ray subtracts the multiplicities of all incident
corners and labels from its base intersection. -/
theorem pairing_boundary_at_base_ray (p : PresentationShape) {f : Fan} (path : Fan.StarPath f p.fan)
    (x : p.LatticeCoordinates) (u : Fin f.rays.size) :
    let B := (p.fan.gram p.labels.size).toBilin'
    let m (j : Fin path.edges.length) := B x (path.cornerExceptional p.labels.size j)
    let base := ((path.coordinates p.labels.size).symm x).1
    B x (p.boundaryClass (path.rayPosition u)) =
      (f.gram p.labels.size).toBilin' base (f.toricBoundary p.labels.size u) -
        (∑ j, m j * path.rayIncidence u j) -
        ∑ i with p.labels[i] = path.rayPosition u, B x (p.exceptional i) := by
  let B := (p.fan.gram p.labels.size).toBilin'
  let m (j : Fin path.edges.length) := B x (path.cornerExceptional p.labels.size j)
  let y := (path.coordinates p.labels.size).symm x
  have hx : path.coordinates p.labels.size y = x := (path.coordinates p.labels.size).apply_symm_apply x
  have hm (j : Fin path.edges.length) : m j = -y.2 j :=
    path.pairing_cornerExceptional p.labels.size x j
  have ht : B x (p.fan.toricBoundary p.labels.size (path.rayPosition u)) =
      (f.gram p.labels.size).toBilin' y.1 (f.toricBoundary p.labels.size u) -
        ∑ j, m j * path.rayIncidence u j := by
    simp only [hm]
    rw [← path.coordinates_toric_ray p.labels.size u, ← hx, Fan.StarPath.coordinates_pairing]
    simp only [mul_neg, neg_mul]
  dsimp only
  rw [boundaryClass, map_sub, map_sum]
  exact congrArg (· - _) ht

end ClusterFactorization.PresentationShape

namespace ClusterFactorization.Descent

/-- A corner is proper if neither incident ray was introduced by a previous
corner. An interior label is proper if it lies on a ray of the base fan. -/
@[expose] def IsProperCenter (p : PresentationShape) {f : Fan} (path : Fan.StarPath f p.fan) :
    (Fin path.edges.length ⊕ Fin p.labels.size) → Prop
  | .inl j => ∀ i, path.cornerIncidence i j = 0
  | .inr k => ∀ i, p.labels[k] ≠ path.cornerPosition i

instance (p : PresentationShape) {f : Fan} (path : Fan.StarPath f p.fan) :
    DecidablePred (IsProperCenter p path) := fun e => by
  cases e <;> simp only [IsProperCenter] <;> infer_instance

/-- Whether a center is incident to the strict transform of a base ray. -/
@[expose] def OnBaseRay (p : PresentationShape) {base : Fan} (path : Fan.StarPath base p.fan)
    (ray : Fin base.rays.size) : (Fin path.edges.length ⊕ Fin p.labels.size) → Prop
  | .inl c => path.rayIncidence ray c ≠ 0
  | .inr i => p.labels[i] = path.rayPosition ray

instance (p : PresentationShape) {base : Fan} (path : Fan.StarPath base p.fan) (ray : Fin base.rays.size) :
    DecidablePred (OnBaseRay p path ray) := fun c => by
  cases c <;> simp only [OnBaseRay] <;> infer_instance

theorem OnBaseRay.charge_eq {p : PresentationShape} {base : Fan} {path : Fan.StarPath base p.fan}
    {ray : Fin base.rays.size} {i : Fin p.labels.size} (h : OnBaseRay p path ray (.inr i)) :
    p.charge i = base.rays[ray] :=
  (congrArg (fun j : Fin p.fan.rays.size => p.fan.rays[j])
    (show p.labels[i] = path.rayPosition ray from h)).trans (path.rayPosition_ray ray)

/-- Find the base ray carrying a proper label by finite search. -/
def properLabelBaseRay (p : PresentationShape) {base : Fan} (path : Fan.StarPath base p.fan)
    (i : Fin p.labels.size) (proper : IsProperCenter p path (.inr i)) :
    { u : Fin base.rays.size // OnBaseRay p path u (.inr i) } := by
  let test (u : Fin base.rays.size) := decide (OnBaseRay p path u (.inr i))
  have existsHit : ∃ u, test u = true := by
    rcases path.rayPosition_or_cornerPosition p.labels[i] with ⟨u, h⟩ | ⟨j, h⟩
    · exact ⟨u, decide_eq_true (show OnBaseRay p path u (.inr i) from h.symm)⟩
    · exact (proper j h.symm).elim
  cases found : (List.finRange base.rays.size).find? test with
  | none =>
    exfalso
    obtain ⟨u, h⟩ := existsHit
    exact (List.find?_eq_none.mp found u (List.mem_finRange u)) h
  | some u =>
    exact ⟨u, of_decide_eq_true (show test u = true from List.find?_some found)⟩

/-- Enumerate corners in insertion order and then interior labels in label order. -/
def orderedCenters (corners labels : ℕ) : List (Fin corners ⊕ Fin labels) :=
  (List.finRange (corners + labels)).map finSumFinEquiv.symm

theorem mem_orderedCenters {corners labels : ℕ} (c : Fin corners ⊕ Fin labels) :
    c ∈ orderedCenters corners labels :=
  List.mem_map.mpr ⟨finSumFinEquiv c, List.mem_finRange _, finSumFinEquiv.symm_apply_apply c⟩

/-- Prefer larger multiplicities, then the earlier index in `orderedCenters`. -/
@[expose] def centerPriority {corners labels : ℕ} (m : Fin corners ⊕ Fin labels → ℤ)
    (c : Fin corners ⊕ Fin labels) : Lex (ℤ × ℕᵒᵈ) :=
  toLex (m c, OrderDual.toDual (finSumFinEquiv c).val)

theorem OnBaseRay.label_proper {p : PresentationShape} {base : Fan} {path : Fan.StarPath base p.fan}
    {u : Fin base.rays.size} {i : Fin p.labels.size} (h : OnBaseRay p path u (.inr i)) :
    IsProperCenter p path (.inr i) := by
  intro j hj
  exact path.cornerPosition_ne_rayPosition j u (hj.symm.trans h)

/-- Pair with either kind of total-transform exceptional class. -/
def centerMultiplicity (p : PresentationShape) {f : Fan} (path : Fan.StarPath f p.fan)
    (x : p.LatticeCoordinates) : (Fin path.edges.length ⊕ Fin p.labels.size) → ℤ :=
  let B := (p.fan.gram p.labels.size).toBilin' x
  Sum.elim (fun i => B (path.cornerExceptional p.labels.size i)) (fun i => B (p.exceptional i))

@[simp] theorem centerMultiplicity_corner (p : PresentationShape) {f : Fan}
    (path : Fan.StarPath f p.fan) (x : p.LatticeCoordinates) (i : Fin path.edges.length) :
    centerMultiplicity p path x (.inl i) =
      (p.fan.gram p.labels.size).toBilin' x (path.cornerExceptional p.labels.size i) := by
  rfl

@[simp] theorem centerMultiplicity_label (p : PresentationShape) {f : Fan}
    (path : Fan.StarPath f p.fan) (x : p.LatticeCoordinates) (i : Fin p.labels.size) :
    centerMultiplicity p path x (.inr i) =
      (p.fan.gram p.labels.size).toBilin' x (p.exceptional i) := by
  rfl

/-- Retain one copy of the multiplicity of each center on the given ray. -/
@[expose] def centerMultiplicitiesOnRay (p : PresentationShape) {f : Fan} (path : Fan.StarPath f p.fan)
    (x : p.LatticeCoordinates) (u : Fin f.rays.size) : Multiset ℤ :=
  (Finset.univ.filter (OnBaseRay p path u)).val.map (centerMultiplicity p path x)

theorem centerMultiplicitiesOnRay_eq_zero_iff (p : PresentationShape) {f : Fan}
    (path : Fan.StarPath f p.fan) (x : p.LatticeCoordinates) (u : Fin f.rays.size) :
    centerMultiplicitiesOnRay p path x u = 0 ↔ ∀ c, ¬ OnBaseRay p path u c := by
  unfold centerMultiplicitiesOnRay
  rw [Multiset.map_eq_zero]
  constructor
  · intro h c hc
    have hm : c ∈ (Finset.univ.filter (OnBaseRay p path u)).val :=
      Finset.mem_def.mp (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩)
    rw [h] at hm
    exact Multiset.notMem_zero _ hm
  · intro empty
    have h : Finset.univ.filter (OnBaseRay p path u) = ∅ :=
      Finset.eq_empty_iff_forall_notMem.mpr (fun c hc => empty c (Finset.mem_filter.mp hc).2)
    rw [h]
    rfl

/-- The coordinates of a plane class give exactly the intersection
multiplicities of its total-transform centers. -/
private theorem planePathCoefficients_multiplicities (p : PresentationShape) (path : Fan.StarPath planeFan p.fan)
    (x : p.LatticeCoordinates) :
    let y := planePathCoefficients p path x
    centerMultiplicity p path x = Sum.elim y.2.1 y.2.2 := by
  funext c
  cases c with
  | inl j =>
    rw [centerMultiplicity_corner, path.pairing_cornerExceptional]
    exact (planePathCoefficients_corner p path x j).symm
  | inr j =>
    rw [centerMultiplicity_label, PresentationShape.exceptional, path.pairing_label]
    exact (planePathCoefficients_label p path x j).symm

/-- Every center of a positive-degree square-one plane class has strictly smaller multiplicity. -/
theorem planeCenterMultiplicity_lt_degree (p : PresentationShape) (path : Fan.StarPath planeFan p.fan)
    (x : p.LatticeCoordinates) (c : Fin path.edges.length ⊕ Fin p.labels.size)
    (degree : 0 < planeDegree p path x) (square : (p.fan.gram p.labels.size).toBilin' x x = 1) :
    centerMultiplicity p path x c < planeDegree p path x := by
  let y := planePathCoefficients p path x
  let m := centerMultiplicity p path x
  have hdeg : planeDegree p path x = y.1 := planeDegree_eq_coefficient p path x
  have hmult : m = Sum.elim y.2.1 y.2.2 := planePathCoefficients_multiplicities p path x
  have hx : planePathClass p path y.1 y.2.1 y.2.2 = x := planePathClass_coefficients p path x
  rw [← hx, planePathClass_pairing, ← hmult] at square
  have bound : m c * m c ≤ ∑ i, m i * m i :=
    Finset.single_le_sum (fun i _ => mul_self_nonneg (m i)) (Finset.mem_univ c)
  rw [hdeg] at degree ⊢
  change m c < y.1
  by_contra! hm
  have hsq := mul_le_mul hm hm degree.le (degree.le.trans hm)
  omega

/-- Reframing a presentation leaves corner indices fixed and transports the label indices. -/
@[expose] def inFrameCenterIndex (p : PresentationShape) {f base : Fan} (e : Fan.FrameChange f p.fan)
    (path : Fan.StarPath base f) :
    (Fin path.edges.length ⊕ Fin (p.inFrame e).labels.size) ≃ (Fin path.edges.length ⊕ Fin p.labels.size) :=
  (Equiv.refl (Fin path.edges.length)).sumCongr (finCongr (p.inFrame_labelCount e))

@[simp] theorem inFrameCenterIndex_corner (p : PresentationShape) {f base : Fan}
    (e : Fan.FrameChange f p.fan) (path : Fan.StarPath base f) (i : Fin path.edges.length) :
    inFrameCenterIndex p e path (.inl i) = .inl i := (rfl)

@[simp] theorem inFrameCenterIndex_label (p : PresentationShape) {f base : Fan}
    (e : Fan.FrameChange f p.fan) (path : Fan.StarPath base f) (j : Fin (p.inFrame e).labels.size) :
    inFrameCenterIndex p e path (.inr j) = .inr (finCongr (p.inFrame_labelCount e) j) := (rfl)

/-- In a framed path incidence of a label is tested at the image of the strict ray. -/
theorem onBaseRay_inFrame (p : PresentationShape) {f base : Fan} (e : Fan.FrameChange f p.fan)
    (path : Fan.StarPath base f) (u : Fin base.rays.size)
    (c : Fin path.edges.length ⊕ Fin (p.inFrame e).labels.size) :
    OnBaseRay (p.inFrame e) path u c ↔
      Sum.elim (fun i => path.rayIncidence u i ≠ 0) (fun j => p.labels[j] = e.rays (path.rayPosition u))
        (inFrameCenterIndex p e path c) := by
  cases c with
  | inl i => rfl
  | inr j =>
    change (p.inFrame e).labels[j] = path.rayPosition u ↔
      p.labels[finCongr (p.inFrame_labelCount e) j] = e.rays (path.rayPosition u)
    rw [← p.inFrame_label e j]
    exact e.rays.injective.eq_iff.symm

/-- Multiplicity in the normalized presentation is the pairing after applying the frame map. -/
theorem centerMultiplicity_inFrame (p : PresentationShape) {f base : Fan}
    (e : Fan.FrameChange f p.fan) (path : Fan.StarPath base f) (x : p.LatticeCoordinates)
    (c : Fin path.edges.length ⊕ Fin (p.inFrame e).labels.size) :
    let B := (p.fan.gram p.labels.size).toBilin' x
    centerMultiplicity (p.inFrame e) path ((p.inFramePullback e).symm x) c =
      Sum.elim (fun i => B (e.coordinates p.labels.size (path.cornerExceptional p.labels.size i)))
        (fun j => B (Pi.single (.inr j) 1)) (inFrameCenterIndex p e path c) := by
  let q := p.inFrame e
  let normalizedPath : Fan.StarPath base q.fan := path
  let A := p.inFramePullback e
  let B := (p.fan.gram p.labels.size).toBilin' x
  have pair (z : q.LatticeCoordinates) :
      (q.fan.gram q.labels.size).toBilin' (A.symm x) z = B (A z) := by
    have h := (p.inFramePullback_pairing e (A.symm x) z).symm
    change _ = (p.fan.gram p.labels.size).toBilin' (A (A.symm x)) (A z) at h
    rwa [A.apply_symm_apply] at h
  cases c with
  | inl i =>
    change centerMultiplicity q normalizedPath (A.symm x) (.inl i) =
      B (e.coordinates p.labels.size (path.cornerExceptional p.labels.size i))
    refine (centerMultiplicity_corner q normalizedPath (A.symm x) i).trans ?_
    rw [pair]
    exact congrArg B (p.inFramePullback_family e (fun r => path.cornerExceptional r i))
  | inr j =>
    change centerMultiplicity q normalizedPath (A.symm x) (.inr j) = B (p.exceptional (finCongr (p.inFrame_labelCount e) j))
    rw [centerMultiplicity_label, pair]
    exact congrArg B (p.inFramePullback_exceptional e j)

/-- A corner keeps its index when normalizing the frame. -/
theorem centerMultiplicity_inFrame_corner (p : PresentationShape) {f base : Fan}
    (e : Fan.FrameChange f p.fan) (path : Fan.StarPath base f) (x : p.LatticeCoordinates)
    (i : Fin path.edges.length) :
    centerMultiplicity (p.inFrame e) path ((p.inFramePullback e).symm x) (.inl i) =
      (p.fan.gram p.labels.size).toBilin' x (e.coordinates p.labels.size (path.cornerExceptional p.labels.size i)) := by
  have eq := centerMultiplicity_inFrame p e path x (.inl i)
  simp only [inFrameCenterIndex_corner, Sum.elim_inl] at eq
  exact eq

/-- A label in the new frame is read via the label index in the old frame. -/
theorem centerMultiplicity_inFrame_label (p : PresentationShape) {f base : Fan}
    (e : Fan.FrameChange f p.fan) (path : Fan.StarPath base f) (x : p.LatticeCoordinates)
    (j : Fin (p.inFrame e).labels.size) :
    centerMultiplicity (p.inFrame e) path ((p.inFramePullback e).symm x) (.inr j) =
      (p.fan.gram p.labels.size).toBilin' x (p.exceptional (finCongr (p.inFrame_labelCount e) j)) := by
  have eq := centerMultiplicity_inFrame p e path x (.inr j)
  simp only [inFrameCenterIndex_label, Sum.elim_inr] at eq
  exact eq

end ClusterFactorization.Descent

namespace ClusterFactorization.Boundary.SynchronizedInput

open Descent

/-- Both kinds of center have nonnegative integral multiplicity. -/
theorem centerMultiplicity_nonnegative (s : SynchronizedInput)
    (targetPlane : Fan.StarPath planeFan s.targetSide.target.shape.fan)
    {f : Fan} (path : Fan.StarPath f s.sourceSide.target.shape.fan)
    (c : Fin path.edges.length ⊕ Fin s.sourceSide.target.shape.labels.size) :
    0 ≤ centerMultiplicity s.sourceSide.target.shape path (s.goalClass targetPlane) c := by
  cases c with
  | inl i =>
    change 0 ≤ (s.sourceSide.target.shape.fan.gram s.sourceSide.target.shape.labels.size).toBilin'
      (s.goalClass targetPlane) (path.cornerExceptional s.sourceSide.target.shape.labels.size i)
    rw [s.goalClass_pairing]
    exact s.corner_multiplicity_nonnegative targetPlane path i
  | inr i =>
    change 0 ≤ (s.sourceSide.target.shape.fan.gram s.sourceSide.target.shape.labels.size).toBilin'
      (s.goalClass targetPlane) (s.sourceSide.target.shape.exceptional i)
    rw [s.goalClass_pairing]
    exact s.label_multiplicity_nonnegative targetPlane i

/-- The strict-boundary intersection bounds the sum of all later multiplicities
incident to the corner. Corner incidences before or at its birth are zero. -/
theorem corner_proximity (s : SynchronizedInput)
    (targetPlane : Fan.StarPath planeFan s.targetSide.target.shape.fan)
    {f : Fan} (path : Fan.StarPath f s.sourceSide.target.shape.fan) (i : Fin path.edges.length) :
    let p := s.sourceSide.target.shape
    let B := (p.fan.gram p.labels.size).toBilin'
    let H := s.goalClass targetPlane
    let m (j : Fin path.edges.length) := B H (path.cornerExceptional p.labels.size j)
    (∑ j, m j * path.cornerIncidence i j) +
      (∑ k with p.labels[k] = path.cornerPosition i, B H (p.exceptional k)) ≤ m i := by
  have pair := s.sourceSide.target.shape.pairing_boundary_at_corner path (s.goalClass targetPlane) i
  obtain h | h := s.goalClass_boundary targetPlane (path.cornerPosition i)
  · dsimp only at pair h ⊢
    rw [h] at pair
    omega
  · dsimp only at pair h ⊢
    rw [h] at pair
    omega

/-- A base ray has at most one unit of intersection left after subtracting
the multiplicities incident to it. -/
theorem base_ray_incidence_bounds (s : SynchronizedInput)
    (targetPlane : Fan.StarPath planeFan s.targetSide.target.shape.fan)
    {f : Fan} (path : Fan.StarPath f s.sourceSide.target.shape.fan) (u : Fin f.rays.size) :
    let p := s.sourceSide.target.shape
    let B := (p.fan.gram p.labels.size).toBilin'
    let H := s.goalClass targetPlane
    let m (j : Fin path.edges.length) := B H (path.cornerExceptional p.labels.size j)
    let base := ((path.coordinates p.labels.size).symm H).1
    let left := (f.gram p.labels.size).toBilin' base (f.toricBoundary p.labels.size u) -
      (∑ j, m j * path.rayIncidence u j) -
      ∑ i with p.labels[i] = path.rayPosition u, B H (p.exceptional i)
    0 ≤ left ∧ left ≤ 1 := by
  have pair := s.sourceSide.target.shape.pairing_boundary_at_base_ray path (s.goalClass targetPlane) u
  obtain h | h := s.goalClass_boundary targetPlane (path.rayPosition u)
  · dsimp only at pair h ⊢
    rw [← pair, h]
    decide
  · dsimp only at pair h ⊢
    rw [← pair, h]
    decide

/-- The strict base ray leaves zero or one unit after its incident multiplicities
are subtracted from the intersection with the total transform. -/
theorem onBaseRay_multiplicity_bounds (s : SynchronizedInput)
    (targetPlane : Fan.StarPath planeFan s.targetSide.target.shape.fan)
    {f : Fan} (path : Fan.StarPath f s.sourceSide.target.shape.fan) (u : Fin f.rays.size) :
    let p := s.sourceSide.target.shape
    let H := s.goalClass targetPlane
    let total := (p.fan.gram p.labels.size).toBilin' H
      (path.pullback p.labels.size (f.toricBoundary p.labels.size u))
    let mult := ∑ c with OnBaseRay p path u c, centerMultiplicity p path H c
    total - 1 ≤ mult ∧ mult ≤ total := by
  let p := s.sourceSide.target.shape
  let H := s.goalClass targetPlane
  let M := centerMultiplicity p path H
  let B := (p.fan.gram p.labels.size).toBilin'
  let all := Finset.univ.filter (OnBaseRay p path u)
  have hcorner (i : Fin path.edges.length) :
      (if OnBaseRay p path u (.inl i) then M (.inl i) else 0) =
        B H (path.cornerExceptional p.labels.size i) * path.rayIncidence u i := by
    rcases path.rayIncidence_zero_or_one u i with h | h
    · simp only [OnBaseRay, h, ne_eq, not_true_eq_false, ↓reduceIte, mul_zero]
    · simp [OnBaseRay, M, B, h]
  have htot : (∑ c ∈ all, M c) =
      (∑ i, B H (path.cornerExceptional p.labels.size i) * path.rayIncidence u i) +
        ∑ i with p.labels[i] = path.rayPosition u, B H (p.exceptional i) := by
    unfold all
    rw [Finset.sum_filter, Fintype.sum_sum_type]
    simp_rw [hcorner]
    rw [Finset.sum_filter]
    simp only [OnBaseRay, M, centerMultiplicity_label, B]
  let x := (path.coordinates p.labels.size).symm H
  have hp : B H (path.pullback p.labels.size (f.toricBoundary p.labels.size u)) =
      (f.gram p.labels.size).toBilin' x.1 (f.toricBoundary p.labels.size u) := by
    rw [Fan.StarPath.pullback_apply, ← (path.coordinates p.labels.size).apply_symm_apply H]
    rw [Fan.StarPath.coordinates_pairing]
    simp [x]
  have hrest := s.base_ray_incidence_bounds targetPlane path u
  change 0 ≤ (f.gram p.labels.size).toBilin' x.1 (f.toricBoundary p.labels.size u) -
      (∑ i, B H (path.cornerExceptional p.labels.size i) * path.rayIncidence u i) -
      (∑ i with p.labels[i] = path.rayPosition u, B H (p.exceptional i)) ∧
    (f.gram p.labels.size).toBilin' x.1 (f.toricBoundary p.labels.size u) -
      (∑ i, B H (path.cornerExceptional p.labels.size i) * path.rayIncidence u i) -
      (∑ i with p.labels[i] = path.rayPosition u, B H (p.exceptional i)) ≤ 1 at hrest
  change B H _ - 1 ≤ (∑ c ∈ all, M c) ∧ (∑ c ∈ all, M c) ≤ B H _
  rw [hp, htot]
  omega

/-- The total multiplicity of any set of centers incident to a base ray is bounded
by the intersection with its total transform. -/
theorem onBaseRay_multiplicity_le (s : SynchronizedInput)
    (targetPlane : Fan.StarPath planeFan s.targetSide.target.shape.fan)
    {f : Fan} (path : Fan.StarPath f s.sourceSide.target.shape.fan) (u : Fin f.rays.size)
    (centers : Finset (Fin path.edges.length ⊕ Fin s.sourceSide.target.shape.labels.size))
    (incident : ∀ c ∈ centers, OnBaseRay s.sourceSide.target.shape path u c) :
    let p := s.sourceSide.target.shape
    let H := s.goalClass targetPlane
    (∑ c ∈ centers, centerMultiplicity p path H c) ≤
      (p.fan.gram p.labels.size).toBilin' H (path.pullback p.labels.size (f.toricBoundary p.labels.size u)) := by
  let p := s.sourceSide.target.shape
  let H := s.goalClass targetPlane
  let M := centerMultiplicity p path H
  let all := Finset.univ.filter (OnBaseRay p path u)
  have hsub : centers ⊆ all := fun c hc => Finset.mem_filter.mpr ⟨Finset.mem_univ c, incident c hc⟩
  have hsum : (∑ c ∈ centers, M c) ≤ ∑ c ∈ all, M c :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun c _ _ => s.centerMultiplicity_nonnegative targetPlane path c
  exact hsum.trans (s.onBaseRay_multiplicity_bounds targetPlane path u).2

/-- At each corner the strict-boundary inequality bounds its incident multiplicities. -/
theorem _root_.ClusterFactorization.Descent.corner_proximity_of_nonneg (p : PresentationShape)
    {f : Fan} (path : Fan.StarPath f p.fan) (H : p.LatticeCoordinates)
    (boundary : ∀ u, 0 ≤ (p.fan.gram p.labels.size).toBilin' H (p.boundaryClass u))
    (i : Fin path.edges.length) :
    let B := (p.fan.gram p.labels.size).toBilin'
    let m (j : Fin path.edges.length) := B H (path.cornerExceptional p.labels.size j)
    (∑ j, m j * path.cornerIncidence i j) +
      (∑ k with p.labels[k] = path.cornerPosition i, B H (p.exceptional k)) ≤ m i := by
  have pair := p.pairing_boundary_at_corner path H i
  have bound := boundary (path.cornerPosition i)
  dsimp only at pair ⊢
  omega

/-- An earlier corner dominates every later corner incident to it. -/
theorem _root_.ClusterFactorization.Descent.cornerMultiplicity_le_of_incidence (p : PresentationShape)
    {base : Fan} (path : Fan.StarPath base p.fan) (H : p.LatticeCoordinates)
    (nonnegative : ∀ c, 0 ≤ centerMultiplicity p path H c)
    (boundary : ∀ u, 0 ≤ (p.fan.gram p.labels.size).toBilin' H (p.boundaryClass u))
    {i j : Fin path.edges.length} (incident : path.cornerIncidence i j ≠ 0) :
    centerMultiplicity p path H (.inl j) ≤ centerMultiplicity p path H (.inl i) := by
  let B := (p.fan.gram p.labels.size).toBilin'
  let C (k : Fin path.edges.length) := B H (path.cornerExceptional p.labels.size k)
  have corners (k : Fin path.edges.length) : 0 ≤ C k * path.cornerIncidence i k := by
    apply mul_nonneg
    · simpa only [C, B, ← centerMultiplicity_corner] using nonnegative (.inl k)
    · rcases path.cornerIncidence_zero_or_one i k with h | h
      · exact h.symm ▸ le_rfl
      · exact h.symm ▸ zero_le_one
  have labels : 0 ≤ ∑ k with p.labels[k] = path.cornerPosition i, B H (p.exceptional k) :=
    Finset.sum_nonneg fun k _ => by
      simpa only [centerMultiplicity_label, B] using nonnegative (.inr k)
  have bound := Finset.single_le_sum (fun k _ => corners k) (Finset.mem_univ j)
  have one := (path.cornerIncidence_zero_or_one i j).resolve_left incident
  rw [one, mul_one] at bound
  have all := corner_proximity_of_nonneg p path H boundary i
  change (∑ k, C k * path.cornerIncidence i k) +
      (∑ k with p.labels[k] = path.cornerPosition i, B H (p.exceptional k)) ≤ C i at all
  simp only [centerMultiplicity_corner]
  change C j ≤ C i
  omega

/-- An earlier corner has at least the multiplicity of each later corner incident to it. -/
theorem cornerMultiplicity_le_of_incidence (s : SynchronizedInput)
    (target : Fan.StarPath planeFan s.targetSide.target.shape.fan)
    {base : Fan} (path : Fan.StarPath base s.sourceSide.target.shape.fan) {i j : Fin path.edges.length}
    (incident : path.cornerIncidence i j ≠ 0) :
    centerMultiplicity s.sourceSide.target.shape path (s.goalClass target) (.inl j) ≤
      centerMultiplicity s.sourceSide.target.shape path (s.goalClass target) (.inl i) := by
  apply Descent.cornerMultiplicity_le_of_incidence _ path _
    (s.centerMultiplicity_nonnegative target path) _ incident
  intro u
  rcases s.goalClass_boundary target u with h | h
  · rw [h]
  · rw [h]
    decide

/-- Maximize multiplicity on one base ray. Ties give priority to the earliest corner
and then to the original order of the interior labels. -/
def findMaxCenterOnRay (s : SynchronizedInput)
    (target : Fan.StarPath planeFan s.targetSide.target.shape.fan)
    {base : Fan} (path : Fan.StarPath base s.sourceSide.target.shape.fan)
    (u : Fin base.rays.size) :
    Option { c // IsProperCenter s.sourceSide.target.shape path c ∧
      OnBaseRay s.sourceSide.target.shape path u c ∧ ∀ d, OnBaseRay s.sourceSide.target.shape path u d →
        centerMultiplicity s.sourceSide.target.shape path (s.goalClass target) d ≤
          centerMultiplicity s.sourceSide.target.shape path (s.goalClass target) c } :=
  let p := s.sourceSide.target.shape
  let M := centerMultiplicity p path (s.goalClass target)
  let centers := (orderedCenters path.edges.length p.labels.size).filter fun c => decide (OnBaseRay p path u c)
  let score := centerPriority M
  match h : centers.argmax score with
  | none => none
  | some c => by
    have winner : c ∈ centers.argmax score := Option.mem_def.mpr h
    have incidence : OnBaseRay p path u c :=
      of_decide_eq_true (List.mem_filter.mp (List.argmax_mem winner)).2
    have score_le (d) (hd : OnBaseRay p path u d) : score d ≤ score c :=
      List.le_of_mem_argmax (List.mem_filter.mpr ⟨mem_orderedCenters d, decide_eq_true hd⟩) winner
    have maximum (d) (hd : OnBaseRay p path u d) : M d ≤ M c := by
      rcases Prod.Lex.toLex_le_toLex.mp (score_le d hd) with less | ⟨eq, _⟩
      · exact less.le
      · exact eq.le
    refine some ⟨c, ?_, incidence, maximum⟩
    cases c with
    | inr i => exact incidence.label_proper
    | inl j =>
      intro i
      by_contra hj
      have earlier : i < j := lt_of_not_ge fun ge => hj (path.cornerIncidence_eq_zero i j ge)
      have before : OnBaseRay p path u (.inl i) := path.rayIncidence_ne_zero_of_corner u i j incidence hj
      have le : M (.inl j) ≤ M (.inl i) := s.cornerMultiplicity_le_of_incidence target path hj
      have better : score (.inl j) < score (.inl i) := by
        apply Prod.Lex.toLex_lt_toLex.mpr
        rcases le.lt_or_eq with low | tie
        · exact Or.inl low
        · refine Or.inr ⟨tie, ?_⟩
          rw [OrderDual.toDual_lt_toDual, finSumFinEquiv_apply_left, finSumFinEquiv_apply_left]
          exact earlier
      exact (not_lt_of_ge (score_le (.inl i) before)) better

/-- An empty maximum search certifies absence of all incident centers. -/
theorem findMaxCenterOnRay_none_iff (s : SynchronizedInput)
    (target : Fan.StarPath planeFan s.targetSide.target.shape.fan)
    {base : Fan} (path : Fan.StarPath base s.sourceSide.target.shape.fan)
    (u : Fin base.rays.size) :
    s.findMaxCenterOnRay target path u = none ↔
      ∀ c, ¬ OnBaseRay s.sourceSide.target.shape path u c := by
  unfold findMaxCenterOnRay
  dsimp only
  split
  · rename_i empty
    simp only [true_iff]
    intro c hc
    have hmem : c ∈ (orderedCenters path.edges.length s.sourceSide.target.shape.labels.size).filter
        (fun j => decide (OnBaseRay s.sourceSide.target.shape path u j)) :=
      List.mem_filter.mpr ⟨mem_orderedCenters c, decide_eq_true hc⟩
    rw [List.argmax_eq_none.mp empty] at hmem
    exact List.not_mem_nil hmem
  · rename_i c found
    simp only [reduceCtorEq, false_iff]
    exact fun h => h c (of_decide_eq_true (List.mem_filter.mp (List.argmax_mem (Option.mem_def.mpr found))).2)

/-- A high multiplicity reaches a proper center by following the corner incidences backwards. -/
theorem _root_.ClusterFactorization.Descent.high_properLabel_or_corner (p : PresentationShape)
    {f : Fan} (path : Fan.StarPath f p.fan) (H : p.LatticeCoordinates)
    (nonnegative : ∀ c, 0 ≤ centerMultiplicity p path H c)
    (boundary : ∀ u, 0 ≤ (p.fan.gram p.labels.size).toBilin' H (p.boundaryClass u))
    (weight threshold : ℤ) (hw : 0 ≤ weight)
    (c : Fin path.edges.length ⊕ Fin p.labels.size)
    (high : threshold < weight * centerMultiplicity p path H c) :
    ((∃ i, c = .inr i) ∧ IsProperCenter p path c) ∨ ∃ j : Fin path.edges.length,
      IsProperCenter p path (.inl j) ∧ threshold < weight * centerMultiplicity p path H (.inl j) := by
  let M := centerMultiplicity p path H
  let C (i : Fin path.edges.length) := M (.inl i)
  let L (i : Fin p.labels.size) := M (.inr i)
  have hC (i : Fin path.edges.length) : 0 ≤ C i :=
    nonnegative (.inl i)
  have hL (i : Fin p.labels.size) : 0 ≤ L i :=
    nonnegative (.inr i)
  have hInc (i j : Fin path.edges.length) : 0 ≤ path.cornerIncidence i j := by
    rcases path.cornerIncidence_zero_or_one i j with h | h
    · exact h.symm ▸ le_rfl
    · exact h.symm ▸ zero_le_one
  let cornerSum (i : Fin path.edges.length) := ∑ j, C j * path.cornerIncidence i j
  let labelSum (i : Fin path.edges.length) := ∑ k with p.labels[k] = path.cornerPosition i, L k
  have hcorner (i : Fin path.edges.length) : 0 ≤ cornerSum i :=
    Finset.sum_nonneg fun j _ => mul_nonneg (hC j) (hInc i j)
  have hp (i : Fin path.edges.length) : cornerSum i + labelSum i ≤ C i := by
    simpa only [cornerSum, labelSum, C, L, M, centerMultiplicity_corner, centerMultiplicity_label]
      using corner_proximity_of_nonneg p path H boundary i
  have climb (j : Fin path.edges.length) (hj : threshold < weight * C j) :
      ∃ i : Fin path.edges.length, IsProperCenter p path (.inl i) ∧
        threshold < weight * M (.inl i) := by
    revert hj
    induction j using (measure (Fin.val : Fin path.edges.length → ℕ)).wf.induction with
    | h i ih =>
      intro hj
      by_cases hi : IsProperCenter p path (.inl i)
      · exact ⟨i, hi, hj⟩
      · change ¬ ∀ k, path.cornerIncidence k i = 0 at hi
        push Not at hi
        obtain ⟨k, hk⟩ := hi
        have before : k < i := lt_of_not_ge fun h => hk (path.cornerIncidence_eq_zero k i h)
        have hc : C i ≤ C k := Descent.cornerMultiplicity_le_of_incidence p path H nonnegative boundary hk
        exact ih k before (hj.trans_le (mul_le_mul_of_nonneg_left hc hw))
  cases c with
  | inl j => exact Or.inr (climb j high)
  | inr k =>
    by_cases hk : IsProperCenter p path (.inr k)
    · exact Or.inl ⟨⟨k, rfl⟩, hk⟩
    · change ¬ ∀ i, p.labels[k] ≠ path.cornerPosition i at hk
      push Not at hk
      obtain ⟨i, hi⟩ := hk
      have single : L k ≤ labelSum i :=
        Finset.single_le_sum (fun j _ => hL j) (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hi⟩)
      have hl : L k ≤ C i := by
        have := hp i
        have := hcorner i
        omega
      exact Or.inr (climb i (high.trans_le (mul_le_mul_of_nonneg_left hl hw)))

/-- A high center is a proper label or yields a high proper corner by following
earlier corner rays. -/
theorem high_properLabel_or_corner (s : SynchronizedInput)
    (targetPlane : Fan.StarPath planeFan s.targetSide.target.shape.fan)
    {f : Fan} (path : Fan.StarPath f s.sourceSide.target.shape.fan)
    (weight threshold : ℤ) (hw : 0 ≤ weight)
    (c : Fin path.edges.length ⊕ Fin s.sourceSide.target.shape.labels.size)
    (high : threshold < weight *
      centerMultiplicity s.sourceSide.target.shape path (s.goalClass targetPlane) c) :
    ((∃ i, c = .inr i) ∧ IsProperCenter s.sourceSide.target.shape path c) ∨
      ∃ j : Fin path.edges.length, IsProperCenter s.sourceSide.target.shape path (.inl j) ∧
        threshold < weight * centerMultiplicity s.sourceSide.target.shape path (s.goalClass targetPlane) (.inl j) := by
  apply Descent.high_properLabel_or_corner _ path _ (s.centerMultiplicity_nonnegative targetPlane path)
    _ weight threshold hw c high
  intro u
  rcases s.goalClass_boundary targetPlane u with h | h
  · rw [h]
  · rw [h]
    decide

/-- A high multiplicity yields a proper center above the same threshold. -/
theorem exists_proper_high_center (s : SynchronizedInput)
    (targetPlane : Fan.StarPath planeFan s.targetSide.target.shape.fan)
    {f : Fan} (path : Fan.StarPath f s.sourceSide.target.shape.fan)
    (weight threshold : ℤ) (hw : 0 ≤ weight)
    (high : ∃ c, threshold < weight *
      centerMultiplicity s.sourceSide.target.shape path (s.goalClass targetPlane) c) :
    ∃ c, IsProperCenter s.sourceSide.target.shape path c ∧ threshold < weight *
      centerMultiplicity s.sourceSide.target.shape path (s.goalClass targetPlane) c := by
  obtain ⟨c, hc⟩ := high
  rcases s.high_properLabel_or_corner targetPlane path weight threshold hw c hc with
    ⟨_, proper⟩ | ⟨i, proper, large⟩
  · exact ⟨c, proper, hc⟩
  · exact ⟨.inl i, proper, large⟩

/-- Search the chosen finite center list in insertion order and then label order. -/
def _root_.ClusterFactorization.Descent.findProperHighCenterWhere (p : PresentationShape)
    {f : Fan} (path : Fan.StarPath f p.fan) (H : p.LatticeCoordinates) (weight threshold : ℤ)
    (allowed : (Fin path.edges.length ⊕ Fin p.labels.size) → Prop) [DecidablePred allowed] :
    Option { c // (IsProperCenter p path c ∧ threshold < weight * centerMultiplicity p path H c) ∧ allowed c } :=
  let centers := orderedCenters path.edges.length p.labels.size
  let eligible c := decide ((IsProperCenter p path c ∧ threshold < weight * centerMultiplicity p path H c) ∧ allowed c)
  match h : centers.find? eligible with
  | some c =>
    have hc : eligible c = true := List.find?_some h
    some ⟨c, of_decide_eq_true hc⟩
  | none => none

/-- The center search fails exactly when every eligible center is at or below the threshold. -/
theorem _root_.ClusterFactorization.Descent.findProperHighCenterWhere_none_iff (p : PresentationShape)
    {f : Fan} (path : Fan.StarPath f p.fan) (H : p.LatticeCoordinates) (weight threshold : ℤ)
    (allowed : (Fin path.edges.length ⊕ Fin p.labels.size) → Prop) [DecidablePred allowed] :
    Descent.findProperHighCenterWhere p path H weight threshold allowed = none ↔
      ∀ c, IsProperCenter p path c → allowed c → weight * centerMultiplicity p path H c ≤ threshold := by
  unfold Descent.findProperHighCenterWhere
  dsimp only
  split
  · rename_i c hc
    simp only [reduceCtorEq, false_iff]
    intro h
    have hb := List.find?_some hc
    have hs : (IsProperCenter p path c ∧ threshold <
        weight * centerMultiplicity p path H c) ∧ allowed c :=
      of_decide_eq_true hb
    exact (not_lt_of_ge (h c hs.1.1 hs.2)) hs.1.2
  · rename_i h
    simp only [true_iff]
    intro c hp ha
    by_contra! high
    exact List.find?_eq_none.mp h c (mem_orderedCenters c) (decide_eq_true ⟨⟨hp, high⟩, ha⟩)

/-- Search eligible proper high centers in corner order, then label order. -/
def findProperHighCenterWhere (s : SynchronizedInput)
    (targetPlane : Fan.StarPath planeFan s.targetSide.target.shape.fan)
    {f : Fan} (path : Fan.StarPath f s.sourceSide.target.shape.fan)
    (weight threshold : ℤ) (allowed : (Fin path.edges.length ⊕ Fin s.sourceSide.target.shape.labels.size) → Prop)
    [DecidablePred allowed] :
    Option { c // (IsProperCenter s.sourceSide.target.shape path c ∧ threshold < weight *
      centerMultiplicity s.sourceSide.target.shape path (s.goalClass targetPlane) c) ∧ allowed c } :=
  Descent.findProperHighCenterWhere _ path (s.goalClass targetPlane) weight threshold allowed

/-- An empty search certifies the threshold for every allowed proper center. -/
theorem findProperHighCenterWhere_none_iff (s : SynchronizedInput)
    (targetPlane : Fan.StarPath planeFan s.targetSide.target.shape.fan)
    {f : Fan} (path : Fan.StarPath f s.sourceSide.target.shape.fan)
    (weight threshold : ℤ) (allowed : (Fin path.edges.length ⊕ Fin s.sourceSide.target.shape.labels.size) → Prop)
    [DecidablePred allowed] :
    s.findProperHighCenterWhere targetPlane path weight threshold allowed = none ↔
      ∀ c, IsProperCenter s.sourceSide.target.shape path c → allowed c →
        weight * centerMultiplicity s.sourceSide.target.shape path (s.goalClass targetPlane) c ≤ threshold := by
  exact Descent.findProperHighCenterWhere_none_iff _ path (s.goalClass targetPlane) weight threshold allowed

/-- Search corners in insertion order and then interior labels in label order. -/
def findProperHighCenter (s : SynchronizedInput)
    (targetPlane : Fan.StarPath planeFan s.targetSide.target.shape.fan)
    {f : Fan} (path : Fan.StarPath f s.sourceSide.target.shape.fan)
    (weight threshold : ℤ) :
    Option { c // IsProperCenter s.sourceSide.target.shape path c ∧ threshold < weight *
      centerMultiplicity s.sourceSide.target.shape path (s.goalClass targetPlane) c } :=
  (s.findProperHighCenterWhere targetPlane path weight threshold (fun _ => True)).map (fun c => ⟨c.val, c.property.1⟩)

/-- If the threshold test is monotone, the search fails exactly when all center multiplicities
are below or at the threshold. -/
theorem findProperHighCenter_none_iff (s : SynchronizedInput)
    (targetPlane : Fan.StarPath planeFan s.targetSide.target.shape.fan)
    {f : Fan} (path : Fan.StarPath f s.sourceSide.target.shape.fan)
    (weight threshold : ℤ) (hw : 0 ≤ weight) :
    s.findProperHighCenter targetPlane path weight threshold = none ↔
      ∀ c, weight * centerMultiplicity s.sourceSide.target.shape path (s.goalClass targetPlane) c ≤ threshold := by
  unfold findProperHighCenter
  rw [Option.map_eq_none_iff, s.findProperHighCenterWhere_none_iff]
  constructor
  · intro bound c
    by_contra! high
    obtain ⟨j, hj⟩ := s.exists_proper_high_center targetPlane path weight threshold hw ⟨c, high⟩
    exact (not_lt_of_ge (bound j hj.1 trivial)) hj.2
  · intro bound c _ _
    exact bound c

/-- Compute a proper high center when existence is already known. -/
def firstProperHighCenter (s : SynchronizedInput)
    (targetPlane : Fan.StarPath planeFan s.targetSide.target.shape.fan)
    {f : Fan} (path : Fan.StarPath f s.sourceSide.target.shape.fan)
    (weight threshold : ℤ) (hw : 0 ≤ weight)
    (high : ∃ c, threshold < weight *
      centerMultiplicity s.sourceSide.target.shape path (s.goalClass targetPlane) c) :
    { c // IsProperCenter s.sourceSide.target.shape path c ∧ threshold < weight *
      centerMultiplicity s.sourceSide.target.shape path (s.goalClass targetPlane) c } :=
  match h : s.findProperHighCenter targetPlane path weight threshold with
  | some c => c
  | none => False.elim (by
    obtain ⟨c, hc⟩ := high
    exact (not_lt_of_ge ((s.findProperHighCenter_none_iff targetPlane path weight threshold hw).mp h c)) hc)

/-- The plane square and canonical degree force a high center in degree greater than one. -/
theorem _root_.ClusterFactorization.Descent.exists_high_plane_center (p : PresentationShape)
    (source : Fan.StarPath planeFan p.fan) (H : p.LatticeCoordinates)
    (nonnegative : ∀ c, 0 ≤ centerMultiplicity p source H c)
    (sq : (p.fan.gram p.labels.size).toBilin' H H = 1)
    (canon : (p.fan.gram p.labels.size).toBilin' p.canonicalClass H = -3)
    (hd : 1 < planeDegree p source H) :
    ∃ c, planeDegree p source H < 3 * centerMultiplicity p source H c := by
  let a := planePathCoefficients p source H
  let m := centerMultiplicity p source H
  have he : planePathClass p source a.1 a.2.1 a.2.2 = H := planePathClass_coefficients p source H
  have hd' : planeDegree p source H = a.1 := planeDegree_eq_coefficient p source H
  have hm : m = Sum.elim a.2.1 a.2.2 := planePathCoefficients_multiplicities p source H
  change (p.fan.gram p.labels.size).toBilin' H H = 1 at sq
  rw [← he, planePathClass_pairing, ← hm] at sq
  change (p.fan.gram p.labels.size).toBilin' p.canonicalClass H = -3 at canon
  rw [← he, canonicalClass_planePath p source, planePathClass_pairing] at canon
  have hs (i : Fin source.edges.length ⊕ Fin p.labels.size) :
      Sum.elim (fun _ => (-1 : ℤ)) (fun _ => -1) i = -1 := by
    cases i <;> rfl
  simp only [hs, neg_one_mul, Finset.sum_neg_distrib, ← hm] at canon
  change 1 < planeDegree p source H at hd
  rw [hd'] at hd
  change ∃ c, planeDegree p source H < 3 * m c
  rw [hd']
  exact exists_plane_high m a.1 hd nonnegative
    (by simpa only [pow_two] using (show (∑ i, m i * m i) = a.1 * a.1 - 1 by omega))
    (by omega)

/-- The plane identities supply a high multiplicity whenever the current degree
is greater than one. -/
theorem exists_high_plane_center (s : SynchronizedInput)
    (source : Fan.StarPath planeFan s.sourceSide.target.shape.fan)
    (target : Fan.StarPath planeFan s.targetSide.target.shape.fan)
    (hd : 1 < planeDegree s.sourceSide.target.shape source (s.goalClass target)) :
    ∃ c, planeDegree s.sourceSide.target.shape source (s.goalClass target) <
      3 * centerMultiplicity s.sourceSide.target.shape source (s.goalClass target) c := by
  exact Descent.exists_high_plane_center _ source _ (s.centerMultiplicity_nonnegative target source)
    (s.goalClass_square target) (s.goalClass_canonical target) hd

/-- Compute the first proper high center in the plane descent when the degree
is greater than one. -/
def firstPlaneCenter (s : SynchronizedInput)
    (source : Fan.StarPath planeFan s.sourceSide.target.shape.fan)
    (target : Fan.StarPath planeFan s.targetSide.target.shape.fan)
    (hd : 1 < planeDegree s.sourceSide.target.shape source (s.goalClass target)) :
    { c // IsProperCenter s.sourceSide.target.shape source c ∧
      planeDegree s.sourceSide.target.shape source (s.goalClass target) <
        3 * centerMultiplicity s.sourceSide.target.shape source (s.goalClass target) c } :=
  s.firstProperHighCenter target source 3
    (planeDegree s.sourceSide.target.shape source (s.goalClass target)) (by decide)
    (s.exists_high_plane_center source target hd)

end ClusterFactorization.Boundary.SynchronizedInput

namespace ClusterFactorization.Boundary.AlignedSynchronization

open Descent

/-- The multiplicities of both corner centers and marked labels are nonnegative. -/
theorem centerMultiplicity_nonnegative {input : StructuralInput} (sync : AlignedSynchronization input)
    (marking : input.HasIdentityMarking) (valid : input.Admissible)
    (target : Fan.StarPath planeFan sync.target.action.val.target.shape.fan)
    {f : Fan} (source : Fan.StarPath f sync.source.action.val.target.shape.fan)
    (c : Fin source.edges.length ⊕ Fin sync.source.action.val.target.shape.labels.size) :
    0 ≤ centerMultiplicity _ source (sync.goalClass marking target) c := by
  cases c with
  | inl i =>
    exact sync.goalClass_pairing_nonneg marking valid target _
      (corner_mem_positiveNumericalExceptionals _ source i)
  | inr i => exact sync.goalClass_pairing_nonneg marking valid target _ (label_mem_positiveNumericalExceptionals _ i)

/-- Select the first proper plane center whose multiplicity exceeds a third of the degree. -/
def firstPlaneCenter {input : StructuralInput} (sync : AlignedSynchronization input)
    (marking : input.HasIdentityMarking) (valid : input.Admissible)
    (source : Fan.StarPath planeFan sync.source.action.val.target.shape.fan)
    (target : Fan.StarPath planeFan sync.target.action.val.target.shape.fan)
    (large : 1 < planeDegree _ source (sync.goalClass marking target)) :
    let p := sync.source.action.val.target.shape
    let H := sync.goalClass marking target
    { c // IsProperCenter p source c ∧ planeDegree p source H < 3 * centerMultiplicity p source H c } := by
  let p := sync.source.action.val.target.shape
  let H := sync.goalClass marking target
  let degree := planeDegree p source H
  let nonnegative := sync.centerMultiplicity_nonnegative marking valid target source
  have boundary (u : Fin p.fan.rays.size) : 0 ≤ (p.fan.gram p.labels.size).toBilin' H (p.boundaryClass u) := by
    rcases sync.goalClass_boundary marking target u with h | h
    · rw [h]
    · rw [h]
      decide
  let L := sync.pullback marking
  let pairing := sync.pullback_pairing marking
  have high := Descent.exists_high_plane_center p source H nonnegative
    (planeLinePullback_square L pairing target) (planeLinePullback_canonical L pairing (sync.pullback_canonical marking) target)
    large
  have exists_proper : ∃ c, IsProperCenter p source c ∧ degree < 3 * centerMultiplicity p source H c := by
    obtain ⟨c, hc⟩ := high
    rcases Descent.high_properLabel_or_corner p source H nonnegative boundary 3 degree (by decide) c hc with
      ⟨_, proper⟩ | ⟨i, proper, high⟩
    · exact ⟨c, proper, hc⟩
    · exact ⟨.inl i, proper, high⟩
  match checked : Descent.findProperHighCenterWhere p source H 3 degree (fun _ => True) with
  | some c => exact ⟨c.val, c.property.1⟩
  | none => exact False.elim (by
    obtain ⟨c, proper, high⟩ := exists_proper
    have bound := (Descent.findProperHighCenterWhere_none_iff p source H 3 degree (fun _ => True)).mp checked
    exact (not_lt_of_ge (bound c proper trivial)) high)

end ClusterFactorization.Boundary.AlignedSynchronization
