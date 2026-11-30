/-
Copyright (c) 2026 The ClusterFactorization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ClusterFactorization contributors
-/

module

public import ClusterFactorization.Algebra.Cluster.Factorization.Descent.Plane.State

/-! # Integral rigidity at plane degree one -/

public section

namespace ClusterFactorization.Descent

/-- The total-transform exceptional class of a plane center. -/
@[expose] def planeCenterClass (p : PresentationShape) (path : Fan.StarPath planeFan p.fan) :
    (Fin path.edges.length ⊕ Fin p.labels.size) → p.LatticeCoordinates :=
  Sum.elim (path.cornerExceptional p.labels.size) p.exceptional

private theorem planeCenterClass_coordinates (p : PresentationShape) (path : Fan.StarPath planeFan p.fan)
    (c : Fin path.edges.length ⊕ Fin p.labels.size) :
    planeCenterClass p path c = planePathClass p path 0
      (fun j => if Sum.inl j = c then -1 else 0) (fun j => if Sum.inr j = c then -1 else 0) := by
  cases c with
  | inl i => simpa only [planeCenterClass, Sum.elim_inl, Sum.inl.injEq, reduceCtorEq, ite_false]
      using (planePathClass_corner p path i).symm
  | inr i => simpa only [planeCenterClass, Sum.elim_inr, Sum.inr.injEq, reduceCtorEq, ite_false]
      using (planePathClass_exceptional p path i).symm

private theorem planeCenterClass_pairing (p : PresentationShape) (path : Fan.StarPath planeFan p.fan)
    (i j : Fin path.edges.length ⊕ Fin p.labels.size) :
    (p.fan.gram p.labels.size).toBilin' (planeCenterClass p path i) (planeCenterClass p path j) =
      if i = j then -1 else 0 := by
  classical
  have coord (c k : Fin path.edges.length ⊕ Fin p.labels.size) :
      Sum.elim (fun x => if Sum.inl x = c then (-1 : ℤ) else 0)
        (fun x => if Sum.inr x = c then -1 else 0) k = if k = c then -1 else 0 := by
    cases k <;> rfl
  rw [planeCenterClass_coordinates, planeCenterClass_coordinates, planePathClass_pairing]
  simp only [coord, ite_mul, neg_one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true, zero_sub]
  split <;> simp_all

private theorem planeCenterClass_canonical (p : PresentationShape) (path : Fan.StarPath planeFan p.fan)
    (i : Fin path.edges.length ⊕ Fin p.labels.size) :
    (p.fan.gram p.labels.size).toBilin' p.canonicalClass (planeCenterClass p path i) = -1 := by
  classical
  have factors (k : Fin path.edges.length ⊕ Fin p.labels.size) :
      Sum.elim (fun _ => (-1 : ℤ)) (fun _ => -1) k *
        Sum.elim (fun x => if Sum.inl x = i then (-1 : ℤ) else 0)
          (fun x => if Sum.inr x = i then -1 else 0) k = if k = i then 1 else 0 := by
    cases k <;> simp [apply_ite (fun x : ℤ => -1 * x)]
  rw [canonicalClass_planePath, planeCenterClass_coordinates, planePathClass_pairing]
  simp only [mul_zero, factors, Finset.sum_ite_eq', Finset.mem_univ, ite_true, zero_sub]

/-- An integral isometry carrying the plane line and canonical class carries each center to another center. -/
private theorem maps_planeCenterClass {p q : PresentationShape}
    (source : Fan.StarPath planeFan p.fan) (target : Fan.StarPath planeFan q.fan)
    (A : q.LatticeCoordinates ≃ₗ[ℤ] p.LatticeCoordinates)
    (pairing : ∀ x y, (p.fan.gram p.labels.size).toBilin' (A x) (A y) =
      (q.fan.gram q.labels.size).toBilin' x y)
    (line : A (planePathClass q target 1 (fun _ => 0) (fun _ => 0)) =
      planePathClass p source 1 (fun _ => 0) (fun _ => 0))
    (canonical : A q.canonicalClass = p.canonicalClass)
    (c : Fin target.edges.length ⊕ Fin q.labels.size) :
    ∃ j, A (planeCenterClass q target c) = planeCenterClass p source j := by
  apply exists_planeCenterClass_of_degree_zero p source
  · rw [planeDegree_apply, ← line, pairing]
    rw [← planeDegree_apply q target, planeCenterClass_coordinates, planeDegree_class]
  · rw [pairing, planeCenterClass_pairing, ite_eq_left rfl]
  · rw [← canonical, pairing, planeCenterClass_canonical]

/-- At degree one the synchronized map sends each target center to a source center. -/
theorem PlaneState.center_image (s : PlaneState) (one : s.degree = 1)
    (i : Fin s.target.edges.length ⊕ Fin s.synchronized.targetSide.target.shape.labels.size) :
    let w := s.synchronized
    ∃ j, w.pullback (planeCenterClass w.targetSide.target.shape s.target i) =
      planeCenterClass w.sourceSide.target.shape s.source j := by
  let w := s.synchronized
  have line := w.goalClass_eq_line_of_degree_one s.source s.target one
  exact maps_planeCenterClass s.source s.target w.pullback w.preservesPairing line w.preserves_canonical i

private theorem planeCenterClass_injective (p : PresentationShape) (path : Fan.StarPath planeFan p.fan) :
    Function.Injective (planeCenterClass p path) := by
  intro i j eq
  by_contra different
  have h := congrArg ((p.fan.gram p.labels.size).toBilin' (planeCenterClass p path i)) eq
  rw [planeCenterClass_pairing, planeCenterClass_pairing, ite_eq_left rfl, ite_eq_right different] at h
  omega

private def findPlaneCenter (p : PresentationShape) (path : Fan.StarPath planeFan p.fan)
    (x : p.LatticeCoordinates) (known : ∃ i, x = planeCenterClass p path i) :
    { i // x = planeCenterClass p path i } := by
  let test (i : Fin path.edges.length ⊕ Fin p.labels.size) := decide (x = planeCenterClass p path i)
  cases found : (orderedCenters path.edges.length p.labels.size).find? test with
  | some i =>
    have hit : test i = true := List.find?_some found
    exact ⟨i, of_decide_eq_true hit⟩
  | none =>
    exfalso
    obtain ⟨i, hi⟩ := known
    exact (List.find?_eq_none.mp found i (mem_orderedCenters i)) (decide_eq_true hi)

/-- Compute the exact bijection of all plane centers in a degree-one synchronized state. -/
def PlaneState.centerEquiv (s : PlaneState) (one : s.degree = 1) :
    (Fin s.target.edges.length ⊕ Fin s.synchronized.targetSide.target.shape.labels.size) ≃
      (Fin s.source.edges.length ⊕ Fin s.synchronized.sourceSide.target.shape.labels.size) := by
  let w := s.synchronized
  let p := w.sourceSide.target.shape
  let q := w.targetSide.target.shape
  let C := planeCenterClass p s.source
  let D := planeCenterClass q s.target
  let forward i := findPlaneCenter p s.source (w.pullback (D i)) (s.center_image one i)
  have pairing (x y : p.LatticeCoordinates) :
      (q.fan.gram q.labels.size).toBilin' (w.pullback.symm x) (w.pullback.symm y) =
        (p.fan.gram p.labels.size).toBilin' x y := by
    simpa only [LinearEquiv.apply_symm_apply] using (w.preservesPairing (w.pullback.symm x) (w.pullback.symm y)).symm
  have line := w.goalClass_eq_line_of_degree_one s.source s.target one
  let backward j := findPlaneCenter q s.target (w.pullback.symm (C j))
    (maps_planeCenterClass s.target s.source w.pullback.symm pairing
      (w.pullback.symm_apply_eq.mpr line.symm) (w.pullback.symm_apply_eq.mpr w.preserves_canonical.symm) j)
  refine ⟨fun i => (forward i).val, fun j => (backward j).val, ?_, ?_⟩
  · intro i
    apply planeCenterClass_injective q s.target
    calc
      _ = w.pullback.symm (C (forward i).val) := (backward (forward i).val).property.symm
      _ = w.pullback.symm (w.pullback (D i)) := congrArg w.pullback.symm (forward i).property.symm
      _ = D i := w.pullback.symm_apply_apply _
  · intro j
    apply planeCenterClass_injective p s.source
    calc
      _ = w.pullback (D (backward j).val) := (forward (backward j).val).property.symm
      _ = w.pullback (w.pullback.symm (C j)) := congrArg w.pullback (backward j).property.symm
      _ = C j := w.pullback.apply_symm_apply _

/-- The computed center correspondence realizes the given residual isometry. -/
theorem PlaneState.centerEquiv_apply (s : PlaneState) (one : s.degree = 1)
    (i : Fin s.target.edges.length ⊕ Fin s.synchronized.targetSide.target.shape.labels.size) :
    let w := s.synchronized
    w.pullback (planeCenterClass w.targetSide.target.shape s.target i) =
      planeCenterClass w.sourceSide.target.shape s.source (s.centerEquiv one i) :=
  (findPlaneCenter s.synchronized.sourceSide.target.shape s.source _ (s.center_image one i)).property

/-- The interior-label classes are exactly the centers meeting the whole boundary nonnegatively. -/
theorem planeCenterClass_boundary_nonnegative_iff (p : PresentationShape) (path : Fan.StarPath planeFan p.fan)
    (i : Fin path.edges.length ⊕ Fin p.labels.size) :
    (∀ u, 0 ≤ (p.fan.gram p.labels.size).toBilin' (planeCenterClass p path i) (p.boundaryClass u)) ↔
      ∃ j, i = Sum.inr j := by
  cases i with
  | inl i =>
    simp only [reduceCtorEq, exists_false, iff_false]
    intro nonnegative
    let B := (p.fan.gram p.labels.size).toBilin' (planeCenterClass p path (.inl i))
    have corners (j : Fin path.edges.length) :
        B (path.cornerExceptional p.labels.size j) = if j = i then -1 else 0 := by
      change ((p.fan.gram p.labels.size).toBilin' (planeCenterClass p path (.inl i)))
        (planeCenterClass p path (.inl j)) = _
      simp only [planeCenterClass_pairing, Sum.inl.injEq, eq_comm]
    have labels (j : Fin p.labels.size) : B (p.exceptional j) = 0 := by
      change ((p.fan.gram p.labels.size).toBilin' (planeCenterClass p path (.inl i)))
        (planeCenterClass p path (.inr j)) = _
      rw [planeCenterClass_pairing, ite_eq_right (Sum.inl_ne_inr : (Sum.inl i : Fin path.edges.length ⊕ Fin p.labels.size) ≠ Sum.inr j)]
    have intersection := p.pairing_boundary_at_corner path (planeCenterClass p path (.inl i)) i
    change B (p.boundaryClass (path.cornerPosition i)) = B (path.cornerExceptional p.labels.size i) -
      (∑ j, B (path.cornerExceptional p.labels.size j) * path.cornerIncidence i j) -
        ∑ j with p.labels[j] = path.cornerPosition i, B (p.exceptional j) at intersection
    rw [corners, ite_eq_left rfl] at intersection
    simp only [corners, labels, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
      path.cornerIncidence_eq_zero i i le_rfl, mul_zero, Finset.sum_const_zero, sub_zero] at intersection
    exact (by decide : ¬ (0 : ℤ) ≤ -1) (intersection ▸ nonnegative (path.cornerPosition i))
  | inr i =>
    refine ⟨fun _ => ⟨i, rfl⟩, fun _ u => ?_⟩
    change 0 ≤ (p.fan.gram p.labels.size).toBilin' (p.exceptional i) (p.boundaryClass u)
    have symmetric := Matrix.isSymm_toBilin'_iff_isSymm.mpr (p.fan.gram_isSymm p.labels.size)
    rw [symmetric.eq, p.boundaryClass_pairing_exceptional]
    split <;> decide

/-- The computed correspondence preserves the distinction between label and corner centers. -/
theorem PlaneState.centerEquiv_label_iff (s : PlaneState) (one : s.degree = 1)
    (i : Fin s.target.edges.length ⊕ Fin s.synchronized.targetSide.target.shape.labels.size) :
    (∃ j, s.centerEquiv one i = Sum.inr j) ↔ ∃ j, i = Sum.inr j := by
  let w := s.synchronized
  let p := w.sourceSide.target.shape
  let q := w.targetSide.target.shape
  let e := w.rayEquiv
  rw [← planeCenterClass_boundary_nonnegative_iff p s.source, ← planeCenterClass_boundary_nonnegative_iff q s.target]
  have pulls := s.centerEquiv_apply one i
  change w.pullback (planeCenterClass q s.target i) = planeCenterClass p s.source (s.centerEquiv one i) at pulls
  constructor
  · intro nonnegative u
    have atRay := nonnegative (e u)
    rw [← w.pullback_boundaryClass, ← pulls, w.preservesPairing] at atRay
    exact atRay
  · intro nonnegative u
    have atRay := nonnegative (e.symm u)
    rw [← w.preservesPairing, pulls, w.pullback_boundaryClass, e.apply_symm_apply] at atRay
    exact atRay

/-- Restrict the center correspondence to the interior labels. -/
def PlaneState.labelEquiv (s : PlaneState) (one : s.degree = 1) :
    Fin s.synchronized.targetSide.target.shape.labels.size ≃ Fin s.synchronized.sourceSide.target.shape.labels.size :=
  Equiv.sumIsRight.symm.trans <| ((s.centerEquiv one).subtypeEquiv (fun i =>
    ((Sum.isRight_iff (x := i))).trans ((s.centerEquiv_label_iff one i).symm.trans
      (Sum.isRight_iff).symm))).trans Equiv.sumIsRight

/-- The residual pullback induces the computed label correspondence on the exceptional classes. -/
theorem PlaneState.pullback_exceptional (s : PlaneState) (one : s.degree = 1)
    (i : Fin s.synchronized.targetSide.target.shape.labels.size) :
    let w := s.synchronized
    w.pullback (w.targetSide.target.shape.exceptional i) = w.sourceSide.target.shape.exceptional (s.labelEquiv one i) := by
  let x : {j // (j : Fin s.source.edges.length ⊕ Fin s.synchronized.sourceSide.target.shape.labels.size).isRight} :=
    (s.centerEquiv one).subtypeEquiv (fun j => ((Sum.isRight_iff (x := j))).trans
      ((s.centerEquiv_label_iff one j).symm.trans (Sum.isRight_iff).symm)) (Equiv.sumIsRight.symm i)
  have index : Sum.inr (s.labelEquiv one i) = s.centerEquiv one (.inr i) :=
    congrArg Subtype.val (Equiv.sumIsRight.symm_apply_apply x)
  have result := s.centerEquiv_apply one (.inr i)
  rw [← index] at result
  exact result

/-- The correspondence of labels carries each support ray to its synchronized ray. -/
theorem PlaneState.labelEquiv_support (s : PlaneState) (one : s.degree = 1)
    (i : Fin s.synchronized.targetSide.target.shape.labels.size) :
    let w := s.synchronized
    w.sourceSide.target.shape.labels[s.labelEquiv one i] = w.rayEquiv w.targetSide.target.shape.labels[i] := by
  let w := s.synchronized
  let p := w.sourceSide.target.shape
  let q := w.targetSide.target.shape
  have h := w.preservesPairing (q.boundaryClass q.labels[i]) (q.exceptional i)
  rw [w.pullback_boundaryClass, s.pullback_exceptional one, p.boundaryClass_pairing_exceptional,
    q.boundaryClass_pairing_exceptional, ite_eq_left rfl] at h
  by_contra notEqual
  rw [ite_eq_right notEqual] at h
  omega

/-- The synchronized residual map recovers every toric boundary generator. -/
theorem PlaneState.pullback_toricBoundary (s : PlaneState) (one : s.degree = 1)
    (u : Fin s.synchronized.targetSide.target.shape.fan.rays.size) :
    let w := s.synchronized
    let p := w.sourceSide.target.shape
    let q := w.targetSide.target.shape
    w.pullback (q.fan.toricBoundary q.labels.size u) = p.fan.toricBoundary p.labels.size (w.rayEquiv u) := by
  let w := s.synchronized
  let p := w.sourceSide.target.shape
  let q := w.targetSide.target.shape
  dsimp only
  rw [q.toricBoundary_eq_boundary_add_exceptional, p.toricBoundary_eq_boundary_add_exceptional,
    map_add, w.pullback_boundaryClass, map_sum]
  congr 1
  apply Finset.sum_equiv (s.labelEquiv one)
  · intro i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [s.labelEquiv_support one i, w.rayEquiv.injective.eq_iff]
  · intro i _
    exact s.pullback_exceptional one i

/-- Recover the unique oriented frame along the marked rays at degree one. -/
def PlaneState.terminalFrame (s : PlaneState) (one : s.degree = 1) :
    Fan.FrameChange s.synchronized.targetSide.target.shape.fan s.synchronized.sourceSide.target.shape.fan := by
  let w := s.synchronized
  let p := w.sourceSide.target.shape
  let q := w.targetSide.target.shape
  refine Fan.FrameChange.ofWallCoefficients w.rayEquiv w.rayEquiv_succ fun u => ?_
  have squares := w.preservesPairing (q.fan.toricBoundary q.labels.size u) (q.fan.toricBoundary q.labels.size u)
  rw [s.pullback_toricBoundary one u, p.fan.toricBoundary_square, q.fan.toricBoundary_square] at squares
  exact neg_injective squares

@[simp] theorem PlaneState.terminalFrame_rays (s : PlaneState) (one : s.degree = 1) :
    (s.terminalFrame one).rays = s.synchronized.rayEquiv := by
  unfold terminalFrame
  rw [Fan.FrameChange.ofWallCoefficients_rays]

/-- The terminal frame and label permutation recover the prescribed auxiliary pullback. -/
theorem PlaneState.terminalFrame_pullback (s : PlaneState) (one : s.degree = 1) :
    let w := s.synchronized
    let p := w.sourceSide.target.shape
    let q := w.targetSide.target.shape
    (w.pullback : q.LatticeCoordinates →ₗ[ℤ] p.LatticeCoordinates) =
      Fan.reindexCoordinates ((s.terminalFrame one).rays.sumCongr (s.labelEquiv one)) := by
  let w := s.synchronized
  let p := w.sourceSide.target.shape
  let q := w.targetSide.target.shape
  change w.pullback.toLinearMap = Fan.reindexCoordinates ((s.terminalFrame one).rays.sumCongr (s.labelEquiv one))
  rw [s.terminalFrame_rays one]
  apply (Pi.basisFun ℤ (q.fan.RemainingRay ⊕ Fin q.labels.size)).ext
  intro i
  rw [Pi.basisFun_apply, Fan.reindexCoordinates_single]
  cases i with
  | inl j =>
    change w.pullback ((Pi.single (.inl j) 1) : q.LatticeCoordinates) =
      p.fan.reduce p.labels.size (Pi.single (.inl (w.rayEquiv j.val)) 1)
    rw [← q.fan.toricBoundary_remaining, ← p.fan.toricBoundary_eq_reduce]
    exact s.pullback_toricBoundary one j.val
  | inr j =>
    change w.pullback (Pi.single (.inr j) 1) = p.fan.reduce p.labels.size (Pi.single (.inr (s.labelEquiv one j)) 1)
    rw [Fan.reduce_exceptional_unit]
    exact s.pullback_exceptional one j

end ClusterFactorization.Descent
