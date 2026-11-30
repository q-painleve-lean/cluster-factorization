/-
Copyright (c) 2026 The ClusterFactorization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ClusterFactorization contributors
-/

module

public import ClusterFactorization.Algebra.Cluster.Factorization.Descent.Plane.State
public import ClusterFactorization.Algebra.Cluster.Factorization.Descent.Plane.Preparation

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

/-- Recover the center permutation from a canonical-class isometry fixing the plane line. -/
def planeCenterEquiv {p q : PresentationShape}
    (source : Fan.StarPath planeFan p.fan) (target : Fan.StarPath planeFan q.fan)
    (L : q.LatticeCoordinates ≃ₗ[ℤ] p.LatticeCoordinates)
    (pairing : ∀ x y, (p.fan.gram p.labels.size).toBilin' (L x) (L y) =
      (q.fan.gram q.labels.size).toBilin' x y)
    (line : L (planePathClass q target 1 (fun _ => 0) (fun _ => 0)) =
      planePathClass p source 1 (fun _ => 0) (fun _ => 0))
    (canonical : L q.canonicalClass = p.canonicalClass) :
    { e : (Fin target.edges.length ⊕ Fin q.labels.size) ≃ (Fin source.edges.length ⊕ Fin p.labels.size) //
      ∀ i, L (planeCenterClass q target i) = planeCenterClass p source (e i) } := by
  let C := planeCenterClass p source
  let D := planeCenterClass q target
  let forward i := findPlaneCenter p source (L (D i)) (maps_planeCenterClass source target L pairing line canonical i)
  have reverse_pairing (x y : p.LatticeCoordinates) :
      (q.fan.gram q.labels.size).toBilin' (L.symm x) (L.symm y) =
        (p.fan.gram p.labels.size).toBilin' x y := by
    simpa only [LinearEquiv.apply_symm_apply] using (pairing (L.symm x) (L.symm y)).symm
  let backward j := findPlaneCenter q target (L.symm (C j))
    (maps_planeCenterClass target source L.symm reverse_pairing
      (L.symm_apply_eq.mpr line.symm) (L.symm_apply_eq.mpr canonical.symm) j)
  refine ⟨⟨fun i => (forward i).val, fun j => (backward j).val, ?_, ?_⟩, fun i => (forward i).property⟩
  · intro i
    apply planeCenterClass_injective q target
    calc
      _ = L.symm (C (forward i).val) := (backward (forward i).val).property.symm
      _ = L.symm (L (D i)) := congrArg L.symm (forward i).property.symm
      _ = D i := L.symm_apply_apply _
  · intro j
    apply planeCenterClass_injective p source
    calc
      _ = L (D (backward j).val) := (forward (backward j).val).property.symm
      _ = L (L.symm (C j)) := congrArg L (backward j).property.symm
      _ = C j := L.apply_symm_apply _

/-- The synchronized general lattices recover the center permutation at degree one. -/
def _root_.ClusterFactorization.Boundary.AlignedSynchronization.centerEquiv {input : StructuralInput}
    (sync : Boundary.AlignedSynchronization input) (marked : input.HasIdentityMarking)
    (source : Fan.StarPath planeFan sync.source.action.val.target.shape.fan)
    (target : Fan.StarPath planeFan sync.target.action.val.target.shape.fan)
    (one : planeDegree _ source (sync.goalClass marked target) = 1) :
    { e : (Fin target.edges.length ⊕ Fin sync.target.action.val.target.shape.labels.size) ≃
        (Fin source.edges.length ⊕ Fin sync.source.action.val.target.shape.labels.size) //
      ∀ i, sync.pullback marked (planeCenterClass _ target i) = planeCenterClass _ source (e i) } :=
  let L := sync.pullback marked
  let pairing := sync.pullback_pairing marked
  planeCenterEquiv source target L pairing
    (eq_planeLine_of_degree_one _ source _ one (planeLinePullback_square L pairing target))
    (sync.pullback_canonical marked)

/-- Compute the exact bijection of all plane centers in a degree-one synchronized state. -/
def PlaneState.centerEquiv (s : PlaneState) (one : s.degree = 1) :
    (Fin s.target.edges.length ⊕ Fin s.synchronized.targetSide.target.shape.labels.size) ≃
      (Fin s.source.edges.length ⊕ Fin s.synchronized.sourceSide.target.shape.labels.size) :=
  let w := s.synchronized
  (planeCenterEquiv s.source s.target w.pullback w.preservesPairing
    (w.goalClass_eq_line_of_degree_one s.source s.target one) w.preserves_canonical).val

/-- The computed center correspondence realizes the given residual isometry. -/
theorem PlaneState.centerEquiv_apply (s : PlaneState) (one : s.degree = 1)
    (i : Fin s.target.edges.length ⊕ Fin s.synchronized.targetSide.target.shape.labels.size) :
    let w := s.synchronized
    w.pullback (planeCenterClass w.targetSide.target.shape s.target i) =
      planeCenterClass w.sourceSide.target.shape s.source (s.centerEquiv one i) :=
  let w := s.synchronized
  (planeCenterEquiv s.source s.target w.pullback w.preservesPairing
    (w.goalClass_eq_line_of_degree_one s.source s.target one) w.preserves_canonical).property i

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

/-- A degree-one correspondence with the directed marked rays identifies the interior labels. -/
private theorem planeCenterEquiv_label_iff {p q : PresentationShape}
    (source : Fan.StarPath planeFan p.fan) (target : Fan.StarPath planeFan q.fan)
    (L : q.LatticeCoordinates ≃ₗ[ℤ] p.LatticeCoordinates)
    (rays : Fin q.fan.rays.size ≃ Fin p.fan.rays.size)
    (pairing : ∀ x y, (p.fan.gram p.labels.size).toBilin' (L x) (L y) =
      (q.fan.gram q.labels.size).toBilin' x y)
    (boundary : ∀ u, L (q.boundaryClass u) = p.boundaryClass (rays u))
    (centers : (Fin target.edges.length ⊕ Fin q.labels.size) ≃ (Fin source.edges.length ⊕ Fin p.labels.size))
    (center : ∀ i, L (planeCenterClass q target i) = planeCenterClass p source (centers i))
    (i : Fin target.edges.length ⊕ Fin q.labels.size) :
    (∃ j, centers i = Sum.inr j) ↔ ∃ j, i = Sum.inr j := by
  rw [← planeCenterClass_boundary_nonnegative_iff p source, ← planeCenterClass_boundary_nonnegative_iff q target]
  constructor
  · intro nonnegative u
    have h := nonnegative (rays u)
    rw [← boundary, ← center, pairing] at h
    exact h
  · intro nonnegative u
    have h := nonnegative (rays.symm u)
    rw [← pairing, center, boundary, rays.apply_symm_apply] at h
    exact h

/-- The computed correspondence preserves the distinction between label and corner centers. -/
theorem PlaneState.centerEquiv_label_iff (s : PlaneState) (one : s.degree = 1)
    (i : Fin s.target.edges.length ⊕ Fin s.synchronized.targetSide.target.shape.labels.size) :
    (∃ j, s.centerEquiv one i = Sum.inr j) ↔ ∃ j, i = Sum.inr j := by
  exact planeCenterEquiv_label_iff s.source s.target s.synchronized.pullback s.synchronized.rayEquiv
    s.synchronized.preservesPairing s.synchronized.pullback_boundaryClass (s.centerEquiv one) (s.centerEquiv_apply one) i

private def restrictLabels {a b m n : ℕ} (e : (Fin a ⊕ Fin m) ≃ (Fin b ⊕ Fin n))
    (right : ∀ i, (∃ j, e i = Sum.inr j) ↔ ∃ j, i = Sum.inr j) : Fin m ≃ Fin n :=
  Equiv.sumIsRight.symm.trans <| (e.subtypeEquiv (fun i =>
    (Sum.isRight_iff (x := i)).trans ((right i).symm.trans (Sum.isRight_iff).symm))).trans Equiv.sumIsRight

private theorem restrictLabels_apply {a b m n : ℕ} (e : (Fin a ⊕ Fin m) ≃ (Fin b ⊕ Fin n))
    (right : ∀ i, (∃ j, e i = Sum.inr j) ↔ ∃ j, i = Sum.inr j) (i : Fin m) :
    Sum.inr (restrictLabels e right i) = e (.inr i) := by
  let x : {j // (j : Fin b ⊕ Fin n).isRight} :=
    e.subtypeEquiv (fun j => (Sum.isRight_iff (x := j)).trans
      ((right j).symm.trans (Sum.isRight_iff).symm)) (Equiv.sumIsRight.symm i)
  exact congrArg Subtype.val (Equiv.sumIsRight.symm_apply_apply x)

/-- The decorated frame that realizes a terminal auxiliary action. -/
structure TerminalFrame (p q : PresentationShape)
    (L : q.LatticeCoordinates ≃ₗ[ℤ] p.LatticeCoordinates)
    (rays : Fin q.fan.rays.size ≃ Fin p.fan.rays.size) where
  frame : Fan.FrameChange q.fan p.fan
  frame_rays : frame.rays = rays
  labels : Fin q.labels.size ≃ Fin p.labels.size
  support : ∀ i, p.labels[labels i] = frame.rays q.labels[i]
  boundary : ∀ u, L (q.boundaryClass u) = p.boundaryClass (frame.rays u)
  action : L.toLinearMap = Fan.reindexCoordinates (frame.rays.sumCongr labels)

private def TerminalFrame.ofCenters {p q : PresentationShape}
    (source : Fan.StarPath planeFan p.fan) (target : Fan.StarPath planeFan q.fan)
    (L : q.LatticeCoordinates ≃ₗ[ℤ] p.LatticeCoordinates)
    (rays : Fin q.fan.rays.size ≃ Fin p.fan.rays.size)
    (succ : ∀ u, rays (finRotate _ u) = finRotate _ (rays u))
    (pairing : ∀ x y, (p.fan.gram p.labels.size).toBilin' (L x) (L y) =
      (q.fan.gram q.labels.size).toBilin' x y)
    (boundary : ∀ u, L (q.boundaryClass u) = p.boundaryClass (rays u))
    (centers : { e : (Fin target.edges.length ⊕ Fin q.labels.size) ≃ (Fin source.edges.length ⊕ Fin p.labels.size) //
      ∀ i, L (planeCenterClass q target i) = planeCenterClass p source (e i) }) : TerminalFrame p q L rays := by
  let right := planeCenterEquiv_label_iff source target L rays pairing boundary centers.val centers.property
  let labels := restrictLabels centers.val right
  have exceptional (i : Fin q.labels.size) : L (q.exceptional i) = p.exceptional (labels i) := by
    have h := centers.property (.inr i)
    rw [← restrictLabels_apply centers.val right i] at h
    exact h
  have support (i : Fin q.labels.size) : p.labels[labels i] = rays q.labels[i] := by
    have h := pairing (q.boundaryClass q.labels[i]) (q.exceptional i)
    rw [boundary, exceptional, p.boundaryClass_pairing_exceptional,
      q.boundaryClass_pairing_exceptional, ite_eq_left rfl] at h
    by_contra unequal
    rw [ite_eq_right unequal] at h
    omega
  have toric (u : Fin q.fan.rays.size) :
      L (q.fan.toricBoundary q.labels.size u) = p.fan.toricBoundary p.labels.size (rays u) := by
    rw [q.toricBoundary_eq_boundary_add_exceptional, p.toricBoundary_eq_boundary_add_exceptional,
      map_add, boundary, map_sum]
    congr 1
    apply Finset.sum_equiv labels
    · intro i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [support i, rays.injective.eq_iff]
    · intro i _
      exact exceptional i
  let frame := Fan.FrameChange.ofWallCoefficients rays succ (fun u => by
    have h := pairing (q.fan.toricBoundary q.labels.size u) (q.fan.toricBoundary q.labels.size u)
    rw [toric, p.fan.toricBoundary_square, q.fan.toricBoundary_square] at h
    exact neg_injective h)
  have frame_rays : frame.rays = rays := Fan.FrameChange.ofWallCoefficients_rays _ _ _
  refine ⟨frame, frame_rays, labels, fun i => ?_, fun u => ?_, ?_⟩
  · rw [frame_rays]
    exact support i
  · rw [frame_rays]
    exact boundary u
  · rw [frame_rays]
    apply (Pi.basisFun ℤ (q.fan.RemainingRay ⊕ Fin q.labels.size)).ext
    intro i
    rw [Pi.basisFun_apply, Fan.reindexCoordinates_single]
    cases i with
    | inl j =>
      change L (Pi.single (.inl j) 1) = p.fan.reduce p.labels.size (Pi.single (.inl (rays j.val)) 1)
      rw [← q.fan.toricBoundary_remaining, ← p.fan.toricBoundary_eq_reduce]
      exact toric j.val
    | inr j =>
      change L (Pi.single (.inr j) 1) = p.fan.reduce p.labels.size (Pi.single (.inr (labels j)) 1)
      rw [Fan.reduce_exceptional_unit]
      exact exceptional j

/-- Recover the decorated frame directly from the synchronized arbitrary-rank plane state. -/
def PlanePreparation.recoverFrame {input : StructuralInput} (s : PlanePreparation input)
    (marked : input.HasIdentityMarking)
    (one : planeDegree _ s.source (s.synchronized.goalClass marked s.target) = 1) :
    TerminalFrame s.synchronized.source.action.val.target.shape s.synchronized.target.action.val.target.shape
      (s.synchronized.pullback marked) s.synchronized.rayEquiv :=
  let w := s.synchronized
  TerminalFrame.ofCenters s.source s.target (w.pullback marked) w.rayEquiv w.rayEquiv_succ
    (w.pullback_pairing marked) (w.pullback_boundaryClass marked) (w.centerEquiv marked s.source s.target one)

/-- Recover the decorated frame of the degree-one plane. -/
def PlaneState.recoverFrame (s : PlaneState) (one : s.degree = 1) :
    TerminalFrame s.synchronized.sourceSide.target.shape s.synchronized.targetSide.target.shape
      s.synchronized.pullback s.synchronized.rayEquiv :=
  let w := s.synchronized
  TerminalFrame.ofCenters s.source s.target w.pullback w.rayEquiv w.rayEquiv_succ w.preservesPairing
    w.pullback_boundaryClass ⟨s.centerEquiv one, s.centerEquiv_apply one⟩

end ClusterFactorization.Descent
