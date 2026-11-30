/-
Copyright (c) 2026 The ClusterFactorization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ClusterFactorization contributors
-/

module

public import ClusterFactorization.Geometry.Toric.Algebraic.Lattice.Interpolation.Sign
public import ClusterFactorization.Algebra.Cluster.Factorization.Boundary.Mutation
public import ClusterFactorization.Geometry.Toric.Algebraic.Lattice.Hirzebruch.Basic

import ClusterFactorization.Geometry.Toric.Algebraic.Lattice.Canonical

/-! # The degrees and multiplicities of an admissible plane-line pullback -/

public section

namespace ClusterFactorization.Descent

variable {p q : PresentationShape}

open Fan

/-- The goal vector determined by the residual isometry and the target plane basis. -/
@[expose] def planeLinePullback (L : q.LatticeCoordinates ≃ₗ[ℤ] p.LatticeCoordinates)
    (target : Fan.StarPath planeFan q.fan) : p.LatticeCoordinates :=
  L (planePathClass q target 1 (fun _ => 0) (fun _ => 0))

theorem planeLinePullback_pairing (L : q.LatticeCoordinates ≃ₗ[ℤ] p.LatticeCoordinates)
    (pairing : ∀ x y, (p.fan.gram p.labels.size).toBilin' (L x) (L y) =
      (q.fan.gram q.labels.size).toBilin' x y)
    (target : Fan.StarPath planeFan q.fan) (x : p.LatticeCoordinates) :
    (p.fan.gram p.labels.size).toBilin' (planeLinePullback L target) x = planeDegree q target (L.symm x) := by
  rw [planeLinePullback, planeDegree_apply]
  conv_lhs => arg 2; rw [← L.apply_symm_apply x]
  exact pairing _ _

theorem planeLinePullback_square (L : q.LatticeCoordinates ≃ₗ[ℤ] p.LatticeCoordinates)
    (pairing : ∀ x y, (p.fan.gram p.labels.size).toBilin' (L x) (L y) =
      (q.fan.gram q.labels.size).toBilin' x y) (target : Fan.StarPath planeFan q.fan) :
    (p.fan.gram p.labels.size).toBilin'
      (planeLinePullback L target) (planeLinePullback L target) = 1 := by
  simp only [planeLinePullback, pairing, planePathClass_pairing, Fintype.sum_sum_type, Sum.elim_inl,
    Sum.elim_inr, zero_mul, one_mul, Finset.sum_const_zero, add_zero, sub_zero]

theorem planeLinePullback_canonical (L : q.LatticeCoordinates ≃ₗ[ℤ] p.LatticeCoordinates)
    (pairing : ∀ x y, (p.fan.gram p.labels.size).toBilin' (L x) (L y) =
      (q.fan.gram q.labels.size).toBilin' x y) (canonical : L q.canonicalClass = p.canonicalClass)
    (target : Fan.StarPath planeFan q.fan) :
    (p.fan.gram p.labels.size).toBilin' p.canonicalClass (planeLinePullback L target) = -3 := by
  rw [planeLinePullback, ← canonical, pairing, canonicalClass_planePath _ target, planePathClass_pairing]
  simp

/-- The total transform of the plane line lies in the numerical positive component. -/
theorem planeLine_mem_positiveCone (p : PresentationShape) (path : Fan.StarPath planeFan p.fan) :
    planePathClass p path 1 (fun _ => 0) (fun _ => 0) ∈
      Lattice.positiveCone (p.fan.gram p.labels.size).toBilin' p.numericalMonoid := by
  let A := planePathClass p path 1 (fun _ => 0) (fun _ => 0)
  have square : 0 < (p.fan.gram p.labels.size).toBilin' A A := by
    change 0 < (p.fan.gram p.labels.size).toBilin'
      (planePathClass p path 1 (fun _ => 0) (fun _ => 0))
      (planePathClass p path 1 (fun _ => 0) (fun _ => 0))
    rw [planePathClass_pairing]
    simp
  exact ⟨square, A, planeLine_mem_numericalMonoid p path, square, square⟩

/-- A class in the chosen positive component has strictly positive degree in any plane basis. -/
theorem planeDegree_pos_of_mem_positiveCone (p : PresentationShape) (path : Fan.StarPath planeFan p.fan)
    (x : p.LatticeCoordinates) (hx : x ∈ Lattice.positiveCone
      (p.fan.gram p.labels.size).toBilin' p.numericalMonoid) :
    0 < planeDegree p path x := by
  let A := planePathClass p path 1 (fun _ => 0) (fun _ => 0)
  let B := (p.fan.gram p.labels.size).toBilin'
  obtain ⟨square, orientation⟩ := hx
  obtain ⟨A_square, _⟩ := planeLine_mem_positiveCone p path
  have nonnegative (y : p.LatticeCoordinates) (hy : y ∈ p.numericalMonoid) : 0 ≤ B A y := by
    rw [← planeDegree_apply p path y]
    exact planeDegree_nonnegative_on_numericalMonoid p path hy
  rw [planeDegree_apply]
  exact (p.positiveOrientation_iff_pairing A x (planeLine_mem_numericalMonoid p path)
    A_square nonnegative square.le).mp orientation

/-- An admissible pullback of a target plane line has positive degree in the source plane basis. -/
theorem planeDegree_pos_of_auxiliary_preserves_positiveCone
    (L : q.LatticeCoordinates ≃ₗ[ℤ] p.LatticeCoordinates)
    (positive : ∀ x, x ∈ Lattice.positiveCone (q.fan.gram q.labels.size).toBilin' q.numericalMonoid →
      L x ∈ Lattice.positiveCone (p.fan.gram p.labels.size).toBilin' p.numericalMonoid)
    (source : Fan.StarPath planeFan p.fan) (target : Fan.StarPath planeFan q.fan) :
    0 < planeDegree p source (planeLinePullback L target) :=
  planeDegree_pos_of_mem_positiveCone p source _ (positive _ (planeLine_mem_positiveCone q target))

/-- The multiple at any positive numerical exceptional class can be read as a
nonnegative plane degree on the target. -/
theorem planeLine_pairing_nonneg_of_auxiliary_preserves_exceptionals
    (L : q.LatticeCoordinates ≃ₗ[ℤ] p.LatticeCoordinates)
    (pairing : ∀ x y, (p.fan.gram p.labels.size).toBilin' (L x) (L y) =
      (q.fan.gram q.labels.size).toBilin' x y)
    (exceptional : ∀ x, x ∈ Lattice.positiveNumericalExceptionals
      (q.fan.gram q.labels.size).toBilin' q.canonicalClass q.numericalMonoid ↔
      L x ∈ Lattice.positiveNumericalExceptionals
        (p.fan.gram p.labels.size).toBilin' p.canonicalClass p.numericalMonoid)
    (target : Fan.StarPath planeFan q.fan) (P : p.LatticeCoordinates)
    (positive : P ∈ Lattice.positiveNumericalExceptionals
      (p.fan.gram p.labels.size).toBilin' p.canonicalClass p.numericalMonoid) :
    0 ≤ (p.fan.gram p.labels.size).toBilin'
      (planeLinePullback L target) P := by
  have before : L.symm P ∈ Lattice.positiveNumericalExceptionals
      (q.fan.gram q.labels.size).toBilin' q.canonicalClass q.numericalMonoid := by
    apply (exceptional _).mpr
    rwa [L.apply_symm_apply]
  have member : L.symm P ∈ q.numericalMonoid := before.2.2
  rw [planeLinePullback_pairing L pairing]
  exact planeDegree_nonnegative_on_numericalMonoid q target member

/-- A total-transform corner is a positive numerical exceptional class in any base fan. -/
theorem corner_mem_positiveNumericalExceptionals (p : PresentationShape) {f : Fan}
    (path : Fan.StarPath f p.fan) (i : Fin path.edges.length) :
    path.cornerExceptional p.labels.size i ∈ Lattice.positiveNumericalExceptionals
      (p.fan.gram p.labels.size).toBilin' p.canonicalClass p.numericalMonoid :=
  ⟨path.cornerExceptional_square p.labels.size i, p.canonicalClass_pair_corner path i,
    path.cornerExceptional_mem p.labels.size p.numericalMonoid p.toricBoundary_mem_numericalMonoid i⟩

/-- An interior label is a positive numerical exceptional class. -/
theorem label_mem_positiveNumericalExceptionals (p : PresentationShape) (i : Fin p.labels.size) :
    p.exceptional i ∈ Lattice.positiveNumericalExceptionals
      (p.fan.gram p.labels.size).toBilin' p.canonicalClass p.numericalMonoid :=
  ⟨p.exceptional_square i, p.canonicalClass_pair_exceptional i, p.exceptional_mem_numericalMonoid i⟩

/-- At degree one, a square-one class has no component in the negative summand. -/
theorem eq_planeLine_of_degree_one (p : PresentationShape) (path : Fan.StarPath planeFan p.fan)
    (x : p.LatticeCoordinates) (h : planeDegree p path x = 1)
    (hs : (p.fan.gram p.labels.size).toBilin' x x = 1) :
    x = planePathClass p path 1 (fun _ => 0) (fun _ => 0) := by
  let a := planePathCoefficients p path x
  have hr : planePathClass p path a.1 a.2.1 a.2.2 = x :=
    planePathClass_coefficients p path _
  have hd : a.1 = 1 := (planeDegree_eq_coefficient p path _).symm.trans h
  rw [← hr, planePathClass_pairing, hd, one_mul, sub_eq_self] at hs
  let m := Sum.elim a.2.1 a.2.2
  have hzero : (∑ i, m i ^ 2) = 0 := by simpa only [m, pow_two] using hs
  have he (i) : m i = 0 := (Finset.sum_sq_eq_zero_iff _ _).mp hzero i (Finset.mem_univ i)
  rw [← hr, hd]
  exact congrArg₂ (planePathClass p path 1)
    (funext fun i => he (.inl i)) (funext fun i => he (.inr i))

end ClusterFactorization.Descent

namespace ClusterFactorization.Boundary.AlignedSynchronization

open Descent

variable {input : StructuralInput} (sync : AlignedSynchronization input)
  (marking : input.HasIdentityMarking)

/-- The class whose degree the descent reduces, in the synchronized source lattice. -/
@[expose] def goalClass (path : Fan.StarPath planeFan sync.target.action.val.target.shape.fan) :
    sync.source.action.val.target.shape.LatticeCoordinates :=
  planeLinePullback (sync.pullback marking) path

/-- The plane goal class is transported by the inverse of an actual source mutation. -/
theorem goalClass_mutateSource {k : Fin sync.source.action.val.target.shape.labels.size}
    {r : PresentationShape.MutationResult sync.source.action.val.target.shape k}
    (computed : sync.source.action.val.target.shape.mutate k = .ok r)
    (path : Fan.StarPath planeFan sync.target.action.val.target.shape.fan) :
    let out := sync.mutateSource computed
    let shape : out.source.action.val.target.shape = r.shape := out.source.shape
    (shape ▸ out.goalClass marking path : r.shape.LatticeCoordinates) =
      r.auxiliaryPullback.equivalence.symm (sync.goalClass marking path) := by
  apply r.auxiliaryPullback.equivalence.eq_symm_apply.mpr
  exact sync.mutateSource_pullback marking computed (planePathClass _ path 1 (fun _ => 0) (fun _ => 0))

/-- Reframing the source transports the pulled back target line by the inverse frame change. -/
theorem goalClass_inSourceFrame {f : Fan} (e : Fan.FrameChange f sync.source.action.val.target.shape.fan)
    (target : Fan.StarPath planeFan sync.target.action.val.target.shape.fan) :
    let out := sync.inSourceFrame e
    let shape := sync.inSourceFrame_source_shape e
    let p := sync.source.action.val.target.shape
    (shape ▸ out.val.goalClass marking (sync.inSourceFrame_targetPath e target) :
      (p.inFrame e).LatticeCoordinates) = (p.inFramePullback e).symm (sync.goalClass marking target) := by
  let p := sync.source.action.val.target.shape
  let out := sync.inSourceFrame e
  let shape := sync.inSourceFrame_source_shape e
  let target_eq := congrArg (fun step => step.val.target.shape) out.property.2
  let line := planePathClass sync.target.action.val.target.shape target 1 (fun _ => 0) (fun _ => 0)
  have transport_line {a b : PresentationShape} (same : a = b) (path : Fan.StarPath planeFan b.fan) :
      let moved := (path.toEndpoint (congrArg PresentationShape.fan same).symm).val
      (same.symm ▸ planePathClass b path 1 (fun _ => 0) (fun _ => 0) : a.LatticeCoordinates) =
        planePathClass a moved 1 (fun _ => 0) (fun _ => 0) := by
    subst b
    rfl
  apply (p.inFramePullback e).eq_symm_apply.mpr
  have replay := sync.inSourceFrame_pullback marking e line
  dsimp only at replay
  change p.inFramePullback e (shape ▸ out.val.pullback marking (target_eq.symm ▸ line)) = _ at replay
  rw [transport_line target_eq target] at replay
  rw [sync.inSourceFrame_targetPath_eq e target]
  exact replay

theorem goalClass_mem_positiveCone (valid : input.Admissible)
    (path : Fan.StarPath planeFan sync.target.action.val.target.shape.fan) :
    let p := sync.source.action.val.target.shape
    sync.goalClass marking path ∈ Lattice.positiveCone (p.fan.gram p.labels.size).toBilin' p.numericalMonoid := by
  let q := sync.target.action.val.target.shape
  change sync.pullback marking (planePathClass q path 1 (fun _ => 0) (fun _ => 0)) ∈ _
  rw [← (sync.pullback_admissible marking valid).1]
  exact ⟨_, planeLine_mem_positiveCone q path, rfl⟩

theorem goalClass_planeDegree_pos (valid : input.Admissible)
    (source : Fan.StarPath planeFan sync.source.action.val.target.shape.fan)
    (target : Fan.StarPath planeFan sync.target.action.val.target.shape.fan) :
    0 < planeDegree _ source (sync.goalClass marking target) :=
  planeDegree_pos_of_mem_positiveCone _ source _ (sync.goalClass_mem_positiveCone marking valid target)

/-- Every total-transform center on the source meets the plane goal class nonnegatively. -/
theorem goalClass_pairing_nonneg (valid : input.Admissible)
    (target : Fan.StarPath planeFan sync.target.action.val.target.shape.fan)
    (P : sync.source.action.val.target.shape.LatticeCoordinates)
    (positive : let p := sync.source.action.val.target.shape
      P ∈ Lattice.positiveNumericalExceptionals (p.fan.gram p.labels.size).toBilin'
        p.canonicalClass p.numericalMonoid) :
    let p := sync.source.action.val.target.shape
    0 ≤ (p.fan.gram p.labels.size).toBilin' (sync.goalClass marking target) P := by
  apply planeLine_pairing_nonneg_of_auxiliary_preserves_exceptionals (sync.pullback marking)
    (sync.pullback_pairing marking) _ target P positive
  intro x
  rw [← (sync.pullback_admissible marking valid).2]
  exact ⟨fun mem => ⟨x, mem, rfl⟩, fun ⟨y, mem, eq⟩ => (sync.pullback marking).injective eq ▸ mem⟩

theorem goalClass_boundary (target : Fan.StarPath planeFan sync.target.action.val.target.shape.fan)
    (u : Fin sync.source.action.val.target.shape.fan.rays.size) :
    let p := sync.source.action.val.target.shape
    let B := (p.fan.gram p.labels.size).toBilin'
    B (sync.goalClass marking target) (p.boundaryClass u) = 0 ∨
      B (sync.goalClass marking target) (p.boundaryClass u) = 1 := by
  let p := sync.source.action.val.target.shape
  let q := sync.target.action.val.target.shape
  let e : Fin q.cycle.vertices.length ≃ Fin p.cycle.vertices.length := finCongr sync.cycleSize
  let i := e.symm (p.rayOfVertex.symm u)
  have onBoundary : sync.pullback marking (q.boundaryClass (q.rayOfVertex i)) = p.boundaryClass u := by
    exact (sync.pullback_boundary marking i).trans (congrArg p.boundaryClass
      ((congrArg p.rayOfVertex (e.apply_symm_apply (p.rayOfVertex.symm u))).trans
        (p.rayOfVertex.apply_symm_apply u)))
  dsimp only
  rw [goalClass, planeLinePullback_pairing _ (sync.pullback_pairing marking), ← onBoundary,
    LinearEquiv.symm_apply_apply]
  exact planeDegree_boundary_zero_or_one q target _

theorem goalClass_toric_nonneg (valid : input.Admissible)
    (target : Fan.StarPath planeFan sync.target.action.val.target.shape.fan)
    (u : Fin sync.source.action.val.target.shape.fan.rays.size) :
    let p := sync.source.action.val.target.shape
    0 ≤ (p.fan.gram p.labels.size).toBilin' (sync.goalClass marking target)
      (p.fan.toricBoundary p.labels.size u) := by
  dsimp only
  rw [PresentationShape.toricBoundary_eq_boundary_add_exceptional, map_add, map_sum]
  apply add_nonneg
  · rcases sync.goalClass_boundary marking target u with h | h
    · rw [h]
    · rw [h]
      decide
  · exact Finset.sum_nonneg fun i _ =>
      sync.goalClass_pairing_nonneg marking valid target _ (label_mem_positiveNumericalExceptionals _ i)

/-- The pullback of the target line pairs with a strict boundary by an integer between zero and one. -/
theorem goalClass_boundary_bounds {input : StructuralInput} (sync : AlignedSynchronization input)
    (marking : input.HasIdentityMarking)
    (target : Fan.StarPath planeFan sync.target.action.val.target.shape.fan)
    (u : Fin sync.source.action.val.target.shape.fan.rays.size) :
    let p := sync.source.action.val.target.shape
    let pairing := (p.fan.gram p.labels.size).toBilin' (sync.goalClass marking target) (p.boundaryClass u)
    0 ≤ pairing ∧ pairing ≤ 1 := by
  dsimp only
  rcases sync.goalClass_boundary marking target u with h | h
  · simp [h]
  · simp [h]

/-- The pullback of the target line has nonnegative intersection with every strict boundary. -/
theorem goalClass_boundary_nonnegative {input : StructuralInput} (sync : AlignedSynchronization input)
    (marking : input.HasIdentityMarking)
    (target : Fan.StarPath planeFan sync.target.action.val.target.shape.fan)
    (u : Fin sync.source.action.val.target.shape.fan.rays.size) :
    let p := sync.source.action.val.target.shape
    0 ≤ (p.fan.gram p.labels.size).toBilin' (sync.goalClass marking target) (p.boundaryClass u) := by
  exact (sync.goalClass_boundary_bounds marking target u).1

/-- The two Hirzebruch coefficients satisfy the descent bounds in arbitrary rank. -/
theorem goalClass_ruled_bounds (valid : input.Admissible) (k : ℕ) {base : Fan}
    (frame : Fan.FrameChange (hirzebruchFan k) base)
    (source : Fan.StarPath base sync.source.action.val.target.shape.fan)
    (target : Fan.StarPath planeFan sync.target.action.val.target.shape.fan) :
    let p := sync.source.action.val.target.shape
    let classes := hirzebruchPathCoefficients p k frame source (sync.goalClass marking target)
    0 < classes.sectionCoeff ∧ k * classes.sectionCoeff ≤ classes.fiberCoeff :=
  hirzebruchPathCoefficients_bounds _ k frame source _
    (planeLinePullback_square _ (sync.pullback_pairing marking) target)
    (sync.goalClass_toric_nonneg marking valid target)

end ClusterFactorization.Boundary.AlignedSynchronization
