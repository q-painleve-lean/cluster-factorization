/-
Copyright (c) 2026 The ClusterFactorization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ClusterFactorization contributors
-/

module

public import ClusterFactorization.Geometry.Toric.Algebraic.Lattice.Interpolation.Basic
public import ClusterFactorization.Geometry.Toric.Algebraic.Lattice.Plane.Basic
public import ClusterFactorization.Geometry.Toric.Algebraic.Lattice.StarSubdivision.Incidence

import ClusterFactorization.Geometry.Toric.Algebraic.Lattice.Plane.Refinement
import ClusterFactorization.Geometry.Toric.Algebraic.Lattice.Interpolation.ExceptionalCount
import ClusterFactorization.LinearAlgebra.BilinearForm.Lorentz
import Mathlib.Tactic.FinCases
import ClusterFactorization.Algebra.Order.BigOperators.Finset.SumSquares

/-! # Interpolation in the plane and corner lattice basis -/

public section

namespace ClusterFactorization.Descent

theorem plane_admitted (d : ℕ) : admittedMonomials planeFan (planeCoefficients (d : ℤ)) d = Finset.univ := by
  ext i
  simp only [mem_admittedMonomials, Finset.mem_univ, iff_true]
  intro j
  have hi := i.2.isLt
  have hj := i.1.isLt
  change Fin 3 at j
  fin_cases j
  · change 0 ≤ 0 + rayDet (planeExponent i) (1, 0)
    simp [planeExponent, rayDet, Matrix.det_fin_two_of]
  · change 0 ≤ 0 + rayDet (planeExponent i) (0, 1)
    simp [planeExponent, rayDet, Matrix.det_fin_two_of]
  · change 0 ≤ (d : ℤ) + rayDet (planeExponent i) (-1, -1)
    simp [planeExponent, rayDet, Matrix.det_fin_two_of]
    omega

/-- Exceptional classes in the basis of the plane, its corners, and the labels. -/
@[expose] def planePathClass (p : PresentationShape) (path : Fan.StarPath planeFan p.fan)
    (d : ℤ) (corners : Fin path.edges.length → ℤ) (labels : Fin p.labels.size → ℤ) :
    p.LatticeCoordinates :=
  p.fan.reduce p.labels.size
    (Sum.elim (path.toricCoefficients (planeCoefficients d) corners) (fun i => -labels i))

private theorem planePathClass_eq_coordinates (p : PresentationShape) (path : Fan.StarPath planeFan p.fan)
    (d : ℤ) (corners : Fin path.edges.length → ℤ) (labels : Fin p.labels.size → ℤ) :
    planePathClass p path d corners labels =
      path.coordinates p.labels.size (planeClass p.labels.size d labels, fun i => -corners i) :=
  path.reduce_toricCoefficients p.labels.size (planeCoefficients d) corners (fun i => -labels i)

/-- Compute the degree, corner multiplicities, and label multiplicities using the
inverse of the integer orthogonal splitting. -/
def planePathCoefficients (p : PresentationShape) (path : Fan.StarPath planeFan p.fan)
    (x : p.LatticeCoordinates) : ℤ × (Fin path.edges.length → ℤ) × (Fin p.labels.size → ℤ) :=
  let y := (path.coordinates p.labels.size).symm x
  (y.1 (.inl planeDegreeIndex), fun i => -y.2 i, fun i => -y.1 (.inr i))

theorem planePathCoefficients_corner (p : PresentationShape) (path : Fan.StarPath planeFan p.fan)
    (x : p.LatticeCoordinates) (i : Fin path.edges.length) :
    (planePathCoefficients p path x).2.1 i = -((path.coordinates p.labels.size).symm x).2 i := by
  simp [planePathCoefficients]

theorem planePathCoefficients_label (p : PresentationShape) (path : Fan.StarPath planeFan p.fan)
    (x : p.LatticeCoordinates) (i : Fin p.labels.size) :
    (planePathCoefficients p path x).2.2 i = -((path.coordinates p.labels.size).symm x).1 (.inr i) := by
  simp [planePathCoefficients]

/-- The computed coefficients reconstruct the original class. -/
theorem planePathClass_coefficients (p : PresentationShape) (path : Fan.StarPath planeFan p.fan)
    (x : p.LatticeCoordinates) :
    let y := planePathCoefficients p path x
    planePathClass p path y.1 y.2.1 y.2.2 = x := by
  simp only [planePathCoefficients, planePathClass_eq_coordinates, planeClass_coordinates, neg_neg, Prod.eta,
    LinearEquiv.apply_symm_apply]

/-- Reading the coordinates of a constructed plane class returns its supplied coefficients. -/
@[simp] theorem planePathCoefficients_class (p : PresentationShape) (path : Fan.StarPath planeFan p.fan)
    (d : ℤ) (corners : Fin path.edges.length → ℤ) (labels : Fin p.labels.size → ℤ) :
    planePathCoefficients p path (planePathClass p path d corners labels) = (d, corners, labels) := by
  simp only [planePathClass_eq_coordinates, planePathCoefficients, LinearEquiv.symm_apply_apply,
    planeClass_degree, planeClass_label, neg_neg]

/-- Every class on a marked plane refinement has degree, corner and label coefficients. -/
theorem exists_planePathClass (p : PresentationShape) (path : Fan.StarPath planeFan p.fan)
    (x : p.LatticeCoordinates) :
    ∃ (d : ℤ) (m : Fin path.edges.length → ℤ) (n : Fin p.labels.size → ℤ),
      planePathClass p path d m n = x := by
  let y := planePathCoefficients p path x
  exact ⟨y.1, y.2.1, y.2.2, planePathClass_coefficients p path x⟩

theorem planePathClass_pairing (p : PresentationShape) (path : Fan.StarPath planeFan p.fan)
    (d e : ℤ) (m m' : Fin path.edges.length → ℤ) (n n' : Fin p.labels.size → ℤ) :
    (p.fan.gram p.labels.size).toBilin' (planePathClass p path d m n) (planePathClass p path e m' n') =
      d * e - ∑ i, (Sum.elim m n i) * (Sum.elim m' n' i) := by
  simp only [planePathClass_eq_coordinates, Fan.StarPath.coordinates_pairing, planeClass_pairing, neg_mul_neg,
    Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
  ring

/-- Plane degree as an integer linear form on the marked auxiliary lattice. -/
def planeDegree (p : PresentationShape) (path : Fan.StarPath planeFan p.fan) :
    p.LatticeCoordinates →ₗ[ℤ] ℤ := by
  let index := p.fan.coordinateIndex p.labels.size
  let line := planePathClass p path 1 (fun _ => 0) (fun _ => 0)
  let lineEntries := Vector.ofFn (fun i => line (index.symm i))
  let pairing := (p.fan.gram p.labels.size).toBilin'
  let eval (x : p.LatticeCoordinates) :=
    let entries := Vector.ofFn (fun i => x (index.symm i))
    pairing (fun i => lineEntries.get (index i)) (fun i => entries.get (index i))
  have value (x : p.LatticeCoordinates) : eval x = pairing line x := by
    simp only [eval, lineEntries, Vector.get_ofFn_eq, Equiv.symm_apply_apply]
  exact {
    toFun := eval
    map_add' := fun x y => by simp only [value, map_add]
    map_smul' := fun a x => by simp only [value, map_smul, RingHom.id_apply] }

theorem planeDegree_apply (p : PresentationShape) (path : Fan.StarPath planeFan p.fan)
    (x : p.LatticeCoordinates) :
    planeDegree p path x =
      (p.fan.gram p.labels.size).toBilin' (planePathClass p path 1 (fun _ => 0) (fun _ => 0)) x := by
  unfold planeDegree
  simp only [LinearMap.coe_mk, AddHom.coe_mk, Vector.get_ofFn_eq, Equiv.symm_apply_apply]

theorem planeDegree_class (p : PresentationShape) (path : Fan.StarPath planeFan p.fan)
    (d : ℤ) (m : Fin path.edges.length → ℤ) (n : Fin p.labels.size → ℤ) :
    planeDegree p path (planePathClass p path d m n) = d := by
  simp only [planeDegree_apply, planePathClass_pairing, Fintype.sum_sum_type, Sum.elim_inl,
    Sum.elim_inr, zero_mul, one_mul, Finset.sum_const_zero, add_zero, sub_zero]

theorem planeDegree_eq_coefficient (p : PresentationShape) (path : Fan.StarPath planeFan p.fan)
    (e : p.LatticeCoordinates) : planeDegree p path e = (planePathCoefficients p path e).1 := by
  have he := congrArg (planeDegree p path) (planePathClass_coefficients p path e)
  rw [planeDegree_class] at he
  exact he.symm

theorem planePathClass_exceptional (p : PresentationShape) (path : Fan.StarPath planeFan p.fan)
    (i : Fin p.labels.size) :
    planePathClass p path 0 (fun _ => 0) (fun j => if j = i then -1 else 0) = p.exceptional i := by
  have h : planeClass p.labels.size 0 (fun j => if j = i then -1 else 0) =
      (Pi.single (.inr i) 1 : planeFan.Coordinates p.labels.size) := calc
      _ = planeFan.reduce p.labels.size (Pi.single (.inr i) 1) := by
        unfold planeClass
        congr 1
        funext k
        cases k with
        | inl u =>
          change planeCoefficients 0 u = 0
          change Fin 3 at u
          fin_cases u <;> simp [planeCoefficients]
        | inr j => simp [Pi.single_apply, apply_ite Neg.neg]
      _ = _ := planeFan.reduce_exceptional_unit p.labels.size i
  rw [PresentationShape.exceptional, ← path.pullback_label p.labels.size i,
    path.pullback_apply, planePathClass_eq_coordinates, h]
  rfl

/-- A unit coordinate in the exceptional corner summand gives its total transform. -/
theorem planePathClass_corner (p : PresentationShape) (path : Fan.StarPath planeFan p.fan)
    (i : Fin path.edges.length) :
    planePathClass p path 0 (fun j => if j = i then -1 else 0) (fun _ => 0) =
      path.cornerExceptional p.labels.size i := by
  rw [planePathClass_eq_coordinates, Fan.StarPath.cornerExceptional]
  have zero : planeClass p.labels.size 0 (fun _ => 0) = 0 := by
    simpa only [Pi.zero_apply, neg_zero] using planeClass_coordinates p.labels.size 0
  rw [zero]
  congr 2
  funext j
  split <;> simp_all

/-- The plane line on a refinement is the total transform of the base line. -/
theorem planePathClass_line_eq_pullback (p : PresentationShape) (path : Fan.StarPath planeFan p.fan) :
    planePathClass p path 1 (fun _ => 0) (fun _ => 0) =
      path.pullback p.labels.size (planeClass p.labels.size 1 (fun _ => 0)) := by
  rw [planePathClass_eq_coordinates, Fan.StarPath.pullback_apply]
  simp only [neg_zero, Pi.zero_def]

theorem planeDegree_exceptional (p : PresentationShape) (path : Fan.StarPath planeFan p.fan)
    (i : Fin p.labels.size) : planeDegree p path (p.exceptional i) = 0 := by
  rw [← planePathClass_exceptional p path i, planeDegree_class]

theorem planeDegree_base_ray (p : PresentationShape) (path : Fan.StarPath planeFan p.fan)
    (j : Fin planeFan.rays.size) :
    planeDegree p path (p.fan.toricBoundary p.labels.size (path.rayPosition j)) = 1 := by
  rw [planeDegree_apply, planePathClass_line_eq_pullback, path.planeLine_pairing_baseRay]

theorem planeDegree_boundary_eq_toric (p : PresentationShape) (path : Fan.StarPath planeFan p.fan)
    (u : Fin p.fan.rays.size) :
    planeDegree p path (p.boundaryClass u) = planeDegree p path (p.fan.toricBoundary p.labels.size u) := by
  simp only [PresentationShape.boundaryClass, map_sub, map_sum, planeDegree_exceptional,
    Finset.sum_const_zero, sub_zero]

theorem planeDegree_boundary_zero_or_one (p : PresentationShape)
    (path : Fan.StarPath planeFan p.fan) (u : Fin p.fan.rays.size) :
    planeDegree p path (p.boundaryClass u) = 0 ∨ planeDegree p path (p.boundaryClass u) = 1 := by
  rw [planeDegree_boundary_eq_toric, planeDegree_apply, planePathClass_line_eq_pullback]
  exact path.planeLine_pairing_toric p.labels.size u

theorem planeDegree_boundary_nonneg (p : PresentationShape) (path : Fan.StarPath planeFan p.fan)
    (u : Fin p.fan.rays.size) : 0 ≤ planeDegree p path (p.boundaryClass u) := by
  rcases planeDegree_boundary_zero_or_one p path u with h | h
  · exact h.symm ▸ le_rfl
  · exact h.symm ▸ zero_le_one

theorem planePathClass_smul (p : PresentationShape) (path : Fan.StarPath planeFan p.fan)
    (s d : ℤ) (m : Fin path.edges.length → ℤ) (n : Fin p.labels.size → ℤ) :
    s • planePathClass p path d m n =
      planePathClass p path (s * d) (fun i => s * m i) (fun i => s * n i) := by
  simp only [planePathClass_eq_coordinates, ← map_smul]
  congr 1
  exact Prod.ext (planeClass_smul _ _ _ _) (funext fun i => mul_neg _ _)

theorem canonicalClass_planePath (p : PresentationShape) (path : Fan.StarPath planeFan p.fan) :
    p.canonicalClass = planePathClass p path (-3) (fun _ => -1) (fun _ => -1) := by
  rw [p.canonicalClass_eq_reduce, planePathClass_eq_coordinates]
  have hpath := Fan.StarPath.reduce_toricCoefficients path p.labels.size
    (fun _ => -1) (fun _ => -1) (fun _ => 1)
  rw [Fan.StarPath.toricCoefficients_canonical, planeCanonical_eq_reduce] at hpath
  simpa only [neg_neg] using hpath

/-- Subtraction in the plane basis is coefficientwise. -/
theorem planePathClass_sub (p : PresentationShape) (path : Fan.StarPath planeFan p.fan)
    (d e : ℤ) (m m' : Fin path.edges.length → ℤ) (n n' : Fin p.labels.size → ℤ) :
    planePathClass p path d m n - planePathClass p path e m' n' =
      planePathClass p path (d - e) (fun i => m i - m' i) (fun i => n i - n' i) := by
  simp only [planePathClass_eq_coordinates, ← map_sub]
  congr 1
  exact Prod.ext (planeClass_sub _ _ _ _ _) (funext fun i => by simp [sub_eq_add_neg, add_comm])

/-- The self-intersection and canonical intersection give the exact finite interpolation count
in the plane basis. -/
theorem planePath_interpolation_count (p : PresentationShape) (path : Fan.StarPath planeFan p.fan)
    (d : ℤ) (corners : Fin path.edges.length → ℤ) (labels : Fin p.labels.size → ℤ)
    (numerical : let x := planePathClass p path d corners labels
      let B := (p.fan.gram p.labels.size).toBilin'
      B x x = B p.canonicalClass x) :
    (d + 1) * (d + 2) = 2 + ∑ i, Sum.elim corners labels i * (Sum.elim corners labels i + 1) := by
  dsimp only at numerical
  rw [canonicalClass_planePath p path, planePathClass_pairing, planePathClass_pairing] at numerical
  simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, mul_add, mul_one,
    Finset.sum_add_distrib]
  simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, neg_one_mul,
    Finset.sum_neg_distrib] at numerical
  nlinarith

/-- In plane coordinates the numerical count pays for the excluded corner
monomials and all interior jet conditions. -/
theorem planePath_interpolation_budget (p : PresentationShape) (path : Fan.StarPath planeFan p.fan)
    (d : ℕ) (corners : Fin path.edges.length → ℤ) (labels : Fin p.labels.size → ℤ)
    (count : ((d : ℤ) + 1) * ((d : ℤ) + 2) =
      2 + ∑ i, Sum.elim corners labels i * (Sum.elim corners labels i + 1)) :
    2 * (Finset.univ \ admittedMonomials p.fan
      (path.toricCoefficients (planeCoefficients (d : ℤ)) corners) d).card +
      ∑ i, (labels i).toNat * ((labels i).toNat + 1) < (d + 1) * (d + 2) := by
  have hcorner := twice_card_path_exclusions_le path d (planeCoefficients (d : ℤ)) corners
  rw [plane_admitted] at hcorner
  have htotal := jet_cost_lt_of_count (Sum.elim corners labels) d count
  simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr] at htotal
  exact (Nat.add_le_add_right hcorner _).trans_lt htotal

/-- The canonical intersection picks the positive exceptional generator among the
integer classes of degree zero and square minus one. -/
theorem exists_planeCenterClass_of_degree_zero (p : PresentationShape)
    (path : Fan.StarPath planeFan p.fan) (x : p.LatticeCoordinates)
    (degree : planeDegree p path x = 0)
    (square : (p.fan.gram p.labels.size).toBilin' x x = -1)
    (canonical : (p.fan.gram p.labels.size).toBilin' p.canonicalClass x = -1) :
    ∃ i : Fin path.edges.length ⊕ Fin p.labels.size,
      x = Sum.elim (path.cornerExceptional p.labels.size) p.exceptional i := by
  let z := planePathCoefficients p path x
  have hx : planePathClass p path 0 z.2.1 z.2.2 = x := by
    have hz := planePathClass_coefficients p path x
    have hdeg : z.1 = 0 := (planeDegree_eq_coefficient p path x).symm.trans degree
    change planePathClass p path z.1 z.2.1 z.2.2 = x at hz
    rwa [hdeg] at hz
  let neg := -(Sum.elim z.2.1 z.2.2)
  rw [← hx, planePathClass_pairing] at square
  have hq : ∑ i, neg i ^ 2 = 1 := by
    simp only [neg, Pi.neg_apply, neg_sq]
    simp only [← pow_two] at square
    omega
  rw [canonicalClass_planePath p path, ← hx, planePathClass_pairing] at canonical
  have ones (i : Fin path.edges.length ⊕ Fin p.labels.size) :
      Sum.elim (fun _ => (-1 : ℤ)) (fun _ => -1) i = -1 := by
    cases i <;> rfl
  simp only [ones, mul_zero, neg_one_mul, zero_sub] at canonical
  have hsum : ∑ i, neg i = 1 := by
    change (∑ i, -Sum.elim z.2.1 z.2.2 i) = 1
    omega
  obtain ⟨i, selected, other⟩ := Finset.exists_single_of_sum_eq_one_of_sum_sq_le_one neg hsum hq.le
  have coordinate (j : Fin path.edges.length ⊕ Fin p.labels.size) :
      Sum.elim z.2.1 z.2.2 j = if j = i then -1 else 0 := by
    split
    · rename_i h
      subst j
      change -Sum.elim z.2.1 z.2.2 i = 1 at selected
      omega
    · rename_i h
      have zero := other j h
      change -Sum.elim z.2.1 z.2.2 j = 0 at zero
      omega
  refine ⟨i, ?_⟩
  cases i with
  | inl i =>
    rw [Sum.elim_inl, ← hx, ← planePathClass_corner p path i]
    congr 1
    · funext j
      simpa only [Sum.elim_inl, Sum.inl.injEq] using coordinate (.inl j)
    · funext j
      simpa only [Sum.elim_inr, reduceCtorEq, ite_false] using coordinate (.inr j)
  | inr i =>
    rw [Sum.elim_inr, ← hx, ← planePathClass_exceptional p path i]
    congr 1
    · funext j
      simpa only [Sum.elim_inl, reduceCtorEq, ite_false] using coordinate (.inl j)
    · funext j
      simpa only [Sum.elim_inr, Sum.inr.injEq] using coordinate (.inr j)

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
