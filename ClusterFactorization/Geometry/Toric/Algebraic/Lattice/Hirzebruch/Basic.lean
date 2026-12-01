/-
Copyright (c) 2026 The ClusterFactorization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ClusterFactorization contributors
-/

module

public import ClusterFactorization.LinearAlgebra.IntegralLattice.Plane.Shear
public import ClusterFactorization.Geometry.Toric.Algebraic.Lattice.Boundary.Pairing
public import ClusterFactorization.Geometry.Toric.Algebraic.Lattice.Fiber
public import ClusterFactorization.Geometry.Toric.Algebraic.Lattice.StarSubdivision.Incidence

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! # Integer coordinates for the Hirzebruch base fan -/

public section

namespace ClusterFactorization.Descent

/-- The ordered rays of the Hirzebruch fan, starting at the negative section. -/
@[expose] def hirzebruchFan (k : ℕ) : Fan :=
  ⟨#[(1, 0), (0, 1), (-1, 0), ((k : ℤ), -1)], by
    constructor
    · change 3 ≤ 4
      decide
    · intro i
      change Fin 4 at i
      fin_cases i
      · change Int.gcd 1 0 = 1
        decide
      · change Int.gcd 0 1 = 1
        decide
      · change Int.gcd (-1) 0 = 1
        decide
      · change Int.gcd (k : ℤ) (-1) = 1
        simp
    · change List.Nodup ([(1, 0), (0, 1), (-1, 0), ((k : ℤ), -1)] : List (ℤ × ℤ))
      simp [List.nodup_cons, Prod.mk.injEq]
    · intro i
      change Fin 4 at i
      fin_cases i
      · change rayDet (1, 0) (0, 1) = 1
        decide
      · change rayDet (0, 1) (-1, 0) = 1
        decide
      · change rayDet (-1, 0) ((k : ℤ), -1) = 1
        simp [rayDet, Matrix.det_fin_two_of]
      · change rayDet ((k : ℤ), -1) (1, 0) = 1
        simp [rayDet, Matrix.det_fin_two_of]
    · let crossing (i : Fin 4) := (#[0, 1, 0, -1] : Array ℤ)[i.val] < 0 ∧
          0 ≤ (#[0, 1, 0, -1] : Array ℤ)[(finRotate 4 i).val]
      change (Finset.univ.filter crossing).card = 1
      decide⟩

/-- Represent (aF+bB) by the fourth ray for the fiber and the first for the negative section. -/
def hirzebruchCoefficients (k : ℕ) (a b : ℤ) : Fin (hirzebruchFan k).rays.size → ℤ :=
  ![b, 0, 0, a]

/-- The ruled coordinates and the signed interior multiplicities in the reference lattice. -/
def hirzebruchClass (k r : ℕ) (a b : ℤ) (m : Fin r → ℤ) : (hirzebruchFan k).Coordinates r :=
  (hirzebruchFan k).reduce r (Sum.elim (hirzebruchCoefficients k a b) (fun i => -m i))

/-- The fiber has square zero, meets the negative section once, and the section
has square minus the Hirzebruch index. The interior labels split off orthogonally. -/
theorem hirzebruchClass_pairing (k r : ℕ) (a b a' b' : ℤ) (m n : Fin r → ℤ) :
    ((hirzebruchFan k).gram r).toBilin' (hirzebruchClass k r a b m) (hirzebruchClass k r a' b' n) =
      a * b' + b * a' - (k : ℤ) * b * b' - ∑ i, m i * n i := by
  simp only [hirzebruchClass, ← (hirzebruchFan k).fullGram_toBilin'_reduce, Matrix.toBilin'_apply']
  simp only [dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
    PresentationShape.gram_toric_row, PresentationShape.gram_exceptional_row, neg_neg,
    neg_mul, Finset.sum_neg_distrib, sub_eq_add_neg]
  congr 1
  change (∑ i : Fin 4, hirzebruchCoefficients k a b i *
    (hirzebruchCoefficients k a' b' ((finRotate 4).symm i) +
      hirzebruchCoefficients k a' b' (finRotate 4 i) +
      -((hirzebruchFan k).wallCoefficient i * hirzebruchCoefficients k a' b' i))) = _
  have wall₀ : (hirzebruchFan k).wallCoefficient (0 : Fin 4) = k := by
    change rayDet ((k : ℤ), -1) (0, 1) = k
    simp [rayDet, Matrix.det_fin_two_of]
  have wall₃ : (hirzebruchFan k).wallCoefficient (3 : Fin 4) = 0 := by
    change rayDet (-1, 0) (1, 0) = 0
    decide
  have prev₀ : (finRotate 4).symm (0 : Fin 4) = 3 := by decide
  have prev₃ : (finRotate 4).symm (3 : Fin 4) = 2 := by decide
  have next₀ : finRotate 4 (0 : Fin 4) = 1 := by decide
  have next₃ : finRotate 4 (3 : Fin 4) = 0 := by decide
  rw [Fin.sum_univ_four]
  simp only [wall₀, wall₃, prev₀, prev₃, next₀, next₃]
  simp [hirzebruchCoefficients]
  ring

/-- The canonical class of a marked ruled refinement in the base and corner coordinates. -/
theorem canonicalClass_hirzebruchPath (p : PresentationShape) (k : ℕ)
    {base : Fan} (frame : Fan.FrameChange (hirzebruchFan k) base)
    (path : Fan.StarPath base p.fan) :
    p.canonicalClass = path.coordinates p.labels.size
      (frame.coordinates p.labels.size
        (hirzebruchClass k p.labels.size (-(k : ℤ) - 2) (-2) (fun _ => -1)), fun _ => 1) := by
  let f := hirzebruchFan k
  have h : Sum.elim (fun _ : Fin f.rays.size => (-1 : ℤ)) (fun _ : Fin p.labels.size => 1) =
      Sum.elim (hirzebruchCoefficients k (-(k : ℤ) - 2) (-2)) (fun _ => 1) +
        f.characterRelations p.labels.size (1, -1) := by
    funext i
    cases i with
    | inl j =>
      change (-1 : ℤ) = hirzebruchCoefficients k (-(k : ℤ) - 2) (-2) j +
        (1 * f.rays[j].1 + (-1) * f.rays[j].2)
      change Fin 4 at j
      fin_cases j
      · rfl
      · rfl
      · rfl
      · change (-1 : ℤ) = (-(k : ℤ) - 2) + (1 * (k : ℤ) + (-1) * (-1))
        ring
    | inr j => rfl
  have hz : f.reduce p.labels.size (Sum.elim (fun _ => -1) (fun _ => 1)) =
      hirzebruchClass k p.labels.size (-(k : ℤ) - 2) (-2) (fun _ => -1) := by
    rw [h, map_add, f.reduce_character, add_zero]
    simp [hirzebruchClass, f]
  have hc := Fan.StarPath.reduce_toricCoefficients path p.labels.size (fun _ => -1) (fun _ => -1) (fun _ => 1)
  rw [Fan.StarPath.toricCoefficients_canonical, ← p.canonicalClass_eq_reduce,
    ← frame.coordinates_reduce_const, hz] at hc
  simpa only [neg_neg] using hc

/-- Shearing along the negative section raises the index in the same ordered frame. -/
theorem hirzebruch_negative_shear (k : ℕ) :
    (hirzebruchFan k).rays.map (shearRay (1, 0)) = (hirzebruchFan (k + 1)).rays := by
  rw [← Array.toList_inj, Array.toList_map]
  change [shearRay (1, 0) (1, 0), shearRay (1, 0) (0, 1), shearRay (1, 0) (-1, 0),
      shearRay (1, 0) ((k : ℤ), -1)] = [(1, 0), (0, 1), (-1, 0), (↑(k + 1), -1)]
  have hl : shearRay (1, 0) ((k : ℤ), -1) = ((k : ℤ) + 1, -1) := by
    simp [shearRay_def, rayDet, Matrix.det_fin_two_of, Prod.add_def]
  rw [hl, Nat.cast_add, Nat.cast_one]
  simp [shearRay_def, rayDet, Matrix.det_fin_two_of]

/-- Shearing along the positive section lowers a positive index. The change of
frame `(x,y) ↦ (x+y,y)` puts the transformed fan back in the ordered reference frame. -/
theorem hirzebruch_positive_shear (k : ℕ) :
    (hirzebruchFan (k + 1)).rays.map (fun u =>
      let v := shearRay (-1, 0) u
      (v.1 + v.2, v.2)) = (hirzebruchFan k).rays := by
  let g (u : ℤ × ℤ) := let v := shearRay (-1, 0) u; (v.1 + v.2, v.2)
  rw [← Array.toList_inj, Array.toList_map]
  change [g (1, 0), g (0, 1), g (-1, 0), g (↑(k + 1), -1)] =
    [(1, 0), (0, 1), (-1, 0), ((k : ℤ), -1)]
  have hl : g ((↑(k + 1) : ℤ), -1) = ((k : ℤ), -1) := by
    simp [g, shearRay_def, rayDet, Matrix.det_fin_two_of, Prod.add_def]
  rw [hl]
  simp [g, shearRay_def, rayDet, Matrix.det_fin_two_of, Prod.add_def]

/-- The retained ray index reading the section coefficient. -/
def hirzebruchSectionIndex (k : ℕ) : (hirzebruchFan k).RemainingRay := ⟨(2 : Fin 4), by change 2 ≤ 2; exact le_rfl⟩

/-- The retained ray index reading the fiber coefficient minus the section correction. -/
def hirzebruchFiberIndex (k : ℕ) : (hirzebruchFan k).RemainingRay := ⟨(3 : Fin 4), by change 2 ≤ 3; decide⟩

@[simp] theorem hirzebruchClass_apply_sectionIndex (k r : ℕ) (a b : ℤ) (m : Fin r → ℤ) :
    hirzebruchClass k r a b m (.inl (hirzebruchSectionIndex k)) = b := by
  rw [hirzebruchClass, Fan.reduce_ray_apply]
  simp [hirzebruchCoefficients, hirzebruchSectionIndex, Fan.first, Fan.second, hirzebruchFan, rayDet, Matrix.det_fin_two_of]

@[simp] theorem hirzebruchClass_apply_fiberIndex (k r : ℕ) (a b : ℤ) (m : Fin r → ℤ) :
    hirzebruchClass k r a b m (.inl (hirzebruchFiberIndex k)) = a - b * (k : ℤ) := by
  rw [hirzebruchClass, Fan.reduce_ray_apply]
  simp [hirzebruchCoefficients, hirzebruchFiberIndex, Fan.first, Fan.second, hirzebruchFan, rayDet, Matrix.det_fin_two_of]

@[simp] theorem hirzebruchClass_label (k r : ℕ) (a b : ℤ) (m : Fin r → ℤ) (i : Fin r) :
    hirzebruchClass k r a b m (.inr i) = -m i := by
  rw [hirzebruchClass, Fan.reduce_label_apply, Sum.elim_inr]

/-- Read the coefficient of the negative section in the standard ruled basis. -/
def hirzebruchSectionCoeff (k : ℕ) {r : ℕ} (x : (hirzebruchFan k).Coordinates r) : ℤ :=
  x (.inl (hirzebruchSectionIndex k))

/-- Read the fiber coefficient, correcting the retained ray coordinate by the section coefficient. -/
def hirzebruchFiberCoeff (k : ℕ) {r : ℕ} (x : (hirzebruchFan k).Coordinates r) : ℤ :=
  x (.inl (hirzebruchFiberIndex k)) + k * hirzebruchSectionCoeff k x

@[simp] theorem hirzebruchClass_sectionCoeff (k r : ℕ) (a b : ℤ) (m : Fin r → ℤ) :
    hirzebruchSectionCoeff k (hirzebruchClass k r a b m) = b := by
  rw [hirzebruchSectionCoeff, hirzebruchClass_apply_sectionIndex]

@[simp] theorem hirzebruchClass_fiberCoeff (k r : ℕ) (a b : ℤ) (m : Fin r → ℤ) :
    hirzebruchFiberCoeff k (hirzebruchClass k r a b m) = a := by
  rw [hirzebruchFiberCoeff, hirzebruchClass_apply_fiberIndex, hirzebruchClass_sectionCoeff,
    mul_comm b (k : ℤ), sub_add_cancel]

@[simp] theorem hirzebruchClass_coordinates (k r : ℕ) (x : (hirzebruchFan k).Coordinates r) :
    hirzebruchClass k r (hirzebruchFiberCoeff k x) (hirzebruchSectionCoeff k x)
      (fun i => -x (.inr i)) = x := by
  let f := hirzebruchFan k
  let b := hirzebruchSectionCoeff k x
  let a := hirzebruchFiberCoeff k x
  have hc :
      f.expand r x = Sum.elim (hirzebruchCoefficients k a b) (fun i => -(-x (.inr i))) +
        f.characterRelations r (-b, 0) := by
    funext i
    cases i with
    | inl j =>
      change (if hj : 2 ≤ j.val then x (.inl ⟨j, hj⟩) else 0) =
        hirzebruchCoefficients k a b j + (-b * f.rays[j].1 + 0 * f.rays[j].2)
      change Fin 4 at j
      fin_cases j <;> simp [f, hirzebruchFan, hirzebruchCoefficients, hirzebruchSectionIndex, hirzebruchFiberIndex,
        hirzebruchSectionCoeff, hirzebruchFiberCoeff, a, b]
      ring
    | inr j => simp [Fan.expand, Fan.characterRelations]
  have h := congrArg (f.reduce r) hc
  rw [f.reduce_expand, map_add, f.reduce_character, add_zero] at h
  exact h.symm

/-- A class in the ruled base, total-transform corner and label basis. -/
def hirzebruchPathClass (p : PresentationShape) (k : ℕ) {base : Fan} (frame : Fan.FrameChange (hirzebruchFan k) base)
    (path : Fan.StarPath base p.fan)
    (a b : ℤ) (corners : Fin path.edges.length → ℤ) (labels : Fin p.labels.size → ℤ) :
    p.LatticeCoordinates :=
  path.coordinates p.labels.size
    (frame.coordinates p.labels.size (hirzebruchClass k p.labels.size a b labels), fun i => -corners i)

/-- Coefficients of the two ruled generators and multiplicities of all centers. -/
structure HirzebruchCoordinates (corners labels : ℕ) where
  fiberCoeff : ℤ
  sectionCoeff : ℤ
  cornerMultiplicity : Fin corners → ℤ
  labelMultiplicity : Fin labels → ℤ

/-- The sum of the multiplicities in the marked ruled basis. -/
def HirzebruchCoordinates.totalMultiplicity {corners labels : ℕ}
    (x : HirzebruchCoordinates corners labels) : ℤ :=
  ∑ i, Sum.elim x.cornerMultiplicity x.labelMultiplicity i

theorem HirzebruchCoordinates.totalMultiplicity_def {corners labels : ℕ}
    (x : HirzebruchCoordinates corners labels) :
    x.totalMultiplicity = ∑ i, Sum.elim x.cornerMultiplicity x.labelMultiplicity i := by rfl

/-- The ruled coefficients come from the inverse of the integer splitting along the refinement. -/
def hirzebruchPathCoefficients (p : PresentationShape) (k : ℕ)
    {base : Fan} (frame : Fan.FrameChange (hirzebruchFan k) base)
    (path : Fan.StarPath base p.fan) (x : p.LatticeCoordinates) :
    HirzebruchCoordinates path.edges.length p.labels.size :=
  let y := (path.coordinates p.labels.size).symm x
  let z := (frame.coordinates p.labels.size).symm y.1
  ⟨hirzebruchFiberCoeff k z, hirzebruchSectionCoeff k z, fun i => -y.2 i, fun i => -z (.inr i)⟩

@[simp] theorem hirzebruchPathClass_coefficients (p : PresentationShape) (k : ℕ)
    {base : Fan} (frame : Fan.FrameChange (hirzebruchFan k) base)
    (path : Fan.StarPath base p.fan) (x : p.LatticeCoordinates) :
    let y := hirzebruchPathCoefficients p k frame path x
    hirzebruchPathClass p k frame path y.fiberCoeff y.sectionCoeff y.cornerMultiplicity y.labelMultiplicity = x := by
  simp only [hirzebruchPathCoefficients, hirzebruchPathClass, hirzebruchClass_coordinates,
    neg_neg, Prod.eta, LinearEquiv.apply_symm_apply]

/-- Reading the coordinates of a constructed ruled class returns its supplied coefficients. -/
@[simp] theorem hirzebruchPathCoefficients_class (p : PresentationShape) (k : ℕ)
    {base : Fan} (frame : Fan.FrameChange (hirzebruchFan k) base)
    (path : Fan.StarPath base p.fan)
    (a b : ℤ) (corners : Fin path.edges.length → ℤ) (labels : Fin p.labels.size → ℤ) :
    hirzebruchPathCoefficients p k frame path (hirzebruchPathClass p k frame path a b corners labels) =
      ⟨a, b, corners, labels⟩ := by
  simp only [hirzebruchPathCoefficients, hirzebruchPathClass, LinearEquiv.symm_apply_apply,
    hirzebruchClass_sectionCoeff, hirzebruchClass_fiberCoeff, hirzebruchClass_label, neg_neg]

theorem hirzebruchPathClass_pairing (p : PresentationShape) (k : ℕ)
    {base : Fan} (frame : Fan.FrameChange (hirzebruchFan k) base)
    (path : Fan.StarPath base p.fan)
    (a b a' b' : ℤ) (m m' : Fin path.edges.length → ℤ) (n n' : Fin p.labels.size → ℤ) :
    (p.fan.gram p.labels.size).toBilin' (hirzebruchPathClass p k frame path a b m n)
        (hirzebruchPathClass p k frame path a' b' m' n') =
      a * b' + b * a' - k * b * b' - ∑ i, Sum.elim m n i * Sum.elim m' n' i := by
  simp only [hirzebruchPathClass, Fan.StarPath.coordinates_pairing, frame.coordinates_pairing, hirzebruchClass_pairing, neg_mul_neg,
    Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
  ring

/-- Corner multiplicities in the computed basis are intersections with the total transforms. -/
theorem hirzebruchPathCoefficients_corner (p : PresentationShape) (k : ℕ)
    {base : Fan} (frame : Fan.FrameChange (hirzebruchFan k) base)
    (path : Fan.StarPath base p.fan) (x : p.LatticeCoordinates) (i : Fin path.edges.length) :
    (hirzebruchPathCoefficients p k frame path x).cornerMultiplicity i =
      (p.fan.gram p.labels.size).toBilin' x (path.cornerExceptional p.labels.size i) := by
  unfold hirzebruchPathCoefficients
  exact (path.pairing_cornerExceptional p.labels.size x i).symm

/-- Label multiplicities are the intersections with the corresponding exceptional classes. -/
theorem hirzebruchPathCoefficients_label (p : PresentationShape) (k : ℕ)
    {base : Fan} (frame : Fan.FrameChange (hirzebruchFan k) base)
    (path : Fan.StarPath base p.fan) (x : p.LatticeCoordinates) (i : Fin p.labels.size) :
    (hirzebruchPathCoefficients p k frame path x).labelMultiplicity i =
      (p.fan.gram p.labels.size).toBilin' x (p.exceptional i) := by
  unfold hirzebruchPathCoefficients PresentationShape.exceptional
  simp only [Fan.FrameChange.coordinates_symm, Fan.FrameChange.coordinates_label_apply]
  exact (path.pairing_label p.labels.size x i).symm

/-- A class of square one and canonical intersection minus three satisfies the two
numerical identities in the computed ruled coordinates. -/
theorem hirzebruchPathCoefficients_identities (p : PresentationShape) (k : ℕ)
    {base : Fan} (frame : Fan.FrameChange (hirzebruchFan k) base)
    (path : Fan.StarPath base p.fan) (x : p.LatticeCoordinates)
    (hsq : (p.fan.gram p.labels.size).toBilin' x x = 1)
    (hcanonical : (p.fan.gram p.labels.size).toBilin' p.canonicalClass x = -3) :
    let y := hirzebruchPathCoefficients p k frame path x
    let m := Sum.elim y.cornerMultiplicity y.labelMultiplicity
    (∑ i, m i ^ 2) = 2 * y.fiberCoeff * y.sectionCoeff - k * y.sectionCoeff ^ 2 - 1 ∧
      (∑ i, m i) = 2 * y.fiberCoeff + (2 - k : ℤ) * y.sectionCoeff - 3 := by
  let y := hirzebruchPathCoefficients p k frame path x
  have hx := hirzebruchPathClass_coefficients p k frame path x
  change hirzebruchPathClass p k frame path y.fiberCoeff y.sectionCoeff y.cornerMultiplicity y.labelMultiplicity = x at hx
  have hk : p.canonicalClass =
      hirzebruchPathClass p k frame path (-(k : ℤ) - 2) (-2) (fun _ => -1) (fun _ => -1) := by
    simpa only [hirzebruchPathClass, neg_neg] using canonicalClass_hirzebruchPath p k frame path
  rw [← hx, hirzebruchPathClass_pairing] at hsq
  rw [hk, ← hx, hirzebruchPathClass_pairing] at hcanonical
  dsimp only
  change (∑ i, (Sum.elim y.cornerMultiplicity y.labelMultiplicity i)^2) = _ ∧ _
  constructor
  · simp only [pow_two]
    linarith
  · have hm (i : Fin path.edges.length ⊕ Fin p.labels.size) :
        Sum.elim (fun _ => (-1 : ℤ)) (fun _ => -1) i = -1 := by cases i <;> rfl
    simp only [hm, neg_one_mul, Finset.sum_neg_distrib] at hcanonical
    linarith

abbrev hirzebruchFiberRay (k : ℕ) : Fin (hirzebruchFan k).rays.size :=
  ⟨3, by change 3 < 4; decide⟩

abbrev hirzebruchSectionRay (k : ℕ) : Fin (hirzebruchFan k).rays.size :=
  ⟨0, by change 0 < 4; decide⟩

/-- The section opposite the negative section in the reference ray order. -/
abbrev hirzebruchPositiveSectionRay (k : ℕ) : Fin (hirzebruchFan k).rays.size :=
  (2 : Fin 4)

/-- The fiber of the section direction is represented by the fourth toric ray. -/
theorem hirzebruchFiber_eq_toric (k r : ℕ) :
    (hirzebruchFan k).fiber r (hirzebruchFan k).rays[hirzebruchSectionRay k] =
      (hirzebruchFan k).toricBoundary r (hirzebruchFiberRay k) := by
  let f := hirzebruchFan k
  have coefficients (j : Fin f.rays.size) :
      (rayDet f.rays[j] f.rays[hirzebruchSectionRay k])⁺ =
        if j = hirzebruchFiberRay k then 1 else 0 := by
    change Fin 4 at j
    change (rayDet f.rays[j] (1, 0))⁺ = if j = (3 : Fin 4) then 1 else 0
    fin_cases j
    · change (rayDet (1, 0) (1, 0))⁺ = 0
      decide
    · change (rayDet (0, 1) (1, 0))⁺ = 0
      decide
    · change (rayDet (-1, 0) (1, 0))⁺ = 0
      decide
    · change (rayDet ((k : ℤ), -1) (1, 0))⁺ = 1
      simp [rayDet, Matrix.det_fin_two_of]
  change f.fiber r f.rays[hirzebruchSectionRay k] = f.toricBoundary r (hirzebruchFiberRay k)
  rw [Fan.fiber_eq_sum]
  simp_rw [coefficients]
  simp only [ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- In a marked ruled fan either section direction yields the marked fiber class. -/
theorem hirzebruchFiber_frame {k : ℕ} {base : Fan} (frame : Fan.FrameChange (hirzebruchFan k) base)
    (r : ℕ) (i : Fin 4) (hi : i = 0 ∨ i = 2) :
    base.fiber r base.rays[frame.rays i] = base.toricBoundary r (frame.rays (hirzebruchFiberRay k)) := by
  have h : (hirzebruchFan k).fiber r (hirzebruchFan k).rays[i] =
      (hirzebruchFan k).toricBoundary r (hirzebruchFiberRay k) := by
    rcases hi with rfl | rfl
    · exact hirzebruchFiber_eq_toric k r
    · change (hirzebruchFan k).fiber r (-(hirzebruchFan k).rays[hirzebruchSectionRay k]) = _
      rw [Fan.fiber_neg, hirzebruchFiber_eq_toric]
  calc
    _ = frame.coordinates r ((hirzebruchFan k).fiber r (hirzebruchFan k).rays[i]) :=
      (frame.coordinates_fiber r (show Fin (hirzebruchFan k).rays.size from i)).symm
    _ = _ := (congrArg (frame.coordinates r) h).trans (frame.coordinates_toricBoundary r _)

/-- The positive section represents the negative section plus `k` fibers. -/
theorem hirzebruchPositiveSection_eq (k r : ℕ) :
    let f := hirzebruchFan k
    f.toricBoundary r (hirzebruchPositiveSectionRay k) =
      f.toricBoundary r (hirzebruchSectionRay k) + (k : ℤ) • f.toricBoundary r (hirzebruchFiberRay k) := by
  let f := hirzebruchFan k
  have h : (Pi.single (.inl (hirzebruchSectionRay k)) 1 +
      (k : ℤ) • Pi.single (.inl (hirzebruchFiberRay k)) 1 -
      Pi.single (.inl (hirzebruchPositiveSectionRay k)) 1 : f.Generators r) =
      f.characterRelations r (1, 0) := by
    funext j
    cases j with
    | inl j =>
      simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, Pi.single_apply,
        Sum.inl.injEq, smul_eq_mul]
      change Fin 4 at j
      change ((if j = (0 : Fin 4) then 1 else 0) + (k : ℤ) * (if j = (3 : Fin 4) then 1 else 0) -
        (if j = (2 : Fin 4) then 1 else 0)) = 1 * f.rays[j].1 + 0 * f.rays[j].2
      fin_cases j <;> simp [f, hirzebruchFan]
    | inr j => simp [Fan.characterRelations]
  have hz := congrArg (f.reduce r) h
  dsimp only
  simp only [map_sub, map_add, map_smul, f.reduce_character, ← f.toricBoundary_eq_reduce] at hz
  exact (sub_eq_zero.mp hz).symm

/-- Transport the positive section formula to any marked ruled basis. -/
theorem hirzebruchPositiveSection_frame_eq {k : ℕ} {base : Fan}
    (frame : Fan.FrameChange (hirzebruchFan k) base) (r : ℕ) :
    base.toricBoundary r (frame.rays (hirzebruchPositiveSectionRay k)) =
      base.toricBoundary r (frame.rays (hirzebruchSectionRay k)) +
        (k : ℤ) • base.toricBoundary r (frame.rays (hirzebruchFiberRay k)) := by
  have h := congrArg (frame.coordinates r) (hirzebruchPositiveSection_eq k r)
  simpa only [frame.coordinates_toricBoundary, map_add, map_smul] using h

/-- The two toric fibers of the standard ruled fan have the same class. -/
theorem hirzebruchFiber_eq_next (k r : ℕ) :
    (hirzebruchFan k).toricBoundary r (finRotate _ (hirzebruchSectionRay k)) =
      (hirzebruchFan k).toricBoundary r (hirzebruchFiberRay k) := by
  let f := hirzebruchFan k
  apply sub_eq_zero.mp
  rw [f.toricBoundary_eq_reduce, f.toricBoundary_eq_reduce, ← map_sub]
  have h : (Pi.single (.inl (finRotate f.rays.size (hirzebruchSectionRay k))) 1 -
      Pi.single (.inl (hirzebruchFiberRay k)) 1 : f.Generators r) =
        f.characterRelations r (0, 1) := by
    funext j
    cases j with
    | inl j =>
      change Fin 4 at j
      have hn : finRotate 4 (hirzebruchSectionRay k) = (1 : Fin 4) := by
        change finRotate 4 (0 : Fin 4) = 1
        decide
      change ((Pi.single (.inl (finRotate 4 (hirzebruchSectionRay k))) 1 -
        Pi.single (.inl (hirzebruchFiberRay k)) 1 : f.Generators r) (.inl j)) = _
      rw [hn]
      rw [Pi.sub_apply, Pi.single_apply, Pi.single_apply]
      change ((if (Sum.inl j : Fin 4 ⊕ Fin r) = .inl 1 then (1 : ℤ) else 0) -
        (if (Sum.inl j : Fin 4 ⊕ Fin r) = .inl 3 then (1 : ℤ) else 0)) =
          0 * f.rays[j].1 + 1 * f.rays[j].2
      simp only [Sum.inl.injEq, zero_mul, one_mul, zero_add]
      fin_cases j
      · change _ = (0 : ℤ)
        decide
      · change _ = (1 : ℤ)
        decide
      · change _ = (0 : ℤ)
        decide
      · change _ = (-1 : ℤ)
        decide
    | inr j => simp [Fan.characterRelations]
  rw [h, f.reduce_character]

/-- The Hirzebruch fan of index zero has opposite rays at distance two. -/
theorem hirzebruchFan_zero_opposite (i : Fin (hirzebruchFan 0).rays.size) :
    (hirzebruchFan 0).rays[finRotate _ (finRotate _ i)] = -(hirzebruchFan 0).rays[i] := by
  change Fin 4 at i
  fin_cases i <;> decide

/-- On the square fan, rotating the ruled index exchanges the two rulings. -/
def hirzebruchRulingSwap : Fan.FrameChange (hirzebruchFan 0) (hirzebruchFan 0) where
  rays := finRotate _
  succ_eq _ := rfl
  det_eq := Fan.rayDet_eq_of_four_opposite_rays rfl _ (fun _ => rfl)
    hirzebruchFan_zero_opposite hirzebruchFan_zero_opposite

@[simp] theorem hirzebruchRulingSwap_rays (i : Fin (hirzebruchFan 0).rays.size) :
    hirzebruchRulingSwap.rays i = finRotate _ i := by
  rfl

private theorem hirzebruchClass_fiber (k r : ℕ) :
    hirzebruchClass k r 1 0 (fun _ => 0) = (hirzebruchFan k).toricBoundary r (hirzebruchFiberRay k) := by
  rw [Fan.toricBoundary_eq_reduce, hirzebruchClass]
  congr 1
  funext j
  cases j with
  | inl u =>
    simp only [Sum.elim_inl, Pi.single_apply, Sum.inl.injEq]
    change Fin 4 at u
    change (![0, 0, 0, 1] : Fin 4 → ℤ) u = if u = (3 : Fin 4) then 1 else 0
    fin_cases u <;> decide
  | inr v => simp

private theorem hirzebruchClass_section (k r : ℕ) :
    hirzebruchClass k r 0 1 (fun _ => 0) = (hirzebruchFan k).toricBoundary r (hirzebruchSectionRay k) := by
  rw [Fan.toricBoundary_eq_reduce, hirzebruchClass]
  congr 1
  funext j
  cases j with
  | inl u =>
    simp only [Sum.elim_inl, Pi.single_apply, Sum.inl.injEq]
    change Fin 4 at u
    change (![1, 0, 0, 0] : Fin 4 → ℤ) u = if u = (0 : Fin 4) then 1 else 0
    fin_cases u <;> decide
  | inr v => simp

/-- The pullbacks of the two ruled generators measure the fiber and section degrees. -/
theorem hirzebruchPathCoefficients_pairings (p : PresentationShape) (k : ℕ)
    {base : Fan} (frame : Fan.FrameChange (hirzebruchFan k) base)
    (path : Fan.StarPath base p.fan) (x : p.LatticeCoordinates) :
    let y := hirzebruchPathCoefficients p k frame path x
    let L := (p.fan.gram p.labels.size).toBilin' x
    L (path.pullback p.labels.size (base.toricBoundary p.labels.size (frame.rays (hirzebruchFiberRay k)))) =
      y.sectionCoeff ∧
    L (path.pullback p.labels.size (base.toricBoundary p.labels.size (frame.rays (hirzebruchSectionRay k)))) =
      y.fiberCoeff - k * y.sectionCoeff := by
  let y := hirzebruchPathCoefficients p k frame path x
  have hx := hirzebruchPathClass_coefficients p k frame path x
  dsimp only
  have hf : path.pullback p.labels.size (base.toricBoundary p.labels.size (frame.rays (hirzebruchFiberRay k))) =
      hirzebruchPathClass p k frame path 1 0 (fun _ => 0) (fun _ => 0) := by
    rw [Fan.StarPath.pullback_apply, hirzebruchPathClass, hirzebruchClass_fiber, frame.coordinates_toricBoundary]
    rfl
  have hs : path.pullback p.labels.size (base.toricBoundary p.labels.size (frame.rays (hirzebruchSectionRay k))) =
      hirzebruchPathClass p k frame path 0 1 (fun _ => 0) (fun _ => 0) := by
    rw [Fan.StarPath.pullback_apply, hirzebruchPathClass, hirzebruchClass_section, frame.coordinates_toricBoundary]
    rfl
  change hirzebruchPathClass p k frame path y.fiberCoeff y.sectionCoeff y.cornerMultiplicity y.labelMultiplicity = x at hx
  constructor
  · conv_lhs => rw [hf, ← hx, hirzebruchPathClass_pairing]
    simp [y]
  · conv_lhs => rw [hs, ← hx, hirzebruchPathClass_pairing]
    simp [y]

/-- Pairing with the positive section measures the fiber coefficient. -/
theorem hirzebruchPathCoefficients_positive_pairing (p : PresentationShape) (k : ℕ)
    {base : Fan} (frame : Fan.FrameChange (hirzebruchFan k) base)
    (path : Fan.StarPath base p.fan) (x : p.LatticeCoordinates) :
    (p.fan.gram p.labels.size).toBilin' x
      (path.pullback p.labels.size (base.toricBoundary p.labels.size (frame.rays (hirzebruchPositiveSectionRay k)))) =
      (hirzebruchPathCoefficients p k frame path x).fiberCoeff := by
  have ⟨hF, hB⟩ := hirzebruchPathCoefficients_pairings p k frame path x
  rw [hirzebruchPositiveSection_frame_eq, map_add, map_smul, map_add, map_smul, hB, hF]
  simp

/-- A square-one class nonnegative on all current toric classes has positive fiber
degree and nonnegative degree on the negative section. -/
theorem hirzebruchPathCoefficients_bounds (p : PresentationShape) (k : ℕ)
    {base : Fan} (frame : Fan.FrameChange (hirzebruchFan k) base)
    (path : Fan.StarPath base p.fan) (x : p.LatticeCoordinates)
    (hsq : (p.fan.gram p.labels.size).toBilin' x x = 1)
    (hboundary : ∀ u, 0 ≤ (p.fan.gram p.labels.size).toBilin' x (p.fan.toricBoundary p.labels.size u)) :
    let y := hirzebruchPathCoefficients p k frame path x
    0 < y.sectionCoeff ∧ k * y.sectionCoeff ≤ y.fiberCoeff := by
  let y := hirzebruchPathCoefficients p k frame path x
  let L := (p.fan.gram p.labels.size).toBilin' x
  have hf := (hboundary _).trans (path.toricBoundary_le_pullback p.labels.size L hboundary (frame.rays (hirzebruchFiberRay k)))
  have hs := (hboundary _).trans (path.toricBoundary_le_pullback p.labels.size L hboundary (frame.rays (hirzebruchSectionRay k)))
  obtain ⟨hF, hS⟩ := hirzebruchPathCoefficients_pairings p k frame path x
  change 0 ≤ L _ at hf hs
  rw [hF] at hf
  rw [hS] at hs
  change 0 < y.sectionCoeff ∧ _
  refine ⟨lt_of_le_of_ne hf ?_, sub_nonneg.mp hs⟩
  intro hz
  have hx := hirzebruchPathClass_coefficients p k frame path x
  change hirzebruchPathClass p k frame path y.fiberCoeff y.sectionCoeff y.cornerMultiplicity y.labelMultiplicity = x at hx
  rw [← hx, hirzebruchPathClass_pairing, ← hz] at hsq
  have hsum := Finset.sum_nonneg (fun i (_ : i ∈ Finset.univ) =>
    mul_self_nonneg (Sum.elim y.cornerMultiplicity y.labelMultiplicity i))
  simp only [mul_zero, zero_mul, sub_zero, add_zero] at hsq
  omega

/-- The two families of ruled coefficients give the intrinsic center multiplicities. -/
theorem hirzebruchPathCoefficients_centers (p : PresentationShape) {k : ℕ} {base : Fan}
    (frame : Fan.FrameChange (hirzebruchFan k) base) (path : Fan.StarPath base p.fan)
    (x : p.LatticeCoordinates) :
    let y := hirzebruchPathCoefficients p k frame path x
    Sum.elim y.cornerMultiplicity y.labelMultiplicity = centerMultiplicity p path x := by
  funext c
  cases c with
  | inl i =>
    simpa only [Sum.elim_inl, centerMultiplicity_corner] using
      hirzebruchPathCoefficients_corner p k frame path x i
  | inr i =>
    simpa only [Sum.elim_inr, centerMultiplicity_label] using
      hirzebruchPathCoefficients_label p k frame path x i

/-- Transport degrees and total multiplicity along a presentation equality. -/
theorem hirzebruchPathCoefficients_toEndpoint {a b : PresentationShape} (same : a = b)
    {k : ℕ} {base : Fan} (frame : Fan.FrameChange (hirzebruchFan k) base)
    (path : Fan.StarPath base b.fan) (x : a.LatticeCoordinates) :
    let u := hirzebruchPathCoefficients a k frame (path.toEndpoint (congrArg PresentationShape.fan same).symm).val x
    let v := hirzebruchPathCoefficients b k frame path (same ▸ x)
    (u.sectionCoeff, u.fiberCoeff, u.totalMultiplicity) = (v.sectionCoeff, v.fiberCoeff, v.totalMultiplicity) := by
  subst b
  rfl

/-- Exchanging the ruling of the square fan swaps the two degree coefficients. -/
theorem hirzebruchPathCoefficients_swap (p : PresentationShape) {base : Fan}
    (frame : Fan.FrameChange (hirzebruchFan 0) base) (source : Fan.StarPath base p.fan)
    (x : p.LatticeCoordinates) :
    let old := hirzebruchPathCoefficients p 0 frame source x
    let new := hirzebruchPathCoefficients p 0 (hirzebruchRulingSwap.trans frame) source x
    new.sectionCoeff = old.fiberCoeff ∧ new.fiberCoeff = old.sectionCoeff := by
  let swapped := hirzebruchRulingSwap.trans frame
  have fiber : swapped.rays (hirzebruchFiberRay 0) = frame.rays (hirzebruchSectionRay 0) := by
    rw [Fan.FrameChange.trans_rays, hirzebruchRulingSwap_rays]
    congr 1
  have sectionRay : swapped.rays (hirzebruchSectionRay 0) =
      frame.rays (finRotate _ (hirzebruchSectionRay 0)) := by
    rw [Fan.FrameChange.trans_rays, hirzebruchRulingSwap_rays]
  have sectionClass :
      base.toricBoundary p.labels.size (swapped.rays (hirzebruchSectionRay 0)) =
      base.toricBoundary p.labels.size (frame.rays (hirzebruchFiberRay 0)) := by
    rw [sectionRay, ← frame.coordinates_toricBoundary, hirzebruchFiber_eq_next, frame.coordinates_toricBoundary]
  have ⟨oldF, oldB⟩ := hirzebruchPathCoefficients_pairings p 0 frame source x
  have ⟨newF, newB⟩ := hirzebruchPathCoefficients_pairings p 0 swapped source x
  rw [fiber] at newF
  rw [sectionClass] at newB
  simp only [Nat.cast_zero, zero_mul, sub_zero] at oldB newB
  exact ⟨newF.symm.trans oldB, newB.symm.trans oldF⟩

end ClusterFactorization.Descent
