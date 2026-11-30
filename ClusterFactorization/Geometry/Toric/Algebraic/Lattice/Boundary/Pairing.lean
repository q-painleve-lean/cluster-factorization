/-
Copyright (c) 2026 The ClusterFactorization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ClusterFactorization contributors
-/

module

public import ClusterFactorization.Geometry.Toric.Algebraic.Lattice.Boundary.Basic
public import ClusterFactorization.Geometry.Toric.Algebraic.Lattice.Intersection
public import TauCeti.LinearAlgebra.BilinearForm.Characteristic

/-! # Pairing and decomposition in the free boundary coordinates -/

public section

namespace ClusterFactorization.PresentationShape

open Matrix

theorem gram_toric_row (f : Fan) (r : ℕ) (u : Fin f.rays.size)
    (a : Fin f.rays.size → ℤ) (e : Fin r → ℤ) :
    (f.fullGram r *ᵥ Sum.elim a e) (.inl u) =
      a ((finRotate f.rays.size).symm u) + a (finRotate f.rays.size u) -
        f.wallCoefficient u * a u := by
  simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fan.fullGram, add_mul, sub_mul,
    ite_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_ite_eq']

theorem gram_exceptional_row (f : Fan) (r : ℕ) (i : Fin r)
    (a : Fin f.rays.size → ℤ) (e : Fin r → ℤ) :
    (f.fullGram r *ᵥ Sum.elim a e) (.inr i) = -e i := by
  simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fan.fullGram, ite_mul, Finset.sum_ite_eq]

/-- The strict boundary intersection of a class given in free coefficient coordinates. -/
theorem boundaryClass_pairing_reduce (p : PresentationShape) (u : Fin p.fan.rays.size)
    (a : Fin p.fan.rays.size → ℤ) (e : Fin p.labels.size → ℤ) :
    (p.fan.gram p.labels.size).toBilin'
      (p.boundaryClass u) (p.fan.reduce p.labels.size (Sum.elim a e)) =
      a ((finRotate p.fan.rays.size).symm u) + a (finRotate p.fan.rays.size u) -
        p.fan.wallCoefficient u * a u + ∑ i with p.labels[i] = u, e i := by
  rw [p.boundaryClass_eq_reduce, ← p.fan.fullGram_toBilin'_reduce, Matrix.toBilin'_apply']
  simp only [dotProduct, Fintype.sum_sum_type, p.boundaryCoefficients_inl, p.boundaryCoefficients_inr,
    gram_toric_row, gram_exceptional_row, Pi.single_apply, ite_mul, one_mul, zero_mul,
    neg_mul_neg, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_filter]

/-- Distinct strict boundary classes meet in the number of edges between their rays. -/
theorem boundaryClass_pairing_ne (p : PresentationShape) {u v : Fin p.fan.rays.size}
    (different : u ≠ v) :
    (p.fan.gram p.labels.size).toBilin' (p.boundaryClass u) (p.boundaryClass v) =
      (if v = (finRotate p.fan.rays.size).symm u then 1 else 0) +
        (if v = finRotate p.fan.rays.size u then 1 else 0) := by
  have lifted : p.boundaryCoefficients v =
      Sum.elim (Pi.single v 1) (fun i => if p.labels[i] = v then -1 else 0) := by
    funext k
    cases k <;> simp
  rw [p.boundaryClass_eq_reduce v, lifted, p.boundaryClass_pairing_reduce]
  have labels :
      ∑ i : Fin p.labels.size with p.labels[i] = u, (if p.labels[i] = v then (-1 : ℤ) else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    rw [Finset.mem_filter] at hi
    simp only [hi.2, ite_eq_right different]
  rw [labels]
  simp only [Pi.single_apply, ite_eq_right different, mul_zero, sub_zero, add_zero, eq_comm]

/-- An interior exceptional class pairs once with the boundary on its own ray. -/
theorem boundaryClass_pairing_exceptional (p : PresentationShape) (u : Fin p.fan.rays.size)
    (i : Fin p.labels.size) :
    (p.fan.gram p.labels.size).toBilin' (p.boundaryClass u) (p.exceptional i) =
      if p.labels[i] = u then 1 else 0 := by
  have h : p.exceptional i = p.fan.reduce p.labels.size (Sum.elim 0 (Pi.single i 1)) := by
    rw [show Sum.elim (0 : Fin p.fan.rays.size → ℤ) (Pi.single i 1) = Pi.single (.inr i) 1 by
      funext k
      cases k <;> simp [Pi.single_apply]]
    rw [p.fan.reduce_exceptional_unit]
    rfl
  rw [h, p.boundaryClass_pairing_reduce]
  simp [Pi.single_apply, eq_comm]

/-- Every interior exceptional generator has square minus one. -/
theorem exceptional_square (p : PresentationShape) (i : Fin p.labels.size) :
    (p.fan.gram p.labels.size).toBilin' (p.exceptional i) (p.exceptional i) = -1 := by
  simp only [exceptional]
  rw [← p.fan.reduce_exceptional_unit, ← p.fan.fullGram_toBilin'_reduce, Matrix.toBilin'_single]
  simp [Fan.fullGram]

/-- The canonical class has coefficient minus one on every toric generator and
coefficient one on every interior exceptional generator. -/
theorem canonicalClass_eq_reduce (p : PresentationShape) :
    p.canonicalClass = p.fan.reduce p.labels.size
      (Sum.elim (fun _ => -1) (fun _ => 1)) := by
  simp only [canonicalClass, boundaryClass_eq_reduce, ← map_sum, ← map_neg]
  congr 1
  funext k
  cases k with
  | inl u => simp [Pi.single_apply]
  | inr i => simp [eq_comm]

/-- Subtract common boundary factors, keeping the actual exceptional coefficients. -/
theorem interpolation_decomposition (p : PresentationShape)
    (a b : Fin p.fan.rays.size → ℤ) (m t : Fin p.labels.size → ℤ) :
    p.fan.reduce p.labels.size (Sum.elim a (fun i => -m i)) =
      p.fan.reduce p.labels.size (Sum.elim (fun u => a u - b u) (fun i => -t i)) +
        (∑ u, b u • p.boundaryClass u) + ∑ i, (b p.labels[i] + t i - m i) • p.exceptional i := by
  rw [show (∑ u, b u • p.boundaryClass u) = p.fan.reduce p.labels.size (∑ u, b u • p.boundaryCoefficients u) by
    simp only [boundaryClass_eq_reduce, map_sum, map_smul]]
  rw [show (∑ i, (b p.labels[i] + t i - m i) • p.exceptional i) =
      p.fan.reduce p.labels.size (∑ i, (b p.labels[i] + t i - m i) • Pi.single (.inr i) 1) by
    simp only [exceptional, map_sum, map_smul, p.fan.reduce_exceptional_unit]]
  rw [← map_add, ← map_add]
  congr 1
  funext k
  cases k with
  | inl u =>
    simp [Pi.single_apply]
  | inr i =>
    simp [Pi.single_apply, eq_comm]
    ring

/-- The intersection with an interior exceptional class is the weight on its supporting ray. -/
theorem weightedBoundary_pair_exceptional_eq (p : PresentationShape)
    (i : Fin p.labels.size) :
    (p.fan.gram p.labels.size).toBilin' p.weightedBoundary (p.exceptional i) =
      (p.cycle.vertices[p.rayOfVertex.symm p.labels[i]].weight : ℤ) := by
  let j := p.rayOfVertex.symm p.labels[i]
  have hj : p.labels[i] = p.rayOfVertex j := (p.rayOfVertex.apply_symm_apply _).symm
  simp only [weightedBoundary, map_sum, LinearMap.sum_apply, map_smul,
    LinearMap.smul_apply, boundaryClass_pairing_exceptional, hj,
    Equiv.apply_eq_iff_eq, smul_eq_mul, mul_ite, mul_zero, mul_one,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true, Equiv.symm_apply_apply]

/-- The weighted boundary meets each interior exceptional class positively. -/
theorem weightedBoundary_pair_exceptional (p : PresentationShape)
    (i : Fin p.labels.size) :
    0 < (p.fan.gram p.labels.size).toBilin' p.weightedBoundary (p.exceptional i) := by
  rw [p.weightedBoundary_pair_exceptional_eq]
  exact Int.natCast_pos.mpr (p.cycle.weight_pos (List.getElem_mem (Fin.isLt _)))

end ClusterFactorization.PresentationShape

namespace ClusterFactorization.Fan

open Matrix

/-- Pairing with an interior exceptional generator is the negative of its coordinate. -/
theorem gram_pairing_label (f : Fan) (r : ℕ) (x : f.Coordinates r) (i : Fin r) :
    (f.gram r).toBilin' x (Pi.single (.inr i) 1) = -x (.inr i) := by
  have hsym := Matrix.isSymm_toBilin'_iff_isSymm.mpr (f.gram_isSymm r)
  let a (j : Fin f.rays.size) := (f.expand r x) (.inl j)
  let e (j : Fin r) := x (.inr j)
  have hx : f.expand r x = Sum.elim a e := by
    funext j
    cases j <;> rfl
  conv_lhs => rw [hsym.eq, ← f.reduce_exceptional_unit r i, ← f.reduce_expand r x, ← f.fullGram_toBilin'_reduce]
  rw [Matrix.toBilin'_apply', hx]
  simp only [dotProduct, Pi.single_apply, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    PresentationShape.gram_exceptional_row]
  rfl

end ClusterFactorization.Fan

namespace ClusterFactorization.PresentationShape

open Matrix

/-- The canonical class is characteristic for the auxiliary integral Gram form. -/
theorem canonicalClass_isCharacteristic (p : PresentationShape) :
    (p.fan.gram p.labels.size).toBilin'.IsCharacteristic p.canonicalClass := by
  let f := p.fan
  let r := p.labels.size
  let B := (f.gram r).toBilin'
  have symm : B.IsSymm := isSymm_toBilin'_iff_isSymm.mpr (f.gram_isSymm r)
  have modTwo (a : ℤ) : (2 : ℤ) ∣ a ^ 2 - a := by
    rw [show a ^ 2 - a = a * (a - 1) by ring]
    exact even_iff_two_dvd.mp (Int.even_mul_pred_self a)
  apply (symm.isCharacteristic_iff_forall_basis modTwo (Pi.basisFun ℤ _)).mpr
  intro j
  rw [Pi.basisFun_apply]
  let u := f.basisIndex r j
  let free : f.Generators r := Pi.single u 1
  have red : f.reduce r free = Pi.single j 1 := by
    change f.reduce r (Pi.single (f.basisIndex r j) 1) = _
    rw [← f.expand_single, f.reduce_expand]
  have rev : (f.fullGram r).toBilin'.IsSymm :=
    isSymm_toBilin'_iff_isSymm.mpr (f.fullGram_isSymm r)
  have canonical :
      B p.canonicalClass (Pi.single j 1) =
        (f.fullGram r *ᵥ Sum.elim (fun _ => -1) (fun _ => 1)) u := by
    rw [← red, p.canonicalClass_eq_reduce, ← f.fullGram_toBilin'_reduce, rev.eq,
      Matrix.toBilin'_apply']
    simp [free, dotProduct, Pi.single_apply]
    rfl
  rw [canonical]
  cases j with
  | inl j =>
    change (2 : ℤ) ∣ (f.fullGram r *ᵥ Sum.elim (fun _ => -1) (fun _ => 1)) (.inl j.val) -
      B (Pi.single (.inl j) 1) (Pi.single (.inl j) 1)
    rw [gram_toric_row, ← f.toricBoundary_remaining r j, f.toricBoundary_square]
    refine ⟨f.wallCoefficient j.val - 1, ?_⟩
    ring
  | inr i =>
    change (2 : ℤ) ∣ (f.fullGram r *ᵥ Sum.elim (fun _ => -1) (fun _ => 1)) (.inr i) -
      (f.gram r).toBilin' (Pi.single (.inr i) 1) (Pi.single (.inr i) 1)
    rw [gram_exceptional_row, f.gram_pairing_label]
    simp

end ClusterFactorization.PresentationShape
