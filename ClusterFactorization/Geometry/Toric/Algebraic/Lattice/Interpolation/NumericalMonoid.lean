/-
Copyright (c) 2026 The ClusterFactorization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ClusterFactorization contributors
-/

module

public import ClusterFactorization.Geometry.Toric.Algebraic.Lattice.Interpolation.Basic
public import ClusterFactorization.Geometry.Toric.Algebraic.Lattice.Boundary.NumericalMonoid

import Mathlib.Data.Rat.Cast.Order

/-! # Finite jets and the dual cone of the boundary and interior marks -/

public section

namespace ClusterFactorization.Descent

open Polynomial
open scoped Classical

variable (p : PresentationShape) (a : Fin p.fan.rays.size → ℤ) (d : ℕ)

local notation "Rays" => Fin p.fan.rays.size
local notation "Labels" => Fin p.labels.size
local notation "Exponents" => admittedMonomials p.fan a d

private def chartNormal (u : Rays) (i : Exponents) : ℕ :=
  normalExponent (a u) p.fan.rays[u] (planeExponent i.val)

private def chartTangent (u : Rays) (i : Exponents) : ℕ :=
  chartNormal p a d ((finRotate _).symm u) i

private theorem chartNormal_cast (u : Rays) (i : Exponents) :
    (chartNormal p a d u i : ℤ) = a u + rayDet (planeExponent i.val) p.fan.rays[u] :=
  Int.toNat_of_nonneg (mem_admittedMonomials.mp i.property u)

private theorem chart_injective (u : Rays) :
    Function.Injective (fun i : Exponents => (chartNormal p a d u i, chartTangent p a d u i)) := by
  let prev := (finRotate p.fan.rays.size).symm u
  have det : rayDet p.fan.rays[prev] p.fan.rays[u] = 1 := by
    simpa only [prev, Equiv.apply_symm_apply] using p.fan.smoothCycle.det_succ prev
  have adm (i : Exponents) :
      0 ≤ a u + rayDet (planeExponent i.val) p.fan.rays[u] ∧
        0 ≤ a prev + rayDet (planeExponent i.val) p.fan.rays[prev] :=
    ⟨mem_admittedMonomials.mp i.property u, mem_admittedMonomials.mp i.property prev⟩
  have eq (i : Exponents) :
      chartTangent p a d u i =
        (a prev - rayDet p.fan.rays[prev] (planeExponent i.val)).toNat := by
    change (a prev + rayDet (planeExponent i.val) p.fan.rays[prev]).toNat = _
    rw [rayDet_flip (planeExponent i.val) p.fan.rays[prev], ← sub_eq_add_neg]
  simp only [eq]
  exact chart_exponents_injective (fun i : Exponents => planeExponent i.val)
    ((planeExponent_injective d).comp Subtype.val_injective) _ _ det _ _ adm

/-- After removing the leading boundary powers, the finite jets supply a class
nonnegative on every mark. The removed boundary and interior powers are
nonnegative multiples of the corresponding marked classes. -/
theorem interpolation_mem_numericalMonoid (m : Labels → ℤ)
    (budget : 2 * (Finset.univ \ admittedMonomials p.fan a d).card +
      ∑ i, (m i).toNat * ((m i).toNat + 1) < (d + 1) * (d + 2)) :
    p.fan.reduce p.labels.size (Sum.elim a (fun i => -m i)) ∈ p.numericalMonoid := by
  let point (i : Labels) : ℚ := (i.val : ℚ) + 1
  have distinct : Function.Injective point := by
    intro i j eq
    apply Fin.ext
    apply Nat.cast_injective (R := ℚ)
    exact add_right_cancel eq
  have point_ne (i : Labels) : point i ≠ 0 :=
    (add_pos_of_nonneg_of_pos (Nat.cast_nonneg i.val) zero_lt_one).ne'
  obtain ⟨c, nonzero, jets⟩ := exists_interpolation_coefficients p a d point
    (fun i => (m i).toNat) budget
  let support : Finset Exponents := Finset.univ.filter (fun i => c i ≠ 0)
  have support_ne : support.Nonempty := by
    obtain ⟨i, hi⟩ := nonzero
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
  let b (u : Rays) : ℕ :=
    (support.image (chartNormal p a d u)).min' (support_ne.image _)
  let a₀ (u : Rays) : ℤ := a u - b u
  let t (i : Labels) : ℕ := (m i - b p.labels[i]).toNat
  have wall (u : Rays) (i : Exponents) (hi : c i ≠ 0) :
      0 ≤ a₀ u + rayDet (planeExponent i.val) p.fan.rays[u] := by
    have member : i ∈ support := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩
    have minimum : b u ≤ chartNormal p a d u i :=
      Finset.min'_le (support.image (chartNormal p a d u)) _ (Finset.mem_image_of_mem _ member)
    have cast := chartNormal_cast p a d u i
    dsimp only [a₀]
    omega
  have leading (u : Rays) (i : Exponents) (hi : chartNormal p a d u i = b u) :
      a₀ u + rayDet (planeExponent i.val) p.fan.rays[u] = 0 := by
    have cast := chartNormal_cast p a d u i
    rw [hi] at cast
    dsimp only [a₀]
    omega
  have bound (u : Rays) :
      (∑ i with p.labels[i] = u, (t i : ℤ)) ≤
        a₀ ((finRotate p.fan.rays.size).symm u) + a₀ (finRotate _ u) - p.fan.wallCoefficient u * a₀ u := by
    let prev := (finRotate p.fan.rays.size).symm u
    let next := finRotate p.fan.rays.size u
    let normal := chartNormal p a d u
    let tangent := chartTangent p a d u
    let P := (chartPolynomial normal tangent c).coeff (b u)
    obtain ⟨j, in_support, first⟩ := Finset.mem_image.mp (Finset.min'_mem _ (support_ne.image normal))
    have P_ne : P ≠ 0 := by
      have coefficient := chartPolynomial_coeff_at normal tangent (chart_injective p a d u) c j
      change normal j = b u at first
      rw [first] at coefficient
      change P.coeff (tangent j) = c j at coefficient
      exact fun zero => (Finset.mem_filter.mp in_support).2 (by
        rw [← coefficient, zero, Polynomial.coeff_zero])
    let J := {i : Labels // p.labels[i] = u}
    have order (i : J) : t i.val ≤ P.rootMultiplicity (point i.val) := by
      have hjet : chartJets normal tangent (point i.val) (m i.val).toNat c = 0 := by
        have hn : normal =
            (fun z : Exponents => normalExponent (a u) p.fan.rays[u] (planeExponent z.val)) := rfl
        have ht : tangent =
            (fun z : Exponents => tangentExponent (a prev) p.fan.rays[prev] (planeExponent z.val)) := rfl
        rw [hn, ht]
        simpa only [labelJets, i.property, prev] using jets i.val
      obtain ⟨j, hj, hj_eq⟩ := chartExpansion_support_of_slice normal tangent (point i.val) c (b u) P_ne
      have lower := chartExpansion_totalDegree_ge normal tangent (point i.val) _ c hjet j hj
      rw [hj_eq] at lower
      dsimp only [t, P]
      rw [i.property]
      omega
    have roots := sum_boundary_rootMultiplicity_le P (fun i : J => point i.val)
      (fun i j eq => Subtype.ext (distinct eq)) (fun i => point_ne i.val)
    have sum_le := (Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => order i)).trans roots
    have left : rayDet p.fan.rays[prev] p.fan.rays[u] = 1 := by
      simpa only [prev, Equiv.apply_symm_apply] using p.fan.smoothCycle.det_succ prev
    have right : rayDet p.fan.rays[u] p.fan.rays[next] = 1 := p.fan.smoothCycle.det_succ u
    have endpoints (k : ℕ) (hk : k ∈ P.support) :
        (b prev : ℤ) ≤ k ∧ (k : ℤ) ≤ a prev + a₀ next - p.fan.wallCoefficient u * a₀ u := by
      obtain ⟨i, hn, ht, hc⟩ := chartPolynomial_support normal tangent c (b u) k hk
      obtain ⟨lo, hi⟩ := boundary_exponent_interval _ _ _ (planeExponent i.val) _ _ _ left right
        (leading u i hn) (wall prev i hc) (wall next i hc)
      have cast := chartNormal_cast p a d prev i
      change chartNormal p a d prev i = k at ht
      rw [ht, rayDet_flip (planeExponent i.val) p.fan.rays[prev]] at cast
      change p.fan.wallCoefficient u * a₀ u - a₀ next ≤ _ at lo
      have nonnegative := wall prev i hc
      rw [rayDet_flip (planeExponent i.val) p.fan.rays[prev]] at nonnegative
      dsimp only [a₀] at nonnegative
      exact ⟨by omega, by omega⟩
    have low := (endpoints _ (Polynomial.natTrailingDegree_mem_support_of_ne_zero P_ne)).1
    have high := (endpoints _ (Polynomial.natDegree_mem_support_of_ne_zero P_ne)).2
    have degree := P.natTrailingDegree_le_natDegree
    rw [← Finset.sum_subtype_eq_sum_filter (s := Finset.univ), Finset.subtype_univ, ← Nat.cast_sum]
    change ((∑ i : J, t i.val : ℕ) : ℤ) ≤ a₀ prev + a₀ next - p.fan.wallCoefficient u * a₀ u
    rw [show a₀ prev = a prev - b prev from rfl]
    omega
  let C := p.fan.reduce p.labels.size (Sum.elim a₀ (fun i => -(t i : ℤ)))
  have symm := Matrix.isSymm_toBilin'_iff_isSymm.mpr (p.fan.gram_isSymm p.labels.size)
  have dual : C ∈ p.numericalMonoid := by
    apply p.mem_numericalMonoid_of_pairing_nonneg
    intro j
    cases j with
    | inl u =>
      rw [p.latticeMark_boundary, symm.eq, p.boundaryClass_pairing_reduce, Finset.sum_neg_distrib,
        ← sub_eq_add_neg]
      exact sub_nonneg.mpr (bound u)
    | inr i =>
      rw [p.latticeMark_exceptional]
      change 0 ≤ (p.fan.gram p.labels.size).toBilin' C (Pi.single (.inr i) 1)
      rw [p.fan.gram_pairing_label]
      dsimp only [C]
      rw [Fan.reduce_label_apply]
      simp
  rw [p.interpolation_decomposition a (fun u => (b u : ℤ)) m (fun i => (t i : ℤ))]
  apply p.numericalMonoid.add_mem (p.numericalMonoid.add_mem dual ?_) ?_
  · apply p.numericalMonoid.sum_mem
    intro u _
    rw [natCast_zsmul]
    exact p.numericalMonoid.nsmul_mem (p.boundaryClass_mem_numericalMonoid u) _
  · apply p.numericalMonoid.sum_mem
    intro i _
    have nonneg : 0 ≤ (b p.labels[i] : ℤ) + (t i : ℤ) - m i := by
      dsimp only [t]
      omega
    rw [← Int.toNat_of_nonneg nonneg, natCast_zsmul]
    exact p.numericalMonoid.nsmul_mem (p.exceptional_mem_numericalMonoid i) _

end ClusterFactorization.Descent
