/-
Copyright (c) 2026 The ClusterFactorization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ClusterFactorization contributors
-/

module

public import ClusterFactorization.Algebra.MvPolynomial.Laurent.Valuation.Polynomial

import Mathlib.Algebra.MonoidAlgebra.MapDomain

/-! # Boundary orders on Laurent polynomials -/

public section

noncomputable section

namespace ClusterFactorization.LaurentChart

open TauCeti
open scoped WithZero

variable {K : Type*} [Field K]

private def naturalExponents : (Option Unit →₀ ℕ) ↪ (Option Unit →₀ ℤ) :=
  ⟨Finsupp.mapRange Nat.cast Nat.cast_zero,
    Finsupp.mapRange_injective Nat.cast Nat.cast_zero Nat.cast_injective⟩

private theorem mem_support_toLaurent (p : MvPolynomial (Option Unit) K)
    (a : Option Unit →₀ ℤ) :
    a ∈ (MvPolynomial.toLaurent p).coeff.support ↔
      ∃ b ∈ p.support, naturalExponents b = a := by
  rw [MvPolynomial.toLaurent_apply, AddMonoidAlgebra.coeff_mapDomain]
  change a ∈ (Finsupp.mapDomain naturalExponents (AddMonoidAlgebra.coeff p)).support ↔ _
  rw [Finsupp.support_mapDomain_embedding, Finset.mem_map]
  rfl

private theorem mem_support_polynomial_with_shift
    (f : LaurentRing K (Option Unit)) (p : MvPolynomial (Option Unit) K) (shift : Option Unit →₀ ℤ)
    (h : f * AddMonoidAlgebra.single shift 1 = MvPolynomial.toLaurent p) (a : Option Unit →₀ ℤ) :
    a ∈ f.coeff.support ↔ ∃ b ∈ p.support, naturalExponents b = a + shift := by
  rw [← mem_support_toLaurent, ← h, Finsupp.mem_support_iff, Finsupp.mem_support_iff,
    AddMonoidAlgebra.coeff_mul_single_add, mul_one]

private theorem support_nonempty (f : LaurentRing K (Option Unit)) (hf : f ≠ 0) :
    f.coeff.support.Nonempty :=
  Finsupp.support_nonempty_iff.mpr (fun eq => hf (AddMonoidAlgebra.coeff_eq_zero.mp eq))

/-- The least normal exponent among the nonzero Laurent coefficients. -/
def leastNormalExponent (f : LaurentRing K (Option Unit)) (hf : f ≠ 0) : ℤ :=
  (f.coeff.support.image (fun m => m none)).min' ((support_nonempty f hf).image _)

theorem leastNormalExponent_eq_min' (f : LaurentRing K (Option Unit)) (hf : f ≠ 0)
    (nonempty : (f.coeff.support.image (fun m => m none)).Nonempty) :
    leastNormalExponent f hf = (f.coeff.support.image (fun m => m none)).min' nonempty := (rfl)

/-- A monomial in the Laurent support has normal exponent at least the boundary order. -/
theorem leastNormalExponent_le {f : LaurentRing K (Option Unit)} {hf : f ≠ 0}
    {m : Option Unit →₀ ℤ} (mem : m ∈ f.coeff.support) :
    leastNormalExponent f hf ≤ m none :=
  Finset.min'_le _ _ (Finset.mem_image.mpr ⟨m, mem, rfl⟩)

/-- Some exponent of a nonzero Laurent coefficient attains the minimum. -/
theorem exists_leastNormalExponent (f : LaurentRing K (Option Unit)) (hf : f ≠ 0) :
    ∃ m ∈ f.coeff.support, m none = leastNormalExponent f hf :=
  Finset.mem_image.mp (Finset.min'_mem _ _)

private theorem exponent_comparison
    (f : LaurentRing K (Option Unit)) (hf : f ≠ 0) (p : MvPolynomial (Option Unit) K) (hp : p ≠ 0)
    (shift : Option Unit →₀ ℤ) (h : f * AddMonoidAlgebra.single shift 1 = MvPolynomial.toLaurent p) :
    ((p.support.image (fun m => m none)).min'
      ((MvPolynomial.support_nonempty.mpr hp).image (fun m => m none)) : ℕ) =
      (leastNormalExponent f hf + shift none : ℤ) := by
  let n := (p.support.image (fun m => m none)).min' ((MvPolynomial.support_nonempty.mpr hp).image _)
  change (n : ℤ) = _
  let corresponds := mem_support_polynomial_with_shift f p shift h
  have coordinate (b : Option Unit →₀ ℕ) : naturalExponents b none = (b none : ℤ) := (rfl)
  apply le_antisymm
  · obtain ⟨a, ha, attained⟩ := exists_leastNormalExponent f hf
    obtain ⟨b, hb, eq⟩ := (corresponds a).mp ha
    have coordinateEq := congrArg (fun x : Option Unit →₀ ℤ => x none) eq
    simp only [coordinate, Finsupp.add_apply] at coordinateEq
    have least : n ≤ b none := Finset.min'_le _ _ (Finset.mem_image.mpr ⟨b, hb, rfl⟩)
    omega
  · obtain ⟨b, hb, attained⟩ : ∃ b ∈ p.support, b none = n :=
      Finset.mem_image.mp (Finset.min'_mem _ _)
    let a := naturalExponents b - shift
    have ha : a ∈ f.coeff.support := (corresponds a).mpr ⟨b, hb, (sub_add_cancel _ _).symm⟩
    have least := leastNormalExponent_le (hf := hf) ha
    have coordinateEq : a none = (b none : ℤ) - shift none := by
      rw [show a none = naturalExponents b none - shift none from rfl, coordinate]
    omega

/-- The boundary valuation of any nonzero Laurent polynomial reads the least normal exponent. -/
theorem boundaryValuation_laurent (f : LaurentRing K (Option Unit)) (hf : f ≠ 0) :
    boundaryValuation (K := K) (algebraMap (LaurentRing K (Option Unit)) _ f) =
      WithZero.exp (-leastNormalExponent f hf) := by
  obtain ⟨n, p, shifted, _⟩ := LaurentRing.exists_mul_toLaurent_monomial f
  rw [MvPolynomial.toLaurent_monomial] at shifted
  let shift := naturalExponents n
  change f * AddMonoidAlgebra.single shift 1 = _ at shifted
  have hp : p ≠ 0 := by
    intro zero
    rw [zero, map_zero] at shifted
    exact (mul_ne_zero hf (AddMonoidAlgebra.single_ne_zero.mpr one_ne_zero)) shifted
  have difference := exponent_comparison f hf p hp shift shifted
  have value := boundaryValuation_toLaurent p hp
  rw [← shifted, map_mul, map_mul, boundaryValuation_single shift 1 one_ne_zero,
    Int.ofNat_eq_natCast, difference] at value
  apply mul_right_cancel₀ (WithZero.exp_ne_zero (a := -(shift none)))
  rw [value, ← WithZero.exp_add, neg_add]

/-- A Laurent polynomial has at least its boundary order at a nonzero interior center. -/
theorem centerValuation_le_boundaryValuation (t₀ : K) (ht : t₀ ≠ 0)
    (f : LaurentRing K (Option Unit)) :
    centerValuation t₀ (algebraMap (LaurentRing K (Option Unit)) _ f) ≤
      boundaryValuation (K := K) (algebraMap (LaurentRing K (Option Unit)) _ f) := by
  by_cases hf : f = 0
  · simp [hf]
  rw [boundaryValuation_laurent f hf]
  have sum : (∑ m ∈ f.coeff.support, AddMonoidAlgebra.single m (f.coeff m)) = f := by
    simpa only [Finsupp.sum] using AddMonoidAlgebra.sum_coeff_single f
  conv_lhs => rw [← sum]
  rw [map_sum]
  apply (centerValuation t₀).map_sum_le
  intro m mem
  rw [centerValuation_single _ ht _ _ (Finsupp.mem_support_iff.mp mem), WithZero.exp_le_exp]
  exact neg_le_neg (leastNormalExponent_le (hf := hf) mem)

end ClusterFactorization.LaurentChart
