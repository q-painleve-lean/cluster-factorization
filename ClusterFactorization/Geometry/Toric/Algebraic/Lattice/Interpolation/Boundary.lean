/-
Copyright (c) 2026 The ClusterFactorization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ClusterFactorization contributors
-/

module

public import ClusterFactorization.Geometry.Toric.Algebraic.Fan.Basic
public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Algebra.Polynomial.Taylor

/-! # Bounding label orders on a one-variable boundary restriction -/

public section

namespace ClusterFactorization.Descent

open Polynomial
open scoped LaurentPolynomial

/-- Restricting a vanishing two-variable jet to the normal coordinate zero retains
all required Taylor vanishing in the tangent coordinate. -/
theorem jet_order_le_boundary_rootMultiplicity {K : Type*} [Field K]
    (localPoly : Polynomial (Polynomial K)) (point : K) (order : ℕ)
    (boundary_nonzero : localPoly.coeff 0 ≠ 0)
    (vanishing : ∀ i j : ℕ, i + j < order →
      (Polynomial.taylor point (localPoly.coeff i)).coeff j = 0) :
    order ≤ (localPoly.coeff 0).rootMultiplicity point := by
  rw [Polynomial.rootMultiplicity_eq_natTrailingDegree, ← Polynomial.taylor_apply]
  exact Polynomial.le_natTrailingDegree ((Polynomial.taylor_eq_zero point (localPoly.coeff 0)).not.mpr boundary_nonzero)
    (fun j hj => vanishing 0 j (by simpa using hj))

/-- The root multiplicities at distinct nonzero points are bounded by the width of the
polynomial support. A possible root at zero consumes the trailing degree. -/
theorem sum_boundary_rootMultiplicity_le {K : Type*} [Field K] {I : Type*} [Fintype I]
    (p : K[X]) (point : I → K) (distinct : Function.Injective point)
    (nonzero : ∀ i, point i ≠ 0) :
    (∑ i, p.rootMultiplicity (point i)) ≤ p.natDegree - p.natTrailingDegree := by
  classical
  let points := Finset.univ.image point
  have hz : (0 : K) ∉ points := by
    simp [points, nonzero]
  have hpoints : (∑ a ∈ points, p.rootMultiplicity a) = ∑ i, p.rootMultiplicity (point i) :=
    Finset.sum_image (fun _ _ _ _ eq => distinct eq)
  let all := insert 0 points ∪ p.roots.toFinset
  have hsubset : insert 0 points ⊆ all := Finset.subset_union_left (s₂ := p.roots.toFinset)
  have hsum : ∑ a ∈ all, p.rootMultiplicity a = p.roots.card := by
    simp only [← Polynomial.count_roots]
    exact Multiset.sum_count_eq_card (fun a ha => Finset.mem_union_right _
      (Multiset.mem_toFinset.mpr ha))
  have hbound := Finset.sum_le_sum_of_subset_of_nonneg hsubset
    (f := fun a => p.rootMultiplicity a) (fun _ _ _ => Nat.zero_le _)
  rw [Finset.sum_insert hz, hpoints, Polynomial.rootMultiplicity_eq_natTrailingDegree',
    hsum] at hbound
  have hdegree := p.card_roots'
  omega

private theorem shifted_coeff {K : Type*} [Field K] (f : K[T;T⁻¹]) (n e : ℤ) :
    (f * LaurentPolynomial.T n).coeff (e + n) = f.coeff e := by
  change (f * AddMonoidAlgebra.single n (1 : K)).coeff (e + n) = _
  rw [AddMonoidAlgebra.coeff_mul_single_apply, add_assoc, add_neg_cancel, add_zero, mul_one]

/-- Clearing negative exponents gives an ordinary polynomial. The sum of its root
multiplicities at distinct nonzero boundary points is bounded by the original Laurent
exponent interval, for every such polynomial representative. -/
theorem sum_laurent_boundary_rootMultiplicity_le {K : Type*} [Field K]
    {I : Type*} [Fintype I] (f : K[T;T⁻¹]) (p : K[X]) (n lo hi : ℤ)
    (repr : p.toLaurent = f * LaurentPolynomial.T n)
    (bounds : ∀ e ∈ f.coeff.support, lo ≤ e ∧ e ≤ hi)
    (point : I → K) (distinct : Function.Injective point) (nonzero : ∀ i, point i ≠ 0) :
    (∑ i, p.rootMultiplicity (point i)) ≤ (hi - lo).toNat := by
  by_cases hp : p = 0
  · simp [hp]
  have hs (i : ℕ) (hi : i ∈ p.support) : (i : ℤ) - n ∈ f.coeff.support := by
    have hLaurent : (i : ℤ) ∈ p.toLaurent.coeff.support := by
      rw [LaurentPolynomial.support_coeff_toLaurent]
      exact Finset.mem_map.mpr ⟨i, hi, rfl⟩
    rw [Finsupp.mem_support_iff, repr] at hLaurent
    rw [Finsupp.mem_support_iff, ← shifted_coeff f n ((i : ℤ) - n), sub_add_cancel]
    exact hLaurent
  have hu := (bounds _ (hs _ (Polynomial.natDegree_mem_support_of_ne_zero hp))).2
  have hl := (bounds _ (hs _ (Polynomial.natTrailingDegree_mem_support_of_ne_zero hp))).1
  have hsum := sum_boundary_rootMultiplicity_le p point distinct nonzero
  have horder := p.natTrailingDegree_le_natDegree
  omega

/-- On the leading face for a ray, the two neighboring inequalities put the tangent
exponent in an interval whose length is the toric intersection with that ray. -/
theorem boundary_exponent_interval (prev u next h : ℤ × ℤ) (aPrev a aNext : ℤ)
    (left : rayDet prev u = 1) (right : rayDet u next = 1)
    (leading : a + rayDet h u = 0)
    (lower : 0 ≤ aPrev + rayDet h prev) (upper : 0 ≤ aNext + rayDet h next) :
    rayDet prev next * a - aNext ≤ rayDet prev h ∧ rayDet prev h ≤ aPrev := by
  have hwall := congrArg (rayDet h) (rayNeighbors_eq_smul prev u next left right)
  have hscale : rayDet h (rayDet prev next • u) = rayDet prev next * rayDet h u := by
    generalize rayDet prev next = b
    simp only [rayDet, Matrix.det_fin_two_of, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ring
  rw [rayDet_add_right, hscale, rayDet_flip h prev, show rayDet h u = -a by omega, mul_neg] at hwall
  rw [rayDet_flip h prev] at lower
  omega

/-- For a nonzero leading-face restriction, any orders bounded by its root multiplicities
sum to at most the toric intersection with the ray. -/
theorem sum_label_orders_le_wall {K : Type*} [Field K] {I : Type*} [Fintype I]
    (prev u next : ℤ × ℤ) (aPrev a aNext : ℤ)
    (left : rayDet prev u = 1) (right : rayDet u next = 1)
    (f : K[T;T⁻¹]) (p : K[X]) (n : ℤ) (repr : p.toLaurent = f * LaurentPolynomial.T n)
    (nonempty : f.coeff.support.Nonempty)
    (face : ∀ e ∈ f.coeff.support, ∃ h : ℤ × ℤ, rayDet prev h = e ∧
      a + rayDet h u = 0 ∧ 0 ≤ aPrev + rayDet h prev ∧ 0 ≤ aNext + rayDet h next)
    (point : I → K) (distinct : Function.Injective point) (nonzero : ∀ i, point i ≠ 0)
    (order : I → ℕ) (order_le : ∀ i, order i ≤ p.rootMultiplicity (point i)) :
    (↑(∑ i, order i) : ℤ) ≤ aPrev + aNext - rayDet prev next * a := by
  let lo := rayDet prev next * a - aNext
  have bounds : ∀ e ∈ f.coeff.support, lo ≤ e ∧ e ≤ aPrev := by
    intro e he
    obtain ⟨h, rfl, hlead, hleft, hright⟩ := face e he
    exact boundary_exponent_interval prev u next h aPrev a aNext left right hlead hleft hright
  obtain ⟨e, he⟩ := nonempty
  have hwidth : 0 ≤ aPrev - lo := sub_nonneg.mpr ((bounds e he).1.trans (bounds e he).2)
  have hsum := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => order_le i)
  have hroot := sum_laurent_boundary_rootMultiplicity_le f p n lo aPrev repr bounds point distinct nonzero
  have hcast : (↑(aPrev - lo).toNat : ℤ) = aPrev - lo := Int.toNat_of_nonneg hwidth
  dsimp [lo] at hcast
  omega

end ClusterFactorization.Descent
