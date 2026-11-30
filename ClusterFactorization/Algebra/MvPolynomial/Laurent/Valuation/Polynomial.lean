/-
Copyright (c) 2026 The ClusterFactorization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ClusterFactorization contributors
-/

module

public import ClusterFactorization.Algebra.MvPolynomial.Laurent.Valuation.Chart

import Mathlib.Algebra.Polynomial.Div
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finsupp.Option

/-! # Orders of polynomial expressions in the Laurent charts -/

public section

noncomputable section

namespace ClusterFactorization.LaurentChart

open TauCeti
open scoped WithZero
open IsDedekindDomain.HeightOneSpectrum

variable {K : Type*} [Field K]

private theorem polynomial_valuation (p : Polynomial (RatFunc K)) (n : ℕ)
    (lower : ∀ i < n, p.coeff i = 0) (exact_order : p.coeff n ≠ 0) :
    (Polynomial.idealX (RatFunc K)).valuation (RatFunc (RatFunc K))
      (algebraMap (Polynomial (RatFunc K)) _ p) = WithZero.exp (-(n : ℤ)) := by
  obtain ⟨q, hq⟩ := Polynomial.X_pow_dvd_iff.mpr lower
  have notDvd : ¬ (Polynomial.X : Polynomial (RatFunc K)) ∣ q := by
    rintro ⟨g, he⟩
    have hd : (Polynomial.X : Polynomial (RatFunc K)) ^ (n + 1) ∣ p :=
      ⟨g, by rw [hq, he, pow_succ, mul_assoc]⟩
    exact exact_order (Polynomial.X_pow_dvd_iff.mp hd n (Nat.lt_succ_self n))
  have constantValue : (Polynomial.idealX (RatFunc K)).intValuation q = 1 := by
    apply le_antisymm (intValuation_le_one _ _)
    apply le_of_not_gt
    rwa [intValuation_lt_one_iff_mem, Polynomial.idealX_span, Ideal.mem_span_singleton]
  rw [hq, map_mul, map_mul, map_pow, map_pow, RatFunc.algebraMap_X, Polynomial.valuation_X_eq_neg_one,
    valuation_of_algebraMap, constantValue, mul_one]
  simp

private def weight (w : ℕ) (m : Option Unit →₀ ℕ) : ℕ :=
  m none + w * m (some ())

private def weightedPolynomial (w : ℕ) :
    MvPolynomial (Option Unit) K →ₐ[K] Polynomial (RatFunc K) :=
  MvPolynomial.aeval fun i => i.elim Polynomial.X (fun _ =>
    Polynomial.C RatFunc.X * Polynomial.X ^ w)

private theorem weightedPolynomial_monomial (w : ℕ) (m : Option Unit →₀ ℕ) (c : K) :
    weightedPolynomial w (MvPolynomial.monomial m c) =
      Polynomial.monomial (weight w m)
        (algebraMap K (RatFunc K) c * RatFunc.X ^ m (some ())) := by
  rw [weightedPolynomial, MvPolynomial.aeval_monomial,
    Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fintype.prod_option]
  simp only [Option.elim_none, Option.elim_some, Fintype.prod_unique, show (default : Unit) = () from rfl,
    Polynomial.algebraMap_apply, mul_pow, ← map_pow, ← pow_mul, ← Polynomial.C_mul_X_pow_eq_monomial, weight]
  rw [pow_add, map_mul]
  ac_rfl

private theorem weightedPolynomial_coeff (w : ℕ) (p : MvPolynomial (Option Unit) K) (d : ℕ) :
    (weightedPolynomial w p).coeff d =
      ∑ m ∈ p.support.filter (fun m => weight w m = d),
        algebraMap K (RatFunc K) (p.coeff m) * RatFunc.X ^ m (some ()) := by
  conv_lhs => rw [p.as_sum]
  simp only [map_sum, Polynomial.finsetSum_coeff, weightedPolynomial_monomial, Polynomial.coeff_monomial_apply]
  rw [Finset.sum_filter]

private theorem weightedPolynomial_coeff_ne_zero (w : ℕ) (p : MvPolynomial (Option Unit) K) (d : ℕ) :
    (weightedPolynomial w p).coeff d ≠ 0 ↔ ∃ m ∈ p.support, weight w m = d := by
  let terms := p.support.filter (fun m => weight w m = d)
  let P : Polynomial K := ∑ m ∈ terms, Polynomial.monomial (m (some ())) (p.coeff m)
  have coeff : (weightedPolynomial w p).coeff d = algebraMap (Polynomial K) (RatFunc K) P := by
    rw [weightedPolynomial_coeff]
    simp [P, terms, ← Polynomial.C_mul_X_pow_eq_monomial, RatFunc.algebraMap_X, RatFunc.algebraMap_C]
  constructor
  · contrapose!
    intro empty
    have noTerms : terms = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro i hi
      exact empty i (Finset.mem_filter.mp hi).1 (Finset.mem_filter.mp hi).2
    rw [coeff]
    simp [P, noTerms]
  · rintro ⟨m, hm, degree⟩
    have present : m ∈ terms := Finset.mem_filter.mpr ⟨hm, degree⟩
    have unique (l : Option Unit →₀ ℕ) (ml : l ∈ terms) (same : l (some ()) = m (some ())) :
        l = m := by
      have eq : weight w l = weight w m := (Finset.mem_filter.mp ml).2.trans degree.symm
      simp only [weight, same, add_right_cancel_iff] at eq
      ext i
      cases i with
      | none => exact eq
      | some j => cases j; exact same
    have nonzero : P ≠ 0 := by
      intro zero
      have value : P.coeff (m (some ())) = p.coeff m := by
        simp only [P, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial_apply]
        rw [Finset.sum_eq_single m]
        · simp
        · intro l hl different
          rw [ite_eq_right (fun h => different (unique l hl h))]
        · exact fun hm' => (hm' present).elim
      rw [zero, Polynomial.coeff_zero] at value
      exact (MvPolynomial.mem_support_iff.mp hm) value.symm
    rw [coeff]
    simpa only [map_zero] using (IsFractionRing.injective (Polynomial K) (RatFunc K)).ne nonzero

private theorem weightedPolynomial_valuation (w : ℕ) (p : MvPolynomial (Option Unit) K)
    (hp : p ≠ 0) :
    (Polynomial.idealX (RatFunc K)).valuation (RatFunc (RatFunc K))
      (algebraMap (Polynomial (RatFunc K)) _ (weightedPolynomial w p)) =
      WithZero.exp (-((p.support.image (weight w)).min'
        ((MvPolynomial.support_nonempty.mpr hp).image (weight w)) : ℤ)) := by
  let n := (p.support.image (weight w)).min' ((MvPolynomial.support_nonempty.mpr hp).image (weight w))
  have present : n ∈ p.support.image (weight w) := Finset.min'_mem _ _
  apply polynomial_valuation
  · intro i hi
    by_contra hz
    obtain ⟨m, hm, hdegree⟩ := (weightedPolynomial_coeff_ne_zero w p i).mp hz
    exact Nat.not_le_of_gt hi (Finset.min'_le _ _ (Finset.mem_image.mpr ⟨m, hm, hdegree⟩))
  · exact (weightedPolynomial_coeff_ne_zero w p n).mpr (Finset.mem_image.mp present)

/-- Regard a polynomial in the normal variable and the tangent displacement from (t₀)
as a rational function of the two Laurent variables. -/
def centerPolynomial (t₀ : K) :
    MvPolynomial (Option Unit) K →ₐ[K] FractionRing (LaurentRing K (Option Unit)) :=
  MvPolynomial.aeval fun i => i.elim
    (algebraMap (LaurentRing K (Option Unit)) _ (LaurentRing.X none))
    (fun _ => algebraMap (LaurentRing K (Option Unit)) _ (LaurentRing.X (some ())) - algebraMap K _ t₀)

private def embedPolynomial (K : Type*) [Field K] : Polynomial (RatFunc K) →ₐ[K] RatFunc (RatFunc K) :=
  IsScalarTower.toAlgHom K _ _

private theorem centerEmbedding_centerPolynomial (t₀ : K) :
    (centerEmbedding t₀).comp (centerPolynomial t₀) = (embedPolynomial K).comp (weightedPolynomial 1) := by
  apply MvPolynomial.algHom_ext
  intro i
  cases i with
  | none =>
    simp [centerPolynomial, weightedPolynomial, centerEmbedding_X, embedPolynomial, RatFunc.algebraMap_X]
  | some j =>
    simp [centerPolynomial, weightedPolynomial, centerEmbedding_X, embedPolynomial, RatFunc.algebraMap_X,
      RatFunc.algebraMap_C]
    exact mul_comm _ _

private theorem boundaryEmbedding_toLaurent :
    boundaryEmbedding.comp
      ((IsScalarTower.toAlgHom K (LaurentRing K (Option Unit)) _).comp MvPolynomial.toLaurent) =
        (embedPolynomial K).comp (weightedPolynomial 0) := by
  apply MvPolynomial.algHom_ext
  intro i
  cases i <;>
    simp [weightedPolynomial, boundaryEmbedding_X, embedPolynomial, RatFunc.algebraMap_X, RatFunc.algebraMap_C]

/-- In the boundary chart, the valuation of a nonzero polynomial is the lowest normal degree. -/
theorem boundaryValuation_toLaurent (p : MvPolynomial (Option Unit) K) (hp : p ≠ 0) :
    boundaryValuation (K := K)
      (algebraMap (LaurentRing K (Option Unit)) _ (MvPolynomial.toLaurent p)) =
      WithZero.exp (-(Int.ofNat ((p.support.image (fun m => m none)).min'
        ((MvPolynomial.support_nonempty.mpr hp).image (fun m => m none))))) := by
  rw [boundaryValuation_apply]
  have comparison := DFunLike.congr_fun (boundaryEmbedding_toLaurent (K := K)) p
  change boundaryEmbedding (algebraMap (LaurentRing K (Option Unit)) _ (MvPolynomial.toLaurent p)) =
    algebraMap (Polynomial (RatFunc K)) (RatFunc (RatFunc K)) (weightedPolynomial 0 p) at comparison
  rw [comparison]
  have normal : weight 0 = fun m => m none := funext (fun _ => by simp [weight])
  simpa only [normal, Int.ofNat_eq_natCast] using weightedPolynomial_valuation 0 p hp

/-- At the center, the valuation in the normal variable and the tangent displacement is
the lowest total degree, with no cancellation in that degree. -/
theorem centerValuation_centerPolynomial (t₀ : K) (p : MvPolynomial (Option Unit) K) (hp : p ≠ 0) :
    centerValuation t₀ (centerPolynomial t₀ p) =
      WithZero.exp (-(Int.ofNat ((p.support.image (fun m => m none + m (some ()))).min'
        ((MvPolynomial.support_nonempty.mpr hp).image (fun m => m none + m (some ())))))) := by
  rw [centerValuation_apply]
  have comparison := DFunLike.congr_fun (centerEmbedding_centerPolynomial t₀) p
  change centerEmbedding t₀ (centerPolynomial t₀ p) =
    algebraMap (Polynomial (RatFunc K)) (RatFunc (RatFunc K)) (weightedPolynomial 1 p) at comparison
  rw [comparison]
  have total : weight 1 = fun m => m none + m (some ()) := funext (fun _ => by simp [weight])
  simpa only [total, Int.ofNat_eq_natCast] using weightedPolynomial_valuation 1 p hp

local notation "LaurentFunctionField" => FractionRing (LaurentRing K (Option Unit))

local notation "normalVariable" => algebraMap (LaurentRing K (Option Unit)) LaurentFunctionField (LaurentRing.X none)
local notation "tangentVariable" => algebraMap (LaurentRing K (Option Unit)) LaurentFunctionField (LaurentRing.X (some ()))

private theorem valuation_monomial {x : Option Unit → LaurentFunctionField}
    (v : Valuation LaurentFunctionField ℤᵐ⁰)
    (hc : ∀ c : K, c ≠ 0 → v (algebraMap K _ c) = 1)
    (m : Option Unit →₀ ℕ) {c : K} (nz : c ≠ 0) :
    v (MvPolynomial.aeval x (MvPolynomial.monomial m c)) =
      v (x none) ^ m none * v (x (some ())) ^ m (some ()) := by
  rw [MvPolynomial.aeval_monomial, map_mul, hc c nz, one_mul, map_finsuppProd]
  simp only [map_pow]
  rw [Finsupp.prod_option_index _ _ (fun _ => pow_zero _) (fun _ a b => pow_add _ a b)]
  simp [Finsupp.some_apply]

private theorem valuation_centerPolynomial_le (v : Valuation LaurentFunctionField ℤᵐ⁰)
    (t₀ : K)
    (hR : v normalVariable = WithZero.exp (-1 : ℤ))
    (hT : v (tangentVariable - algebraMap K _ t₀) = WithZero.exp (-1 : ℤ))
    (hc : ∀ c : K, c ≠ 0 → v (algebraMap K _ c) = 1)
    (p : MvPolynomial (Option Unit) K) :
    v (centerPolynomial t₀ p) ≤ centerValuation t₀ (centerPolynomial t₀ p) := by
  by_cases hp : p = 0
  · simp [hp]
  rw [centerValuation_centerPolynomial t₀ p hp]
  let degree (m : Option Unit →₀ ℕ) := m none + m (some ())
  let degrees := p.support.image degree
  have nonempty : degrees.Nonempty := (MvPolynomial.support_nonempty.mpr hp).image degree
  let n := degrees.min' nonempty
  change v (centerPolynomial t₀ p) ≤ WithZero.exp (-((n : ℕ) : ℤ))
  conv_lhs => rw [p.as_sum]
  rw [map_sum]
  apply v.map_sum_le
  intro m hm
  rw [centerPolynomial, valuation_monomial v hc m (MvPolynomial.mem_support_iff.mp hm)]
  have hmn : n ≤ degree m :=
    Finset.min'_le degrees (degree m) (Finset.mem_image.mpr ⟨m, hm, rfl⟩)
  change v normalVariable ^ m none * v (tangentVariable - algebraMap K _ t₀) ^ m (some ()) ≤ _
  rw [hR, hT, ← pow_add, ← WithZero.exp_nsmul, nsmul_eq_mul, mul_neg, mul_one, WithZero.exp_le_exp]
  exact neg_le_neg (Int.ofNat_le.mpr hmn)

private def polynomialLaurent : MvPolynomial (Option Unit) K →ₐ[K] LaurentFunctionField :=
  (IsScalarTower.toAlgHom K (LaurentRing K (Option Unit)) _).comp MvPolynomial.toLaurent

private theorem polynomialLaurent_eq_aeval :
    polynomialLaurent (K := K) = MvPolynomial.aeval (fun i => i.elim normalVariable (fun _ => tangentVariable)) := by
  apply MvPolynomial.algHom_ext
  intro i
  cases i <;> simp [polynomialLaurent]

private def recenter (t₀ : K) : MvPolynomial (Option Unit) K →ₐ[K] MvPolynomial (Option Unit) K :=
  MvPolynomial.aeval (fun i => i.elim (MvPolynomial.X none)
    (fun _ => MvPolynomial.X (some ()) + MvPolynomial.C t₀))

private theorem centerPolynomial_comp_recenter (t₀ : K) :
    (centerPolynomial t₀).comp (recenter t₀) = polynomialLaurent := by
  apply MvPolynomial.algHom_ext
  intro i
  rcases i with _ | ⟨⟩ <;> simp [centerPolynomial, recenter, polynomialLaurent]

private theorem centerValuation_normal (t₀ : K) (ht : t₀ ≠ 0) :
    centerValuation t₀ normalVariable = WithZero.exp (-1 : ℤ) := by
  rw [LaurentRing.X_def, centerValuation_single _ ht _ _ one_ne_zero, Finsupp.single_eq_same]

/-- A nonzero constant has order zero at the interior center. -/
theorem centerValuation_const (t₀ c : K) (ht : t₀ ≠ 0) (hc : c ≠ 0) :
    centerValuation t₀ (algebraMap K LaurentFunctionField c) = 1 := by
  rw [IsScalarTower.algebraMap_apply K (LaurentRing K (Option Unit)) LaurentFunctionField]
  change centerValuation t₀ (algebraMap (LaurentRing K (Option Unit)) _
    (AddMonoidAlgebra.single 0 c)) = 1
  rw [centerValuation_single _ ht _ _ hc, Finsupp.zero_apply, neg_zero, WithZero.exp_zero]

private theorem tangentValue
    (v : Valuation LaurentFunctionField ℤᵐ⁰) {t₀ : K} (ht : t₀ ≠ 0)
    (hT : v (tangentVariable - algebraMap K _ t₀) = WithZero.exp (-1 : ℤ))
    (hc : ∀ c : K, c ≠ 0 → v (algebraMap K _ c) = 1) : v tangentVariable = 1 := by
  have lower : v (tangentVariable - algebraMap K _ t₀) < v (algebraMap K _ t₀) := by
    rw [hT, hc t₀ ht, ← WithZero.exp_zero (M := ℤ), WithZero.exp_lt_exp]
    decide
  simpa only [sub_add_cancel, hc t₀ ht] using v.map_add_eq_of_lt_right lower

/-- A valuation has at least the center order on each Laurent polynomial if it
has order one on the two local parameters and is trivial on base constants. -/
theorem valuation_le_centerValuation
    (v : Valuation LaurentFunctionField ℤᵐ⁰) (t₀ : K) (ht : t₀ ≠ 0)
    (hR : v normalVariable = WithZero.exp (-1 : ℤ))
    (hT : v (tangentVariable - algebraMap K _ t₀) = WithZero.exp (-1 : ℤ))
    (hc : ∀ c : K, c ≠ 0 → v (algebraMap K _ c) = 1)
    (f : LaurentRing K (Option Unit)) :
    v (algebraMap (LaurentRing K (Option Unit)) _ f) ≤
      centerValuation t₀ (algebraMap (LaurentRing K (Option Unit)) _ f) := by
  obtain ⟨n, p, shifted, _⟩ := LaurentRing.exists_mul_toLaurent_monomial f
  let u := algebraMap (LaurentRing K (Option Unit)) LaurentFunctionField
    (MvPolynomial.toLaurent (MvPolynomial.monomial n (1 : K)))
  have value :
      v u = centerValuation t₀ u := by
    change v (polynomialLaurent (MvPolynomial.monomial n (1 : K))) =
      centerValuation t₀ (polynomialLaurent (MvPolynomial.monomial n (1 : K)))
    rw [polynomialLaurent_eq_aeval, valuation_monomial v hc n one_ne_zero,
      valuation_monomial (centerValuation t₀) (fun c hc => centerValuation_const t₀ c ht hc) n one_ne_zero]
    rw [Option.elim_none, Option.elim_some, hR, tangentValue v ht hT hc,
      centerValuation_normal t₀ ht,
      tangentValue (centerValuation t₀) ht (centerValuation_tangent_sub t₀)
        (fun c hc => centerValuation_const t₀ c ht hc)]
  have positive : 0 < centerValuation t₀ u := by
    apply pos_iff_ne_zero.mpr
    apply (map_ne_zero (centerValuation t₀)).mpr
    have nonzero : MvPolynomial.monomial n (1 : K) ≠ 0 :=
      fun zero => one_ne_zero (MvPolynomial.monomial_eq_zero.mp zero)
    simpa only [u, map_zero] using
      (IsFractionRing.injective (LaurentRing K (Option Unit)) LaurentFunctionField).ne
        (MvPolynomial.toLaurent_injective.ne nonzero)
  have comparison := valuation_centerPolynomial_le v t₀ hR hT hc (recenter t₀ p)
  change v (((centerPolynomial t₀).comp (recenter t₀)) p) ≤
    centerValuation t₀ (((centerPolynomial t₀).comp (recenter t₀)) p) at comparison
  rw [centerPolynomial_comp_recenter] at comparison
  change v (algebraMap (LaurentRing K (Option Unit)) _ (MvPolynomial.toLaurent p)) ≤
    centerValuation t₀ (algebraMap (LaurentRing K (Option Unit)) _ (MvPolynomial.toLaurent p)) at comparison
  rw [← shifted, map_mul, map_mul, map_mul] at comparison
  change v (algebraMap (LaurentRing K (Option Unit)) _ f) * v u ≤
    centerValuation t₀ (algebraMap (LaurentRing K (Option Unit)) _ f) * centerValuation t₀ u at comparison
  rw [value] at comparison
  exact le_of_mul_le_mul_right comparison positive

end ClusterFactorization.LaurentChart
