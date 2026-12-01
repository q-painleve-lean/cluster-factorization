/-
Copyright (c) 2026 The ClusterFactorization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ClusterFactorization contributors
-/

module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Algebra.Polynomial.Taylor
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Dimension.Constructions

import ClusterFactorization.Algebra.BigOperators.Nat.Sum

/-! # The triangular monomial count and the finite jet dimension bound -/

public section

namespace ClusterFactorization.Descent

/-- Exponents `(p,q)` with `p+q ≤ d`. -/
abbrev MonomialIndex (d : ℕ) := Σ p : Fin (d + 1), Fin (d + 1 - p.val)

/-- Normal and tangent exponents of total degree strictly below the order. -/
abbrev JetIndex (order : ℕ) := Σ n : Fin order, Fin (order - n.val)

/-- Twice the number of monomials has the integral triangular formula. -/
theorem twice_card_monomials (d : ℕ) :
    2 * Fintype.card (MonomialIndex d) = (d + 1) * (d + 2) := by
  simpa using Nat.two_mul_sum_sub_range d

/-- Twice the number of retained coefficients in a jet of the given order. -/
theorem twice_card_jets (order : ℕ) : 2 * Fintype.card (JetIndex order) = order * (order + 1) := by
  cases order with
  | zero => simp [JetIndex]
  | succ d => exact twice_card_monomials d

section DimensionBound

variable {K : Type*} [DivisionRing K]

/-- Fewer scalar jet conditions than monomials leave a nonzero coefficient vector. -/
theorem exists_nonzero_jet_kernel {d : ℕ} {J : Type*} [Fintype J]
    (jets : (MonomialIndex d → K) →ₗ[K] (J → K))
    (h : 2 * Fintype.card J < (d + 1) * (d + 2)) :
    ∃ f : MonomialIndex d → K, f ≠ 0 ∧ jets f = 0 := by
  have hdim : Module.finrank K (J → K) < Module.finrank K (MonomialIndex d → K) := by
    rw [Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card]
    rw [← twice_card_monomials] at h
    omega
  obtain ⟨f, hf, hne⟩ :=
    Submodule.exists_mem_ne_zero_of_ne_bot (LinearMap.ker_ne_bot_of_finrank_lt (f := jets) hdim)
  exact ⟨f, hne, LinearMap.mem_ker.mp hf⟩

/-- Joint interpolation with deleted monomials and a finite family of jet maps.
There are no equations for a zero-order jet. -/
theorem exists_interpolation_solution {d : ℕ} {J : Type*} [Fintype J]
    (excluded : Finset (MonomialIndex d)) (orders : J → ℕ)
    (jets : ∀ j, (MonomialIndex d → K) →ₗ[K] (JetIndex (orders j) → K))
    (budget : 2 * excluded.card + ∑ j, orders j * (orders j + 1) < (d + 1) * (d + 2)) :
    ∃ c : MonomialIndex d → K, c ≠ 0 ∧ (∀ i ∈ excluded, c i = 0) ∧ ∀ j, jets j c = 0 := by
  let conditions : Type _ := {i // i ∈ excluded} ⊕ Σ j, JetIndex (orders j)
  let system : (MonomialIndex d → K) →ₗ[K] (conditions → K) :=
    LinearMap.pi (fun q => match q with
      | .inl i => LinearMap.proj i.val
      | .inr ⟨j, ij⟩ => (LinearMap.proj ij).comp (jets j))
  have hcard : 2 * Fintype.card conditions =
      2 * excluded.card + ∑ j, orders j * (orders j + 1) := by
    change 2 * Fintype.card ({i // i ∈ excluded} ⊕ Σ j, JetIndex (orders j)) = _
    rw [Fintype.card_sum, Fintype.card_sigma, Fintype.card_coe, Nat.mul_add, Finset.mul_sum]
    simp only [twice_card_jets]
  obtain ⟨c, hc, hsys⟩ := exists_nonzero_jet_kernel system (by rw [hcard]; exact budget)
  refine ⟨c, hc, ?_, ?_⟩
  · intro i hi
    exact congrFun hsys (.inl ⟨i, hi⟩)
  · intro j
    funext ij
    exact congrFun hsys (.inr ⟨j, ij⟩)

end DimensionBound

section Charts

open Polynomial

variable {K : Type*} [CommRing K]

/-- Write a finite coefficient vector in normal and tangent coordinates. -/
noncomputable def chartPolynomial {I : Type*} [Fintype I] (normal tangent : I → ℕ) :
    (I → K) →ₗ[K] Polynomial (Polynomial K) := by
  classical
  exact (LinearEquiv.piRing K _ I K).symm fun i => monomial (normal i) (X ^ tangent i)

/-- The normal slice and its coefficients are obtained by collecting exponents. -/
theorem chartPolynomial_coeff {I : Type*} [Fintype I] (normal tangent : I → ℕ)
    (c : I → K) (n t : ℕ) :
    ((chartPolynomial normal tangent c).coeff n).coeff t =
      ∑ i, if normal i = n ∧ tangent i = t then c i else 0 := by
  simp only [chartPolynomial, LinearEquiv.piRing_symm_apply]
  -- Read both coefficients as linear functionals so they can be distributed over the sum.
  change Polynomial.lcoeff K t
    (Polynomial.lcoeff (Polynomial K) n (∑ i, c i • monomial (normal i) (X ^ tangent i))) = _
  rw [map_sum, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Polynomial.lcoeff_apply, AddMonoidAlgebra.coeff_smul_apply, Polynomial.coeff_monomial_apply]
  by_cases hn : normal i = n
  · simp [hn, Polynomial.coeff_X_pow, eq_comm (a := t)]
  · simp [hn]

/-- There is no cancellation between distinct local exponent pairs. -/
theorem chartPolynomial_coeff_at {I : Type*} [Fintype I]
    (normal tangent : I → ℕ) (injective : Function.Injective (fun i => (normal i, tangent i)))
    (c : I → K) (i : I) :
    ((chartPolynomial normal tangent c).coeff (normal i)).coeff (tangent i) = c i := by
  classical
  rw [chartPolynomial_coeff]
  have unique (j : I) : (normal j = normal i ∧ tangent j = tangent i) ↔ j = i :=
    ⟨fun h => injective (Prod.ext h.1 h.2), fun h => h ▸ ⟨rfl, rfl⟩⟩
  simp [unique]

/-- Every nonzero term in the slice comes from a nonzero original coefficient. -/
theorem chartPolynomial_support {I : Type*} [Fintype I] (normal tangent : I → ℕ)
    (c : I → K) (n t : ℕ) (in_support : t ∈ ((chartPolynomial normal tangent c).coeff n).support) :
    ∃ i, normal i = n ∧ tangent i = t ∧ c i ≠ 0 := by
  have hn := Polynomial.mem_support_iff.mp in_support
  rw [chartPolynomial_coeff] at hn
  by_contra! h
  apply hn
  apply Finset.sum_eq_zero
  intro i _
  split_ifs with hi
  · exact h i hi.1 hi.2
  · rfl

/-- Truncate the local expansion at the specified tangent point to total degree
strictly less than `order`. -/
noncomputable def chartJets {I : Type*} [Fintype I] (normal tangent : I → ℕ)
    (point : K) (order : ℕ) : (I → K) →ₗ[K] (JetIndex order → K) :=
  LinearMap.pi fun ij =>
    (Polynomial.lcoeff K ij.2.val).comp ((Polynomial.taylor point).comp
      (((Polynomial.lcoeff (Polynomial K) ij.1.val).restrictScalars K).comp
        (chartPolynomial normal tangent)))

/-- The chart polynomial expressed in the normal variable and the displacement
from the specified tangent point. -/
noncomputable def chartExpansion {I : Type*} [Fintype I] (normal tangent : I → ℕ)
    (point : K) (c : I → K) : MvPolynomial (Option Unit) K :=
  (MvPolynomial.optionEquivLeft K Unit).symm
    (Polynomial.mapAlgHom ((MvPolynomial.uniqueAlgEquiv K Unit).symm.toAlgHom.comp
      (Polynomial.taylorAlgHom point)) (chartPolynomial normal tangent c))

/-- The chart jet coefficients are the low total degree coefficients of the translated expansion. -/
theorem chartExpansion_coeff {I : Type*} [Fintype I] (normal tangent : I → ℕ)
    (point : K) (c : I → K) (m : Option Unit →₀ ℕ) :
    (chartExpansion normal tangent point c).coeff m =
      (Polynomial.taylor point ((chartPolynomial normal tangent c).coeff (m none))).coeff (m (some ())) := by
  rw [← MvPolynomial.optionEquivLeft_coeff_some_coeff_none K Unit]
  unfold chartExpansion
  rw [AlgEquiv.apply_symm_apply, Polynomial.coeff_mapAlgHom_apply]
  simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, MvPolynomial.coeff_uniqueAlgEquiv_symm,
    Finsupp.some_apply]
  rfl

/-- A nonzero normal slice contributes a term of total degree equal to the
normal exponent plus the root multiplicity of the slice. -/
theorem chartExpansion_support_of_slice {I : Type*} [Fintype I] (normal tangent : I → ℕ)
    (point : K) (c : I → K) (n : ℕ) (nonzero : (chartPolynomial normal tangent c).coeff n ≠ 0) :
    ∃ m ∈ (chartExpansion normal tangent point c).support,
      m none + m (some ()) = n + ((chartPolynomial normal tangent c).coeff n).rootMultiplicity point := by
  let P := (chartPolynomial normal tangent c).coeff n
  let t := P.rootMultiplicity point
  let m := (Finsupp.single () t).optionElim n
  refine ⟨m, MvPolynomial.mem_support_iff.mpr ?_, by simp [m, t, P]⟩
  rw [chartExpansion_coeff]
  simp only [m, Finsupp.optionElim_apply_none, Finsupp.optionElim_apply_some, Finsupp.single_eq_same]
  -- Name the nonzero slice and its vanishing order for the trailing-coefficient formula.
  change (Polynomial.taylor point P).coeff t ≠ 0
  rw [show t = (Polynomial.taylor point P).natTrailingDegree by
    dsimp only [t]
    rw [Polynomial.rootMultiplicity_eq_natTrailingDegree, ← Polynomial.taylor_apply]]
  exact Polynomial.mem_support_iff.mp (Polynomial.natTrailingDegree_mem_support_of_ne_zero
    ((Polynomial.taylor_eq_zero point _).not.mpr nonzero))

/-- Vanishing jets eliminate all supported terms of total degree below the specified order. -/
theorem chartExpansion_totalDegree_ge {I : Type*} [Fintype I] (normal tangent : I → ℕ)
    (point : K) (order : ℕ) (c : I → K) (vanishing : chartJets normal tangent point order c = 0) :
    ∀ m ∈ (chartExpansion normal tangent point c).support, order ≤ m none + m (some ()) := by
  intro m mem
  by_contra! small
  let j : JetIndex order :=
    ⟨⟨m none, by omega⟩, ⟨m (some ()), by
      -- JetIndex uses the remaining degree after choosing the normal exponent.
      change m (some ()) < order - m none
      omega⟩⟩
  have h := congrFun vanishing j
  have zero : (chartExpansion normal tangent point c).coeff m = 0 := by
    rw [chartExpansion_coeff]
    simpa [chartJets, j] using h
  exact (MvPolynomial.mem_support_iff.mp mem) zero

/-- Vanishing jets bound the requested order by the slice index plus the root
multiplicity of its nonzero coefficient polynomial. -/
theorem order_le_slice_add_rootMultiplicity_of_chartJets_eq_zero
    {I : Type*} [Fintype I] (normal tangent : I → ℕ) (point : K) (order : ℕ)
    (c : I → K) (n : ℕ) (nonzero : (chartPolynomial normal tangent c).coeff n ≠ 0)
    (vanishing : chartJets normal tangent point order c = 0) :
    order ≤ n + ((chartPolynomial normal tangent c).coeff n).rootMultiplicity point := by
  obtain ⟨index, in_support, degree⟩ :=
    chartExpansion_support_of_slice normal tangent point c n nonzero
  rw [← degree]
  exact chartExpansion_totalDegree_ge normal tangent point order c vanishing index in_support

end Charts

end ClusterFactorization.Descent
