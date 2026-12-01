/-
Copyright (c) 2026 The ClusterFactorization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ClusterFactorization contributors
-/

module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Dimension.Constructions

import Mathlib.Algebra.BigOperators.Intervals

/-! # The triangular monomial count and the finite jet dimension bound -/

public section

namespace ClusterFactorization.Descent

/-- Exponents `(p,q)` with `p+q ≤ d`. -/
abbrev MonomialIndex (d : ℕ) := Σ p : Fin (d + 1), Fin (d + 1 - p.val)

/-- Normal and tangent exponents of total degree strictly below the order. -/
abbrev JetIndex (order : ℕ) := Σ n : Fin order, Fin (order - n.val)

private theorem triangular_sum (d : ℕ) :
    2 * (∑ p : Fin (d + 1), ((d + 1) - p.val)) = (d + 1) * (d + 2) := by
  rw [Fin.sum_univ_eq_sum_range]
  have sum_eq :
      (∑ p ∈ Finset.range (d + 1), (d + 1 - p)) = ∑ n ∈ Finset.range (d + 2), n := by
    calc
      _ = ∑ p ∈ Finset.range (d + 2), (d + 1 - p) := by
        rw [Finset.sum_range_succ (fun p => d + 1 - p) (d + 1), Nat.sub_self, add_zero]
      _ = _ := Finset.sum_range_reflect (fun n => n) (d + 2)
  rw [sum_eq, Nat.mul_comm 2, Finset.sum_range_id_mul_two]
  exact Nat.mul_comm _ _

/-- Twice the number of monomials has the integral triangular formula. -/
theorem twice_card_monomials (d : ℕ) :
    2 * Fintype.card (MonomialIndex d) = (d + 1) * (d + 2) := by
  simpa using triangular_sum d

/-- Twice the number of retained coefficients in a jet of the given order. -/
theorem twice_card_jets (order : ℕ) : 2 * Fintype.card (JetIndex order) = order * (order + 1) := by
  cases order with
  | zero => simp [JetIndex]
  | succ d => exact twice_card_monomials d

variable {K : Type*} [Field K]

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

end ClusterFactorization.Descent
