/-
Copyright (c) 2026 The ClusterFactorization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ClusterFactorization contributors
-/

module

public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset

import Mathlib.Algebra.EuclideanDomain.Int
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! # Integer row operations preserving two by two minors -/

public section

namespace Matrix

/-- Two rows with equal minors against a common nonzero row differ by a multiple of its primitive part. -/
theorem exists_primitiveRow_eq_add_mul_of_minors_eq {I : Type*} [Fintype I]
    (a a' b : I → ℤ) (d : ℤ) (hd : d ≠ 0)
    (gcd : Finset.univ.gcd b = d)
    (minors : ∀ i j, a' i * b j - a' j * b i = a i * b j - a j * b i) :
    ∃ (c : I → ℤ) (t : ℤ),
      (∀ i, b i = d * c i) ∧
      (∃ u : I → ℤ, ∑ i, c i * u i = 1) ∧
      ∀ i, a' i = a i + t * c i := by
  classical
  have divides (i : I) : d ∣ b i := gcd ▸ Finset.gcd_dvd (f := b) (Finset.mem_univ i)
  let c (i : I) := (divides i).choose
  have scaled (i : I) : b i = d * c i := (divides i).choose_spec
  obtain ⟨u, hu⟩ := (Finset.univ : Finset I).gcd_eq_sum_mul b
  have bezout : ∑ i, c i * u i = 1 := by
    apply mul_left_cancel₀ hd
    calc
      d * (∑ i, c i * u i) = ∑ i, b i * u i := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        rw [scaled i, mul_assoc]
      _ = d * 1 := by rw [mul_one, ← gcd, hu]
  let t := ∑ i, (a' i - a i) * u i
  refine ⟨c, t, scaled, ⟨u, bezout⟩, fun i => ?_⟩
  have prop (j : I) : (a' i - a i) * c j = (a' j - a j) * c i := by
    apply mul_left_cancel₀ hd
    have h := minors i j
    rw [scaled i, scaled j] at h
    linear_combination h
  have equation : a' i - a i = t * c i := by
    calc
      a' i - a i = (a' i - a i) * (∑ j, c j * u j) := by rw [bezout, mul_one]
      _ = t * c i := by
        simp only [t, Finset.mul_sum, Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro j _
        calc
          _ = ((a' i - a i) * c j) * u j := by ring
          _ = _ := by rw [prop]; ring
  omega

end Matrix
