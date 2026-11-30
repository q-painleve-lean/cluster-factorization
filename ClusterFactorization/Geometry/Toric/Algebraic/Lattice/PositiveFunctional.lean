/-
Copyright (c) 2026 The ClusterFactorization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ClusterFactorization contributors
-/

module

public import ClusterFactorization.Geometry.Toric.Algebraic.Fan.Refinement
public import ClusterFactorization.Geometry.Toric.Algebraic.Lattice.Boundary.Pairing

import Mathlib.Tactic.Ring

/-! # A functional positive on the toric generators of a complete fan -/

public section

namespace ClusterFactorization.Fan

private theorem exists_nonnegative_ray_coefficients (f : Fan) (u : ℤ × ℤ) :
    ∃ a : Fin f.rays.size → ℤ, (∀ i, 0 ≤ a i) ∧
      (∑ i : Fin f.rays.size, a i • f.rays[i]) = u := by
  obtain ⟨j, hA, hB, he⟩ := f.exists_nonnegative_adjacent_coefficients u
  let k := finRotate f.rays.size j
  let A := rayDet u f.rays[k]
  let B := rayDet f.rays[j] u
  let a : Fin f.rays.size → ℤ := Pi.single j A + Pi.single k B
  refine ⟨a, ?_, ?_⟩
  · intro i
    have hA' : 0 ≤ A := hA
    have hB' : 0 ≤ B := hB
    simp only [a, Pi.add_apply, Pi.single_apply]
    split_ifs <;> omega
  · simp only [a, Pi.add_apply, add_smul, Finset.sum_add_distrib,
      Pi.single_apply, ite_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    exact he

private theorem exists_positive_ray_relation (f : Fan) :
    ∃ w : Fin f.rays.size → ℤ, (∀ i, 0 < w i) ∧
      (∑ i : Fin f.rays.size, w i • f.rays[i]) = 0 := by
  classical
  choose a hnonneg hbalance using fun j : Fin f.rays.size =>
    f.exists_nonnegative_ray_coefficients (-f.rays[j])
  let w (i : Fin f.rays.size) := 1 + ∑ j, a j i
  refine ⟨w, fun i => ?_, ?_⟩
  · have h := Finset.sum_nonneg (s := Finset.univ) fun j _ => hnonneg j i
    exact Int.add_pos_of_pos_of_nonneg Int.zero_lt_one h
  · simp only [w, add_smul, one_smul, Finset.sum_add_distrib, Finset.sum_smul]
    rw [Finset.sum_comm (f := fun i j : Fin f.rays.size => a j i • f.rays[i])]
    simp only [hbalance, Finset.sum_neg_distrib, add_neg_cancel]

/-- A complete fan admits an integer functional positive on every toric
generator and zero on the interior exceptional directions. -/
theorem exists_positive_toric_functional (f : Fan) (r : ℕ) :
    ∃ L : f.Coordinates r →ₗ[ℤ] ℤ, (∀ u, 0 < L (f.toricBoundary r u)) ∧
      ∀ i : Fin r, L (Pi.single (.inr i) 1) = 0 := by
  obtain ⟨w, hw, balance⟩ := f.exists_positive_ray_relation
  let A : f.Generators r →ₗ[ℤ] ℤ :=
    ∑ u : Fin f.rays.size, (LinearMap.proj (.inl u)).smulRight (w u)
  have eval (x : f.Generators r) : A x = ∑ u : Fin f.rays.size, w u * x (.inl u) := by
    simp only [A, LinearMap.sum_apply, LinearMap.smulRight_apply, LinearMap.proj_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun u _ => mul_comm _ _
  have first : ∑ u : Fin f.rays.size, w u * f.rays[u].1 = 0 := by
    simpa only [Prod.fst_sum, Prod.smul_fst, smul_eq_mul, Prod.fst_zero] using congrArg Prod.fst balance
  have second : ∑ u : Fin f.rays.size, w u * f.rays[u].2 = 0 := by
    simpa only [Prod.snd_sum, Prod.smul_snd, smul_eq_mul, Prod.snd_zero] using congrArg Prod.snd balance
  have character (m : ℤ × ℤ) : A (f.characterRelations r m) = 0 := by
    rw [eval]
    change (∑ u : Fin f.rays.size,
      w u * (m.1 * f.rays[u].1 + m.2 * f.rays[u].2)) = 0
    calc
      _ = ∑ u : Fin f.rays.size, (m.1 * (w u * f.rays[u].1) + m.2 * (w u * f.rays[u].2)) := by
        apply Finset.sum_congr rfl
        intro u _
        ring
      _ = 0 := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, first, second]; simp
  let L := A.comp (f.expand r)
  have hreduce (x : f.Generators r) : L (f.reduce r x) = A x := by
    obtain ⟨m, h⟩ := f.exists_character_of_expand_reduce_sub r x
    have hh := congrArg A h
    rw [map_sub, character, sub_eq_zero] at hh
    exact hh
  refine ⟨L, fun u => ?_, fun i => ?_⟩
  · rw [f.toricBoundary_eq_reduce, hreduce, eval]
    simpa [Pi.single_apply, mul_ite] using hw u
  · rw [← f.reduce_exceptional_unit, hreduce, eval]
    simp

end ClusterFactorization.Fan
