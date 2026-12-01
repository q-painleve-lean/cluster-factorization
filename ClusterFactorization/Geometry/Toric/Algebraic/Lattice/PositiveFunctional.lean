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
