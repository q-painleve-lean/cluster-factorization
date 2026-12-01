/-
Copyright (c) 2026 The ClusterFactorization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ClusterFactorization contributors
-/

module

public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Algebra.Polynomial.Taylor

/-! # Root multiplicities away from zero -/

public section

namespace Polynomial

/-- The root multiplicities at distinct nonzero points are bounded by the width of the
polynomial support. A possible root at zero consumes the trailing degree. -/
theorem sum_rootMultiplicity_nonzero_le {K : Type*} [CommRing K] [IsDomain K] {I : Type*} [Fintype I]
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

end Polynomial
