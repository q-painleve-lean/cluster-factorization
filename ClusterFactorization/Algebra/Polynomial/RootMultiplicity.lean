/-
Copyright (c) 2026 The ClusterFactorization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ClusterFactorization contributors
-/

module

public import TauCeti.Algebra.Polynomial.Roots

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
  have hbound := p.sum_rootMultiplicity_le_natDegree (insert 0 points)
  rw [Finset.sum_insert hz, hpoints, Polynomial.rootMultiplicity_eq_natTrailingDegree'] at hbound
  omega

end Polynomial
