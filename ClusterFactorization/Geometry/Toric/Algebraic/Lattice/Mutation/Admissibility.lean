/-
Copyright (c) 2026 The ClusterFactorization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ClusterFactorization contributors
-/

module

public import ClusterFactorization.Geometry.Toric.Algebraic.Lattice.Mutation.Marking
public import ClusterFactorization.Geometry.Toric.Algebraic.Lattice.Boundary.Fiber

/-! # The numerical admissibility of a mutation -/

public section

namespace ClusterFactorization.PresentationShape

variable {p : PresentationShape} {k : Fin p.labels.size} {r : MutationResult p k}

private theorem MutationResult.axis_rays (r : MutationResult p k) :
    ∃ (neg : Fin p.fan.rays.size), p.fan.rays[neg] = -p.charge k ∧
      r.shape.fan.rays[r.rayIndex.symm p.labels[k]] = p.charge k ∧
      r.shape.fan.rays[r.rayIndex.symm neg] = -p.charge k := by
  obtain ⟨neg, opposite⟩ := r.exists_opposite
  refine ⟨neg, opposite, ?_, ?_⟩
  · rw [r.shear_at, ← show p.charge k = p.fan.rays[p.labels[k]] from rfl, shearRay_def,
      rayDet_self, posPart_zero, zero_smul, add_zero]
  · rw [r.shear_at, opposite, shearRay_opposite]

/-- Mutation preserves the positive component of the auxiliary positive cone. -/
theorem MutationPullback.positiveCone_iff (I : MutationPullback r) (x : r.shape.LatticeCoordinates) :
    x ∈ LinearMap.BilinForm.positiveCone (r.shape.fan.gram r.shape.labels.size).toBilin' r.shape.numericalMonoid ↔
      I.equivalence x ∈ LinearMap.BilinForm.positiveCone (p.fan.gram p.labels.size).toBilin' p.numericalMonoid := by
  obtain ⟨neg, hn, hpos', hneg'⟩ := r.axis_rays
  rw [r.shape.mem_positiveCone_iff_fiber_pos (p.charge k) _ _ hpos' hneg',
    p.mem_positiveCone_iff_fiber_pos (p.charge k) p.labels[k] neg rfl hn, I.pairing,
    ← I.fiber_eq, I.pairing]

/-- Mutation preserves the positive numerical exceptional classes of the auxiliary lattice. -/
theorem MutationPullback.positiveNumericalExceptionals_iff (I : MutationPullback r)
    (x : r.shape.LatticeCoordinates) :
    x ∈ LinearMap.BilinForm.positiveNumericalExceptionals (r.shape.fan.gram r.shape.labels.size).toBilin'
      r.shape.canonicalClass r.shape.numericalMonoid ↔
    I.equivalence x ∈ LinearMap.BilinForm.positiveNumericalExceptionals (p.fan.gram p.labels.size).toBilin'
      p.canonicalClass p.numericalMonoid := by
  let q := r.shape
  let B := (p.fan.gram p.labels.size).toBilin'
  let Q := (q.fan.gram q.labels.size).toBilin'
  let L := I.equivalence
  obtain ⟨neg, hn, hpos', hneg'⟩ := r.axis_rays
  rw [LinearMap.BilinForm.mem_positiveNumericalExceptionals, LinearMap.BilinForm.mem_positiveNumericalExceptionals]
  change (Q x x = -1 ∧ Q q.canonicalClass x = -1 ∧ x ∈ q.numericalMonoid) ↔
    (B (L x) (L x) = -1 ∧ B p.canonicalClass (L x) = -1 ∧ L x ∈ p.numericalMonoid)
  rw [I.pairing, ← I.canonicalClass_eq, I.pairing]
  refine and_congr_right (fun square => and_congr_right (fun canonical => ?_))
  rw [q.numericalExceptional_mem_iff_fiber_nonneg (p.charge k) _ _ hpos' hneg' x square canonical,
    p.numericalExceptional_mem_iff_fiber_nonneg (p.charge k) p.labels[k] neg rfl hn (L x)
      (by rwa [I.pairing]) (by rwa [← I.canonicalClass_eq, I.pairing]),
    ← I.fiber_eq, I.pairing]

end ClusterFactorization.PresentationShape
