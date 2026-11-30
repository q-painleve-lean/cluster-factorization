/-
Copyright (c) 2026 The ClusterFactorization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ClusterFactorization contributors
-/

module

public import ClusterFactorization.Geometry.Toric.Algebraic.Lattice.Interpolation.Refinement
public import ClusterFactorization.Geometry.Toric.Algebraic.Lattice.Boundary.Pairing

/-! # Interpolation at the interior labels of a toric presentation -/

public section

namespace ClusterFactorization.Descent

private def restrictCoefficients {I K : Type*} [Field K] (allowed : Finset I) :
    (I → K) →ₗ[K] (allowed → K) :=
  LinearMap.pi fun i => LinearMap.proj i.val

/-- The label jet maps in the chart given by a ray and its preceding ray. -/
@[expose] noncomputable def labelJets {K : Type*} [Field K] (p : PresentationShape)
    (a : Fin p.fan.rays.size → ℤ) (d : ℕ) (point : Fin p.labels.size → K)
    (orders : Fin p.labels.size → ℕ) (i : Fin p.labels.size) :
    ((admittedMonomials p.fan a d) → K) →ₗ[K] (JetIndex (orders i) → K) :=
  let u := p.labels[i]
  let prev := (finRotate p.fan.rays.size).symm u
  chartJets (fun z : admittedMonomials p.fan a d => normalExponent (a u) p.fan.rays[u] (planeExponent z.val))
    (fun z => tangentExponent (a prev) p.fan.rays[prev] (planeExponent z.val))
    (point i) (orders i)

/-- Finite interpolation gives a nonzero coefficient vector on the admissible Laurent
exponents, with the requested jets at the supplied tangent points. -/
theorem exists_interpolation_coefficients {K : Type*} [Field K] (p : PresentationShape)
    (a : Fin p.fan.rays.size → ℤ) (d : ℕ) (point : Fin p.labels.size → K)
    (orders : Fin p.labels.size → ℕ)
    (budget : 2 * (Finset.univ \ admittedMonomials p.fan a d).card +
      ∑ i, orders i * (orders i + 1) < (d + 1) * (d + 2)) :
    ∃ c : admittedMonomials p.fan a d → K,
      (∃ i, c i ≠ 0) ∧ ∀ j, labelJets p a d point orders j c = 0 := by
  classical
  let support := admittedMonomials p.fan a d
  obtain ⟨c, hc, excluded, jets⟩ := exists_interpolation_solution (Finset.univ \ support) orders
    (fun j => (labelJets p a d point orders j).comp (restrictCoefficients support)) budget
  let supported : support → K := fun i => c i.val
  refine ⟨supported, ?_, jets⟩
  by_contra! h
  apply hc
  funext i
  by_cases hi : i ∈ support
  · exact h ⟨i, hi⟩
  · exact excluded i (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hi⟩)

end ClusterFactorization.Descent
