/-
Copyright (c) 2026 The ClusterFactorization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ClusterFactorization contributors
-/

module

public import ClusterFactorization.Geometry.Toric.Algebraic.Lattice.Interpolation.Basic
public import ClusterFactorization.Geometry.Toric.Algebraic.Lattice.Plane.Coordinates

import ClusterFactorization.Geometry.Toric.Algebraic.Lattice.Interpolation.ExceptionalCount
import Mathlib.Tactic.FinCases

/-! # Monomial and jet counts in plane coordinates -/

public section

namespace ClusterFactorization.Descent

theorem plane_admitted (d : ℕ) : admittedMonomials planeFan (planeCoefficients (d : ℤ)) d = Finset.univ := by
  ext i
  simp only [mem_admittedMonomials, Finset.mem_univ, iff_true]
  intro j
  have hi := i.2.isLt
  have hj := i.1.isLt
  change Fin 3 at j
  fin_cases j
  · change 0 ≤ 0 + rayDet (planeExponent i) (1, 0)
    simp [planeExponent, rayDet, Matrix.det_fin_two_of]
  · change 0 ≤ 0 + rayDet (planeExponent i) (0, 1)
    simp [planeExponent, rayDet, Matrix.det_fin_two_of]
  · change 0 ≤ (d : ℤ) + rayDet (planeExponent i) (-1, -1)
    simp [planeExponent, rayDet, Matrix.det_fin_two_of]
    omega

/-- The self-intersection and canonical intersection give the exact finite interpolation count
in the plane basis. -/
theorem planePath_interpolation_count (p : PresentationShape) (path : Fan.StarPath planeFan p.fan)
    (d : ℤ) (corners : Fin path.edges.length → ℤ) (labels : Fin p.labels.size → ℤ)
    (numerical : let x := planePathClass p path d corners labels
      let B := (p.fan.gram p.labels.size).toBilin'
      B x x = B p.canonicalClass x) :
    (d + 1) * (d + 2) = 2 + ∑ i, Sum.elim corners labels i * (Sum.elim corners labels i + 1) := by
  dsimp only at numerical
  rw [canonicalClass_planePath p path, planePathClass_pairing, planePathClass_pairing] at numerical
  simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, mul_add, mul_one,
    Finset.sum_add_distrib]
  simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, neg_one_mul,
    Finset.sum_neg_distrib] at numerical
  nlinarith

/-- In plane coordinates the numerical count pays for the excluded corner
monomials and all interior jet conditions. -/
theorem planePath_interpolation_budget (p : PresentationShape) (path : Fan.StarPath planeFan p.fan)
    (d : ℕ) (corners : Fin path.edges.length → ℤ) (labels : Fin p.labels.size → ℤ)
    (count : ((d : ℤ) + 1) * ((d : ℤ) + 2) =
      2 + ∑ i, Sum.elim corners labels i * (Sum.elim corners labels i + 1)) :
    2 * (Finset.univ \ admittedMonomials p.fan
      (path.toricCoefficients (planeCoefficients (d : ℤ)) corners) d).card +
      ∑ i, (labels i).toNat * ((labels i).toNat + 1) < (d + 1) * (d + 2) := by
  have hcorner := twice_card_path_exclusions_le path d (planeCoefficients (d : ℤ)) corners
  rw [plane_admitted] at hcorner
  have htotal := jet_cost_lt_of_count (Sum.elim corners labels) d count
  simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr] at htotal
  exact (Nat.add_le_add_right hcorner _).trans_lt htotal

end ClusterFactorization.Descent
