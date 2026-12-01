/-
Copyright (c) 2026 The ClusterFactorization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ClusterFactorization contributors
-/

module

public import ClusterFactorization.Algebra.Cluster.Factorization.Descent.Plane.Preparation
public import ClusterFactorization.Algebra.Cluster.Factorization.Descent.Ruled.State
public import ClusterFactorization.Geometry.Toric.Algebraic.Lattice.Plane.Frame

/-! # Ruling exchange and the return to a plane base -/

public section

namespace ClusterFactorization.Descent

/-- Execute the two ruled exits when all centers are below or at half of the section coefficient. -/
def RuledPreparation.descendOfSmallMultiplicities {input : StructuralInput} {k : ℕ}
    (s : RuledPreparation input k) (marking : input.HasIdentityMarking) (valid : input.Admissible)
    (small : ∀ c, 2 * centerMultiplicity _ s.source (s.synchronized.goalClass marking s.target) c ≤
      (s.coefficients marking).sectionCoeff) :
    { next : RuledPreparation input 0 // 3 * (next.coefficients marking).sectionCoeff <
        3 * (s.coefficients marking).sectionCoeff } ⊕
      { next : PlanePreparation input //
        2 * planeDegree _ next.source (next.synchronized.goalClass marking next.target) <
          3 * (s.coefficients marking).sectionCoeff } := by
  have exits : (k = 0 ∧ (s.coefficients marking).fiberCoeff < (s.coefficients marking).sectionCoeff) ∨
      (k = 1 ∧ 2 * (s.coefficients marking).fiberCoeff < 3 * (s.coefficients marking).sectionCoeff) := by
    rw [RuledPreparation.coefficients_def] at small ⊢
    exact s.synchronized.ruled_no_high marking valid s.frame s.source s.target small
  if zero : k = 0 then
    subst k
    let next : RuledPreparation input 0 := {s with frame := hirzebruchRulingSwap.trans s.frame}
    have exchanged : (next.coefficients marking).sectionCoeff = (s.coefficients marking).fiberCoeff := by
      rw [RuledPreparation.coefficients_def, RuledPreparation.coefficients_def]
      exact (hirzebruchPathCoefficients_swap _ s.frame s.source (s.synchronized.goalClass marking s.target)).1
    have lower := (exits.resolve_right (by omega)).2
    exact .inl ⟨next, mul_lt_mul_of_pos_left (exchanged.trans_lt lower) (by decide : (0 : ℤ) < 3)⟩
  else
    have ⟨one, lower⟩ := exits.resolve_left (fun h => zero h.1)
    subst k
    let r := ruledOneToPlane s.frame s.source
    let next := normalizePlane s.synchronized r s.target
    have d : planeDegree _ next.source (next.synchronized.goalClass marking next.target) =
        (s.coefficients marking).fiberCoeff := by
      rw [RuledPreparation.coefficients_def]
      exact (normalizePlane_degree s.synchronized marking r s.target).trans
        (ruledOneToPlane_pairing _ s.frame s.source (s.synchronized.goalClass marking s.target))
    exact .inr ⟨next, d.symm ▸ lower⟩

end ClusterFactorization.Descent
