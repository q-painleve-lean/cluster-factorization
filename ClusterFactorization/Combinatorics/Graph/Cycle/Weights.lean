/-
Copyright (c) 2026 The ClusterFactorization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ClusterFactorization contributors
-/

module

public import ClusterFactorization.Combinatorics.Graph.Cycle.History.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Fintype.Basic

import Mathlib.Algebra.BigOperators.Fin

/-! # Coefficient sums at a recorded subdivision -/

public section

namespace ClusterFactorization.Boundary.History

private theorem insertion_vertices {n : ℕ} {c : Cycle n} (history : History n c)
    {r : Insertion} (mem : r ∈ history.reverseInsertions) :
    ∃ tail head inserted : Fin c.vertices.length,
      c.vertices[tail].id = r.tailId ∧ c.vertices[head].id = r.headId ∧
      c.vertices[inserted].id = r.insertedId ∧
      c.vertices[inserted].weight = c.vertices[tail].weight + c.vertices[head].weight := by
  induction history with
  | initial => simp at mem
  | @insert c prior lower edge ih =>
    rw [prior.reverseInsertions_insert] at mem
    rcases List.mem_cons.mp mem with rfl | mem
    · refine ⟨c.subdivideLift lower edge edge, c.subdivideLift lower edge (finRotate _ edge),
        c.subdivideInserted lower edge, ?_, ?_, ?_, ?_⟩
      · rw [c.subdivide_get_lift]
      · rw [c.subdivide_get_lift]
      · exact c.subdivide_inserted_id lower edge
      · rw [c.subdivide_get_inserted, c.insertedVertex_eq, c.subdivide_get_lift, c.subdivide_get_lift]
    · obtain ⟨tail, head, inserted, ht, hh, hi, hw⟩ := ih mem
      refine ⟨c.subdivideLift lower edge tail, c.subdivideLift lower edge head,
        c.subdivideLift lower edge inserted, ?_⟩
      simpa only [c.subdivide_get_lift] using And.intro ht (And.intro hh (And.intro hi hw))

/-- The strict-boundary incidences of a contracted class have sum one.
With total-transform weights the same incidences have sum zero. -/
theorem contraction_incidence_sums {n : ℕ} {c : Cycle n} (history : History n c)
    {r : Insertion} (mem : r ∈ history.reverseInsertions) :
    let incidence := fun i : Fin c.vertices.length =>
      if c.vertices[i].id = r.insertedId then (-1 : ℤ) else r.expectedIntersection c.vertices[i].id
    (∑ i, incidence i) = 1 ∧
    (∑ i, (c.vertices[i].weight : ℤ) * incidence i) = 0 := by
  obtain ⟨tail, head, inserted, ht, hh, hi, hw⟩ := history.insertion_vertices mem
  obtain ⟨ltTail, ltHead⟩ := history.reverseInsertions_endpoints_lt mem
  have notTail : inserted ≠ tail := by
    intro eq
    exact ltTail.ne (ht.symm.trans (eq ▸ hi))
  have notHead : inserted ≠ head := by
    intro eq
    exact ltHead.ne (hh.symm.trans (eq ▸ hi))
  have incidence (i : Fin c.vertices.length) :
      (if c.vertices[i].id = r.insertedId then (-1 : ℤ) else r.expectedIntersection c.vertices[i].id) =
        (if i = tail then 1 else 0) + (if i = head then 1 else 0) - (if i = inserted then 1 else 0) := by
    rw [Insertion.expectedIntersection, ← ht, ← hh, ← hi]
    simp only [c.vertexId_injective.eq_iff]
    by_cases he : i = inserted
    · subst i
      simp [notTail, notHead]
    · simp [he]
  dsimp only
  simp only [incidence, mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib, mul_ite,
    mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  constructor
  · decide
  · exact sub_eq_zero.mpr (by exact_mod_cast hw.symm)

end ClusterFactorization.Boundary.History
