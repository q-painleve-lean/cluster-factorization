/-
Copyright (c) 2026 The ClusterFactorization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ClusterFactorization contributors
-/

module
public import ClusterFactorization.Geometry.Toric.Algebraic.Lattice.Mutation.Basic

/-! # Marked boundary and contracted coordinates under mutation -/

public section

namespace ClusterFactorization.PresentationShape

/-- The marked boundary on the target is sent to the same vertex on the source. -/
theorem MutationPullback.markedBoundary_eq {p : PresentationShape} {k : Fin p.labels.size}
    {r : MutationResult p k} (I : MutationPullback r) (i : Fin p.cycle.vertices.length) :
    I.equivalence (r.shape.boundaryClass (r.shape.rayOfVertex (finCongr r.cycleSize_eq.symm i))) =
      p.boundaryClass (p.rayOfVertex i) := by
  rw [r.rayOfVertex_eq]
  exact I.boundaryClass_eq (p.rayOfVertex i)

/-- The auxiliary canonical class is preserved by mutation. -/
theorem MutationPullback.canonicalClass_eq {p : PresentationShape} {k : Fin p.labels.size}
    {r : MutationResult p k} (I : MutationPullback r) :
    I.equivalence r.shape.canonicalClass = p.canonicalClass := by
  simp only [canonicalClass, map_neg, map_sum]
  apply congrArg Neg.neg
  rw [← r.rayIndex.symm.sum_comp (fun i => I.equivalence (r.shape.boundaryClass i))]
  apply Finset.sum_congr rfl
  intro i _
  have h := I.boundaryClass_eq i
  dsimp only at h
  exact h

/-- The weighted total transform of the marked boundary is preserved by mutation. -/
theorem MutationPullback.weightedBoundary_eq {p : PresentationShape} {k : Fin p.labels.size}
    {r : MutationResult p k} (I : MutationPullback r) :
    I.equivalence r.shape.weightedBoundary = p.weightedBoundary := by
  let e := finCongr r.cycleSize_eq.symm
  let term (i : Fin r.shape.cycle.vertices.length) :=
    (r.shape.cycle.vertices[i].weight : ℤ) • I.equivalence (r.shape.boundaryClass (r.shape.rayOfVertex i))
  simp only [weightedBoundary, map_sum, map_smul]
  change (∑ i, term i) = _
  rw [← e.sum_comp term]
  apply Finset.sum_congr rfl
  intro i _
  have hv : r.shape.cycle.vertices[e i] = p.cycle.vertices[i] :=
    getElem_congr r.vertices_eq rfl (e i).isLt
  change (r.shape.cycle.vertices[e i].weight : ℤ) •
    I.equivalence (r.shape.boundaryClass (r.shape.rayOfVertex (e i))) = _
  have hw := congrArg Boundary.Vertex.weight hv
  change (r.shape.cycle.vertices[e i]).weight = _ at hw
  rw [hw, I.markedBoundary_eq i]

end ClusterFactorization.PresentationShape
