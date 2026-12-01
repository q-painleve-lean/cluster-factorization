/-
Copyright (c) 2026 The ClusterFactorization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ClusterFactorization contributors
-/

module

public import ClusterFactorization.Geometry.Toric.Algebraic.Fan.Marked.Basic

/-! # Permutations of the labels of a marked fan -/

public section

namespace ClusterFactorization.PresentationShape

/-- Renumber the labels without changing the fan and marked boundary. -/
@[expose] def relabelShape (p : PresentationShape) (σ : Equiv.Perm (Fin p.labels.size)) : PresentationShape :=
  { p with labels := Array.ofFn (fun i => p.labels[σ i]) }

/-- The equivalence from reordered label indices to the original indices. -/
@[expose] def relabelIndices (p : PresentationShape) (σ : Equiv.Perm (Fin p.labels.size)) :
    Fin (p.relabelShape σ).labels.size ≃ Fin p.labels.size :=
  (finCongr (Array.size_ofFn (f := fun i => p.labels[σ i]))).trans σ

theorem relabelIndices_apply (p : PresentationShape) (σ : Equiv.Perm (Fin p.labels.size))
    (i : Fin (p.relabelShape σ).labels.size) :
    p.relabelIndices σ i = σ (finCongr Array.size_ofFn i) := rfl

theorem relabel_label (p : PresentationShape) (σ : Equiv.Perm (Fin p.labels.size))
    (i : Fin (p.relabelShape σ).labels.size) : (p.relabelShape σ).labels[i] = p.labels[p.relabelIndices σ i] :=
  Array.getElem_ofFn i.isLt

theorem relabel_rayOfVertex (p : PresentationShape) (σ : Equiv.Perm (Fin p.labels.size))
    (i : Fin p.cycle.vertices.length) : (p.relabelShape σ).rayOfVertex i = p.rayOfVertex i := by
  apply Fin.ext
  have h := (p.relabelShape σ).rayOfVertex_val (show Fin (p.relabelShape σ).cycle.vertices.length from i)
  exact h.trans (p.rayOfVertex_val i).symm

end ClusterFactorization.PresentationShape
