/-
Copyright (c) 2026 The ClusterFactorization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ClusterFactorization contributors
-/

module

public import ClusterFactorization.Geometry.Toric.Algebraic.Fan.Marked.Relabel
public import ClusterFactorization.Geometry.Toric.Algebraic.Lattice.Boundary.Basic
public import ClusterFactorization.Geometry.Toric.Algebraic.Lattice.Intersection

import ClusterFactorization.LinearAlgebra.Pi

/-! # Lattice pullback for a permutation of labels -/

public section

namespace ClusterFactorization.PresentationShape

/-- Relabeling fixes the toric basis directions and permutes the exceptional ones. -/
def relabelBasis (p : PresentationShape) (σ : Equiv.Perm (Fin p.labels.size)) :=
  (Equiv.refl p.fan.RemainingRay).sumCongr (p.relabelIndices σ)

/-- The induced auxiliary pullback permutes the exceptional coordinates. -/
def relabelPullback (p : PresentationShape) (σ : Equiv.Perm (Fin p.labels.size)) :
    p.fan.Coordinates (p.relabelShape σ).labels.size ≃ₗ[ℤ] p.LatticeCoordinates :=
  LinearEquiv.piCongrLeft' ℤ (fun _ => ℤ) (p.relabelBasis σ)

/-- A relabeled coordinate is read at the inverse image of the specified basis index. -/
theorem relabelPullback_apply (p : PresentationShape) (σ : Equiv.Perm (Fin p.labels.size))
    (x : p.fan.Coordinates (p.relabelShape σ).labels.size) (j : p.fan.RemainingRay ⊕ Fin p.labels.size) :
    p.relabelPullback σ x j = x ((p.relabelBasis σ).symm j) := by rfl

theorem relabelPullback_single (p : PresentationShape) (σ : Equiv.Perm (Fin p.labels.size))
    (i : p.fan.RemainingRay ⊕ Fin (p.relabelShape σ).labels.size) :
    p.relabelPullback σ (Pi.single i 1) = Pi.single (p.relabelBasis σ i) 1 :=
  LinearEquiv.piCongrLeft'_single (p.relabelBasis σ) i 1

theorem relabelPullback_toric (p : PresentationShape) (σ : Equiv.Perm (Fin p.labels.size))
    (u : Fin p.fan.rays.size) : p.relabelPullback σ (p.fan.toricBoundary (p.relabelShape σ).labels.size u) =
      p.fan.toricBoundary p.labels.size u := by
  funext j
  rw [relabelPullback_apply]
  cases j with
  | inl j =>
    have index : (p.relabelBasis σ).symm (.inl j) = .inl j := rfl
    rw [index]
    exact p.fan.toricBoundary_rayCoordinate _ _ u j
  | inr j =>
    have index : (p.relabelBasis σ).symm (.inr j) = .inr ((p.relabelIndices σ).symm j) := rfl
    rw [index]
    simp [Fan.toricBoundary_eq_reduce, Fan.reduce_label_apply]

theorem relabelPullback_exceptional (p : PresentationShape) (σ : Equiv.Perm (Fin p.labels.size))
    (i : Fin (p.relabelShape σ).labels.size) :
    p.relabelPullback σ ((p.relabelShape σ).exceptional i) = p.exceptional (p.relabelIndices σ i) :=
  p.relabelPullback_single σ (.inr i)

theorem relabelPullback_pairing (p : PresentationShape) (σ : Equiv.Perm (Fin p.labels.size))
    (x y : (p.relabelShape σ).LatticeCoordinates) :
    (p.fan.gram p.labels.size).toBilin' (p.relabelPullback σ x) (p.relabelPullback σ y) =
      (p.fan.gram (p.relabelShape σ).labels.size).toBilin' x y := by
  let A : p.fan.Coordinates (p.relabelShape σ).labels.size ≃ₗ[ℤ] p.LatticeCoordinates := p.relabelPullback σ
  have commutes : ((p.fan.gram p.labels.size).toBilin').comp A.toLinearMap A.toLinearMap =
      (p.fan.gram (p.relabelShape σ).labels.size).toBilin' := by
    apply LinearMap.BilinForm.ext_basis (Pi.basisFun ℤ (p.fan.RemainingRay ⊕ Fin (p.relabelShape σ).labels.size))
    intro i j
    simp only [Pi.basisFun_apply, LinearMap.BilinForm.comp_apply, LinearEquiv.coe_toLinearMap, A]
    rw [relabelPullback_single, relabelPullback_single, Matrix.toBilin'_single, Matrix.toBilin'_single]
    exact p.fan.gram_labelEquiv (p.relabelIndices σ) i j
  exact congrArg (fun B : LinearMap.BilinForm ℤ ((p.relabelShape σ).LatticeCoordinates) => B x y) commutes

theorem relabelPullback_boundary (p : PresentationShape) (σ : Equiv.Perm (Fin p.labels.size))
    (u : Fin p.fan.rays.size) : p.relabelPullback σ ((p.relabelShape σ).boundaryClass u) = p.boundaryClass u := by
  exact map_boundaryClass_of_reindex (p := p) (q := p.relabelShape σ) (p.relabelPullback σ).toLinearMap
    (Equiv.refl _) (p.relabelIndices σ) (p.relabel_label σ) (p.relabelPullback_toric σ)
    (p.relabelPullback_exceptional σ) u

end ClusterFactorization.PresentationShape
