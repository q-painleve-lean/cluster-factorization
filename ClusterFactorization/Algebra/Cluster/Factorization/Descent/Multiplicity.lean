/-
Copyright (c) 2026 The ClusterFactorization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ClusterFactorization contributors
-/

module

public import ClusterFactorization.Algebra.Cluster.Factorization.Boundary.Synchronize
public import ClusterFactorization.Geometry.Toric.Algebraic.Lattice.Interpolation.PositiveWeight
public import ClusterFactorization.Geometry.Toric.Algebraic.Lattice.Boundary.Coordinates.ZeroWeight

import Mathlib.Data.List.OfFn

/-! # Multiplicities under a marked auxiliary isometry -/

public section

namespace ClusterFactorization

theorem Fan.StarPath.cornerExceptional_square {f g : Fan} (path : Fan.StarPath f g)
    (r : ℕ) (i : Fin path.edges.length) :
    (g.gram r).toBilin' (path.cornerExceptional r i) (path.cornerExceptional r i) = -1 := by
  simp only [Fan.StarPath.cornerExceptional, Fan.StarPath.coordinates_pairing, map_zero,
    zero_sub, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]

namespace PresentationShape

theorem canonicalClass_pair_corner (p : PresentationShape) {f : Fan} (path : Fan.StarPath f p.fan)
    (i : Fin path.edges.length) :
    (p.fan.gram p.labels.size).toBilin' p.canonicalClass (path.cornerExceptional p.labels.size i) = -1 := by
  have h := Fan.StarPath.reduce_toricCoefficients path p.labels.size
    (fun _ => -1) (fun _ => -1) (fun _ => 1)
  rw [Fan.StarPath.toricCoefficients_canonical, ← p.canonicalClass_eq_reduce] at h
  simp only [h, Fan.StarPath.cornerExceptional, Fan.StarPath.coordinates_pairing, map_zero,
    neg_neg, one_mul, zero_sub, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

theorem canonicalClass_pair_exceptional (p : PresentationShape) (i : Fin p.labels.size) :
    (p.fan.gram p.labels.size).toBilin' p.canonicalClass (p.exceptional i) = -1 := by
  simp only [canonicalClass, map_neg, map_sum, LinearMap.neg_apply, LinearMap.sum_apply,
    p.boundaryClass_pairing_exceptional, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

theorem exceptional_square (p : PresentationShape) (i : Fin p.labels.size) :
    (p.fan.gram p.labels.size).toBilin' (p.exceptional i) (p.exceptional i) = -1 := by
  simp only [exceptional]
  rw [← p.fan.reduce_exceptional_unit, ← p.fan.fullGram_toBilin'_reduce, Matrix.toBilin'_single]
  simp [Fan.fullGram]

end PresentationShape

namespace CoordinateData

theorem weightedBoundary_pair_node (c : CoordinateData)
    (entry : ℕ × c.shape.LatticeCoordinates) (hm : entry ∈ c.contracted.exceptional) :
    (c.shape.fan.gram c.shape.labels.size).toBilin' c.shape.weightedBoundary entry.2 = 0 := by
  rw [← c.identities.1]
  exact c.contracted.orthogonal entry hm c.delta

theorem canonicalClass_pair_node (c : CoordinateData)
    (entry : ℕ × c.shape.LatticeCoordinates) (hm : entry ∈ c.contracted.exceptional) :
    (c.shape.fan.gram c.shape.labels.size).toBilin' c.shape.canonicalClass entry.2 = -1 := by
  let s := c.contracted
  let E := s.exceptional
  let B := (c.shape.fan.gram c.shape.labels.size).toBilin'
  have hsym := Matrix.isSymm_toBilin'_iff_isSymm.mpr (c.shape.fan.gram_isSymm c.shape.labels.size)
  obtain ⟨j, hj, he⟩ := List.mem_iff_getElem.mp hm
  let i : Fin E.length := ⟨j, hj⟩
  have hin : E[i] = entry := he
  have hK : c.shape.canonicalClass = -c.shape.weightedBoundary + ∑ j : Fin E.length, E[j].2 := by
    rw [← Fin.sum_ofFn, ← c.identities.1, c.identities.2]
    exact congrArg (-c.contracted.embedding c.delta + ·)
      (congrArg List.sum (List.ofFn_getElem_eq_map E Prod.snd).symm)
  rw [hK, map_add, map_neg, map_sum, LinearMap.add_apply, LinearMap.neg_apply,
    LinearMap.sum_apply, c.weightedBoundary_pair_node entry hm, neg_zero, zero_add]
  change (∑ j : Fin E.length, B E[j].2 entry.2) = -1
  have hp (j : Fin E.length) : B E[j].2 entry.2 = if j = i then -1 else 0 := by
    by_cases h : j = i
    · rw [h, hin]
      simpa only [ite_true] using s.exceptional_squares entry hm
    · rw [ite_eq_right h, ← hin]
      rcases lt_or_gt_of_ne h with hlo | hhi
      · exact s.exceptional_pairs.rel_getElem_of_lt j.isLt i.isLt hlo
      · rw [hsym.eq]
        exact s.exceptional_pairs.rel_getElem_of_lt i.isLt j.isLt hhi
  calc
    _ = ∑ j : Fin E.length, if j = i then (-1 : ℤ) else 0 :=
      Finset.sum_congr rfl fun j _ => hp j
    _ = -1 := by simp

theorem weightedBoundary_pair_toric_nonneg (c : CoordinateData) (u : Fin c.shape.fan.rays.size) :
    0 ≤ (c.shape.fan.gram c.shape.labels.size).toBilin'
      c.shape.weightedBoundary (c.shape.fan.toricBoundary c.shape.labels.size u) := by
  rw [c.shape.toricBoundary_eq_boundary_add_exceptional, map_add,
    c.weightedBoundary_pair_boundary, zero_add, map_sum]
  exact Finset.sum_nonneg fun i _ => (c.shape.weightedBoundary_pair_exceptional i).le

theorem weightedBoundary_pair_corner_nonneg (c : CoordinateData) {f : Fan}
    (path : Fan.StarPath f c.shape.fan) (i : Fin path.edges.length) :
    0 ≤ (c.shape.fan.gram c.shape.labels.size).toBilin'
      c.shape.weightedBoundary (path.cornerExceptional c.shape.labels.size i) := by
  let L := (c.shape.fan.gram c.shape.labels.size).toBilin' c.shape.weightedBoundary
  exact (c.weightedBoundary_pair_toric_nonneg _).trans
    (path.toricBoundary_le_cornerExceptional c.shape.labels.size L c.weightedBoundary_pair_toric_nonneg i)

end CoordinateData

namespace Descent

private theorem planeDegree_nonneg_of_node_translation (c : CoordinateData)
    (plane : Fan.StarPath planeFan c.shape.fan) (entry : ℕ × c.shape.LatticeCoordinates)
    (hm : entry ∈ c.contracted.exceptional) (t : ℕ) :
    0 ≤ planeDegree c.shape plane (entry.2 + (t : ℤ) • c.shape.weightedBoundary) := by
  let L := planeDegree c.shape plane
  have hn := (c.contracted.nonnegative_transforms L (planeDegree_boundary_nonneg c.shape plane)).2 entry hm
  have hd : 0 ≤ L c.shape.weightedBoundary := by
    simp only [PresentationShape.weightedBoundary, map_sum, map_smul, smul_eq_mul]
    exact Finset.sum_nonneg fun j _ =>
      mul_nonneg (Int.natCast_nonneg _) (planeDegree_boundary_nonneg c.shape plane _)
  change 0 ≤ L (entry.2 + (t : ℤ) • c.shape.weightedBoundary)
  rw [map_add, map_smul, smul_eq_mul]
  exact add_nonneg hn (mul_nonneg (Int.natCast_nonneg t) hd)

/-- The multiplicity at a corner is nonnegative when the residual isometry transports
the canonical class, total boundary and contracted node classes. -/
theorem corner_multiplicity_nonnegative (source target : CoordinateData)
    (targetPlane : Fan.StarPath planeFan target.shape.fan)
    {f : Fan} (path : Fan.StarPath f source.shape.fan) (i : Fin path.edges.length)
    (g : source.shape.LatticeCoordinates ≃ₗ[ℤ] target.shape.LatticeCoordinates)
    (pairing : ∀ x y,
      (target.shape.fan.gram target.shape.labels.size).toBilin' (g x) (g y) =
        (source.shape.fan.gram source.shape.labels.size).toBilin' x y)
    (hK : g source.shape.canonicalClass = target.shape.canonicalClass)
    (hD : g source.shape.weightedBoundary = target.shape.weightedBoundary)
    (hnode : ∀ entry ∈ source.contracted.exceptional, ∃ v ∈ target.contracted.exceptional, g entry.2 = v.2) :
    0 ≤ planeDegree target.shape targetPlane (g (path.cornerExceptional source.shape.labels.size i)) := by
  let P := path.cornerExceptional source.shape.labels.size i
  have hs : (source.shape.fan.gram source.shape.labels.size).toBilin' P P = -1 :=
    path.cornerExceptional_square source.shape.labels.size i
  have hC : (source.shape.fan.gram source.shape.labels.size).toBilin' source.shape.canonicalClass P = -1 :=
    source.shape.canonicalClass_pair_corner path i
  have hw := source.weightedBoundary_pair_corner_nonneg path i
  rcases hw.eq_or_lt with hz | hp
  · obtain ⟨entry, hm, t, ht⟩ := corner_of_zero_weight source path i hs hC hz.symm
    obtain ⟨v, hv, he⟩ := hnode entry hm
    change P = entry.2 + (t : ℤ) • source.shape.weightedBoundary at ht
    change 0 ≤ planeDegree target.shape targetPlane (g P)
    rw [ht, map_add, map_smul, he, hD]
    exact planeDegree_nonneg_of_node_translation target targetPlane v hv t
  · apply planeDegree_nonneg_of_positive_weight target targetPlane (g P)
    · rw [pairing, hs]
    · rw [← hK, pairing, hC]
    · rw [← hD, pairing]
      exact hp

/-- The same isometry gives nonnegative multiplicities at the interior labels. -/
theorem label_multiplicity_nonnegative (source target : CoordinateData)
    (targetPlane : Fan.StarPath planeFan target.shape.fan) (i : Fin source.shape.labels.size)
    (g : source.shape.LatticeCoordinates ≃ₗ[ℤ] target.shape.LatticeCoordinates)
    (pairing : ∀ x y,
      (target.shape.fan.gram target.shape.labels.size).toBilin' (g x) (g y) =
        (source.shape.fan.gram source.shape.labels.size).toBilin' x y)
    (hK : g source.shape.canonicalClass = target.shape.canonicalClass)
    (hD : g source.shape.weightedBoundary = target.shape.weightedBoundary) :
    0 ≤ planeDegree target.shape targetPlane (g (source.shape.exceptional i)) := by
  apply planeDegree_nonneg_of_positive_weight target targetPlane (g (source.shape.exceptional i))
  · rw [pairing, source.shape.exceptional_square]
  · rw [← hK, pairing, source.shape.canonicalClass_pair_exceptional]
  · rw [← hD, pairing]
    exact source.shape.weightedBoundary_pair_exceptional i

end Descent

namespace Boundary.SynchronizedInput

open Descent

/-- Preservation of the minimal summand forces a transported node class to have
zero total-boundary translation in its target node basis. -/
theorem transports_node (s : SynchronizedInput)
    (plane : Fan.StarPath planeFan s.targetSide.target.shape.fan)
    (entry : ℕ × s.sourceSide.target.shape.LatticeCoordinates)
    (hm : entry ∈ s.sourceSide.target.contracted.exceptional) :
    ∃ v ∈ s.targetSide.target.contracted.exceptional, s.pullback.symm entry.2 = v.2 := by
  let source := s.sourceSide.target
  let target := s.targetSide.target
  let p := target.shape
  let B := (p.fan.gram p.labels.size).toBilin'
  let e := s.pullback.symm entry.2
  have he : s.pullback e = entry.2 := s.pullback.apply_symm_apply _
  have sq : B e e = -1 := by
    change (p.fan.gram p.labels.size).toBilin' e e = -1
    rw [← s.preservesPairing, he]
    exact source.contracted.exceptional_squares entry hm
  have hc : B p.canonicalClass e = -1 := by
    change (p.fan.gram p.labels.size).toBilin' target.shape.canonicalClass e = -1
    rw [← s.preservesPairing, s.preserves_canonical, he]
    exact source.canonicalClass_pair_node entry hm
  have hz : B p.weightedBoundary e = 0 := by
    change (p.fan.gram p.labels.size).toBilin' target.shape.weightedBoundary e = 0
    rw [← s.preservesPairing, s.preserves_weightedBoundary, he]
    exact source.weightedBoundary_pair_node entry hm
  obtain ⟨v, hv, t, ht⟩ := exceptional_of_zero_weight target e sq hc hz
  let line := planePathClass p plane 1 (fun _ => 0) (fun _ => 0)
  let x := target.contracted.projection line
  have hp : B (target.contracted.embedding x) p.weightedBoundary = B line p.weightedBoundary := by
    rw [← target.identities.1, target.contracted.pairing, target.contracted.projection_pairing]
  have positive : 0 < B (target.contracted.embedding x) p.weightedBoundary := by
    rw [hp]
    simpa only [planeDegree_apply] using planeDegree_weightedBoundary_pos p plane
  have ho : B (target.contracted.embedding x) e = 0 := by
    change (p.fan.gram p.labels.size).toBilin' (target.contracted.embedding x) e = 0
    rw [← s.preservesPairing, he]
    have hmin := LinearMap.congr_fun s.minimal_action x
    change s.pullback (target.contracted.embedding x) = _ at hmin
    rw [hmin]
    exact source.contracted.orthogonal entry hm _
  change e = v.2 + t • p.weightedBoundary at ht
  rw [ht, map_add, map_smul, smul_eq_mul, target.contracted.orthogonal v hv x, zero_add] at ho
  have ht0 := (mul_eq_zero.mp ho).resolve_right positive.ne'
  exact ⟨v, hv, by simpa [ht0] using ht⟩

theorem corner_multiplicity_nonnegative (s : SynchronizedInput)
    (targetPlane : Fan.StarPath planeFan s.targetSide.target.shape.fan)
    {f : Fan} (path : Fan.StarPath f s.sourceSide.target.shape.fan) (i : Fin path.edges.length) :
    0 ≤ planeDegree s.targetSide.target.shape targetPlane
      (s.pullback.symm (path.cornerExceptional s.sourceSide.target.shape.labels.size i)) := by
  apply Descent.corner_multiplicity_nonnegative s.sourceSide.target s.targetSide.target
    targetPlane path i s.pullback.symm
  · intro x y
    rw [← s.preservesPairing, s.pullback.apply_symm_apply, s.pullback.apply_symm_apply]
  · exact s.pullback.symm_apply_eq.mpr s.preserves_canonical.symm
  · exact s.pullback.symm_apply_eq.mpr s.preserves_weightedBoundary.symm
  · exact s.transports_node targetPlane

theorem label_multiplicity_nonnegative (s : SynchronizedInput)
    (targetPlane : Fan.StarPath planeFan s.targetSide.target.shape.fan)
    (i : Fin s.sourceSide.target.shape.labels.size) :
    0 ≤ planeDegree s.targetSide.target.shape targetPlane
      (s.pullback.symm (s.sourceSide.target.shape.exceptional i)) := by
  apply Descent.label_multiplicity_nonnegative s.sourceSide.target s.targetSide.target
    targetPlane i s.pullback.symm
  · intro x y
    rw [← s.preservesPairing, s.pullback.apply_symm_apply, s.pullback.apply_symm_apply]
  · exact s.pullback.symm_apply_eq.mpr s.preserves_canonical.symm
  · exact s.pullback.symm_apply_eq.mpr s.preserves_weightedBoundary.symm

end Boundary.SynchronizedInput
end ClusterFactorization
