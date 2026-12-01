/-
Copyright (c) 2026 The ClusterFactorization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ClusterFactorization contributors
-/

module

public import ClusterFactorization.Geometry.Toric.Algebraic.Lattice.Plane.Coordinates

import ClusterFactorization.Data.List.FinRange
import ClusterFactorization.Geometry.Toric.Algebraic.Lattice.Canonical

/-! # Integral rigidity of the plane center classes -/

public section

namespace ClusterFactorization

open PresentationShape (centerClass centerClass_inl centerClass_inr)

private theorem planeCenterClass_coordinates (p : PresentationShape) (path : Fan.StarPath planeFan p.fan)
    (c : Fin path.edges.length ⊕ Fin p.labels.size) :
    centerClass p path c = planePathClass p path 0
      (fun j => if Sum.inl j = c then -1 else 0) (fun j => if Sum.inr j = c then -1 else 0) := by
  cases c with
  | inl i => simpa only [centerClass_inl, Sum.inl.injEq, reduceCtorEq, ite_false]
      using (planePathClass_corner p path i).symm
  | inr i => simpa only [centerClass_inr, Sum.inr.injEq, reduceCtorEq, ite_false]
      using (planePathClass_exceptional p path i).symm

/-- An integral isometry carrying the plane line and canonical class carries each center to another center. -/
private theorem maps_planeCenterClass {p q : PresentationShape}
    (source : Fan.StarPath planeFan p.fan) (target : Fan.StarPath planeFan q.fan)
    (A : q.LatticeCoordinates ≃ₗ[ℤ] p.LatticeCoordinates)
    (pairing : ∀ x y, (p.fan.gram p.labels.size).toBilin' (A x) (A y) =
      (q.fan.gram q.labels.size).toBilin' x y)
    (line : A (planePathClass q target 1 (fun _ => 0) (fun _ => 0)) =
      planePathClass p source 1 (fun _ => 0) (fun _ => 0))
    (canonical : A q.canonicalClass = p.canonicalClass)
    (c : Fin target.edges.length ⊕ Fin q.labels.size) :
    ∃ j, A (centerClass q target c) = centerClass p source j := by
  apply exists_planeCenterClass_of_degree_zero p source
  · rw [planeDegree_apply, ← line, pairing]
    rw [← planeDegree_apply q target, planeCenterClass_coordinates, planeDegree_class]
  · rw [pairing, PresentationShape.centerClass_pairing, ite_eq_left rfl]
  · rw [← canonical, pairing, PresentationShape.canonicalClass_pair_center]

private theorem planeCenterClass_injective (p : PresentationShape) (path : Fan.StarPath planeFan p.fan) :
    Function.Injective (centerClass p path) := by
  intro i j eq
  by_contra different
  have h := congrArg ((p.fan.gram p.labels.size).toBilin' (centerClass p path i)) eq
  rw [PresentationShape.centerClass_pairing, PresentationShape.centerClass_pairing, ite_eq_left rfl, ite_eq_right different] at h
  omega

private def findPlaneCenter (p : PresentationShape) (path : Fan.StarPath planeFan p.fan)
    (x : p.LatticeCoordinates) (known : ∃ i, x = centerClass p path i) :
    { i // x = centerClass p path i } := by
  let test (i : Fin path.edges.length ⊕ Fin p.labels.size) := decide (x = centerClass p path i)
  cases found : (List.finRangeSum path.edges.length p.labels.size).find? test with
  | some i =>
    have hit : test i = true := List.find?_some found
    exact ⟨i, of_decide_eq_true hit⟩
  | none =>
    exfalso
    obtain ⟨i, hi⟩ := known
    exact (List.find?_eq_none.mp found i (List.mem_finRangeSum i)) (decide_eq_true hi)

/-- Recover the center permutation from a canonical-class isometry fixing the plane line. -/
def planeCenterEquiv {p q : PresentationShape}
    (source : Fan.StarPath planeFan p.fan) (target : Fan.StarPath planeFan q.fan)
    (L : q.LatticeCoordinates ≃ₗ[ℤ] p.LatticeCoordinates)
    (pairing : ∀ x y, (p.fan.gram p.labels.size).toBilin' (L x) (L y) =
      (q.fan.gram q.labels.size).toBilin' x y)
    (line : L (planePathClass q target 1 (fun _ => 0) (fun _ => 0)) =
      planePathClass p source 1 (fun _ => 0) (fun _ => 0))
    (canonical : L q.canonicalClass = p.canonicalClass) :
    { e : (Fin target.edges.length ⊕ Fin q.labels.size) ≃ (Fin source.edges.length ⊕ Fin p.labels.size) //
      ∀ i, L (centerClass q target i) = centerClass p source (e i) } := by
  let C := centerClass p source
  let D := centerClass q target
  let forward i := findPlaneCenter p source (L (D i)) (maps_planeCenterClass source target L pairing line canonical i)
  have reverse_pairing (x y : p.LatticeCoordinates) :
      (q.fan.gram q.labels.size).toBilin' (L.symm x) (L.symm y) =
        (p.fan.gram p.labels.size).toBilin' x y := by
    simpa only [LinearEquiv.apply_symm_apply] using (pairing (L.symm x) (L.symm y)).symm
  let backward j := findPlaneCenter q target (L.symm (C j))
    (maps_planeCenterClass target source L.symm reverse_pairing
      (L.symm_apply_eq.mpr line.symm) (L.symm_apply_eq.mpr canonical.symm) j)
  refine ⟨⟨fun i => (forward i).val, fun j => (backward j).val, ?_, ?_⟩, fun i => (forward i).property⟩
  · intro i
    apply planeCenterClass_injective q target
    calc
      _ = L.symm (C (forward i).val) := (backward (forward i).val).property.symm
      _ = L.symm (L (D i)) := congrArg L.symm (forward i).property.symm
      _ = D i := L.symm_apply_apply _
  · intro j
    apply planeCenterClass_injective p source
    calc
      _ = L (D (backward j).val) := (forward (backward j).val).property.symm
      _ = L (L.symm (C j)) := congrArg L (backward j).property.symm
      _ = C j := L.apply_symm_apply _

end ClusterFactorization
