/-
Copyright (c) 2026 The ClusterFactorization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ClusterFactorization contributors
-/

module

public import ClusterFactorization.Geometry.Toric.Algebraic.Lattice.Boundary.Coordinates.Contraction
public import ClusterFactorization.Geometry.Toric.Algebraic.Lattice.Frame
public import ClusterFactorization.Geometry.Toric.Algebraic.Lattice.Plane.Basic
public import ClusterFactorization.Geometry.Toric.Algebraic.Lattice.StarSubdivision.Path
public import Mathlib.LinearAlgebra.PerfectPairing.Basic

/-! # Integral duality for the auxiliary and contracted lattices -/

public section

namespace ClusterFactorization

open Matrix

private theorem planeGram_surjective (r : ℕ) :
    Function.Surjective (planeFan.gram r).toBilin' := by
  intro L
  let unit (i : planeFan.RemainingRay ⊕ Fin r) : planeFan.Coordinates r := Pi.single i 1
  let x := planeClass r (L (unit (.inl planeDegreeIndex))) (fun i => L (unit (.inr i)))
  refine ⟨x, (Pi.basisFun ℤ _).ext fun j => ?_⟩
  rw [Pi.basisFun_apply]
  change (planeFan.gram r).toBilin' x (unit j) = L (unit j)
  conv_lhs =>
    rw [← planeClass_coordinates r (unit j)]
  rw [planeClass_pairing]
  cases j with
  | inl j =>
    have h : j = planeDegreeIndex := by
      apply Subtype.ext
      apply Fin.ext
      have bound := j.val.isLt
      have lower := j.property
      change j.val.val < 3 at bound
      change 2 ≤ j.val.val at lower
      rw [planeDegreeIndex_val]
      omega
    subst j
    simp [unit]
  | inr j =>
    simp [unit, Pi.single_apply, mul_ite, eq_comm]

private theorem Fan.StarPath.gram_surjective_iff {f g : Fan} (path : StarPath f g) (r : ℕ) :
    Function.Surjective (g.gram r).toBilin' ↔ Function.Surjective (f.gram r).toBilin' := by
  let e := path.coordinates r
  constructor
  · intro h L
    let lift := (L.comp (LinearMap.fst ℤ _ _)).comp e.symm.toLinearMap
    obtain ⟨y, hy⟩ := h lift
    let z := e.symm y
    refine ⟨z.1, LinearMap.ext fun x => ?_⟩
    calc
      (f.gram r).toBilin' z.1 x = (g.gram r).toBilin' (e z) (e (x, 0)) := by
        rw [path.coordinates_pairing]
        simp
      _ = L x := by rw [show e z = y from e.apply_symm_apply y, hy]; simp [lift]
  · intro h L
    let old := (L.comp e.toLinearMap).comp (LinearMap.inl ℤ _ _)
    obtain ⟨u, hu⟩ := h old
    let corner (i : Fin path.edges.length) := -L (e (0, Pi.single i 1))
    let y := e (u, corner)
    have eq : ((g.gram r).toBilin' y).comp e.toLinearMap = L.comp e.toLinearMap := by
      apply LinearMap.prod_ext
      · apply LinearMap.ext
        intro x
        change (g.gram r).toBilin' (e (u, corner)) (e (x, 0)) = L (e (x, 0))
        rw [path.coordinates_pairing]
        simpa [old] using DFunLike.congr_fun hu x
      · apply (Pi.basisFun ℤ (Fin path.edges.length)).ext
        intro i
        rw [Pi.basisFun_apply]
        change (g.gram r).toBilin' (e (u, corner)) (e (0, Pi.single i 1)) = L (e (0, Pi.single i 1))
        rw [path.coordinates_pairing]
        simp [corner, Pi.single_apply]
    refine ⟨y, LinearMap.ext fun x => ?_⟩
    obtain ⟨z, rfl⟩ := e.surjective x
    exact DFunLike.congr_fun eq z

private theorem Fan.gram_surjective (f : Fan) (r : ℕ) :
    Function.Surjective (f.gram r).toBilin' := by
  let common := f.commonRefinement planeFan
  apply (common.leftPath.gram_surjective_iff r).mp
  have right := (common.rightPath.gram_surjective_iff r).mpr (planeGram_surjective r)
  let e := common.frame.coordinates r
  intro L
  obtain ⟨y, hy⟩ := right (L.comp e.toLinearMap)
  refine ⟨e y, LinearMap.ext fun x => ?_⟩
  obtain ⟨z, rfl⟩ := e.surjective x
  rw [common.frame.coordinates_pairing]
  exact DFunLike.congr_fun hy z

private theorem pairing_bijective_of_surjective {I : Type*} [Fintype I] [DecidableEq I]
    (B : LinearMap.BilinForm ℤ (I → ℤ)) (surj : Function.Surjective B) : Function.Bijective B := by
  let e := LinearEquiv.piRing ℤ ℤ I ℤ
  have h : Function.Surjective (e.toLinearMap.comp B) := e.surjective.comp surj
  have inject : Function.Injective (e ∘ B) :=
    OrzechProperty.injective_of_surjective_endomorphism (e.toLinearMap.comp B) h
  exact ⟨inject.of_comp, surj⟩

/-- The auxiliary Gram form identifies the integer coordinate space with its dual. -/
theorem Fan.gram_isPerfPair (f : Fan) (r : ℕ) : (f.gram r).toBilin'.IsPerfPair :=
  LinearMap.IsPerfPair.of_bijective _ (pairing_bijective_of_surjective _ (f.gram_surjective r))

/-- The contracted Gram form is perfect over the integers. -/
theorem Boundary.Coordinates.gram_isPerfPair {p : PresentationShape} {d : ℕ} (s : Boundary.Coordinates p d) :
    s.gram.toBilin'.IsPerfPair := by
  apply LinearMap.IsPerfPair.of_bijective
  apply pairing_bijective_of_surjective
  intro L
  obtain ⟨x, hx⟩ := (p.fan.gram_isPerfPair p.labels.size).bijective_left.surjective (L.comp s.projection)
  refine ⟨s.projection x, LinearMap.ext fun y => ?_⟩
  rw [← s.projection_pairing]
  have pair := DFunLike.congr_fun hx (s.embedding y)
  rw [LinearMap.comp_apply, s.project_embed] at pair
  exact pair

end ClusterFactorization
