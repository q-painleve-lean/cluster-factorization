/-
Copyright (c) 2026 The ClusterFactorization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ClusterFactorization contributors
-/

module

public import ClusterFactorization.Geometry.Toric.Algebraic.Fan.Complete
public import ClusterFactorization.Geometry.Toric.Algebraic.Fan.StarSubdivision.Basic
public import TauCeti.Geometry.Toric.Algebraic.Fan.StarSubdivision

/-!
# Agreement with Tau Ceti star subdivision

The integer insertion splits exactly the cone at the selected edge. The
compared fans use the same fixed lattice and the same ray generators.
-/

public section

open TauCeti.Toric

namespace ClusterFactorization.Fan

private theorem realRay_star_lift (f : Fan) (j k : Fin f.rays.size) :
    (f.starSubdivide j).realRay (f.starSubdivideLift j k) = f.realRay k := by
  simp only [realRay, starSubdivide_get_lift]

private theorem realRay_star_inserted (f : Fan) (j : Fin f.rays.size) :
    (f.starSubdivide j).realRay (f.starSubdivideInserted j) =
      f.realRay j + f.realRay (finRotate _ j) := by
  simp only [realRay, starSubdivide_get_inserted]
  funext i
  fin_cases i <;> simp

private theorem subdividedCone_mem (f : Fan) (j : Fin f.rays.size) (endpoint : Fin 2) :
    PointedCone.hull ℝ {f.realRay j + f.realRay (finRotate _ j),
      ![f.realRay j, f.realRay (finRotate _ j)] endpoint} ∈
      (f.toToricFan.starSubdivisionAlong f.isRegular_toToricFan
        (f.adjacentCone_mem_toToricFan j)).cones := by
  classical
  let Φ := f.toToricFan
  let σ := f.adjacentCone j
  have hσ := f.adjacentCone_mem_toToricFan j
  have hreg := f.isRegular_adjacentCone j
  let A := ToricRay.faceFinset (PointedCone.IsFaceOf.refl σ) (Φ.isToricCone hσ).fg
  let e := f.adjacentRayIndex j
  let : Fintype (ToricRay σ) := Fintype.ofEquiv (Fin 2) e.symm
  have hall : A = Finset.univ := by
    ext ρ
    exact iff_of_true ((ToricRay.mem_faceFinset _ _).2 ρ.val.isFaceOf.le) (Finset.mem_univ _)
  have hgen (k : Fin 2) : primitiveGenerator Φ.lattice hreg.toIsToricCone (e.symm k) =
      ![f.intRay j, f.intRay (finRotate _ j)] k :=
    ((f.isPrimitiveGenerator_adjacentRay j k).eq_primitiveGenerator _ _).symm
  have hsum : ∑ ρ ∈ A, primitiveGenerator Φ.lattice hreg.toIsToricCone ρ =
      f.intRay j + f.intRay (finRotate _ j) := by
    rw [hall, ← e.symm.sum_comp, Fin.sum_univ_two, hgen, hgen]
    rfl
  have hend : ((Int.castAddHom ℝ).compLeft (Fin 2))
      (![f.intRay j, f.intRay (finRotate _ j)] endpoint) =
      ![f.realRay j, f.realRay (finRotate _ j)] endpoint := by
    have two : ∀ k : Fin 2, k = 0 ∨ k = 1 := by decide
    rcases two endpoint with rfl | rfl <;> exact f.cast_intRay _
  apply (Φ.mem_starSubdivisionAlong_cones f.isRegular_toToricFan hσ).2
  refine .inr ⟨σ, hσ, le_rfl, ?_⟩
  change _ ∈ (TauCeti.Toric.Fan.starSubdivision Φ.lattice A hreg).cones
  rw [TauCeti.Toric.Fan.mem_starSubdivision_cones]
  refine ⟨{none, some (e.symm endpoint)}, ?_, ?_⟩
  · have hne : ∀ k : Fin 2, k.rev ≠ k := by decide
    exact ⟨e.symm endpoint.rev, by simp [hall], by simp [hne]⟩
  · rw [starSubdivisionCone_def, Set.image_pair, Set.image_pair, starSubdivisionGenerator_none,
      starSubdivisionGenerator_some, hsum, hgen, map_add, f.cast_intRay, f.cast_intRay, hend]

/-- Integer star subdivision of a ray cycle produces Tau Ceti's star subdivision of its fan. -/
theorem toToricFan_starSubdivide (f : Fan) (j : Fin f.rays.size) :
    (f.starSubdivide j).toToricFan =
      f.toToricFan.starSubdivisionAlong f.isRegular_toToricFan
        (f.adjacentCone_mem_toToricFan j) := by
  apply (f.starSubdivide j).toToricFan_eq_of_cones_subset
  let Ψ := f.toToricFan.starSubdivisionAlong f.isRegular_toToricFan
    (f.adjacentCone_mem_toToricFan j)
  intro σ hσ
  obtain ⟨k, hface⟩ := (f.starSubdivide j).mem_toToricFan_cones.mp hσ
  apply Ψ.mem_of_isFaceOf _ hface
  rcases f.starSubdivide_eq_inserted_or_lift j k with rfl | ⟨l, rfl⟩
  · rw [adjacentCone_eq_hull, starSubdivide_succ_inserted, realRay_star_inserted,
      realRay_star_lift, Matrix.range_cons_cons_empty]
    exact f.subdividedCone_mem j 1
  · by_cases hl : l = j
    · subst l
      rw [adjacentCone_eq_hull, starSubdivide_succ_edge, realRay_star_lift,
        realRay_star_inserted, Matrix.range_cons_cons_empty, Set.pair_comm]
      exact f.subdividedCone_mem j 0
    · rw [adjacentCone_eq_hull, starSubdivide_succ_lift _ _ _ hl, realRay_star_lift,
        realRay_star_lift, ← adjacentCone_eq_hull]
      exact f.toToricFan.mem_starSubdivisionAlong_cones_of_not_le f.isRegular_toToricFan
        (f.adjacentCone_mem_toToricFan j) (f.adjacentCone_mem_toToricFan l)
        (f.adjacentCone_not_le (Ne.symm hl))

/-- Every integer star step is a subdivision of the original Tau Ceti fan. -/
theorem starSubdivide_isSubdivision (f : Fan) (j : Fin f.rays.size) :
    (f.starSubdivide j).toToricFan.IsSubdivision f.toToricFan := by
  rw [f.toToricFan_starSubdivide j]
  refine f.toToricFan.starSubdivisionAlong_isSubdivision f.isRegular_toToricFan
    (f.adjacentCone_mem_toToricFan j) ?_
  intro hbot
  have hmem : f.realRay j ∈ f.adjacentCone j :=
    (f.mem_adjacentCone_iff_exists j _).2 ⟨1, 0, zero_le_one, le_rfl, by simp⟩
  rw [hbot] at hmem
  have hz : f.realRay j = 0 := by simpa using hmem
  simpa [hz] using f.realDet_adjacent j

end ClusterFactorization.Fan
