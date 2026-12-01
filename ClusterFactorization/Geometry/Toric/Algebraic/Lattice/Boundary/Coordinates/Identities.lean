/-
Copyright (c) 2026 The ClusterFactorization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ClusterFactorization contributors
-/

module

public import ClusterFactorization.Geometry.Toric.Algebraic.Lattice.Boundary.Coordinates.Quotient
public import Mathlib.Algebra.GCDMonoid.Finset

public import ClusterFactorization.Combinatorics.Graph.Cycle.Pairing

import ClusterFactorization.Combinatorics.Graph.Cycle.Weights
import ClusterFactorization.Geometry.Toric.Algebraic.Lattice.Canonical
public import ClusterFactorization.Geometry.Toric.Algebraic.Lattice.Boundary.Coordinates.Splitting

/-! # Boundary and canonical identities of a successful contraction -/

public section

namespace ClusterFactorization

/-- Identities relating the contracted boundary to the auxiliary boundary and canonical class. -/
structure CoordinateIdentities (p : PresentationShape) {d : ℕ} (state : Boundary.Coordinates p d)
    (delta : Fin d → ℤ) : Prop where
  embedding_delta : state.embedding delta = p.weightedBoundary
  canonicalClass_eq : p.canonicalClass = -state.embedding delta + (state.exceptional.map Prod.snd).sum

namespace Boundary

open Matrix

private theorem projection_sum {p : PresentationShape} {d : ℕ} {s : Coordinates p d}
    (checked : coordinates p = .ok ⟨d, s⟩) (w : Fin p.cycle.vertices.length → ℤ)
    (minimal : ∀ i, p.cycle.vertices[i].id < p.n → w i = 1) :
    (∑ i : Fin p.cycle.vertices.length, w i • s.projection (p.boundaryClass (p.rayOfVertex i))) =
      ∑ j, s.boundaryAt j := by
  let projected := fun i => s.projection (p.boundaryClass (p.rayOfVertex i))
  let small := (Finset.univ : Finset (Fin p.cycle.vertices.length)).filter
    (fun i => p.cycle.vertices[i].id < p.n)
  let index (i : Fin p.cycle.vertices.length) (hi : i ∈ small) : Fin p.n :=
    ⟨p.cycle.vertices[i].id, (Finset.mem_filter.mp hi).2⟩
  have boundaryOf (j : Fin p.n) : (j.val, s.boundaryAt j) ∈ s.boundary := by
    rw [coordinates_boundary_eq checked]
    exact List.mem_map_of_mem (List.mem_finRange j)
  calc
    _ = ∑ i ∈ small, projected i := by
      rw [show small = Finset.univ.filter _ from rfl, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro i _
      by_cases hi : p.cycle.vertices[i].id < p.n
      · rw [minimal i hi, one_smul, ite_eq_left hi]
      · rw [ite_eq_right hi]
        rw [Coordinates.boundary_projection_inserted checked i (Nat.le_of_not_gt hi),
          smul_zero]
    _ = _ := by
      refine Finset.sum_bij index (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
      · intro i hi j hj eq
        exact p.cycle.vertexId_injective (congrArg Fin.val eq)
      · intro j _
        obtain ⟨i, hi, _⟩ := s.boundary_from_projection _ (boundaryOf j)
        have h : i ∈ small := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi.symm ▸ j.isLt⟩
        exact ⟨i, h, Fin.ext hi⟩
      · intro i hi
        exact Coordinates.boundary_projection checked i (index i hi) rfl

/-- The projected canonical class is the negative of the sum of the retained boundary classes. -/
theorem coordinates_projection_canonical {p : PresentationShape} {d : ℕ} {s : Coordinates p d}
    (checked : coordinates p = .ok ⟨d, s⟩) : s.projection p.canonicalClass = -(∑ j, s.boundaryAt j) := by
  rw [PresentationShape.canonicalClass, map_neg, neg_inj, map_sum]
  rw [← p.rayOfVertex.sum_comp (fun i => s.projection (p.boundaryClass i))]
  simpa only [one_smul] using projection_sum checked (fun _ => 1) (fun _ _ => rfl)

/-- Every successful contraction identifies the weighted strict boundary with the
sum of the retained classes, and recovers the canonical class from that sum and the exceptions. -/
theorem coordinates_identities {p : PresentationShape} {d : ℕ} {s : Coordinates p d}
    (checked : coordinates p = .ok ⟨d, s⟩) :
    CoordinateIdentities p s (∑ j, s.boundaryAt j) := by
  let A := (p.fan.gram p.labels.size).toBilin'
  let D := ∑ j, s.boundaryAt j
  have pairings (v : ℕ × p.LatticeCoordinates) (mem : v ∈ s.exceptional) :
      A p.canonicalClass v.2 = -1 ∧ A p.weightedBoundary v.2 = 0 := by
    obtain ⟨r, hr, _, intersection⟩ := coordinates_exceptionalIncidence checked v mem
    have incidence := p.history.contraction_incidence_sums hr
    dsimp only at incidence
    constructor
    · rw [PresentationShape.canonicalClass, map_neg, LinearMap.neg_apply, neg_inj]
      simp only [map_sum, LinearMap.sum_apply]
      rw [← p.rayOfVertex.sum_comp (fun i => (A (p.boundaryClass i)) v.2)]
      simpa only [A, intersection] using incidence.1
    · simp only [A, PresentationShape.weightedBoundary, map_sum, LinearMap.sum_apply, map_smul,
        LinearMap.smul_apply, smul_eq_mul, intersection]
      exact incidence.2
  have weighted : s.projection p.weightedBoundary = D := by
    simp only [PresentationShape.weightedBoundary, map_sum, map_smul]
    apply projection_sum checked
    intro i hi
    exact_mod_cast (ite_eq_left hi ▸ p.cycle.weights _ (List.getElem_mem i.isLt))
  have canonical : s.projection p.canonicalClass = -D := coordinates_projection_canonical checked
  refine ⟨?_, ?_⟩
  · change s.embedding D = p.weightedBoundary
    rw [← weighted]
    exact s.embedding_project_of_orthogonal _ (fun v mem => (pairings v mem).2)
  · have h := s.decomposition p.canonicalClass
    rw [canonical, map_neg] at h
    have he : (s.exceptional.map (fun v => A p.canonicalClass v.2 • v.2)) =
        s.exceptional.map (Neg.neg ∘ Prod.snd) := by
      apply List.map_congr_left
      intro v mem
      rw [(pairings v mem).1, neg_one_smul]
      rfl
    change -s.embedding D = p.canonicalClass + (s.exceptional.map (fun v => A p.canonicalClass v.2 • v.2)).sum at h
    rw [he, ← List.map_map (f := Prod.snd) (g := Neg.neg)] at h
    rw [← List.sum_neg] at h
    exact sub_eq_iff_eq_add.mp h.symm

/-- An integral pairing of one with the retained boundary sum certifies its primitive coordinates. -/
theorem Coordinates.boundary_sum_primitive_of_pairing_one {p : PresentationShape} {d : ℕ}
    (s : Coordinates p d) (y : Fin d → ℤ)
    (one : s.gram.toBilin' (∑ j, s.boundaryAt j) y = 1) :
    Finset.univ.gcd (fun i => ((∑ j, s.boundaryAt j) i).natAbs) = 1 := by
  let x := ∑ j, s.boundaryAt j
  change s.gram.toBilin' x y = 1 at one
  let g := Finset.univ.gcd (fun i => (x i).natAbs)
  have dvd (i : Fin d) : (g : ℤ) ∣ x i :=
    Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr (Finset.gcd_dvd (Finset.mem_univ i)))
  choose z hz using dvd
  have scaled : x = (g : ℤ) • z := funext hz
  apply Nat.dvd_one.mp
  apply Int.natCast_dvd_natCast.mp
  change (g : ℤ) ∣ 1
  rw [← one, scaled, map_smul, LinearMap.smul_apply, smul_eq_mul]
  exact dvd_mul_right _ _

/-- The canonical class has exceptional coefficient one in each contracted direction. -/
theorem Coordinates.orthogonalCoordinates_canonicalClass {p : PresentationShape} {d : ℕ} (s : Coordinates p d)
    (checked : coordinates p = .ok ⟨d, s⟩) :
    s.orthogonalCoordinates p.canonicalClass = (-(∑ j, s.boundaryAt j), fun _ => 1) := by
  apply s.orthogonalCoordinates.symm.injective
  rw [s.orthogonalCoordinates.symm_apply_apply, s.orthogonalCoordinates_symm_apply,
    (coordinates_identities checked).canonicalClass_eq]
  simp only [map_neg, one_smul, ← List.ofFn_getElem_eq_map, List.sum_ofFn]
  rfl

/-- The square of the retained boundary sum plus the contracted rank is ten. -/
theorem coordinates_boundary_square_add_rank {p : PresentationShape} {d : ℕ} {s : Coordinates p d}
    (checked : coordinates p = .ok ⟨d, s⟩) :
    s.gram.toBilin' (∑ j, s.boundaryAt j) (∑ j, s.boundaryAt j) + d = 10 := by
  let D := ∑ j, s.boundaryAt j
  have B := s.orthogonalCoordinates_pairing p.canonicalClass p.canonicalClass
  rw [s.orthogonalCoordinates_canonicalClass checked] at B
  change (p.fan.gram p.labels.size).toBilin' p.canonicalClass p.canonicalClass =
    s.gram.toBilin' (-D) (-D) - ∑ i : Fin s.exceptional.length, (1 : ℤ) at B
  simp only [map_neg, LinearMap.neg_apply, neg_neg, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at B
  change s.gram.toBilin' D D + (d : ℤ) = 10
  have hex : s.exceptional.length = p.history.reverseInsertions.length := by
    have h := congrArg List.length (coordinates_exceptionalIds checked)
    simpa only [List.length_map, List.length_reverse] using h
  have rank := coordinates_rank checked
  have canon := p.canonicalClass_square_add_rank
  omega

/-- An isotropic retained boundary sum therefore has rank ten. -/
theorem coordinates_rank_eq_ten {p : PresentationShape} {d : ℕ} {s : Coordinates p d}
    (checked : coordinates p = .ok ⟨d, s⟩)
    (isotropic : s.gram.toBilin' (∑ j, s.boundaryAt j) (∑ j, s.boundaryAt j) = 0) :
    d = 10 := by
  have rank := coordinates_boundary_square_add_rank checked
  rw [isotropic, zero_add] at rank
  exact_mod_cast rank

/-- The determinant of the minimal boundary with its last class omitted. -/
theorem Coordinates.boundary_castSucc_gramDet {p : PresentationShape} {d n : ℕ}
    (c : Coordinates p d) (size : p.n = n + 1)
    (pairing : ∀ i j, c.gram.toBilin' (c.boundaryAt i) (c.boundaryAt j) =
      cyclePairing p.n i j) :
    let entry (i : Fin n) := c.boundaryAt (finCongr size.symm i.castSucc)
    (Matrix.of fun i j => c.gram.toBilin' (entry i) (entry j)).det =
      (-1 : ℤ) ^ n * ((n : ℤ) + 1) := by
  dsimp only
  have form : (Matrix.of fun (i j : Fin n) =>
      c.gram.toBilin' (c.boundaryAt (finCongr size.symm i.castSucc))
        (c.boundaryAt (finCongr size.symm j.castSucc))) =
      Matrix.of (fun i j : Fin n => cyclePairing (n + 1) i.castSucc j.castSucc) := by
    ext i j
    rw [Matrix.of_apply, Matrix.of_apply, pairing, cyclePairing_cast]
  rw [form, det_cyclePairing_castSucc]

end Boundary
end ClusterFactorization
