/-
Copyright (c) 2026 The ClusterFactorization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ClusterFactorization contributors
-/

module

public import ClusterFactorization.Geometry.Toric.Algebraic.Lattice.Boundary.PositiveCone

import ClusterFactorization.Geometry.Toric.Algebraic.Lattice.Interpolation.Sign
import ClusterFactorization.Geometry.Toric.Algebraic.Lattice.Signature
import ClusterFactorization.LinearAlgebra.IntegralLattice.Orthogonal.Lorentz
import ClusterFactorization.Algebra.Order.BigOperators.Finset.SumSquares

/-! # The exceptional sign and positive orientation under the specified contractions -/

public section

namespace ClusterFactorization

open Boundary

/-- The orthogonal decomposition decides the sign of a numerical exceptional class.
A nonzero component in both summands is tested by the orientation on the specified lattice. -/
theorem Boundary.ValidatedPresentation.auxiliary_exceptional_sign (p : ValidatedPresentation)
    (z : p.shape.LatticeCoordinates)
    (square : (p.shape.fan.gram p.shape.labels.size).toBilin' z z = -1)
    (canonical : (p.shape.fan.gram p.shape.labels.size).toBilin' p.shape.canonicalClass z = -1) :
    let s := p.contracted
    let x := s.projection z
    let a := (s.orthogonalCoordinates z).2
    z ∈ p.shape.numericalMonoid ↔
      (a = 0 ∧ x ∈ Lattice.positiveNumericalExceptionals s.gram.toBilin' (-p.boundarySum) (s.numericalMonoid)) ∨
        x = 0 ∨ (a ≠ 0 ∧ x ≠ 0 ∧ 0 ≤ s.gram.toBilin' x x ∧
          Lattice.positiveOrientation s.gram.toBilin' (s.numericalMonoid) x) := by
  classical
  let s := p.contracted
  let B := s.gram.toBilin'
  let x := s.projection z
  let a := (s.orthogonalCoordinates z).2
  let E := p.shape.numericalMonoid
  let E₀ := s.numericalMonoid
  obtain ⟨A, A_mem, A_square, nonnegative_A, positive_boundary⟩ := p.shape.exists_numericalClass_positiveSquare
  let h := s.projection A
  have h_mem : h ∈ E₀ := s.projection_mem_numericalMonoid A_mem
  have h_square : 0 < B h h := A_square.trans_le (s.auxiliarySquare_le_projected A)
  have nonnegative_h (y : Fin p.rank → ℤ) (mem : y ∈ E₀) : 0 ≤ B h y := by
    change 0 ≤ s.gram.toBilin' (s.projection A) y
    rw [← s.projection_pairing]
    exact nonnegative_A (s.embedding y) ((s.mem_numericalMonoid_iff_embedding y).mp mem)
  have negative : B h (-p.boundarySum) < 0 := by
    change s.gram.toBilin' (s.projection A) (-p.boundarySum) < 0
    rw [map_neg, neg_lt_zero, ← s.projection_pairing]
    exact (coordinates_identities p.contraction_eq).1.symm ▸ positive_boundary
  change z ∈ E ↔ (a = 0 ∧ x ∈ Lattice.positiveNumericalExceptionals B (-p.boundarySum) E₀) ∨ x = 0 ∨
    (a ≠ 0 ∧ x ≠ 0 ∧ 0 ≤ B x x ∧ Lattice.positiveOrientation B E₀ x)
  have decomposition : s.orthogonalCoordinates z = (x, a) :=
    Prod.ext (s.orthogonalCoordinates_fst z) rfl
  have old_square : B x x - ∑ i, a i * a i = -1 := by
    rw [s.orthogonalCoordinates_pairing, decomposition] at square
    exact square
  have old_canonical : B (-p.boundarySum) x - ∑ i, a i = -1 := by
    rw [s.orthogonalCoordinates_pairing, decomposition, s.orthogonalCoordinates_canonicalClass p.contraction_eq] at canonical
    simpa only [B, s, ValidatedPresentation.boundarySum, one_mul] using canonical
  have square_nonneg (nonzero : a ≠ 0) : 0 ≤ B x x := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp nonzero
    have positive : 0 < a i * a i := mul_self_pos.mpr hi
    have bound : a i * a i ≤ ∑ j, a j * a j :=
      Finset.single_le_sum (fun j _ => mul_self_nonneg (a j)) (Finset.mem_univ i)
    omega
  have orientation (nonzero : a ≠ 0) : Lattice.positiveOrientation B E₀ x ↔ 0 < B h x :=
    s.positiveOrientation_iff_pairing h x h_mem h_square nonnegative_h (square_nonneg nonzero)
  have positive_of_mem : z ∈ E → x ∈ E₀ := s.projection_mem_numericalMonoid
  constructor
  · intro mem
    by_cases empty : a = 0
    · simp only [empty, Pi.zero_apply, zero_mul, Finset.sum_const_zero, sub_zero] at old_square old_canonical
      exact Or.inl ⟨empty, old_square, old_canonical, positive_of_mem mem⟩
    · by_cases zero : x = 0
      · exact Or.inr (Or.inl zero)
      · exact Or.inr (Or.inr ⟨empty, zero, square_nonneg empty, (orientation empty).mpr (s.pairing_pos_of_mem_numericalMonoid h x h_square (square_nonneg empty) zero
        (nonnegative_h x (positive_of_mem mem)))⟩)
  · rintro (⟨empty, _, _, mem⟩ | zero | ⟨nonzero, _, _, positive⟩)
    · have eq : z = s.embedding x := by
        apply s.orthogonalCoordinates.injective
        rw [s.orthogonalCoordinates_embedding, decomposition, empty]
      rw [eq]
      exact (s.mem_numericalMonoid_iff_embedding x).mp mem
    · have norm : ∑ i, a i * a i = 1 := by rw [zero, map_zero] at old_square; omega
      have total : ∑ i, a i = 1 := by rw [zero, map_zero] at old_canonical; omega
      obtain ⟨i, one, vanish⟩ := Finset.exists_single_of_sum_eq_one_of_sum_sq_le_one a total (by
        simpa only [pow_two, norm] using (le_rfl : (1 : ℤ) ≤ 1))
      have repr := s.orthogonalCoordinates.symm_apply_apply z
      rw [decomposition, zero, s.orthogonalCoordinates_symm_apply, map_zero, zero_add] at repr
      change (∑ j : Fin s.exceptional.length, a j • s.exceptional[j].2) = z at repr
      rw [Finset.sum_eq_single i (fun j _ ne => by rw [vanish j ne, zero_smul]) (by simp),
        one, one_smul] at repr
      rw [← repr]
      exact s.exceptional_mem_numericalMonoid (List.getElem_mem i.isLt)
    · have sign := (orientation nonzero).mp positive
      by_contra ineffective
      have alt := (p.shape.commonPlaneDegree_spec z (square.trans canonical.symm)).2
      have other := alt.resolve_left ineffective
      have otherProjected := s.projection_mem_numericalMonoid other
      rw [map_sub, p.projection_canonicalClass] at otherProjected
      change -p.boundarySum - x ∈ E₀ at otherProjected
      have comp := nonnegative_h _ otherProjected
      rw [map_sub] at comp
      omega

/-- For nonnegative square, projection along the contracted directions detects the auxiliary orientation. -/
theorem Boundary.ValidatedPresentation.auxiliary_orientation (p : ValidatedPresentation)
    (z : p.shape.LatticeCoordinates) (nonnegative : 0 ≤ (p.shape.fan.gram p.shape.labels.size).toBilin' z z) :
    Lattice.positiveOrientation (p.shape.fan.gram p.shape.labels.size).toBilin' (p.shape.numericalMonoid) z ↔
      Lattice.positiveOrientation p.contracted.gram.toBilin' (p.contracted.numericalMonoid)
        (p.contracted.projection z) := by
  let s := p.contracted
  let B := s.gram.toBilin'
  let Q := (p.shape.fan.gram p.shape.labels.size).toBilin'
  let x := s.projection z
  change 0 ≤ Q z z at nonnegative
  obtain ⟨A, A_mem, A_pos, _⟩ := s.exists_numericalClass_positiveSquare
  let a := s.embedding A
  have a_mem : a ∈ p.shape.numericalMonoid := (s.mem_numericalMonoid_iff_embedding A).mp A_mem
  have a_pos : 0 < Q a a := by
    change 0 < Q (s.embedding A) (s.embedding A)
    rw [s.pairing]
    exact A_pos
  have aCone : A ∈ Lattice.positiveCone B (s.numericalMonoid) := ⟨A_pos, A, A_mem, A_pos, A_pos⟩
  have x_nonnegative : 0 ≤ B x x := by
    rw [s.orthogonalCoordinates_pairing z z, s.orthogonalCoordinates_fst] at nonnegative
    change 0 ≤ B x x - ∑ i, (s.orthogonalCoordinates z).2 i * (s.orthogonalCoordinates z).2 i at nonnegative
    have := Finset.sum_nonneg (fun i (_ : i ∈ Finset.univ) => mul_self_nonneg ((s.orthogonalCoordinates z).2 i))
    omega
  obtain ⟨h, h_mem, h_square, nonnegative_h, _⟩ := p.shape.exists_numericalClass_positiveSquare
  have strict_a : 0 < Q h a := by
    refine lt_of_le_of_ne (nonnegative_h a a_mem) (Ne.symm ?_)
    apply p.shape.fan.gram_pair_ne_zero_of_pos_of_nonneg _ _ _ h_square a_pos.le
    intro zero
    rw [zero, map_zero] at a_pos
    exact (lt_irrefl 0) a_pos
  rw [p.shape.positiveOrientation_iff_pairing h z h_mem h_square nonnegative_h nonnegative,
    s.positiveOrientation_iff_pairing_of_mem_positiveCone A x aCone x_nonnegative]
  have symmetric : Q.IsSymm := Matrix.isSymm_toBilin'_iff_isSymm.mpr (p.shape.fan.gram_isSymm p.shape.labels.size)
  have evaluate : Q a z = B A x := by
    change Q (s.embedding A) z = B A (s.projection z)
    rw [symmetric.eq, s.projection_pairing, s.pairing_isSymm.eq]
  rw [← evaluate]
  exact p.shape.fan.gram_pair_pos_iff_of_pair_pos p.shape.labels.size h a z h_square a_pos nonnegative strict_a

/-- The selected positive cone is the restriction of the auxiliary positive cone. -/
theorem Boundary.ValidatedPresentation.mem_positiveCone_iff_embedding (p : ValidatedPresentation)
    (x : Fin p.rank → ℤ) :
    x ∈ p.positiveCone ↔ p.contracted.embedding x ∈
      Lattice.positiveCone (p.shape.fan.gram p.shape.labels.size).toBilin' p.shape.numericalMonoid := by
  let s := p.contracted
  change (0 < s.gram.toBilin' x x ∧ _) ↔
    (0 < (p.shape.fan.gram p.shape.labels.size).toBilin' (s.embedding x) (s.embedding x) ∧ _)
  rw [s.pairing]
  refine and_congr_right (fun hs => ?_)
  have lifted : 0 ≤ (p.shape.fan.gram p.shape.labels.size).toBilin' (s.embedding x) (s.embedding x) := by
    rw [s.pairing]
    exact hs.le
  have orientation := p.auxiliary_orientation (s.embedding x) lifted
  rw [s.project_embed] at orientation
  exact orientation.symm

/-- The positive numerical exceptionals on the specified lattice are exactly the
positive auxiliary numerical exceptionals in the orthogonal image. -/
theorem Boundary.ValidatedPresentation.mem_positiveNumericalExceptionals_iff_embedding
    (p : ValidatedPresentation) (x : Fin p.rank → ℤ) :
    x ∈ p.positiveNumericalExceptionals ↔ p.contracted.embedding x ∈
      Lattice.positiveNumericalExceptionals (p.shape.fan.gram p.shape.labels.size).toBilin'
        p.shape.canonicalClass p.shape.numericalMonoid := by
  let s := p.contracted
  let Q := (p.shape.fan.gram p.shape.labels.size).toBilin'
  change (s.gram.toBilin' x x = -1 ∧ s.gram.toBilin' (-p.boundarySum) x = -1 ∧ x ∈ s.numericalMonoid) ↔
    (Q (s.embedding x) (s.embedding x) = -1 ∧ Q p.shape.canonicalClass (s.embedding x) = -1 ∧
      s.embedding x ∈ p.shape.numericalMonoid)
  rw [s.pairing, s.projection_pairing, p.projection_canonicalClass, s.mem_numericalMonoid_iff_embedding]

end ClusterFactorization
