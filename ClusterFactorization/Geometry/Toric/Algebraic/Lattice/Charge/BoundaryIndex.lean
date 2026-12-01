/-
Copyright (c) 2026 The ClusterFactorization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ClusterFactorization contributors
-/

module

public import ClusterFactorization.Geometry.Toric.Algebraic.Lattice.Charge.Index
public import ClusterFactorization.Geometry.Toric.Algebraic.Lattice.Charge.Null
public import ClusterFactorization.Geometry.Toric.Algebraic.Lattice.Boundary.Coordinates.Null.Saturation

import Mathlib.LinearAlgebra.FreeModule.Finite.Quotient
import Mathlib.Algebra.Group.Int.Units
import ClusterFactorization.LinearAlgebra.FreeModule.Int.Index
import TauCeti.LinearAlgebra.PerfectPairing.Basis
import ClusterFactorization.LinearAlgebra.Matrix.Determinant.Parity

/-! # The square of the boundary saturation index -/

public section

namespace ClusterFactorization

open Matrix

private theorem projectedSaturatedBoundarySpan_isPerfPair (data : RankTenBoundaryCoordinates)
    (f : Fin 10 → ℤ) (pair : data.contracted.gram.toBilin' data.delta f = 1)
    (square : data.contracted.gram.toBilin' f f = -1) :
    let B := data.contracted.gram.toBilin'
    let D := B.orthogonal (Submodule.span ℤ {data.delta})
    let W := B.orthogonal (Submodule.span ℤ (Set.range ![data.delta, f]))
    let S := (data.contracted.saturatedBoundarySpan.comap D.subtype).map (data.projectNullOrthogonal f pair)
    Finite (W ⧸ S) → ((B.restrict W).restrict S).IsPerfPair := by
  intro B D W S finite
  have full : S = ⊤ := by
    let _ : Finite (W ⧸ S) := finite
    have pos : 0 < S.toAddSubgroup.index := (Nat.card_pos : 0 < Nat.card (W ⧸ S))
    apply top_unique
    intro x _
    have multiple := S.toAddSubgroup.nsmul_index_mem x
    obtain ⟨k, hk, hlarge⟩ := (data.mem_projectedSaturatedBoundarySpan f pair _).mp multiple
    apply (data.mem_projectedSaturatedBoundarySpan f pair x).mpr
    refine ⟨k * (S.toAddSubgroup.index : ℤ), mul_ne_zero hk (by exact_mod_cast pos.ne'), ?_⟩
    rw [mul_smul, natCast_zsmul]
    exact hlarge
  let e : S ≃ₗ[ℤ] W := (LinearEquiv.ofEq _ _ full).trans Submodule.topEquiv
  have he (x : S) : e x = x.val := LinearEquiv.coe_ofEq_apply full x
  have form_eq : ((B.restrict W).restrict S).compl₁₂ e.symm e.symm = B.restrict W := by
    apply LinearMap.ext
    intro x
    apply LinearMap.ext
    intro y
    -- Identify the restricted form by applying the inclusion to both vectors.
    change (B.restrict W) (e.symm x).val (e.symm y).val = _
    rw [← he, ← he, e.apply_symm_apply, e.apply_symm_apply]
  let _ : (B.restrict W).IsPerfPair := data.nullPlane_orthogonal_isPerfPair f pair square
  exact LinearMap.IsPerfPair.congr (B.restrict W) e e _ form_eq

private theorem chargeIndex_factors (data : RankTenBoundaryCoordinates) :
    ∃ d : ℕ, data.shape.n = data.shape.chargeIndex ^ 2 * d ∧
      (data.shape.n = 4 → 2 ∣ d) ∧ (data.shape.n = 9 → d = 1) := by
  obtain ⟨f, pair, square⟩ := data.exists_null_partner
  obtain ⟨n, size⟩ := Nat.exists_eq_succ_of_ne_zero data.shape.history.base_pos.ne'
  let B := data.contracted.gram.toBilin'
  let D := B.orthogonal (Submodule.span ℤ {data.delta})
  let W := B.orthogonal (Submodule.span ℤ (Set.range ![data.delta, f]))
  let P := data.projectNullOrthogonal f pair
  let A := data.projectedBoundarySpan f pair
  let S := (data.contracted.saturatedBoundarySpan.comap D.subtype).map P
  have le : A ≤ S := by
    intro x hx
    exact (data.mem_projectedSaturatedBoundarySpan f pair x).mpr
      ⟨1, one_ne_zero, by simpa only [one_smul] using hx⟩
  let image := A.comap S.subtype
  have card : Nat.card (S ⧸ image) = data.shape.chargeIndex := by
    exact (Nat.card_congr (data.projectedBoundarySaturationQuotientEquiv f pair).symm.toEquiv).trans
      (Boundary.Coordinates.card_boundarySaturationQuotient data.contraction_eq data.exists_independent_charges)
  let a := data.projectedBoundaryBasis f pair size
  have rank : Module.finrank ℤ S = n := by
    have finite : Finite (S ⧸ image) := Nat.finite_of_card_ne_zero (card.trans_ne (PresentationShape.chargeIndex_pos data.exists_independent_charges).ne')
    calc
      Module.finrank ℤ S = Module.finrank ℤ image := ((Submodule.finiteQuotient_iff image).mp finite).symm
      _ = Module.finrank ℤ A := (Submodule.comapSubtypeEquivOfLe le).finrank_eq
      _ = n := by simpa only [Fintype.card_fin] using Module.finrank_eq_card_basis a
  let s : Module.Basis (Fin n) ℤ S := Module.finBasisOfFinrankEq ℤ S rank
  let incl : A →ₗ[ℤ] S := Submodule.inclusion le
  let t := LinearMap.toMatrix a s incl
  have index : t.det.natAbs = data.shape.chargeIndex :=
    (Submodule.natAbs_det_toMatrix_inclusion le a s).trans card
  -- Pulling the form back to the boundary span multiplies its determinant by the square of the index.
  let form := (B.restrict W).restrict S
  have entries : (form.comp incl incl).toMatrix a =
      Matrix.of (fun i j : Fin n => (B.restrict W)
        (data.projectedBoundaryClass f pair (finCongr size.symm i.castSucc))
        (data.projectedBoundaryClass f pair (finCongr size.symm j.castSucc))) := by
    ext i j
    rw [LinearMap.BilinForm.toMatrix_apply, Matrix.of_apply]
    -- Evaluate the restricted form in the ambient complement to use the boundary basis formula.
    change (B.restrict W) (a i).val (a j).val = _
    rw [data.projectedBoundaryBasis_val, data.projectedBoundaryBasis_val]
  have gram : ((form.comp incl incl).toMatrix a).det = (-1 : ℤ) ^ n * ((n : ℤ) + 1) := by
    rw [entries]
    exact data.projectedBoundaryClass_castSucc_gramDet f pair size
  rw [LinearMap.BilinForm.toMatrix_comp s a, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose] at gram
  have abs := congrArg Int.natAbs gram
  simp only [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_neg, Int.natAbs_one, one_pow,
    one_mul, ← Int.natCast_succ, Int.natAbs_natCast] at abs
  -- Read the common inclusion matrix on both sides of the Gram matrix.
  change t.det.natAbs * (form.toMatrix s).det.natAbs * t.det.natAbs = n + 1 at abs
  rw [index] at abs
  refine ⟨(form.toMatrix s).det.natAbs, ?_, ?_, ?_⟩
  · rw [size, Nat.succ_eq_add_one, ← abs, pow_two]
    ac_rfl
  · -- Three independent boundary classes give an even diagonal Gram matrix of odd rank.
    intro four
    have n3 : n = 3 := by omega
    let e := finCongr n3
    let G := form.toMatrix s
    let H := Matrix.reindex e e G
    have diagonal (i : Fin 3) : (2 : ℤ) ∣ H i i := by
      -- Compare the diagonal after reindexing the basis to Fin 3.
      change (2 : ℤ) ∣ (form.toMatrix s) (e.symm i) (e.symm i)
      rw [LinearMap.BilinForm.toMatrix_apply]
      let v := (s (e.symm i)).val
      -- The saturation vector still lies in the orthogonal complement of the null direction.
      change (2 : ℤ) ∣ B v.val v.val
      apply data.two_dvd_square_of_deltaOrthogonal
      exact (B.mem_orthogonal_iff.mp v.property) data.delta (Submodule.subset_span ⟨(0 : Fin 2), rfl⟩)
    have sym : H.IsSymm := by
      apply Matrix.IsSymm.ext
      intro i j
      -- Reindex the original symmetry identity to the three boundary labels.
      change G (e.symm j) (e.symm i) = G (e.symm i) (e.symm j)
      simp only [G, LinearMap.BilinForm.toMatrix_apply]
      exact ((data.contracted.pairing_isSymm.restrict W).restrict S).eq _ _
    have even := Matrix.two_dvd_det_fin_three_of_even_diagonal sym diagonal
    rw [show H.det = G.det from Matrix.det_reindex_self _ _] at even
    exact Int.natAbs_dvd_natAbs.mpr even
  · -- In rank eight the projected saturation has finite index in the full perfect complement.
    intro nine
    have n8 : n = 8 := by omega
    have rankW : Module.finrank ℤ W = 8 := data.nullPlane_orthogonal_finrank f pair square
    have finite : Finite (W ⧸ S) := (Submodule.finiteQuotient_iff S).mpr (rank.trans (n8.trans rankW.symm))
    have perfect : form.IsPerfPair := projectedSaturatedBoundarySpan_isPerfPair data f pair square finite
    exact Int.isUnit_iff_natAbs_eq.mp (Module.Basis.isUnit_det_of_isPerfPair s s form perfect)

/-- The square of the charge index divides the number of minimal boundary components. -/
theorem RankTenBoundaryCoordinates.chargeIndex_sq_dvd_boundaryCount (data : RankTenBoundaryCoordinates) :
    data.shape.chargeIndex ^ 2 ∣ data.shape.n := by
  obtain ⟨d, hd, _, _⟩ := chargeIndex_factors data
  exact ⟨d, hd⟩

/-- Charge index one occurs with at most eight boundary components. The remaining
possibilities are index two with eight components or index three with nine. -/
theorem RankTenBoundaryCoordinates.chargeIndex_cases (data : RankTenBoundaryCoordinates) :
    (data.shape.n ≤ 8 ∧ data.shape.chargeIndex = 1) ∨
    (data.shape.n = 8 ∧ data.shape.chargeIndex = 2) ∨
    (data.shape.n = 9 ∧ data.shape.chargeIndex = 3) := by
  obtain ⟨d, eq, four, nine⟩ := chargeIndex_factors data
  generalize hn : data.shape.n = n at eq four nine ⊢
  generalize ht : data.shape.chargeIndex = t at eq ⊢
  have hpos : 0 < n := hn ▸ data.shape.history.base_pos
  have tpos : 0 < t := ht ▸ (PresentationShape.chargeIndex_pos data.exists_independent_charges)
  have nle : n ≤ 9 := hn ▸ data.boundaryCount_le_nine
  have hsq : t ^ 2 ≤ n := Nat.le_of_dvd hpos ⟨d, eq⟩
  have ht3 : t ≤ 3 := by
    by_contra! large
    have lower : (4 : ℕ) ^ 2 ≤ t ^ 2 := Nat.pow_le_pow_left large 2
    norm_num at lower
    omega
  have hd : 0 < d := by
    by_contra! hd
    have zero : d = 0 := by omega
    simp [zero] at eq
    omega
  interval_cases t
  · have neq : n ≠ 9 := by
      intro h
      have one := nine h
      norm_num [one] at eq
      omega
    exact Or.inl ⟨by omega, rfl⟩
  · norm_num at eq
    have hn8 : n = 8 := by
      by_contra! different
      have h4 : n = 4 := by omega
      have even := four h4
      omega
    exact Or.inr (Or.inl ⟨hn8, rfl⟩)
  · exact Or.inr (Or.inr ⟨by omega, rfl⟩)

end ClusterFactorization
