/-
Copyright (c) 2026 The ClusterFactorization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ClusterFactorization contributors
-/

module

public import ClusterFactorization.Lattice.Coordinates
public import TauCeti.LinearAlgebra.IntegralLattice.Gram

import TauCeti.LinearAlgebra.IntegralLattice.StandardCoordinates

/-!
# The auxiliary intersection matrix

The wall relations annihilate character relations in the full intersection
matrix. Its restriction to the retained generators provides integer Gram
coordinates and an interpretation in Tau Ceti's integral lattice API.
-/

public section

namespace ClusterFactorization.Fan

open Matrix
open scoped Matrix

/-- The coefficient of a ray in the sum of its two neighbors. -/
@[expose] def wallCoefficient (f : Fan) (i : Fin f.rays.size) : ℤ :=
  rayDet f.rays[(finRotate f.rays.size).symm i] f.rays[finRotate f.rays.size i]

/-- The two neighbouring rays sum to a multiple of the middle ray. -/
private theorem wall (f : Fan) (i : Fin f.rays.size) :
    f.rays[(finRotate f.rays.size).symm i] + f.rays[finRotate f.rays.size i] =
      f.wallCoefficient i • f.rays[i] := by
  have hp := f.smoothCycle.det_succ ((finRotate f.rays.size).symm i)
  have hn := f.smoothCycle.det_succ i
  simp only [Equiv.apply_symm_apply, rayDet, Matrix.det_fin_two_of] at hp hn
  apply Prod.ext
  · simp only [Prod.fst_add, Prod.smul_fst, wallCoefficient, rayDet, Matrix.det_fin_two_of]
    simp only [zsmul_eq_mul, Int.cast_id]
    linear_combination -f.rays[(finRotate f.rays.size).symm i].1 * hn -
      f.rays[finRotate f.rays.size i].1 * hp
  · simp only [Prod.snd_add, Prod.smul_snd, wallCoefficient, rayDet, Matrix.det_fin_two_of]
    simp only [zsmul_eq_mul, Int.cast_id]
    linear_combination -f.rays[(finRotate f.rays.size).symm i].2 * hn -
      f.rays[finRotate f.rays.size i].2 * hp

/-- The form on the free generators before imposing the character relations. -/
@[expose] def fullGram (f : Fan) (r : ℕ) : Matrix (Fin f.rays.size ⊕ Fin r) (Fin f.rays.size ⊕ Fin r) ℤ :=
  fun i j => match i, j with
  | .inl i, .inl j =>
    (if j = (finRotate f.rays.size).symm i then 1 else 0) +
      (if j = finRotate f.rays.size i then 1 else 0) -
      (if j = i then f.wallCoefficient i else 0)
  | .inr i, .inr j => if i = j then -1 else 0
  | _, _ => 0

theorem fullGram_isSymm (f : Fan) (r : ℕ) : (f.fullGram r).IsSymm := by
  ext i j
  change f.fullGram r j i = f.fullGram r i j
  rcases i with i | i <;> rcases j with j | j <;> simp only [fullGram]
  · have hprev : i = (finRotate f.rays.size).symm j ↔ j = finRotate f.rays.size i :=
      (Equiv.eq_symm_apply _).trans eq_comm
    have hnext : i = finRotate f.rays.size j ↔ j = (finRotate f.rays.size).symm i :=
      eq_comm.trans (Equiv.eq_symm_apply _).symm
    simp only [hprev, hnext]
    by_cases h : i = j
    · subst j
      simp [add_comm]
    · simp [h, Ne.symm h, add_comm]
  · simp only [eq_comm (a := j) (b := i)]

/-- The character relations lie in the kernel of the matrix on free generators. -/
theorem fullGram_mulVec_character (f : Fan) (r : ℕ) (m : ℤ × ℤ) :
    f.fullGram r *ᵥ f.characterRelations r m = 0 := by
  funext i
  rcases i with i | i
  · simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, fullGram, characterRelations,
      LinearMap.coe_mk, AddHom.coe_mk, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, mul_zero,
      Finset.sum_const_zero, add_zero, add_mul, sub_mul, ite_mul, one_mul, zero_mul,
      Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    have hx := congrArg Prod.fst (f.wall i)
    have hy := congrArg Prod.snd (f.wall i)
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd] at hx hy
    simp only [zsmul_eq_mul] at hx hy
    linear_combination m.1 * hx + m.2 * hy
  · simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, fullGram, characterRelations]

/-- The inclusion of the retained generator indices. -/
def basisIndex (f : Fan) (r : ℕ) : (f.RemainingRay ⊕ Fin r) → (Fin f.rays.size ⊕ Fin r) :=
  Sum.map Subtype.val id

/-- Gram matrix in the fixed integer coordinates. -/
def gram (f : Fan) (r : ℕ) : Matrix (f.RemainingRay ⊕ Fin r) (f.RemainingRay ⊕ Fin r) ℤ :=
  (f.fullGram r).submatrix (f.basisIndex r) (f.basisIndex r)

theorem gram_isSymm (f : Fan) (r : ℕ) : (f.gram r).IsSymm :=
  (f.fullGram_isSymm r).submatrix _

private theorem expand_single (f : Fan) (r : ℕ) (i : f.RemainingRay ⊕ Fin r) :
    f.expand r (Pi.single i 1) = Pi.single (f.basisIndex r i) 1 := by
  funext j
  rcases i with i | i <;> rcases j with j | j
  · by_cases hj : 2 ≤ j.val
    · simp [expand, Pi.single_apply, basisIndex, hj, Subtype.ext_iff]
    · have hne : i.val ≠ j := fun heq => hj (heq ▸ i.property)
      simp [expand, Pi.single_apply, basisIndex, hj, Ne.symm hne]
  · simp [expand, Pi.single_apply, basisIndex]
  · simp [expand, Pi.single_apply, basisIndex]
  · simp [expand, Pi.single_apply, basisIndex]

private theorem fullGram_expand (f : Fan) (r : ℕ) (x y : f.Coordinates r) :
    (f.fullGram r).toBilin' (f.expand r x) (f.expand r y) = (f.gram r).toBilin' x y := by
  have h : ((f.fullGram r).toBilin').comp (f.expand r) (f.expand r) = (f.gram r).toBilin' := by
    apply LinearMap.BilinForm.ext_basis (Pi.basisFun ℤ _)
    intro i j
    simp [LinearMap.BilinForm.comp_apply, Pi.basisFun_apply, expand_single, gram]
  exact congrArg (fun b : LinearMap.BilinForm ℤ (f.Coordinates r) => b x y) h

/-- The reduced Gram form preserves the intersection pairing on all free generators. -/
theorem fullGram_toBilin'_reduce (f : Fan) (r : ℕ) (x y : f.Generators r) :
    (f.fullGram r).toBilin' x y = (f.gram r).toBilin' (f.reduce r x) (f.reduce r y) := by
  let B := (f.fullGram r).toBilin'
  have hsymm := Matrix.isSymm_toBilin'_iff_isSymm.mpr (f.fullGram_isSymm r)
  have hzero (a b : f.Generators r) : B a (b - f.expand r (f.reduce r b)) = 0 := by
    have hk : b - f.expand r (f.reduce r b) ∈ (f.reduce r).ker := by
      rw [LinearMap.mem_ker]
      simp
    rw [f.ker_reduce, LinearMap.mem_range] at hk
    obtain ⟨m, hm⟩ := hk
    rw [← hm]
    simp [B, Matrix.toBilin'_apply', f.fullGram_mulVec_character]
  have hright (a b : f.Generators r) : B a b = B a (f.expand r (f.reduce r b)) := by
    simpa only [map_sub, sub_eq_zero] using hzero a b
  calc
    B x y = B y x := hsymm.eq _ _
    _ = B y (f.expand r (f.reduce r x)) := hright y x
    _ = B (f.expand r (f.reduce r x)) y := hsymm.eq _ _
    _ = B (f.expand r (f.reduce r x)) (f.expand r (f.reduce r y)) := hright _ y
    _ = _ := f.fullGram_expand _ _ _

/-- The integral lattice represented by the computed Gram matrix. -/
noncomputable def integralLattice (f : Fan) (r : ℕ) :
    TauCeti.IntegralLattice ((f.RemainingRay ⊕ Fin r) → ℚ) :=
  TauCeti.IntegralLattice.ofGramMatrix (Pi.basisFun ℚ _) (f.gram r) (f.gram_isSymm r)

/-- The canonical integral basis associated to the retained generator indices. -/
noncomputable def integralBasis (f : Fan) (r : ℕ) :
    Module.Basis (f.RemainingRay ⊕ Fin r) ℤ (f.integralLattice r) :=
  TauCeti.IntegralLattice.ofGramMatrix.basis (Pi.basisFun ℚ _) (f.gram r) (f.gram_isSymm r)

@[simp] theorem gramMatrix_integralBasis (f : Fan) (r : ℕ) :
    (f.integralLattice r).gramMatrix (f.integralBasis r) = f.gram r :=
  TauCeti.IntegralLattice.gramMatrix_ofGramMatrix _ _ _

/-- Interpret the quotient of the free generators in Tau Ceti's lattice carrier. -/
noncomputable def quotientIntegralEquiv (f : Fan) (r : ℕ) :
    f.AuxiliaryQuotient r ≃ₗ[ℤ] (f.integralLattice r) :=
  (f.quotientEquiv r).trans
    (TauCeti.IntegralLattice.ofGramMatrixBasisFunEquiv (f.gram r) (f.gram_isSymm r))

@[simp] theorem quotientIntegralEquiv_mk (f : Fan) (r : ℕ) (x : f.Generators r) :
    (f.quotientIntegralEquiv r (Submodule.Quotient.mk x) : (f.RemainingRay ⊕ Fin r) → ℚ) =
      fun i => (f.reduce r x i : ℚ) := by
  change (TauCeti.IntegralLattice.ofGramMatrixBasisFunEquiv (f.gram r) (f.gram_isSymm r)
    (f.quotientEquiv r (Submodule.Quotient.mk x)) : (f.RemainingRay ⊕ Fin r) → ℚ) = _
  rw [TauCeti.IntegralLattice.coe_ofGramMatrixBasisFunEquiv_apply, f.quotientEquiv_mk]

/-- Under the quotient identification, the native lattice form agrees with the free form. -/
theorem quotientIntegralEquiv_preserves_pairing (f : Fan) (r : ℕ) (x y : f.Generators r) :
    (f.integralLattice r).integralForm (f.quotientIntegralEquiv r (Submodule.Quotient.mk x))
      (f.quotientIntegralEquiv r (Submodule.Quotient.mk y)) = (f.fullGram r).toBilin' x y := by
  apply Int.cast_injective (α := ℚ)
  rw [TauCeti.IntegralLattice.integralForm_cast, f.quotientIntegralEquiv_mk,
    f.quotientIntegralEquiv_mk]
  change (TauCeti.IntegralLattice.ofGramMatrix (Pi.basisFun ℚ _) (f.gram r) (f.gram_isSymm r)).form
    (fun i => (f.reduce r x i : ℚ)) (fun i => (f.reduce r y i : ℚ)) = _
  rw [TauCeti.IntegralLattice.form_ofGramMatrix_basisFun_intCast, ← dotProduct_mulVec,
    ← Matrix.toBilin'_apply', f.fullGram_toBilin'_reduce]

end ClusterFactorization.Fan
