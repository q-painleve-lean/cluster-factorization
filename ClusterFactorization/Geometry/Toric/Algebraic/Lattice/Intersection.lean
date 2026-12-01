/-
Copyright (c) 2026 The ClusterFactorization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ClusterFactorization contributors
-/

module

public import ClusterFactorization.Geometry.Toric.Algebraic.Lattice.Coordinates
public import TauCeti.LinearAlgebra.IntegralLattice.Gram

import ClusterFactorization.LinearAlgebra.Pi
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
theorem wall (f : Fan) (i : Fin f.rays.size) :
    f.rays[(finRotate f.rays.size).symm i] + f.rays[finRotate f.rays.size i] =
      f.wallCoefficient i • f.rays[i] := by
  have hp : rayDet f.rays[(finRotate f.rays.size).symm i] f.rays[i] = 1 := by
    simpa only [Equiv.apply_symm_apply] using f.smoothCycle.det_succ ((finRotate f.rays.size).symm i)
  exact rayNeighbors_eq_smul _ _ _ hp (f.smoothCycle.det_succ i)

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


/-- Reflection with reversed cyclic order preserves the full Gram matrix. -/
theorem fullGram_reflect {p q : Fan} {r s : ℕ}
    (e : Fin p.rays.size ≃ Fin q.rays.size) (labels : Fin r ≃ Fin s)
    (succ : ∀ i, e (finRotate _ i) = (finRotate _).symm (e i))
    (rays : ∀ i, q.rays[e i] = reflectRay p.rays[i])
    (i j : Fin p.rays.size ⊕ Fin r) :
    q.fullGram s (e.sumCongr labels i) (e.sumCongr labels j) = p.fullGram r i j := by
  rcases i with i | i <;> rcases j with j | j <;>
    simp only [Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr, Fan.fullGram, labels.injective.eq_iff]
  have pred (i : Fin p.rays.size) : e ((finRotate _).symm i) = finRotate _ (e i) := by
    have h := succ ((finRotate p.rays.size).symm i)
    rw [Equiv.apply_symm_apply, Equiv.eq_symm_apply] at h
    exact h.symm
  have wall : q.wallCoefficient (e i) = p.wallCoefficient i := by
    simp only [Fan.wallCoefficient]
    change rayDet q.rays[(finRotate q.rays.size).symm (e i)] q.rays[finRotate q.rays.size (e i)] = _
    have hnext := congrArg (fun a : Fin q.rays.size => q.rays[a]) (succ i)
    have hprev := congrArg (fun a : Fin q.rays.size => q.rays[a]) (pred i)
    rw [← hnext, ← hprev, rays, rays]
    rw [rayDet_reflectRay, rayDet_flip, neg_neg]
  rw [← succ, ← pred, wall]
  simp only [e.injective.eq_iff]
  rw [add_comm (if j = finRotate p.rays.size i then (1 : ℤ) else 0)]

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

/-- Gram matrix in the fixed integer coordinates. -/
def gram (f : Fan) (r : ℕ) : Matrix (f.RemainingRay ⊕ Fin r) (f.RemainingRay ⊕ Fin r) ℤ :=
  (f.fullGram r).submatrix (f.basisIndex r) (f.basisIndex r)

/-- Renumbering the orthogonal label coordinates preserves every Gram entry. -/
theorem gram_labelEquiv (f : Fan) {r s : ℕ} (e : Fin r ≃ Fin s)
    (i j : f.RemainingRay ⊕ Fin r) :
    f.gram s ((Equiv.refl f.RemainingRay).sumCongr e i) ((Equiv.refl f.RemainingRay).sumCongr e j) =
      f.gram r i j := by
  cases i <;> cases j <;> simp [gram, basisIndex, fullGram, e.injective.eq_iff]

theorem gram_isSymm (f : Fan) (r : ℕ) : (f.gram r).IsSymm :=
  (f.fullGram_isSymm r).submatrix _

/-- A retained toric generator is a unit vector in the standard coordinates. -/
theorem toricBoundary_remaining (f : Fan) (r : ℕ) (j : f.RemainingRay) :
    f.toricBoundary r j.val = Pi.single (.inl j) 1 := by
  rw [toricBoundary_eq_reduce]
  change f.reduce r (Pi.single (f.basisIndex r (.inl j)) 1) = _
  rw [← expand_single, reduce_expand]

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

/-- Entrywise invariance of the free Gram matrix suffices for the reduced lattice pairing. -/
theorem reindexCoordinates_pairing {f g : Fan} {r s : ℕ}
    (e : (Fin f.rays.size ⊕ Fin r) ≃ (Fin g.rays.size ⊕ Fin s))
    (entries : ∀ i j, g.fullGram s (e i) (e j) = f.fullGram r i j) (x y : f.Coordinates r) :
    (g.gram s).toBilin' (reindexCoordinates e x) (reindexCoordinates e y) = (f.gram r).toBilin' x y := by
  let G := LinearEquiv.piCongrLeft' ℤ (fun _ => ℤ) e
  have h : ((g.fullGram s).toBilin').comp G.toLinearMap G.toLinearMap = (f.fullGram r).toBilin' := by
    apply LinearMap.BilinForm.ext_basis (Pi.basisFun ℤ _)
    intro i j
    simp only [G, LinearMap.BilinForm.comp_apply, Pi.basisFun_apply, LinearEquiv.coe_coe,
      LinearEquiv.piCongrLeft'_single, Matrix.toBilin'_single, entries]
  have hab := congrArg (fun B : LinearMap.BilinForm ℤ (f.Generators r) => B (f.expand r x) (f.expand r y)) h
  change (g.fullGram s).toBilin' (G (f.expand r x)) (G (f.expand r y)) =
    (f.fullGram r).toBilin' (f.expand r x) (f.expand r y) at hab
  rw [g.fullGram_toBilin'_reduce, f.fullGram_toBilin'_reduce, f.reduce_expand, f.reduce_expand] at hab
  exact hab

/-- The intersection form of the reduced fan coordinates is symmetric. -/
theorem gram_toBilin'_isSymm (f : Fan) (r : ℕ) : (f.gram r).toBilin'.IsSymm :=
  Matrix.isSymm_toBilin'_iff_isSymm.mpr (f.gram_isSymm r)

/-- The toric classes pair by the corresponding entries of the full Gram matrix. -/
theorem toricBoundary_pairing_toricBoundary (f : Fan) (r : ℕ) (i j : Fin f.rays.size) :
    (f.gram r).toBilin' (f.toricBoundary r i) (f.toricBoundary r j) =
      f.fullGram r (.inl i) (.inl j) := by
  rw [toricBoundary_eq_reduce, toricBoundary_eq_reduce, ← fullGram_toBilin'_reduce, Matrix.toBilin'_single]

/-- Every toric class is orthogonal to the interior exceptional generators. -/
theorem toricBoundary_pairing_exceptional (f : Fan) (r : ℕ) (i : Fin f.rays.size) (j : Fin r) :
    (f.gram r).toBilin' (f.toricBoundary r i) (Pi.single (.inr j) 1) = 0 := by
  rw [toricBoundary_eq_reduce, ← f.reduce_exceptional_unit r j, ← fullGram_toBilin'_reduce,
    Matrix.toBilin'_single]
  rfl

/-- The interior exceptional generators are orthogonal with square minus one. -/
theorem exceptional_pairing_exceptional (f : Fan) (r : ℕ) (i j : Fin r) :
    (f.gram r).toBilin' (Pi.single (.inr i) 1) (Pi.single (.inr j) 1) =
      if i = j then -1 else 0 := by
  rw [← f.reduce_exceptional_unit r i, ← f.reduce_exceptional_unit r j,
    ← fullGram_toBilin'_reduce, Matrix.toBilin'_single]
  rfl

/-- The negative wall coefficient is the square of the toric boundary class. -/
theorem toricBoundary_square (f : Fan) (r : ℕ) (i : Fin f.rays.size) :
    (f.gram r).toBilin' (f.toricBoundary r i) (f.toricBoundary r i) = -f.wallCoefficient i := by
  have prev : i ≠ (finRotate _).symm i := (Equiv.eq_symm_apply _).not.mpr (f.finRotate_ne_self i)
  rw [f.toricBoundary_pairing_toricBoundary]
  simp only [fullGram, prev, (f.finRotate_ne_self i).symm, ite_false, ite_true, zero_add, zero_sub]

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

theorem castCoordinates_pairing (f : Fan) {m n : ℕ} (h : m = n) (x y : f.Coordinates m) :
    let cast := LinearEquiv.cast (R := ℤ) (M := f.Coordinates) h
    (f.gram n).toBilin' (cast x) (cast y) = (f.gram m).toBilin' x y := by
  subst n
  rfl

theorem fullGram_mulVec_toric (f : Fan) (r : ℕ) (u : Fin f.rays.size)
    (a : Fin f.rays.size → ℤ) (e : Fin r → ℤ) :
    (f.fullGram r *ᵥ Sum.elim a e) (.inl u) =
      a ((finRotate f.rays.size).symm u) + a (finRotate f.rays.size u) -
        f.wallCoefficient u * a u := by
  simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fan.fullGram, add_mul, sub_mul,
    ite_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_ite_eq']

theorem fullGram_mulVec_exceptional (f : Fan) (r : ℕ) (i : Fin r)
    (a : Fin f.rays.size → ℤ) (e : Fin r → ℤ) :
    (f.fullGram r *ᵥ Sum.elim a e) (.inr i) = -e i := by
  simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fan.fullGram, ite_mul, Finset.sum_ite_eq]

theorem castCoordinates_symm_pairing (f : Fan) {r s : ℕ} (h : r = s)
    (x y : f.Coordinates s) :
    (f.gram r).toBilin' ((LinearEquiv.cast (R := ℤ) (M := f.Coordinates) h).symm x) ((LinearEquiv.cast (R := ℤ) (M := f.Coordinates) h).symm y) =
      (f.gram s).toBilin' x y := by
  rw [← f.castCoordinates_pairing h, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]

/-- Pairing with an interior exceptional generator is the negative of its coordinate. -/
theorem gram_pairing_label (f : Fan) (r : ℕ) (x : f.Coordinates r) (i : Fin r) :
    (f.gram r).toBilin' x (Pi.single (.inr i) 1) = -x (.inr i) := by
  have hsym := Matrix.isSymm_toBilin'_iff_isSymm.mpr (f.gram_isSymm r)
  let a (j : Fin f.rays.size) := (f.expand r x) (.inl j)
  let e (j : Fin r) := x (.inr j)
  have hx : f.expand r x = Sum.elim a e := by
    funext j
    cases j <;> rfl
  conv_lhs => rw [hsym.eq, ← f.reduce_exceptional_unit r i, ← f.reduce_expand r x, ← f.fullGram_toBilin'_reduce]
  rw [Matrix.toBilin'_apply', hx]
  simp only [dotProduct, Pi.single_apply, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    Fan.fullGram_mulVec_exceptional]
  rfl

end ClusterFactorization.Fan
