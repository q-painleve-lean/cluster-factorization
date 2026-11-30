/-
Copyright (c) 2026 The QPainleve contributors, The ClusterFactorization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors, The ClusterFactorization contributors
-/

module

public import ClusterFactorization.Geometry.Toric.Algebraic.Fan.CyclicOrder
public import ClusterFactorization.Geometry.Toric.Algebraic.Lattice.Intersection

import Mathlib.LinearAlgebra.Quotient.Bilinear

/-! # The challenge's auxiliary lattice and its integer presentation

The challenge forms the intersection matrix before choosing any numbering of the
interior labels. Transporting both index sets recovers `Fan.fullGram`.
-/

public section

namespace QPainleveChallenge.Toric

open ClusterFactorization Matrix

variable {r : ℕ} [NeZero r] (u : ZMod r → ℤ × ℤ)

/-- Integer coefficients on the toric boundary and the interior exceptional generators. -/
abbrev V (I : Type) := ZMod r ⊕ I → ℤ

/-- The wall coefficient in the residue numbering of the challenge. -/
@[expose] def selfIntersectionDefect (j : ZMod r) : ℤ := det (u (j - 1)) (u (j + 1))

variable {I : Type}

/-- The intersection matrix in the generator numbering of the original challenge. -/
@[expose] def gram [DecidableEq I] : Matrix (ZMod r ⊕ I) (ZMod r ⊕ I) ℤ := fun a b =>
  match a, b with
  | .inl j, .inl k =>
      (if k = j + 1 then 1 else 0) + (if k = j - 1 then 1 else 0) -
        (if k = j then selfIntersectionDefect u j else 0)
  | .inr i, .inr j => if i = j then -1 else 0
  | _, _ => 0

variable (I) in
/-- The original intersection form before imposing character relations. -/
noncomputable def form₀ [Fintype I] [DecidableEq I] : LinearMap.BilinForm ℤ (V (r := r) I) :=
  (gram u).toBilin'

theorem form₀_apply [Fintype I] [DecidableEq I] (x y : V (r := r) I) :
    form₀ u I x y = x ⬝ᵥ (gram u *ᵥ y) :=
  (gram u).toBilin'_apply' x y

variable (I) in
/-- The two original coordinate-character relations. -/
def relations : Submodule ℤ (V (r := r) I) :=
  Submodule.span ℤ {Sum.elim (fun j => (u j).1) 0, Sum.elim (fun j => (u j).2) 0}

variable {u} {n : ℕ}

/-- Transport the toric and exceptional generators while preserving their respective summands. -/
def IsSmoothCompleteFan.generatorIndex (hu : IsSmoothCompleteFan u) (e : Fin n ≃ I) :
    Fin hu.toFan.rays.size ⊕ Fin n ≃ ZMod r ⊕ I :=
  hu.rayIndex.sumCongr e

@[simp] theorem IsSmoothCompleteFan.generatorIndex_inl (hu : IsSmoothCompleteFan u)
    (e : Fin n ≃ I) (j : Fin hu.toFan.rays.size) :
    hu.generatorIndex e (.inl j) = .inl (hu.rayIndex j) :=
  (rfl)

@[simp] theorem IsSmoothCompleteFan.generatorIndex_inr (hu : IsSmoothCompleteFan u)
    (e : Fin n ≃ I) (i : Fin n) : hu.generatorIndex e (.inr i) = .inr (e i) :=
  (rfl)

theorem IsSmoothCompleteFan.gram_submatrix [DecidableEq I] (hu : IsSmoothCompleteFan u) (e : Fin n ≃ I) :
    (gram u).submatrix (hu.generatorIndex e) (hu.generatorIndex e) = hu.toFan.fullGram n := by
  ext a b
  rcases a with a | a <;> rcases b with b | b
  · change gram u (I := I) (.inl (hu.rayIndex a)) (.inl (hu.rayIndex b)) =
      hu.toFan.fullGram n (.inl a) (.inl b)
    simp only [gram, Fan.fullGram, selfIntersectionDefect, Fan.wallCoefficient, IsSmoothCompleteFan.toFan_ray,
      det_eq_rayDet, ← IsSmoothCompleteFan.rayIndex_rotate, ← IsSmoothCompleteFan.rayIndex_rotate_symm,
      hu.rayIndex.injective.eq_iff]
    ring
  · rfl
  · rfl
  · change gram u (.inr (e a)) (.inr (e b)) = hu.toFan.fullGram n (.inr a) (.inr b)
    simp only [gram, Fan.fullGram, e.injective.eq_iff]

/-- Renumber the original generator coefficients by the finite presentation's indices. -/
def IsSmoothCompleteFan.generators (hu : IsSmoothCompleteFan u) (e : Fin n ≃ I) :
    V (r := r) I ≃ₗ[ℤ] hu.toFan.Generators n :=
  LinearEquiv.funCongrLeft ℤ ℤ (hu.generatorIndex e)

@[simp] theorem IsSmoothCompleteFan.generators_apply (hu : IsSmoothCompleteFan u)
    (e : Fin n ≃ I) (x : V (r := r) I) (i : Fin hu.toFan.rays.size ⊕ Fin n) :
    hu.generators e x i = x (hu.generatorIndex e i) :=
  (rfl)

theorem IsSmoothCompleteFan.form₀_generators [Fintype I] [DecidableEq I]
    (hu : IsSmoothCompleteFan u) (e : Fin n ≃ I) (x y : V (r := r) I) :
    form₀ u I x y = (hu.toFan.fullGram n).toBilin' (hu.generators e x) (hu.generators e y) := by
  rw [form₀, ← hu.gram_submatrix e, Matrix.toBilin'_apply', Matrix.toBilin'_apply',
    Matrix.submatrix_mulVec_equiv]
  have hx (v : V (r := r) I) : hu.generators e v ∘ (hu.generatorIndex e).symm = v := by
    funext i
    change v (hu.generatorIndex e ((hu.generatorIndex e).symm i)) = v i
    rw [Equiv.apply_symm_apply]
  simpa only [Equiv.symm_symm, hx] using
    (dotProduct_comp_equiv_symm (u := hu.generators e x)
      (x := gram u *ᵥ ((hu.generators e y) ∘ (hu.generatorIndex e).symm))
      (hu.generatorIndex e).symm).symm

theorem IsSmoothCompleteFan.relations_map (hu : IsSmoothCompleteFan u) (e : Fin n ≃ I) :
    (relations u I).map (hu.generators e).toLinearMap = (hu.toFan.characterRelations n).range := by
  have transport (a b : ℤ) : hu.generators e
      (a • (Sum.elim (fun j => (u j).1) 0 : V (r := r) I) + b • Sum.elim (fun j => (u j).2) 0) =
      hu.toFan.characterRelations n (a, b) := by
    funext j
    rcases j with j | j
    · change a * (u (hu.rayIndex j)).1 + b * (u (hu.rayIndex j)).2 =
        a * hu.toFan.rays[j].1 + b * hu.toFan.rays[j].2
      simp only [hu.toFan_ray]
    · change a * 0 + b * 0 = 0
      simp only [mul_zero, add_zero]
  ext x
  rw [Submodule.mem_map, LinearMap.mem_range]
  constructor
  · rintro ⟨v, hv, rfl⟩
    obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.mp hv
    exact ⟨(a, b), (transport a b).symm⟩
  · rintro ⟨⟨a, b⟩, rfl⟩
    exact ⟨_, Submodule.mem_span_pair.mpr ⟨a, b, rfl⟩, transport a b⟩

/-- The challenge's quotient by linear equivalence. -/
abbrev PicBlowup (u : ZMod r → ℤ × ℤ) (I : Type) := V (r := r) I ⧸ relations u I

/-- The original quotient lattice in the finite presentation's coordinates. -/
noncomputable def IsSmoothCompleteFan.picBlowupEquiv (hu : IsSmoothCompleteFan u) (e : Fin n ≃ I) :
    PicBlowup u I ≃ₗ[ℤ] hu.toFan.Coordinates n :=
  (Submodule.Quotient.equiv _ _ (hu.generators e) (hu.relations_map e)).trans (hu.toFan.quotientEquiv n)

@[simp] theorem IsSmoothCompleteFan.picBlowupEquiv_mk
    (hu : IsSmoothCompleteFan u) (e : Fin n ≃ I) (x : V (r := r) I) :
    hu.picBlowupEquiv e (Submodule.Quotient.mk x) = hu.toFan.reduce n (hu.generators e x) := by
  rw [picBlowupEquiv, LinearEquiv.trans_apply, Submodule.Quotient.equiv_apply,
    Submodule.mapQ_apply, Fan.quotientEquiv_mk]
  rfl

/-- The original form evaluated on the reduced integer representatives. -/
theorem IsSmoothCompleteFan.form₀_coordinates [Fintype I] [DecidableEq I]
    (hu : IsSmoothCompleteFan u) (e : Fin n ≃ I) (x y : V (r := r) I) :
    form₀ u I x y =
      (hu.toFan.gram n).toBilin' (hu.toFan.reduce n (hu.generators e x)) (hu.toFan.reduce n (hu.generators e y)) :=
  (hu.form₀_generators e x y).trans (hu.toFan.fullGram_toBilin'_reduce n _ _)

theorem IsSmoothCompleteFan.form₀_isSymm [Fintype I] [DecidableEq I]
    (hu : IsSmoothCompleteFan u) : (form₀ u I).IsSymm := by
  let e := (Fintype.equivFin I).symm
  refine ⟨fun x y => ?_⟩
  rw [hu.form₀_coordinates e x y, hu.form₀_coordinates e y x]
  exact (Matrix.isSymm_toBilin'_iff_isSymm.mpr (hu.toFan.gram_isSymm _)).eq _ _

private theorem IsSmoothCompleteFan.reduce_relation (hu : IsSmoothCompleteFan u)
    (e : Fin n ≃ I) {x : V (r := r) I} (hx : x ∈ relations u I) :
    hu.toFan.reduce n (hu.generators e x) = 0 := by
  apply LinearMap.mem_ker.mp
  rw [Fan.ker_reduce, ← hu.relations_map e]
  exact Submodule.mem_map_of_mem hx

/-- The original intersection form descended through the character relations. -/
noncomputable def picBlowupForm (u : ZMod r → ℤ × ℤ) [Fintype I] [DecidableEq I]
    (hu : IsSmoothCompleteFan u) : LinearMap.BilinForm ℤ (PicBlowup u I) := by
  let e := (Fintype.equivFin I).symm
  apply (form₀ u I).liftQ₂ (relations u I) (relations u I)
  · intro x hx
    apply LinearMap.mem_ker.mpr
    apply LinearMap.ext
    intro y
    rw [hu.form₀_coordinates e, hu.reduce_relation e hx]
    simp
  · intro x hx
    apply LinearMap.mem_ker.mpr
    apply LinearMap.ext
    intro y
    rw [LinearMap.flip_apply, hu.form₀_coordinates e, hu.reduce_relation e hx]
    simp

@[simp] theorem picBlowupForm_mk_mk (u : ZMod r → ℤ × ℤ) [Fintype I] [DecidableEq I]
    (hu : IsSmoothCompleteFan u) (x y : V (r := r) I) :
    picBlowupForm u hu (Submodule.Quotient.mk x) (Submodule.Quotient.mk y) = form₀ u I x y := by
  rw [picBlowupForm, LinearMap.liftQ₂_mk]

/-- The quotient equivalence preserves the original intersection form on all classes. -/
theorem IsSmoothCompleteFan.picBlowupEquiv_pairing [Fintype I] [DecidableEq I]
    (hu : IsSmoothCompleteFan u) (e : Fin n ≃ I) (x y : PicBlowup u I) :
    picBlowupForm u hu x y =
      (hu.toFan.gram n).toBilin' (hu.picBlowupEquiv e x) (hu.picBlowupEquiv e y) := by
  induction x using Submodule.Quotient.induction_on with
  | H x =>
    induction y using Submodule.Quotient.induction_on with
    | H y =>
      rw [picBlowupForm_mk_mk, picBlowupEquiv_mk, picBlowupEquiv_mk]
      exact hu.form₀_coordinates e x y

end QPainleveChallenge.Toric
