/-
Copyright (c) 2026 The ClusterFactorization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ClusterFactorization contributors
-/

module

public import ClusterFactorization.LinearAlgebra.Matrix.Cache
public import Mathlib.Data.Int.GCD
public import Mathlib.LinearAlgebra.Prod
public import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Coordinates for an integer kernel

Boundary contractions need a computable basis of the kernel of a primitive integer
row. The change of coordinates below records both directions, using one extended
Euclidean step per additional column.
-/

public section

open scoped BigOperators Matrix

namespace Int

/-- A Bézout change of integer coordinates making the first coordinate the primitive part
of the row `(a, b)`. The zero row uses the identity. -/
def gcdPairEquiv (a b : ℤ) : (ℤ × ℤ) ≃ₗ[ℤ] ℤ × ℤ :=
  if h : a = 0 ∧ b = 0 then .refl ℤ _ else
    let g : ℤ := a.gcd b
    let p := a / g
    let q := b / g
    let s := a.gcdA b
    let t := a.gcdB b
    have hg : g ≠ 0 := by
      simpa [g, Int.gcd_eq_zero_iff] using h
    have ha : g * p = a := by
      simpa [p, mul_comm] using Int.ediv_mul_cancel (Int.gcd_dvd_left a b)
    have hb : g * q = b := by
      simpa [q, mul_comm] using Int.ediv_mul_cancel (Int.gcd_dvd_right a b)
    have hbezout : p * s + q * t = 1 := by
      have heq : g * (p * s + q * t) = g * 1 := by
        rw [mul_add, ← mul_assoc, ← mul_assoc, ha, hb, mul_one]
        exact (Int.gcd_eq_gcd_ab a b).symm
      exact (mul_right_injective₀ hg) heq
    { toFun := fun x => (p * x.1 + q * x.2, -t * x.1 + s * x.2)
      invFun := fun x => (s * x.1 - q * x.2, t * x.1 + p * x.2)
      left_inv := by
        intro x
        apply Prod.ext <;> dsimp
        · linear_combination x.1 * hbezout
        · linear_combination x.2 * hbezout
      right_inv := by
        intro x
        apply Prod.ext <;> dsimp
        · linear_combination x.1 * hbezout
        · linear_combination x.2 * hbezout
      map_add' := by intro x y; apply Prod.ext <;> dsimp <;> ring
      map_smul' := by intro m x; apply Prod.ext <;> dsimp [smul_eq_mul] <;> ring }

@[simp] theorem gcdPairEquiv_zero_zero :
    gcdPairEquiv 0 0 = LinearEquiv.refl ℤ (ℤ × ℤ) := by
  simp [gcdPairEquiv]

/-- The first coordinate evaluates the primitive row, and the second uses the Bézout coefficients. -/
theorem gcdPairEquiv_apply_of_ne_zero (a b : ℤ) (x : ℤ × ℤ) (h : ¬ (a = 0 ∧ b = 0)) :
    a.gcdPairEquiv b x =
      (a / (a.gcd b : ℤ) * x.1 + b / (a.gcd b : ℤ) * x.2, -a.gcdB b * x.1 + a.gcdA b * x.2) := by
  rw [gcdPairEquiv, dite_eq_right h]
  rfl

/-- The inverse reconstructs the original coordinates from the primitive row and Bézout coordinates. -/
theorem gcdPairEquiv_symm_apply_of_ne_zero (a b : ℤ) (x : ℤ × ℤ) (h : ¬ (a = 0 ∧ b = 0)) :
    (a.gcdPairEquiv b).symm x =
      (a.gcdA b * x.1 - b / (a.gcd b : ℤ) * x.2, a.gcdB b * x.1 + a / (a.gcd b : ℤ) * x.2) := by
  rw [gcdPairEquiv, dite_eq_right h]
  rfl

/-- Multiplying the new first coordinate by the gcd recovers the original row evaluation. -/
theorem gcd_mul_gcdPairEquiv_fst (a b : ℤ) (x : ℤ × ℤ) :
    (a.gcd b : ℤ) * (a.gcdPairEquiv b x).1 = a * x.1 + b * x.2 := by
  by_cases h : a = 0 ∧ b = 0
  · simp [h.1, h.2]
  · rw [gcdPairEquiv_apply_of_ne_zero a b x h, mul_add, ← mul_assoc, ← mul_assoc, mul_comm (a.gcd b : ℤ),
      Int.ediv_mul_cancel (Int.gcd_dvd_left a b), mul_comm (a.gcd b : ℤ),
      Int.ediv_mul_cancel (Int.gcd_dvd_right a b)]

end Int

namespace ClusterFactorization.Lattice

/-- Exchange the first two scalar coordinates, leaving the tail unchanged. -/
private def swapScalars (n : ℕ) :
    (ℤ × (ℤ × (Fin n → ℤ))) ≃ₗ[ℤ] ℤ × (ℤ × (Fin n → ℤ)) :=
  (LinearEquiv.prodAssoc ℤ ℤ ℤ (Fin n → ℤ)).symm ≪≫ₗ
    (LinearEquiv.prodComm ℤ ℤ ℤ).prodCongr (.refl ℤ _) ≪≫ₗ
    LinearEquiv.prodAssoc ℤ ℤ ℤ (Fin n → ℤ)

private theorem swapScalars_apply (n : ℕ) (x : ℤ × (ℤ × (Fin n → ℤ))) :
    swapScalars n x = (x.2.1, x.1, x.2.2) := rfl

/-- The first output is the eliminated direction. The second consists of the
new leading coordinate and all unprocessed coordinates. -/
private def reduceFirst (n : ℕ) (a b : ℤ) :
    (Fin (n + 2) → ℤ) ≃ₗ[ℤ] ℤ × (Fin (n + 1) → ℤ) :=
  let splitHead := (Fin.consLinearEquiv ℤ (fun _ : Fin (n + 2) => ℤ)).symm
  let splitTail := (Fin.consLinearEquiv ℤ (fun _ : Fin (n + 1) => ℤ)).symm
  splitHead ≪≫ₗ (LinearEquiv.refl ℤ ℤ).prodCongr splitTail ≪≫ₗ
    (LinearEquiv.prodAssoc ℤ ℤ ℤ (Fin n → ℤ)).symm ≪≫ₗ
    (a.gcdPairEquiv b).prodCongr (.refl ℤ _) ≪≫ₗ
    (LinearEquiv.prodComm ℤ ℤ ℤ).prodCongr (.refl ℤ _) ≪≫ₗ
    LinearEquiv.prodAssoc ℤ ℤ ℤ (Fin n → ℤ) ≪≫ₗ
    (LinearEquiv.refl ℤ ℤ).prodCongr (Fin.consLinearEquiv ℤ (fun _ : Fin (n + 1) => ℤ))

private theorem reduceFirst_split {n : ℕ} (a b : ℤ) (x : Fin (n + 2) → ℤ) :
    (Fin.consLinearEquiv ℤ (fun _ : Fin (n + 1) => ℤ)).symm (reduceFirst n a b x).2 =
      ((a.gcdPairEquiv b (x 0, x (Fin.succ 0))).1, fun i => x i.succ.succ) := by
  simp only [reduceFirst, LinearEquiv.trans_apply, LinearEquiv.prodCongr_apply]
  rfl

private def reducedRow {n : ℕ} (a : Fin (n + 2) → ℤ) : Fin (n + 1) → ℤ :=
  Fin.cons (a 0 |>.gcd (a (Fin.succ 0)) : ℤ) (fun i => a i.succ.succ)

private theorem dotProduct_reduceFirst {n : ℕ} (a x : Fin (n + 2) → ℤ) :
    dotProduct (reducedRow a) (reduceFirst n (a 0) (a (Fin.succ 0)) x).2 = dotProduct a x := by
  rw [dotProduct, dotProduct, Fin.sum_univ_succ, Fin.sum_univ_succ (n := n + 1),
    Fin.sum_univ_succ (n := n)]
  have h := reduceFirst_split (a 0) (a (Fin.succ 0)) x
  have h₁ := congrArg Prod.fst h
  have h₂ (i : Fin n) := congrFun (congrArg Prod.snd h) i
  simp only [Fin.consLinearEquiv_symm_apply, Equiv.invFun_as_coe, Fin.consEquiv_symm_apply, Fin.tail] at h₁ h₂
  simp only [reducedRow, Fin.cons_zero, Fin.cons_succ, h₁, h₂, Int.gcd_mul_gcdPairEquiv_fst, add_assoc]

/-- A change of integer basis that puts a row in the first coordinate. -/
private structure RowReduction {n : ℕ} (a : Fin (n + 1) → ℤ) where
  coefficient : ℤ
  coordinates : (Fin (n + 1) → ℤ) ≃ₗ[ℤ] ℤ × (Fin n → ℤ)
  row_eq (x : Fin (n + 1) → ℤ) : dotProduct a x = coefficient * (coordinates x).1

private def reduceRow (n : ℕ) (a : Fin (n + 1) → ℤ) : RowReduction a :=
  match n with
  | 0 => ⟨a 0, (Fin.consLinearEquiv ℤ (fun _ : Fin 1 => ℤ)).symm, by simp [dotProduct]⟩
  | n + 1 =>
    let table := Vector.ofFn (reducedRow a)
    let rest := reduceRow n table.get
    let initial := reduceFirst n (a 0) (a (Fin.succ 0))
    ⟨rest.coefficient,
      initial ≪≫ₗ (LinearEquiv.refl ℤ ℤ).prodCongr rest.coordinates ≪≫ₗ swapScalars n ≪≫ₗ
        (LinearEquiv.refl ℤ ℤ).prodCongr (Fin.consLinearEquiv ℤ (fun _ : Fin (n + 1) => ℤ)),
      fun x => by
        calc
          dotProduct a x = dotProduct table.get (initial x).2 := by
            simp only [table, Vector.get_ofFn_eq]
            rw [dotProduct_reduceFirst]
          _ = rest.coefficient * (rest.coordinates (initial x).2).1 := rest.row_eq _
          _ = _ := by simp [initial, swapScalars_apply]⟩

/-- Compute integer coordinates for the kernel of a nonzero row, with the
inverse giving the corresponding basis expansion. -/
def kernelCoordinates {n : ℕ} (a : Fin (n + 1) → ℤ)
    (ha : ∃ x, dotProduct a x ≠ 0) : (dotProductBilin ℤ ℤ a).ker ≃ₗ[ℤ] (Fin n → ℤ) :=
  let reduced := reduceRow n a
  have hcoef : reduced.coefficient ≠ 0 := by
    rintro h
    obtain ⟨x, hx⟩ := ha
    exact hx (by rw [reduced.row_eq, h, zero_mul])
  have hzero (x : (dotProductBilin ℤ ℤ a).ker) : (reduced.coordinates x.val).1 = 0 := by
    have hx : dotProduct a x.val = 0 := x.property
    simpa [reduced.row_eq, hcoef] using hx
  { toFun := fun x => (reduced.coordinates x.val).2
    invFun := fun y => ⟨reduced.coordinates.symm (0, y), by
      simp [LinearMap.mem_ker, reduced.row_eq]⟩
    left_inv := fun x => Subtype.ext (by
      apply reduced.coordinates.injective
      rw [LinearEquiv.apply_symm_apply]
      exact Prod.ext (hzero x).symm rfl)
    right_inv := fun y => congrArg Prod.snd (reduced.coordinates.apply_symm_apply (0, y))
    map_add' := by simp
    map_smul' := fun m x => congrArg Prod.snd (reduced.coordinates.map_smul m x.val) }

private def rowReducedMap (n : ℕ) (transformed : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ) :
    (ℤ × (Fin n → ℤ)) →ₗ[ℤ] ℤ × (Fin n → ℤ) :=
  let s := (Fin.consLinearEquiv ℤ (fun _ : Fin (n + 1) => ℤ)).symm
  s.toLinearMap.comp (transformed.toLin'.comp s.symm.toLinearMap)

private def rowReducedTail {n : ℕ} (transformed : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ) :
    Matrix (Fin n) (Fin n) ℤ :=
  transformed.submatrix Fin.succ Fin.succ

private def rowReducedOff {n : ℕ} (transformed : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ) :
    ℤ →ₗ[ℤ] (Fin n → ℤ) :=
  (LinearMap.id : ℤ →ₗ[ℤ] ℤ).smulRight (fun i => transformed i.succ 0)

private theorem rowReducedMap_apply {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ)
    (e : (Fin (n + 1) → ℤ) ≃ₗ[ℤ] ℤ × (Fin n → ℤ)) (x : ℤ × (Fin n → ℤ)) :
    rowReducedMap n (Matrix.cache
      (A * (LinearMap.cachedMatrix (((Fin.consLinearEquiv ℤ (fun _ : Fin (n + 1) => ℤ)).symm).trans e.symm).toLinearMap).toMatrix)).toMatrix x =
      (Fin.consLinearEquiv ℤ (fun _ : Fin (n + 1) => ℤ)).symm (A.toLin' (e.symm x)) := by
  dsimp only [rowReducedMap]
  rw [Matrix.cache_eq, LinearMap.cachedMatrix_eq, Matrix.toLin'_mul, Matrix.toLin'_toMatrix']
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]

private theorem rowReducedMap_snd {n : ℕ} (transformed : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ)
    (x : ℤ × (Fin n → ℤ)) :
    (rowReducedMap n transformed x).2 = (rowReducedTail transformed).toLin' x.2 + rowReducedOff transformed x.1 := by
  let s := (Fin.consLinearEquiv ℤ (fun _ : Fin (n + 1) => ℤ)).symm
  have cons : ∀ j, s.symm x j = Fin.cons (α := fun _ => ℤ) x.1 x.2 j := by
    intro j
    simp only [s, LinearEquiv.symm_symm, Fin.consLinearEquiv_apply]
    rfl
  have head : s.symm x 0 = x.1 := (cons 0).trans (Fin.cons_zero (α := fun _ => ℤ) _ _)
  have tail (j : Fin n) : s.symm x j.succ = x.2 j := (cons j.succ).trans (Fin.cons_succ (α := fun _ => ℤ) _ _ _)
  funext i
  -- The tail coordinate of the conjugated matrix is the successor entry of its output.
  change (transformed *ᵥ s.symm x) i.succ = _
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, head, tail,
    Pi.add_apply, rowReducedTail, rowReducedOff, Matrix.toLin'_apply,
    Matrix.submatrix_apply, LinearMap.smulRight_apply, LinearMap.id_apply,
    Pi.smul_apply, smul_eq_mul]
  ring

private theorem rowReduced_first {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ)
    (r : RowReduction (Vector.ofFn (A 0)).get) (x : ℤ × (Fin n → ℤ)) :
    ((Fin.consLinearEquiv ℤ (fun _ : Fin (n + 1) => ℤ)).symm (A.toLin' (r.coordinates.symm x))).1 = r.coefficient * x.1 := by
  -- Read the first component as evaluation at zero before expanding the matrix product.
  change A.toLin' (r.coordinates.symm x) 0 = r.coefficient * x.1
  rw [Matrix.toLin'_apply, Matrix.mulVec]
  simpa only [Vector.get_ofFn_eq, LinearEquiv.apply_symm_apply] using r.row_eq (r.coordinates.symm x)

/-- Compute an integer inverse by eliminating one row at a time. A successful result
certifies the exact column action of the input matrix. -/
def unimodularCoordinates (n : ℕ) (A : Matrix (Fin n) (Fin n) ℤ) :
    Option { e : (Fin n → ℤ) ≃ₗ[ℤ] (Fin n → ℤ) // e.toLinearMap = A.toLin' } :=
  match n with
  | 0 => some ⟨.refl ℤ _, by ext x i; exact i.elim0⟩
  | n + 1 => do
    let table := Vector.ofFn (A 0)
    let r := reduceRow n table.get
    let c := r.coefficient
    if hc : c = 1 ∨ c = -1 then
      let D := ℤ × (Fin n → ℤ)
      let s := (Fin.consLinearEquiv ℤ (fun _ : Fin (n + 1) => ℤ)).symm
      let pre := s.trans r.coordinates.symm
      let preColumns := LinearMap.cachedMatrix pre.toLinearMap
      let transformed := (Matrix.cache (A * preColumns.toMatrix)).toMatrix
      let f := rowReducedMap n transformed
      have hf (x : D) : f x = s (A.toLin' (r.coordinates.symm x)) := rowReducedMap_apply _ _ _
      let off := rowReducedOff transformed
      let tailTable := rowReducedTail transformed
      let ⟨eTail, heTail⟩ ← unimodularCoordinates n tailTable
      let eHead : ℤ ≃ₗ[ℤ] ℤ := if c = 1 then .refl ℤ ℤ else .neg ℤ
      have hHead (a : ℤ) : eHead a = c * a := by
        rcases hc with h | h <;> simp [eHead, h]
      let e := eHead.skewProd eTail off
      have he (x : D) : e x = f x := by
        apply Prod.ext
        · rw [LinearEquiv.skewProd_apply, hHead]
          exact ((congrArg Prod.fst (hf x)).trans (rowReduced_first A r x)).symm
        · rw [LinearEquiv.skewProd_apply]
          -- Use the recursive equation for the linear-map coercion of the tail equivalence.
          change eTail.toLinearMap x.2 + off x.1 = (f x).2
          rw [heTail]
          exact (rowReducedMap_snd transformed x).symm
      let full := r.coordinates.trans (e.trans (Fin.consLinearEquiv ℤ (fun _ : Fin (n + 1) => ℤ)))
      have hfull : full.toLinearMap = A.toLin' := by
        apply LinearMap.ext
        intro x
        simp only [full, LinearEquiv.coe_coe, LinearEquiv.trans_apply, he, hf, s,
          LinearEquiv.apply_symm_apply, LinearEquiv.symm_apply_apply]
      let inverse := full.symm.toLinearMap.cache
      have hinverse : inverse = full.symm.toLinearMap := LinearMap.cache_eq _
      return ⟨LinearEquiv.ofLinearMap A.toLin' inverse
        (by rw [← hfull, hinverse]; exact full.comp_symm)
        (by rw [← hfull, hinverse]; exact full.symm_comp), rfl⟩
    else
      none

/-- The integer inverse computation succeeds when the column action is surjective. -/
theorem unimodularCoordinates_complete {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ)
    (surjective : Function.Surjective A.toLin') : ∃ e, unimodularCoordinates n A = some e := by
  induction n with
  | zero => exact ⟨_, rfl⟩
  | succ n ih =>
    let r := reduceRow n (Vector.ofFn (A 0)).get
    let s := (Fin.consLinearEquiv ℤ (fun _ : Fin (n + 1) => ℤ)).symm
    let transformed := (Matrix.cache
      (A * (LinearMap.cachedMatrix (s.trans r.coordinates.symm).toLinearMap).toMatrix)).toMatrix
    let f := rowReducedMap n transformed
    let tail := rowReducedTail transformed
    have hfst (x : ℤ × (Fin n → ℤ)) : (f x).1 = r.coefficient * x.1 :=
      (congrArg Prod.fst (rowReducedMap_apply A r.coordinates x)).trans (rowReduced_first A r x)
    have hsurj : Function.Surjective f := by
      intro x
      obtain ⟨y, hy⟩ := surjective (s.symm x)
      refine ⟨r.coordinates y, ?_⟩
      have coordinate_action : f (r.coordinates y) = s (A.toLin' (r.coordinates.symm (r.coordinates y))) :=
        rowReducedMap_apply _ _ _
      rw [coordinate_action, LinearEquiv.symm_apply_apply, hy, LinearEquiv.apply_symm_apply]
    obtain ⟨x, hx⟩ := hsurj (1, 0)
    have hunit : IsUnit r.coefficient := isUnit_iff_exists_inv.mpr ⟨x.1, (hfst x).symm.trans
      (congrArg Prod.fst hx)⟩
    have htail : Function.Surjective tail.toLin' := by
      intro z
      obtain ⟨y, hy⟩ := hsurj (0, z)
      have hz : y.1 = 0 := (mul_eq_zero.mp ((hfst y).symm.trans (congrArg Prod.fst hy))).resolve_left
        hunit.ne_zero
      refine ⟨y.2, ?_⟩
      have row : (f y).2 = tail.toLin' y.2 + rowReducedOff transformed y.1 :=
        rowReducedMap_snd transformed y
      rw [hy, hz, map_zero, add_zero] at row
      exact row.symm
    obtain ⟨e, he⟩ := ih tail htail
    rw [unimodularCoordinates]
    dsimp only
    rw [dite_eq_left (Int.isUnit_iff.mp hunit)]
    dsimp only [tail, transformed, s, r] at he
    rw [he]
    exact ⟨_, rfl⟩

end ClusterFactorization.Lattice
