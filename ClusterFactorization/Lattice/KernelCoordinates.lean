/-
Copyright (c) 2026 The ClusterFactorization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ClusterFactorization contributors
-/

module

public import Mathlib.Data.Int.GCD
public import Mathlib.LinearAlgebra.Matrix.ToLin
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

open scoped BigOperators

namespace ClusterFactorization.Lattice

/-- Separate the coordinate at zero from the coordinates at successor indices. -/
private def firstCoord (n : ℕ) : (Fin (n + 1) → ℤ) ≃ₗ[ℤ] ℤ × (Fin n → ℤ) :=
  (LinearEquiv.piCongrLeft ℤ (fun _ : Option (Fin n) => ℤ) (finSuccEquiv n)).trans
    (LinearEquiv.piOptionEquivProd ℤ)

private theorem firstCoord_fst {n : ℕ} (x : Fin (n + 1) → ℤ) :
    (firstCoord n x).1 = x 0 := rfl

private theorem firstCoord_snd {n : ℕ} (x : Fin (n + 1) → ℤ) (i : Fin n) :
    (firstCoord n x).2 i = x i.succ := rfl

/-- Send the row `(a,b)` to `(gcd a b,0)`. For the zero row, both coordinates
remain available and the identity is the change of basis. -/
private def reducePair (a b : ℤ) : (ℤ × ℤ) ≃ₗ[ℤ] ℤ × ℤ :=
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

private theorem reducePair_fst (a b : ℤ) (x : ℤ × ℤ) :
    (a.gcd b : ℤ) * (reducePair a b x).1 = a * x.1 + b * x.2 := by
  unfold reducePair
  split
  · rename_i h
    simp [h.1, h.2]
  · change (a.gcd b : ℤ) * (a / (a.gcd b : ℤ) * x.1 + b / (a.gcd b : ℤ) * x.2) = _
    rw [mul_add, ← mul_assoc, ← mul_assoc, mul_comm (a.gcd b : ℤ),
      Int.ediv_mul_cancel (Int.gcd_dvd_left a b), mul_comm (a.gcd b : ℤ),
      Int.ediv_mul_cancel (Int.gcd_dvd_right a b)]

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
  firstCoord (n + 1) ≪≫ₗ (LinearEquiv.refl ℤ ℤ).prodCongr (firstCoord n) ≪≫ₗ
    (LinearEquiv.prodAssoc ℤ ℤ ℤ (Fin n → ℤ)).symm ≪≫ₗ
    (reducePair a b).prodCongr (.refl ℤ _) ≪≫ₗ
    (LinearEquiv.prodComm ℤ ℤ ℤ).prodCongr (.refl ℤ _) ≪≫ₗ
    LinearEquiv.prodAssoc ℤ ℤ ℤ (Fin n → ℤ) ≪≫ₗ
    (LinearEquiv.refl ℤ ℤ).prodCongr (firstCoord n).symm

private theorem reduceFirst_split {n : ℕ} (a b : ℤ) (x : Fin (n + 2) → ℤ) :
    firstCoord n (reduceFirst n a b x).2 =
      ((reducePair a b (x 0, x (Fin.succ 0))).1, fun i => x i.succ.succ) := by
  change firstCoord n ((firstCoord n).symm _) = _
  rw [LinearEquiv.apply_symm_apply]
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
  simp only [firstCoord_fst] at h₁
  simp only [firstCoord_snd] at h₂
  simp only [reducedRow, Fin.cons_zero, Fin.cons_succ, h₁, h₂, reducePair_fst, add_assoc]

/-- A change of integer basis that puts a row in the first coordinate. -/
private structure RowReduction {n : ℕ} (a : Fin (n + 1) → ℤ) where
  coefficient : ℤ
  coordinates : (Fin (n + 1) → ℤ) ≃ₗ[ℤ] ℤ × (Fin n → ℤ)
  row_eq (x : Fin (n + 1) → ℤ) : dotProduct a x = coefficient * (coordinates x).1

private def reduceRow (n : ℕ) (a : Fin (n + 1) → ℤ) : RowReduction a :=
  match n with
  | 0 => ⟨a 0, firstCoord 0, by simp [dotProduct, firstCoord_fst]⟩
  | n + 1 =>
    let rest := reduceRow n (reducedRow a)
    let initial := reduceFirst n (a 0) (a (Fin.succ 0))
    ⟨rest.coefficient,
      initial ≪≫ₗ (LinearEquiv.refl ℤ ℤ).prodCongr rest.coordinates ≪≫ₗ swapScalars n ≪≫ₗ
        (LinearEquiv.refl ℤ ℤ).prodCongr (firstCoord n).symm,
      fun x => by
        rw [← dotProduct_reduceFirst a x, rest.row_eq]
        simp [initial, swapScalars_apply]⟩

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
    right_inv := fun y => by
      change (reduced.coordinates (reduced.coordinates.symm (0, y))).2 = y
      rw [LinearEquiv.apply_symm_apply]
    map_add' := by simp
    map_smul' := fun m x => by
      change (reduced.coordinates (m • x.val)).2 = m • (reduced.coordinates x.val).2
      rw [map_smul]
      rfl }

end ClusterFactorization.Lattice
