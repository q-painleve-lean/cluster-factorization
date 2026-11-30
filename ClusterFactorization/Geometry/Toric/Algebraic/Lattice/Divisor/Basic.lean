/-
Copyright (c) 2026 The ClusterFactorization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ClusterFactorization contributors
-/

module

public import ClusterFactorization.Algebra.MvPolynomial.Laurent.Factorization
public import ClusterFactorization.Geometry.Toric.Algebraic.Lattice.Boundary.Pairing
public import ClusterFactorization.Geometry.Toric.Algebraic.Lattice.Valuation

import ClusterFactorization.LinearAlgebra.Quotient.Finsupp
import Mathlib.Algebra.Group.TypeTags.Hom
import Mathlib.Tactic.Ring

/-! # Principal orders in the auxiliary toric divisor basis -/

public section

noncomputable section

namespace ClusterFactorization.PresentationShape

open TauCeti LaurentChart
open scoped WithZero

variable {K : Type*} [Field K]

local notation "Laurent" => LaurentRing K (Option Unit)
local notation "FunctionField" => FractionRing Laurent

private def valuationOrder (v : Valuation FunctionField ℤᵐ⁰) : Additive FunctionFieldˣ →ₗ[ℤ] ℤ :=
  AddMonoidHom.toIntLinearMap
    { toFun := fun f => -WithZero.log (v (f.toMul : FunctionField))
      map_zero' := by simp
      map_add' := by
        intro a b
        change -WithZero.log (v ((a.toMul : FunctionField) * (b.toMul : FunctionField))) = _
        rw [map_mul, WithZero.log_mul ((map_ne_zero v).mpr a.toMul.ne_zero)
          ((map_ne_zero v).mpr b.toMul.ne_zero), neg_add] }

private theorem valuationOrder_apply (v : Valuation FunctionField ℤᵐ⁰) (f : Additive FunctionFieldˣ) :
    valuationOrder v f = -WithZero.log (v (f.toMul : FunctionField)) := rfl

variable (p : PresentationShape)

private def rayCompanion (j : Fin p.fan.rays.size) : ℤ × ℤ :=
  -p.fan.rays[finRotate _ j]

private theorem rayCompanion_det (j : Fin p.fan.rays.size) :
    rayDet (p.rayCompanion j) p.fan.rays[j] = 1 := by
  have opposite : p.rayCompanion j = (-1 : ℤ) • p.fan.rays[finRotate _ j] := by simp [rayCompanion]
  rw [opposite, rayDet_smul_left, rayDet_flip, p.fan.smoothCycle.det_succ j]
  decide

/-- The boundary order of the rational function at a ray of the marked fan. -/
def boundaryOrder (j : Fin p.fan.rays.size) : Additive FunctionFieldˣ →ₗ[ℤ] ℤ :=
  valuationOrder (boundaryRayValuation (p.rayCompanion j) p.fan.rays[j] (p.rayCompanion_det j))

variable (centers : Fin p.labels.size → Kˣ)

/-- The interior order of the rational function at the center on a labelled ray. -/
def centerOrder (i : Fin p.labels.size) : Additive FunctionFieldˣ →ₗ[ℤ] ℤ :=
  valuationOrder (centerRayValuation (p.rayCompanion p.labels[i]) p.fan.rays[p.labels[i]]
    (p.rayCompanion_det p.labels[i]) (centers i : K))

/-- Principal boundary and interior orders in the total-transform basis.
Replacing each strict boundary generator with its total transform subtracts its order
from every interior center on that ray. -/
def principalOrders : Additive FunctionFieldˣ →ₗ[ℤ] p.fan.Generators p.labels.size :=
  LinearMap.pi <| Sum.elim (p.boundaryOrder (K := K))
    (fun i => p.centerOrder centers i - p.boundaryOrder p.labels[i])

private theorem boundaryOrder_monomial (j : Fin p.fan.rays.size) (f : Additive FunctionFieldˣ)
    (c : Kˣ) (m : Option Unit →₀ ℤ)
    (hf : algebraMap Laurent _ (AddMonoidAlgebra.single m (c : K)) = (f.toMul : FunctionField)) :
    p.boundaryOrder j f = rayDet (exponentPair m) p.fan.rays[j] := by
  rw [boundaryOrder, valuationOrder_apply, ← hf, boundaryRayValuation_single _ _ _ _ _ c.ne_zero,
    WithZero.log_exp, neg_neg]

private theorem centerOrder_monomial (i : Fin p.labels.size) (f : Additive FunctionFieldˣ)
    (c : Kˣ) (m : Option Unit →₀ ℤ)
    (hf : algebraMap Laurent _ (AddMonoidAlgebra.single m (c : K)) = (f.toMul : FunctionField)) :
    p.centerOrder centers i f = rayDet (exponentPair m) p.fan.rays[p.labels[i]] := by
  rw [centerOrder, valuationOrder_apply, ← hf, centerRayValuation_single _ _ _ _ (centers i).ne_zero _ _ c.ne_zero,
    WithZero.log_exp, neg_neg]

/-- A Laurent monomial gives an ordinary lattice character relation. -/
theorem principalOrders_monomial (f : Additive FunctionFieldˣ)
    (c : Kˣ) (m : Option Unit →₀ ℤ)
    (hf : algebraMap Laurent _ (AddMonoidAlgebra.single m (c : K)) = (f.toMul : FunctionField)) :
    p.principalOrders centers f =
      p.fan.characterRelations p.labels.size (-(exponentPair m).2, (exponentPair m).1) := by
  ext index
  cases index with
  | inl j =>
    change p.boundaryOrder j f = _
    rw [p.boundaryOrder_monomial j f c m hf]
    simp [Fan.characterRelations, rayDet, Matrix.det_fin_two_of]
    ring
  | inr i =>
    change p.centerOrder centers i f - p.boundaryOrder p.labels[i] f = 0
    rw [p.centerOrder_monomial centers i f c m hf, p.boundaryOrder_monomial p.labels[i] f c m hf, sub_self]

local instance : UniqueFactorizationMonoid Laurent :=
  laurentRing_uniqueFactorizationMonoid K (Option Unit)

local notation "PrimeOrders" => {a : Associates Laurent // Prime a} →₀ ℤ

/-- The Laurent prime exponents of a nonzero rational function. -/
def laurentOrders : Additive FunctionFieldˣ →ₗ[ℤ] PrimeOrders :=
  (MonoidHom.toAdditiveLeft (fractionPrimeDivisor (R := Laurent) (K := FunctionField))).toIntLinearMap

theorem laurentOrders_surjective : Function.Surjective (laurentOrders (K := K)) := by
  intro v
  obtain ⟨x, hx⟩ := fractionPrimeDivisor_surjective (R := Laurent) (K := FunctionField)
    (Multiplicative.ofAdd v)
  exact ⟨Additive.ofMul x, congrArg Multiplicative.toAdd hx⟩

private theorem mem_ker_laurentOrders_iff (x : Additive FunctionFieldˣ) :
    x ∈ LinearMap.ker (laurentOrders (K := K)) ↔
      ∃ (c : Kˣ) (m : Option Unit →₀ ℤ),
        algebraMap Laurent _ (AddMonoidAlgebra.single m (c : K)) = (x.toMul : FunctionField) := by
  rw [LinearMap.mem_ker, ← laurentPrimeDivisor_eq_one]
  change (fractionPrimeDivisor (R := Laurent) x.toMul).toAdd = 0 ↔ _
  exact Multiplicative.toAdd.injective.eq_iff

private theorem principalOrders_ker_laurentOrders :
    (LinearMap.ker (laurentOrders (K := K))).map (p.principalOrders centers) =
      (p.fan.characterRelations p.labels.size).range := by
  ext g
  rw [Submodule.mem_map, LinearMap.mem_range]
  constructor
  · rintro ⟨x, xker, rfl⟩
    obtain ⟨c, m, hx⟩ := (mem_ker_laurentOrders_iff x).mp xker
    exact ⟨(-(exponentPair m).2, (exponentPair m).1), (p.principalOrders_monomial centers x c m hx).symm⟩
  · rintro ⟨⟨a, b⟩, rfl⟩
    let m := exponentPair.symm (b, -a)
    let x := Additive.ofMul (Units.map (algebraMap Laurent FunctionField).toMonoidHom
      (AddMonoidAlgebra.unitsSingle ((1 : Kˣ), Multiplicative.ofAdd (toAddUnits m))))
    have hx : algebraMap Laurent _ (AddMonoidAlgebra.single m ((1 : Kˣ) : K)) = (x.toMul : FunctionField) := by
      change _ = (Units.map _ _).val
      rw [Units.coe_map, AddMonoidAlgebra.coe_unitsSingle]
      rfl
    refine ⟨x, (mem_ker_laurentOrders_iff x).mpr ⟨1, m, hx⟩, ?_⟩
    simpa only [m, LinearEquiv.apply_symm_apply, neg_neg] using p.principalOrders_monomial centers x 1 m hx

/-- The principal divisor in the toric boundary, interior, and Laurent prime coordinates. -/
def principalDivisor : Additive FunctionFieldˣ →ₗ[ℤ]
    p.fan.Generators p.labels.size × PrimeOrders :=
  (p.principalOrders centers).prod laurentOrders

/-- Eliminating the Laurent prime coordinates recovers exactly the auxiliary
lattice modulo its character relations. -/
def principalDivisorQuotientEquiv :
    ((p.fan.Generators p.labels.size × PrimeOrders) ⧸ (p.principalDivisor centers).range) ≃ₗ[ℤ]
      p.LatticeCoordinates :=
  (LinearMap.cokerProdFinsuppEquiv (p.principalOrders centers) laurentOrders laurentOrders_surjective).trans
    ((Submodule.quotEquivOfEq _ _ (p.principalOrders_ker_laurentOrders centers)).trans
      (p.fan.quotientEquiv p.labels.size))

@[simp]
theorem principalDivisorQuotientEquiv_mk_finite (x : p.fan.Generators p.labels.size) :
    p.principalDivisorQuotientEquiv centers (Submodule.Quotient.mk (x, 0)) =
      p.fan.reduce p.labels.size x := by
  change ((LinearMap.cokerProdFinsuppEquiv (p.principalOrders centers) laurentOrders laurentOrders_surjective).trans
    ((Submodule.quotEquivOfEq _ _ (p.principalOrders_ker_laurentOrders centers)).trans
      (p.fan.quotientEquiv p.labels.size))) (Submodule.Quotient.mk (x, 0)) = _
  rw [LinearEquiv.trans_apply, LinearMap.cokerProdFinsuppEquiv_mk_left,
    LinearEquiv.trans_apply, Submodule.quotEquivOfEq_mk, Fan.quotientEquiv_mk]

/-- In the principal divisor quotient the prime part of a function has class
equal to the negative of its boundary and interior orders. -/
theorem principalDivisorQuotientEquiv_mk_primePart (x : Additive FunctionFieldˣ) :
    p.principalDivisorQuotientEquiv centers (Submodule.Quotient.mk (0, laurentOrders x)) =
      p.fan.reduce p.labels.size (-(p.principalOrders centers x)) := by
  have same :
      (Submodule.Quotient.mk (0, laurentOrders x) :
        (p.fan.Generators p.labels.size × PrimeOrders) ⧸ (p.principalDivisor centers).range) =
      Submodule.Quotient.mk (-(p.principalOrders centers x), 0) := by
    apply (Submodule.Quotient.eq _).mpr
    change (0 - -(p.principalOrders centers x), laurentOrders x - 0) ∈ (p.principalDivisor centers).range
    rw [zero_sub, neg_neg, sub_zero]
    exact ⟨x, rfl⟩
  rw [same, principalDivisorQuotientEquiv_mk_finite]

private theorem centerOrder_sub_boundaryOrder_nonneg
    (i : Fin p.labels.size) (f : Laurent) (x : Additive FunctionFieldˣ)
    (hx : (x.toMul : FunctionField) = algebraMap Laurent _ f) :
    0 ≤ p.centerOrder centers i x - p.boundaryOrder p.labels[i] x := by
  rw [sub_nonneg, centerOrder, boundaryOrder, valuationOrder_apply, valuationOrder_apply, neg_le_neg_iff]
  apply (WithZero.log_le_log ((map_ne_zero _).mpr x.toMul.ne_zero)
    ((map_ne_zero _).mpr x.toMul.ne_zero)).mpr
  rw [hx]
  exact centerRayValuation_le_boundaryRayValuation _ _ _ _ (centers i).ne_zero f

/-- The prime part of every nonzero Laurent polynomial pairs nonnegatively
with each interior exceptional class. -/
theorem principalDivisorQuotientEquiv_pairing_nonneg
    (i : Fin p.labels.size) (f : Laurent) (x : Additive FunctionFieldˣ)
    (hx : (x.toMul : FunctionField) = algebraMap Laurent _ f) :
    0 ≤ (p.fan.gram p.labels.size).toBilin'
      (p.principalDivisorQuotientEquiv centers (Submodule.Quotient.mk (0, laurentOrders x)))
      (p.exceptional i) := by
  rw [principalDivisorQuotientEquiv_mk_primePart]
  have single : p.exceptional i = Pi.single (.inr i) 1 := by
    rw [exceptional]
  rw [single, Fan.gram_pairing_label, Fan.reduce_label_apply, Pi.neg_apply, neg_neg]
  exact p.centerOrder_sub_boundaryOrder_nonneg centers i f x hx

/-- The labels of strict boundary, interior exceptional, and Laurent prime divisors. -/
abbrev DivisorIndex :=
  Fin p.fan.rays.size ⊕ (Fin p.labels.size ⊕ {a : Associates Laurent // Prime a})

/-- The auxiliary lattice class of each individual formal divisor. -/
def divisorClass : p.DivisorIndex (K := K) → p.LatticeCoordinates
  | .inl j => p.boundaryClass j
  | .inr (.inl i) => p.exceptional i
  | .inr (.inr q) => p.principalDivisorQuotientEquiv centers
    (Submodule.Quotient.mk (0, Finsupp.single q 1))

private theorem divisorClass_prime_pairing_nonneg
    (i : Fin p.labels.size) (q : {a : Associates Laurent // Prime a}) :
    0 ≤ (p.fan.gram p.labels.size).toBilin'
      (p.divisorClass centers (.inr (.inr q))) (p.exceptional i) := by
  obtain ⟨f, x, hx, divisor⟩ :=
    exists_integral_fractionPrimeDivisor_single (R := Laurent) (K := FunctionField) q
  have primePart : laurentOrders (Additive.ofMul x) = Finsupp.single q 1 :=
    congrArg Multiplicative.toAdd divisor
  simpa only [divisorClass, primePart] using
    p.principalDivisorQuotientEquiv_pairing_nonneg centers i f (Additive.ofMul x) hx

/-- An interior exceptional class determines its formal divisor among all the
strict boundary, interior exceptional, and Laurent prime divisors. -/
theorem divisorClass_eq_exceptional_iff (i : Fin p.labels.size) (q : p.DivisorIndex (K := K)) :
    p.divisorClass centers q = p.exceptional i ↔ q = .inr (.inl i) := by
  constructor
  · intro same
    have square : (p.fan.gram p.labels.size).toBilin' (p.exceptional i) (p.exceptional i) = -1 := by
      nth_rw 2 [exceptional]
      rw [Fan.gram_pairing_label]
      simp [exceptional]
    cases q with
    | inl u =>
      have lower : 0 ≤ (p.fan.gram p.labels.size).toBilin' (p.divisorClass centers (.inl u)) (p.exceptional i) := by
        rw [divisorClass, p.boundaryClass_pairing_exceptional]
        split <;> decide
      rw [same, square] at lower
      omega
    | inr q =>
      cases q with
      | inl j =>
        change p.exceptional j = p.exceptional i at same
        by_contra different
        have distinct : i ≠ j := fun eq => different (eq ▸ rfl)
        have coordinate := congrFun same (.inr i)
        simp [exceptional, distinct.symm] at coordinate
      | inr q =>
        have lower := p.divisorClass_prime_pairing_nonneg centers i q
        rw [same, square] at lower
        omega
  · rintro rfl
    rfl

end ClusterFactorization.PresentationShape
