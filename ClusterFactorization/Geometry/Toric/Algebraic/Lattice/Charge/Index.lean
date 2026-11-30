/-
Copyright (c) 2026 The ClusterFactorization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ClusterFactorization contributors
-/

module

public import ClusterFactorization.Geometry.Toric.Algebraic.Lattice.Boundary.Coordinates.Saturation
public import ClusterFactorization.Geometry.Toric.Algebraic.Lattice.Charge.Basic
public import ClusterFactorization.Geometry.Toric.Algebraic.Fan.Frame
public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.Data.ZMod.Basic

import Mathlib.RingTheory.PrincipalIdealDomain
import TauCeti.Algebra.Module.Torsion.Basic

/-! # The index of the integral charge image -/

public section

namespace ClusterFactorization

namespace PresentationShape

variable (p : PresentationShape)

/-- The adjacent ray gives a determinant-one partner for the chosen charge. -/
def chargeSuccessorRay (i : Fin p.labels.size) : ℤ × ℤ :=
  p.fan.rays[finRotate p.fan.rays.size p.labels[i]]

theorem det_chargeSuccessorRay (i : Fin p.labels.size) :
    rayDet (p.charge i) (p.chargeSuccessorRay i) = 1 :=
  p.fan.smoothCycle.det_succ p.labels[i]

/-- Compute the gcd of the absolute values of all two-column charge minors. -/
def chargeIndex : ℕ :=
  Finset.univ.gcd fun ij : Fin p.labels.size × Fin p.labels.size =>
    (rayDet (p.charge ij.1) (p.charge ij.2)).natAbs

theorem dvd_chargeIndex_iff (d : ℤ) :
    d ∣ (p.chargeIndex : ℤ) ↔ ∀ i j, d ∣ rayDet (p.charge i) (p.charge j) := by
  rw [← Int.natAbs_dvd_natAbs, Int.natAbs_natCast, chargeIndex, Finset.dvd_gcd_iff]
  simp only [Finset.mem_univ, true_implies, Int.natAbs_dvd_natAbs, Prod.forall]

/-- In an oriented basis starting with a charge, the second row has gcd equal to the charge index. -/
theorem int_chargeIndex_eq_transverse_gcd (i : Fin p.labels.size) :
    (p.chargeIndex : ℤ) = Finset.univ.gcd (fun j => rayDet (p.charge i) (p.charge j)) := by
  let d := Finset.univ.gcd (fun j => rayDet (p.charge i) (p.charge j))
  change (p.chargeIndex : ℤ) = d
  have nonneg : 0 ≤ d := Finset.Int.finsetGcd_nonneg
  have divides (j : Fin p.labels.size) : d ∣ rayDet (p.charge i) (p.charge j) :=
    Finset.gcd_dvd (Finset.mem_univ j)
  apply Int.dvd_antisymm (Int.natCast_nonneg _) nonneg
  · apply Finset.dvd_gcd
    intro j _
    exact (p.dvd_chargeIndex_iff _).mp dvd_rfl i j
  · apply (p.dvd_chargeIndex_iff d).mpr
    intro a b
    rw [Fan.rayDet_basis_coordinates _ _ _ _ (p.det_chargeSuccessorRay i)]
    exact dvd_sub ((divides b).mul_left _) ((divides a).mul_right _)

/-- An integral vector lies in the charge image exactly when its determinant with a chosen
label charge is a multiple of the charge index. The label lies on a ray of the regular fan. -/
theorem mem_chargeRange_iff (i : Fin p.labels.size) (x : ℤ × ℤ) :
    x ∈ (chargeMap p.charge).range ↔ (p.chargeIndex : ℤ) ∣ rayDet (p.charge i) x := by
  let v := p.charge i
  let det := Fan.rayDetLinear v
  have sum_det (c : Fin p.labels.size → ℤ) :
      det (chargeMap p.charge c) = ∑ j, c j * rayDet v (p.charge j) := by
    change Fan.rayDetLinear v (chargeMap p.charge c) = _
    rw [chargeMap_apply, map_sum]
    simp only [map_smul, smul_eq_mul, Fan.rayDetLinear_apply]
  change x ∈ _ ↔ (p.chargeIndex : ℤ) ∣ rayDet v x
  rw [← Fan.rayDetLinear_apply]
  constructor
  · rintro ⟨c, rfl⟩
    rw [show Fan.rayDetLinear v = det from rfl, sum_det]
    apply Finset.dvd_sum
    intro j _
    exact ((p.dvd_chargeIndex_iff _).mp dvd_rfl i j).mul_left _
  · rintro ⟨a, ha⟩
    obtain ⟨c, hc⟩ := Finset.univ.gcd_eq_sum_mul (fun j => rayDet v (p.charge j))
    rw [← p.int_chargeIndex_eq_transverse_gcd i] at hc
    let y := chargeMap p.charge (fun j => a * c j)
    have vertical : det y = (p.chargeIndex : ℤ) * a := calc
      det y = ∑ j, (a * c j) * rayDet v (p.charge j) := sum_det _
      _ = a * ∑ j, rayDet v (p.charge j) * c j := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by ring
      _ = (p.chargeIndex : ℤ) * a := by rw [← hc, mul_comm]
    have zero : rayDet v (x - y) = 0 := by
      rw [← Fan.rayDetLinear_apply, map_sub]
      exact sub_eq_zero.mpr (ha.trans vertical.symm)
    let next := p.chargeSuccessorRay i
    have basis : rayDet v next = 1 := p.det_chargeSuccessorRay i
    have horizontal : x - y = rayDet (x - y) next • v := by
      rw [← add_zero (rayDet (x - y) next • v), ← zero_smul ℤ next, ← zero]
      exact (Fan.determinant_coordinates v next (x - y) basis).symm
    have label : v ∈ (chargeMap p.charge).range :=
      ⟨Pi.single i 1, by simp [v]⟩
    have hx : x - y ∈ (chargeMap p.charge).range := horizontal ▸
      (chargeMap p.charge).range.smul_mem _ label
    have hy : y ∈ (chargeMap p.charge).range := LinearMap.mem_range_self _ _
    simpa only [sub_add_cancel] using (chargeMap p.charge).range.add_mem hx hy

private def chargeResidue (i : Fin p.labels.size) : (ℤ × ℤ) →ₗ[ℤ] ZMod p.chargeIndex :=
  (Int.castAddHom (ZMod p.chargeIndex)).toIntLinearMap.comp (Fan.rayDetLinear (p.charge i))

private theorem chargeResidue_ker (i : Fin p.labels.size) :
    (p.chargeResidue i).ker = (chargeMap p.charge).range := by
  ext x
  rw [LinearMap.mem_ker, p.mem_chargeRange_iff i]
  change ((Fan.rayDetLinear (p.charge i) x : ℤ) : ZMod p.chargeIndex) = 0 ↔ _
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd, Fan.rayDetLinear_apply]

private theorem chargeResidue_surjective (i : Fin p.labels.size) :
    Function.Surjective (p.chargeResidue i) := by
  intro z
  obtain ⟨a, rfl⟩ := ZMod.intCast_surjective z
  let next := p.chargeSuccessorRay i
  have basis : rayDet (p.charge i) next = 1 := p.det_chargeSuccessorRay i
  refine ⟨a • next, ?_⟩
  change ((Fan.rayDetLinear (p.charge i) (a • next) : ℤ) : ZMod p.chargeIndex) = _
  rw [Fan.rayDetLinear_apply, rayDet_smul_right, basis, mul_one]

/-- The quotient of the ray lattice by the charge image is cyclic, with reduction
given by the determinant with the specified label charge. -/
noncomputable def chargeQuotientEquivZMod (i : Fin p.labels.size) :
    ((ℤ × ℤ) ⧸ (chargeMap p.charge).range) ≃ₗ[ℤ] ZMod p.chargeIndex :=
  (Submodule.quotEquivOfEq _ _ (p.chargeResidue_ker i).symm).trans
    ((p.chargeResidue i).quotKerEquivOfSurjective (p.chargeResidue_surjective i))

@[simp] theorem chargeQuotientEquivZMod_mk (i : Fin p.labels.size) (x : ℤ × ℤ) :
    p.chargeQuotientEquivZMod i (Submodule.Quotient.mk x) = (rayDet (p.charge i) x : ZMod p.chargeIndex) := by
  unfold chargeQuotientEquivZMod
  rw [LinearEquiv.trans_apply, Submodule.quotEquivOfEq_mk, LinearMap.quotKerEquivOfSurjective_apply_mk]
  change ((Fan.rayDetLinear (p.charge i) x : ℤ) : ZMod p.chargeIndex) = _
  rw [Fan.rayDetLinear_apply]

private def firstChargeRow (i : Fin p.labels.size) : Fin p.labels.size → ℤ :=
  fun j => rayDet (p.charge j) (p.chargeSuccessorRay i)

private def secondChargeRow (i : Fin p.labels.size) : Fin p.labels.size → ℤ :=
  fun j => rayDet (p.charge i) (p.charge j)

private theorem chargeDual_eq_rows (i : Fin p.labels.size) (m : ℤ × ℤ) :
    p.chargeDual m =
      (m.1 * (p.charge i).1 + m.2 * (p.charge i).2) • p.firstChargeRow i +
      (m.1 * (p.chargeSuccessorRay i).1 + m.2 * (p.chargeSuccessorRay i).2) • p.secondChargeRow i := by
  funext j
  rw [p.chargeDual_apply]
  have coordinates := Fan.determinant_coordinates (p.charge i) (p.chargeSuccessorRay i)
    (p.charge j) (p.det_chargeSuccessorRay i)
  conv_lhs => rw [← coordinates]
  simp only [Pi.add_apply, Pi.smul_apply, firstChargeRow, secondChargeRow, Prod.fst_add,
    Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

private theorem mem_chargeDual_range_iff (i : Fin p.labels.size) (x : Fin p.labels.size → ℤ) :
    x ∈ p.chargeDual.range ↔ ∃ a b : ℤ, x = a • p.firstChargeRow i + b • p.secondChargeRow i := by
  constructor
  · rintro ⟨m, rfl⟩
    exact ⟨_, _, p.chargeDual_eq_rows i m⟩
  · rintro ⟨a, b, rfl⟩
    let u := p.charge i
    let v := p.chargeSuccessorRay i
    let m : ℤ × ℤ := (a * v.2 - b * u.2, b * u.1 - a * v.1)
    have basis : u.1 * v.2 - v.1 * u.2 = 1 := by
      simpa only [rayDet, Matrix.det_fin_two_of] using p.det_chargeSuccessorRay i
    have first : m.1 * u.1 + m.2 * u.2 = a := by
      dsimp only [m]
      linear_combination a * basis
    have second : m.1 * v.1 + m.2 * v.2 = b := by
      dsimp only [m]
      linear_combination b * basis
    exact ⟨m, by rw [p.chargeDual_eq_rows, first, second]⟩

/-- The torsion of the dual charge cokernel is cyclic of the same order as the charge quotient.
The proof splits the two rows using the selected charge ray and a Bézout combination of the
transverse coefficients. -/
noncomputable def chargeDualTorsionEquivZMod (i : Fin p.labels.size) (positive : 0 < p.chargeIndex) :
    Submodule.torsion ℤ ((Fin p.labels.size → ℤ) ⧸ p.chargeDual.range) ≃ₗ[ℤ] ZMod p.chargeIndex := by
  let X := Fin p.labels.size → ℤ
  let S := p.chargeDual.range
  let d : ℤ := p.chargeIndex
  have hd : d ≠ 0 := by
    change (p.chargeIndex : ℤ) ≠ 0
    exact_mod_cast positive.ne'
  let A := p.firstChargeRow i
  let B := p.secondChargeRow i
  let q : X := fun j => B j / d
  have hB : B = d • q := by
    funext j
    change B j = d * (B j / d)
    exact (Int.mul_ediv_cancel' ((p.dvd_chargeIndex_iff d).mp dvd_rfl i j)).symm
  have hAi : A i = 1 := p.det_chargeSuccessorRay i
  have hqi : q i = 0 := by
    change rayDet (p.charge i) (p.charge i) / d = 0
    rw [rayDet_self, Int.zero_ediv]
  let bezout := Finset.univ.gcd_eq_sum_mul B
  let c := bezout.choose
  have hc := bezout.choose_spec
  change (Finset.univ.gcd (fun j => rayDet (p.charge i) (p.charge j))) = _ at hc
  rw [← p.int_chargeIndex_eq_transverse_gcd i] at hc
  let L := (LinearEquiv.piRing ℤ ℤ (Fin p.labels.size) ℤ).symm c
  have LB : L B = d := (LinearEquiv.piRing_symm_apply ℤ c B).trans hc.symm
  have Lq : L q = 1 := by
    apply mul_left_cancel₀ hd
    rw [mul_one, ← smul_eq_mul, ← map_smul, ← hB, LB]
  have Amem : A ∈ S := (p.mem_chargeDual_range_iff i A).mpr ⟨1, 0, by simp [A]⟩
  have Bmem : B ∈ S := (p.mem_chargeDual_range_iff i B).mpr ⟨0, 1, by simp [B]⟩
  let T := Submodule.torsion ℤ (X ⧸ S)
  have qT : S.mkQ q ∈ T := by
    refine (Submodule.mem_torsion_iff (R := ℤ) (S.mkQ q)).mpr
      ⟨⟨d, mem_nonZeroDivisors_iff_ne_zero.mpr hd⟩, ?_⟩
    change d • S.mkQ q = 0
    rw [← map_smul, ← hB, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact Bmem
  let f : ℤ →ₗ[ℤ] T := (LinearMap.id : ℤ →ₗ[ℤ] ℤ).smulRight ⟨S.mkQ q, qT⟩
  have f_apply (a : ℤ) : (f a).val = S.mkQ (a • q) := by
    change a • S.mkQ q = S.mkQ (a • q)
    rw [map_smul]
  let cast := (Int.castAddHom (ZMod p.chargeIndex)).toIntLinearMap
  have kernels : f.ker = cast.ker := by
    ext a
    rw [LinearMap.mem_ker, LinearMap.mem_ker]
    have hf : f a = 0 ↔ S.mkQ (a • q) = 0 := by
      rw [← f_apply]
      constructor
      · intro h
        rw [h]
        rfl
      · intro h
        exact Subtype.ext h
    rw [hf, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    change a • q ∈ p.chargeDual.range ↔ (a : ZMod p.chargeIndex) = 0
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd, p.mem_chargeDual_range_iff i]
    constructor
    · rintro ⟨u, v, h⟩
      change a • q = u • A + v • B at h
      have zero : 0 = u := by
        have atLabel := congrFun h i
        rw [hB] at atLabel
        change a * q i = u * A i + v * (d * q i) at atLabel
        simpa only [hAi, hqi, mul_zero, mul_one, add_zero]
          using atLabel
      rw [← zero, zero_smul, zero_add, hB, smul_smul] at h
      have multiple := congrArg L h
      simp only [map_smul, Lq, smul_eq_mul, mul_one] at multiple
      exact ⟨v, multiple.trans (mul_comm _ _)⟩
    · rintro ⟨v, rfl⟩
      refine ⟨0, v, ?_⟩
      change (d * v) • q = (0 : ℤ) • A + v • B
      rw [zero_smul, zero_add, hB, smul_smul, mul_comm]
  have surjective : Function.Surjective f := by
    intro z
    obtain ⟨x, hx⟩ := S.mkQ_surjective z.val
    obtain ⟨t, ht⟩ := (Submodule.mem_torsion_iff (R := ℤ) z.val).mp z.property
    change (t : ℤ) • z.val = 0 at ht
    have htx : (t : ℤ) • x ∈ p.chargeDual.range := by
      have : S.mkQ ((t : ℤ) • x) = 0 := by rw [map_smul, hx, ht]
      exact (Submodule.Quotient.mk_eq_zero S).mp this
    obtain ⟨u, v, relation⟩ := (p.mem_chargeDual_range_iff i _).mp htx
    change (t : ℤ) • x = u • A + v • B at relation
    have atLabel : (t : ℤ) * x i = u := by
      have eq := congrFun relation i
      rw [hB] at eq
      change (t : ℤ) * x i = u * A i + v * (d * q i) at eq
      simpa only [hAi, hqi, mul_one, mul_zero, add_zero] using eq
    let y := x - (x i) • A
    have scaled : (t : ℤ) • y = (v * d) • q := by
      change (t : ℤ) • (x - x i • A) = _
      rw [smul_sub, smul_smul, atLabel, relation, hB, smul_smul, add_sub_cancel_left]
    have coeff : (t : ℤ) * L y = v * d := by
      have h := congrArg L scaled
      simpa only [map_smul, Lq, smul_eq_mul, mul_one] using h
    have normalized : y = (L y) • q := by
      apply smul_right_injective X (mem_nonZeroDivisors_iff_ne_zero.mp t.property)
      change (t : ℤ) • y = (t : ℤ) • (L y • q)
      rw [scaled, smul_smul, coeff]
    refine ⟨L y, Subtype.ext (f_apply _ |>.trans ?_)⟩
    rw [← normalized]
    have Azero : S.mkQ A = 0 := (Submodule.Quotient.mk_eq_zero S).mpr Amem
    simp only [y, map_sub, map_smul, Azero, smul_zero, sub_zero, hx]
  exact (f.quotKerEquivOfSurjective surjective).symm.trans
    ((Submodule.quotEquivOfEq _ _ kernels).trans
      (cast.quotKerEquivOfSurjective ZMod.intCast_surjective))

end PresentationShape

theorem PresentationShape.chargeIndex_pos {p : PresentationShape} (rankTwo : p.HasRankTwoCharges) : 0 < p.chargeIndex := by
  obtain ⟨i, j, nonzero⟩ := rankTwo
  by_contra! h
  have zero : p.chargeIndex = 0 := Nat.eq_zero_of_le_zero h
  have divides := (p.dvd_chargeIndex_iff (p.chargeIndex : ℤ)).mp dvd_rfl i j
  rw [zero, Nat.cast_zero, zero_dvd_iff] at divides
  exact nonzero divides

/-- On a valid presentation the charge index is the finite cardinality of the quotient
of the ray lattice by its integral charge image. -/
theorem PresentationShape.card_chargeQuotient {p : PresentationShape} (rankTwo : p.HasRankTwoCharges) :
    Nat.card ((ℤ × ℤ) ⧸ (chargeMap p.charge).range) = p.chargeIndex := by
  have existsLabel : Nonempty (Fin p.labels.size) := by
    obtain ⟨i, _, _⟩ := rankTwo
    exact ⟨i⟩
  obtain ⟨i⟩ := existsLabel
  have : NeZero p.chargeIndex := ⟨(PresentationShape.chargeIndex_pos rankTwo).ne'⟩
  rw [Nat.card_congr (p.chargeQuotientEquivZMod i).toEquiv, Nat.card_eq_fintype_card, ZMod.card]

/-- The torsion of the quotient by the minimal boundary is the cyclic charge quotient. -/
noncomputable def Boundary.Coordinates.boundaryQuotientTorsionEquivZMod {p : PresentationShape} {d : ℕ} {data : Boundary.Coordinates p d}
    (checked : Boundary.coordinates p = .ok ⟨d, data⟩) (rankTwo : p.HasRankTwoCharges)
    (i : Fin p.labels.size) :
    Submodule.torsion ℤ ((Fin d → ℤ) ⧸ data.boundarySpan) ≃ₗ[ℤ] ZMod p.chargeIndex := by
  let e := Boundary.Coordinates.boundaryQuotientEquivCharge checked
  let source := Submodule.torsion ℤ ((Fin d → ℤ) ⧸ data.boundarySpan)
  let target := Submodule.torsion ℤ ((Fin p.labels.size → ℤ) ⧸ p.chargeDual.range)
  have related : source.map e.toLinearMap = target := by
    apply le_antisymm (Submodule.map_le_iff_le_comap.mpr e.toLinearMap.le_comap_torsion)
    rw [Submodule.map_equiv_eq_comap_symm]
    exact e.symm.toLinearMap.le_comap_torsion
  exact (e.ofSubmodules source target related).trans
    (p.chargeDualTorsionEquivZMod i (PresentationShape.chargeIndex_pos rankTwo))

/-- The saturation of the minimal boundary modulo its original span is cyclic of order
equal to the charge index. -/
noncomputable def Boundary.Coordinates.boundarySaturationQuotientEquivZMod {p : PresentationShape} {d : ℕ} {data : Boundary.Coordinates p d}
    (checked : Boundary.coordinates p = .ok ⟨d, data⟩) (rankTwo : p.HasRankTwoCharges)
    (i : Fin p.labels.size) :
    (data.saturatedBoundarySpan ⧸ data.boundarySpan.comap data.saturatedBoundarySpan.subtype) ≃ₗ[ℤ]
      ZMod p.chargeIndex :=
  data.boundarySaturationQuotientEquivTorsion.trans (Boundary.Coordinates.boundaryQuotientTorsionEquivZMod checked rankTwo i)

theorem Boundary.Coordinates.card_boundarySaturationQuotient {p : PresentationShape} {d : ℕ} {data : Boundary.Coordinates p d}
    (checked : Boundary.coordinates p = .ok ⟨d, data⟩) (rankTwo : p.HasRankTwoCharges) :
    Nat.card (data.saturatedBoundarySpan ⧸ data.boundarySpan.comap data.saturatedBoundarySpan.subtype) =
      p.chargeIndex := by
  have existsLabel : Nonempty (Fin p.labels.size) := by
    obtain ⟨i, _, _⟩ := rankTwo
    exact ⟨i⟩
  obtain ⟨i⟩ := existsLabel
  have : NeZero p.chargeIndex := ⟨(PresentationShape.chargeIndex_pos rankTwo).ne'⟩
  rw [Nat.card_congr (Boundary.Coordinates.boundarySaturationQuotientEquivZMod checked rankTwo i).toEquiv,
    Nat.card_eq_fintype_card, ZMod.card]

end ClusterFactorization
