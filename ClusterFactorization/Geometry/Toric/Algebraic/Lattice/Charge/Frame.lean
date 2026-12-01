/-
Copyright (c) 2026 The ClusterFactorization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ClusterFactorization contributors
-/

module

public import ClusterFactorization.Geometry.Toric.Algebraic.Lattice.Charge.BoundaryIndex
import ClusterFactorization.Geometry.Toric.Algebraic.Lattice.Charge.Norm
import Mathlib.Algebra.Field.ZMod

/-! # Extending a signed identification of charge minors to the ray lattice -/

public section

open scoped BigOperators

namespace ClusterFactorization

private theorem shear_scalar {I : Type*} [Fintype I] [DecidableEq I]
    (a a' b : I → ℤ) (d : ℤ) (hd : d ≠ 0)
    (gcd : Finset.univ.gcd b = d)
    (minors : ∀ i j, a' i * b j - a' j * b i = a i * b j - a j * b i) :
    ∃ (c : I → ℤ) (t : ℤ),
      (∀ i, b i = d * c i) ∧
      (∃ u : I → ℤ, ∑ i, c i * u i = 1) ∧
      ∀ i, a' i = a i + t * c i := by
  classical
  have divides (i : I) : d ∣ b i := gcd ▸ Finset.gcd_dvd (f := b) (Finset.mem_univ i)
  let c (i : I) := (divides i).choose
  have scaled (i : I) : b i = d * c i := (divides i).choose_spec
  obtain ⟨u, hu⟩ := (Finset.univ : Finset I).gcd_eq_sum_mul b
  have bezout : ∑ i, c i * u i = 1 := by
    apply mul_left_cancel₀ hd
    calc
      d * (∑ i, c i * u i) = ∑ i, b i * u i := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        rw [scaled i, mul_assoc]
      _ = d * 1 := by rw [mul_one, ← gcd, hu]
  let t := ∑ i, (a' i - a i) * u i
  refine ⟨c, t, scaled, ⟨u, bezout⟩, fun i => ?_⟩
  have prop (j : I) : (a' i - a i) * c j = (a' j - a j) * c i := by
    apply mul_left_cancel₀ hd
    have h := minors i j
    rw [scaled i, scaled j] at h
    linear_combination h
  have equation : a' i - a i = t * c i := by
    calc
      a' i - a i = (a' i - a i) * (∑ j, c j * u j) := by rw [bezout, mul_one]
      _ = t * c i := by
        simp only [t, Finset.mul_sum, Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro j _
        calc
          _ = ((a' i - a i) * c j) * u j := by ring
          _ = _ := by rw [prop]; ring
  omega

private theorem modTwo_nonzero_add_mul (a c t : ZMod 2) :
    a ≠ 0 → c ≠ 0 → a + t * c ≠ 0 → t = 0 := by
  revert a c t
  decide

private theorem modThree_of_square_sum_zero (w : Fin 3 → ZMod 3) :
    (∑ i, w i ^ 2) = 0 → (∃ i, w i ≠ 0) → ∀ i, w i ≠ 0 := by
  revert w
  decide

private theorem modThree_constant_of_sum_zero (w : Fin 3 → ZMod 3) :
    (∑ i, w i) = 0 → (∀ i, w i ≠ 0) → ∀ i j, w i = w j := by
  revert w
  decide

private theorem shear_modTwo {I : Type*} [Fintype I] (a a' c : I → ℤ) (t : ℤ)
    (before : ∀ i, ¬ (2 : ℤ) ∣ a i) (after : ∀ i, ¬ (2 : ℤ) ∣ a' i)
    (slope : ∀ i, a' i = a i + t * c i)
    (u : I → ℤ) (bezout : ∑ i, c i * u i = 1) : (2 : ℤ) ∣ t := by
  have castBezout : ∑ i, (c i : ZMod 2) * (u i : ZMod 2) = 1 := by
    simpa only [map_sum, map_mul, map_one, Int.coe_castRingHom] using
      congrArg (Int.castRingHom (ZMod 2)) bezout
  obtain ⟨j, hj⟩ : ∃ i, (c i : ZMod 2) ≠ 0 := by
    by_contra! all
    simp [all] at castBezout
  have castSlope : (a' j : ZMod 2) = (a j : ZMod 2) + (t : ZMod 2) * (c j : ZMod 2) := by
    simpa only [map_add, map_mul, Int.coe_castRingHom] using
      congrArg (Int.castRingHom (ZMod 2)) (slope j)
  have ha : (a j : ZMod 2) ≠ 0 := fun z => before j ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp z)
  have ha' : (a' j : ZMod 2) ≠ 0 := fun z => after j ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp z)
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (modTwo_nonzero_add_mul _ _ _ ha hj (castSlope ▸ ha'))

private theorem shear_modThree (a a' c w u : Fin 3 → ℤ) (t : ℤ) (pivot : Fin 3)
    (before : ∀ i, ¬ (3 : ℤ) ∣ a i) (after : ∀ i, ¬ (3 : ℤ) ∣ a' i) (atPivot : c pivot = 0)
    (slope : ∀ i, a' i = a i + t * c i)
    (bezout : ∑ i, c i * u i = 1)
    (sumA : ∑ i, a i * w i = 0) (sumC : ∑ i, c i * w i = 0)
    (sumSquares : (3 : ℤ) ∣ ∑ i, w i ^ 2) (nonzero : ∃ i, ¬ (3 : ℤ) ∣ w i) : (3 : ℤ) ∣ t := by
  have castSquares : ∑ i, (w i : ZMod 3) ^ 2 = 0 := by
    have h := (ZMod.intCast_zmod_eq_zero_iff_dvd (∑ i, w i ^ 2) 3).mpr sumSquares
    change Int.castRingHom (ZMod 3) (∑ i, w i ^ 2) = 0 at h
    simpa only [map_sum, map_pow, Int.coe_castRingHom] using h
  have castNonzero : ∃ i, (w i : ZMod 3) ≠ 0 := by
    obtain ⟨i, hi⟩ := nonzero
    exact ⟨i, fun zero => hi ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp zero)⟩
  let _ : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hw := modThree_of_square_sum_zero _ castSquares castNonzero
  have sumA' : ∑ i, a' i * w i = 0 := by
    simp_rw [slope, add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum, sumA, sumC, mul_zero,
      add_zero]
  let v (i : Fin 3) := (a i : ZMod 3) * (w i : ZMod 3)
  let v' (i : Fin 3) := (a' i : ZMod 3) * (w i : ZMod 3)
  have sv : ∑ i, v i = 0 := by
    simpa only [v, map_sum, map_mul, map_zero, Int.coe_castRingHom] using
      congrArg (Int.castRingHom (ZMod 3)) sumA
  have sv' : ∑ i, v' i = 0 := by
    simpa only [v', map_sum, map_mul, map_zero, Int.coe_castRingHom] using
      congrArg (Int.castRingHom (ZMod 3)) sumA'
  have hv (i : Fin 3) : v i ≠ 0 := mul_ne_zero
    (fun z => before i ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp z)) (hw i)
  have hv' (i : Fin 3) : v' i ≠ 0 := mul_ne_zero
    (fun z => after i ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp z)) (hw i)
  have matching : v' pivot = v pivot := by simp [v', v, slope, atPivot]
  have all (i : Fin 3) : v' i = v i :=
    (modThree_constant_of_sum_zero _ sv' hv' i pivot).trans
      (matching.trans (modThree_constant_of_sum_zero _ sv hv pivot i))
  have castBezout : ∑ i, (c i : ZMod 3) * (u i : ZMod 3) = 1 := by
    simpa only [map_sum, map_mul, map_one, Int.coe_castRingHom] using
      congrArg (Int.castRingHom (ZMod 3)) bezout
  obtain ⟨j, hj⟩ : ∃ i, (c i : ZMod 3) ≠ 0 := by
    by_contra! allZero
    simp [allZero] at castBezout
  have matchingA : (a' j : ZMod 3) = (a j : ZMod 3) :=
    mul_right_cancel₀ (hw j) (all j)
  have castSlope : (a' j : ZMod 3) = (a j : ZMod 3) + (t : ZMod 3) * (c j : ZMod 3) := by
    simpa only [map_add, map_mul, Int.coe_castRingHom] using
      congrArg (Int.castRingHom (ZMod 3)) (slope j)
  have zero : (t : ZMod 3) * (c j : ZMod 3) = 0 := by
    rw [matchingA] at castSlope
    exact add_left_cancel (castSlope.symm.trans (add_zero _).symm)
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp ((mul_eq_zero.mp zero).resolve_right hj)

private theorem not_dvd_first_of_primitive {v : ℤ × ℤ} (primitive : TauCeti.IsPrimitive v)
    {d : ℕ} (nonunit : d ≠ 1) (second : (d : ℤ) ∣ v.2) : ¬ (d : ℤ) ∣ v.1 := by
  rintro ⟨a, ha⟩
  obtain ⟨b, hb⟩ := second
  refine nonunit (primitive.eq_one_of_eq_nsmul (w := (a, b)) ?_)
  ext <;> simp [ha, hb]

private theorem PresentationShape.charge_isPrimitive (p : PresentationShape) (i : Fin p.labels.size) :
    TauCeti.IsPrimitive (p.charge i) := by
  refine TauCeti.isPrimitive_def.mpr ⟨-Fan.rayDetLinear (p.chargeSuccessorRay i), ?_⟩
  simp only [LinearMap.neg_apply, Fan.rayDetLinear_apply, ← rayDet_flip (p.charge i) (p.chargeSuccessorRay i),
    p.det_chargeSuccessorRay]

private theorem RankTenBoundaryCoordinates.exists_weight_not_dvd (data : RankTenBoundaryCoordinates) {d : ℕ}
    (positive : 0 < d) (nonunit : d ≠ 1) :
    ∃ i, ¬(d : ℤ) ∣ ((Boundary.Coordinates.chargeKernelEquiv data.contraction_eq).symm ⟨data.delta, data.delta_mem_boundaryOrthogonal⟩).val i := by
  let w := (Boundary.Coordinates.chargeKernelEquiv data.contraction_eq).symm ⟨data.delta, data.delta_mem_boundaryOrthogonal⟩
  have primitive : TauCeti.IsPrimitive w := data.chargeKernelEquiv_symm_delta_isPrimitive
  by_contra! all
  classical
  let y (i : Fin data.shape.labels.size) := (all i).choose
  have value : w.val = d • y := by
    ext i
    exact (all i).choose_spec
  have kernel : y ∈ (chargeMap data.shape.charge).ker := by
    have h : (d : ℤ) • chargeMap data.shape.charge y = 0 := by
      rw [natCast_zsmul, ← map_nsmul, ← value]
      exact w.property
    exact LinearMap.mem_ker.mpr ((smul_eq_zero.mp h).resolve_left (by exact_mod_cast positive.ne'))
  exact nonunit (primitive.eq_one_of_eq_nsmul (w := ⟨y, kernel⟩) (Subtype.ext value))

private theorem normalized_slope_dvd (data : RankTenBoundaryCoordinates)
    (E : (ℤ × ℤ) ≃ₗ[ℤ] ℤ × ℤ) (a a' b c u : Fin data.shape.labels.size → ℤ)
    (t : ℤ) (pivot : Fin data.shape.labels.size)
    (first : ∀ i, (E (data.shape.charge i)).1 = a i)
    (second : ∀ i, (E (data.shape.charge i)).2 = b i)
    (atPivot : b pivot = 0) (scaled : ∀ i, b i = (data.shape.chargeIndex : ℤ) * c i)
    (slope : ∀ i, a' i = a i + t * c i) (bezout : ∑ i, c i * u i = 1)
    (before : data.shape.chargeIndex ≠ 1 → ∀ i, ¬ (data.shape.chargeIndex : ℤ) ∣ a i)
    (after : data.shape.chargeIndex ≠ 1 → ∀ i, ¬ (data.shape.chargeIndex : ℤ) ∣ a' i) :
    (data.shape.chargeIndex : ℤ) ∣ t := by
  rcases data.chargeIndex_cases with ⟨_, h⟩ | ⟨_, h⟩ | ⟨nine, h⟩
  · simp [h]
  · have hn : data.shape.chargeIndex ≠ 1 := by omega
    simpa only [h, Nat.cast_ofNat] using
      shear_modTwo a a' c t (by simpa only [h, Nat.cast_ofNat] using before hn)
        (by simpa only [h, Nat.cast_ofNat] using after hn) slope u bezout
  · have hn : data.shape.chargeIndex ≠ 1 := by omega
    let w := (Boundary.Coordinates.chargeKernelEquiv data.contraction_eq).symm ⟨data.delta, data.delta_mem_boundaryOrthogonal⟩
    have min : ∀ i j, (3 : ℤ) ∣ rayDet (data.shape.charge i) (data.shape.charge j) := by
      apply (data.shape.dvd_chargeIndex_iff _).mp
      rw [h, Nat.cast_ofNat]
    have square := Boundary.Coordinates.chargeKernelEquiv_square_mod data.contraction_eq w 3 min
    dsimp only at square
    rw [LinearEquiv.apply_symm_apply, data.delta_square, Int.modEq_iff_dvd, sub_neg_eq_add, zero_add] at square
    have zero : ∑ i, w.val i • E (data.shape.charge i) = 0 := by
      have kernel := (chargeMap_apply data.shape.charge w.val).symm.trans (LinearMap.mem_ker.mp w.property)
      simpa only [map_sum, map_smul, map_zero] using congrArg E kernel
    have sumA : ∑ i, a i * w.val i = 0 := by
      have eq := congrArg (fun v : ℤ × ℤ => v.1) zero
      change (∑ i, w.val i • E (data.shape.charge i)).1 = (0 : ℤ) at eq
      simpa only [Prod.fst_sum, Prod.smul_fst, smul_eq_mul, first, mul_comm (w.val _)] using eq
    have sumC : ∑ i, c i * w.val i = 0 := by
      apply mul_left_cancel₀ (show (3 : ℤ) ≠ 0 by decide)
      have eq := congrArg (fun v : ℤ × ℤ => v.2) zero
      change (∑ i, w.val i • E (data.shape.charge i)).2 = (0 : ℤ) at eq
      simpa only [Prod.snd_sum, Prod.smul_snd, smul_eq_mul, second, mul_comm (w.val _),
        scaled, h, Nat.cast_ofNat, mul_assoc, ← Finset.mul_sum, mul_zero] using eq
    have cp : c pivot = 0 := by
      have eq := scaled pivot
      rw [atPivot, h, Nat.cast_ofNat] at eq
      exact (mul_eq_zero.mp eq.symm).resolve_left (by decide)
    have size : data.shape.labels.size = 3 := by
      have count := data.labelCount_add_boundary
      omega
    let e := finCongr size.symm
    rw [h, Nat.cast_ofNat]
    apply shear_modThree (a ∘ e) (a' ∘ e) (c ∘ e) (w.val ∘ e) (u ∘ e) t (e.symm pivot)
    · intro i
      exact (show ∀ j, ¬ (3 : ℤ) ∣ a j by simpa only [h, Nat.cast_ofNat] using before hn) (e i)
    · intro i
      exact (show ∀ j, ¬ (3 : ℤ) ∣ a' j by simpa only [h, Nat.cast_ofNat] using after hn) (e i)
    · simpa only [Function.comp_apply, Equiv.apply_symm_apply] using cp
    · exact fun i => slope (e i)
    · exact (e.sum_comp fun i => c i * u i).trans bezout
    · exact (e.sum_comp fun i => a i * w.val i).trans sumA
    · exact (e.sum_comp fun i => c i * w.val i).trans sumC
    · exact (e.sum_comp fun i => w.val i ^ 2).symm ▸ square
    · obtain ⟨j, hj⟩ := data.exists_weight_not_dvd (d := 3) (by decide) (by decide)
      have hj' : ¬ (3 : ℤ) ∣ w.val j := hj
      exact ⟨e.symm j, by simpa only [Function.comp_apply, Equiv.apply_symm_apply] using hj'⟩

private def signedShear (s : ℤˣ) (k : ℤ) : (ℤ × ℤ) ≃ₗ[ℤ] ℤ × ℤ :=
  (LinearEquiv.prodComm ℤ ℤ ℤ).trans
    (((s.mulLeftLinearEquiv ℤ ℤ).skewProd (LinearEquiv.refl ℤ ℤ) (k • LinearMap.id)).trans
      (LinearEquiv.prodComm ℤ ℤ ℤ))

private theorem signedShear_apply (s : ℤˣ) (k : ℤ) (x : ℤ × ℤ) :
    signedShear s k x = (x.1 + k * x.2, (s : ℤ) * x.2) := by
  simp [signedShear, LinearEquiv.skewProd_apply]

/-- A signed identification of the charge minors extends uniquely to an integral
linear equivalence of the entire ray lattice. The sign is its action on determinants. -/
theorem RankTenBoundaryCoordinates.existsUnique_chargeFrame (source target : RankTenBoundaryCoordinates)
    (labels : Fin source.shape.labels.size ≃ Fin target.shape.labels.size) (s : ℤˣ)
    (signed : ∀ i j, rayDet (target.shape.charge (labels i)) (target.shape.charge (labels j)) =
      (s : ℤ) * rayDet (source.shape.charge i) (source.shape.charge j)) :
    ∃! F : (ℤ × ℤ) ≃ₗ[ℤ] ℤ × ℤ,
      (∀ i, F (source.shape.charge i) = target.shape.charge (labels i)) ∧
      ∀ x y, rayDet (F x) (F y) = (s : ℤ) * rayDet x y := by
  obtain ⟨i, j, indep⟩ := source.exists_independent_charges
  let p := source.shape
  let q := target.shape
  let E := Fan.rayBasisCoordinates (p.charge i) (p.chargeSuccessorRay i) (p.det_chargeSuccessorRay i)
  let E' := Fan.rayBasisCoordinates (q.charge (labels i)) (q.chargeSuccessorRay (labels i))
    (q.det_chargeSuccessorRay (labels i))
  let a (l : Fin p.labels.size) := (E (p.charge l)).1
  let b (l : Fin p.labels.size) := (E (p.charge l)).2
  let a' (l : Fin p.labels.size) := (E' (q.charge (labels l))).1
  let b' (l : Fin p.labels.size) := (E' (q.charge (labels l))).2
  have bs (l : Fin p.labels.size) : b l = rayDet (p.charge i) (p.charge l) := by
    simp only [b, E, Fan.rayBasisCoordinates_apply]
  have bt (l : Fin p.labels.size) : b' l = (s : ℤ) * b l := by
    simpa only [b', E', Fan.rayBasisCoordinates_apply, bs] using signed i l
  have invariant (k l : Fin p.labels.size) : a' k * b l - a' l * b k = a k * b l - a l * b k := by
    apply mul_left_cancel₀ (Units.ne_zero s)
    have targetEq : rayDet (E' (q.charge (labels k))) (E' (q.charge (labels l))) =
        rayDet (q.charge (labels k)) (q.charge (labels l)) :=
      Fan.rayBasisCoordinates_preserves_det _ _ (q.det_chargeSuccessorRay (labels i)) _ _
    have sourceEq : rayDet (E (p.charge k)) (E (p.charge l)) = rayDet (p.charge k) (p.charge l) :=
      Fan.rayBasisCoordinates_preserves_det _ _ (p.det_chargeSuccessorRay i) _ _
    have h := (targetEq.trans (signed k l)).trans (congrArg ((s : ℤ) * ·) sourceEq.symm)
    simp only [rayDet, Matrix.det_fin_two_of] at h
    change a' k * b' l - a' l * b' k = (s : ℤ) * (a k * b l - a l * b k) at h
    rw [bt, bt] at h
    linear_combination h
  have normalizedGcd : Finset.univ.gcd b = (p.chargeIndex : ℤ) := by
    rw [show b = (fun l => rayDet (p.charge i) (p.charge l)) from funext bs]
    exact (p.int_chargeIndex_eq_transverse_gcd i).symm
  have dpos : 0 < (p.chargeIndex : ℤ) := by exact_mod_cast (PresentationShape.chargeIndex_pos source.exists_independent_charges)
  obtain ⟨c, t, scaled, ⟨u, bezout⟩, slope⟩ := shear_scalar a a' b _ dpos.ne' normalizedGcd invariant
  have bzero : b i = 0 := (bs i).trans (rayDet_self _)
  have before (hn : p.chargeIndex ≠ 1) (l : Fin p.labels.size) : ¬ (p.chargeIndex : ℤ) ∣ a l :=
    not_dvd_first_of_primitive (E.isPrimitive_iff.mpr (p.charge_isPrimitive l)) hn ⟨c l, scaled l⟩
  have after (hn : p.chargeIndex ≠ 1) (l : Fin p.labels.size) : ¬ (p.chargeIndex : ℤ) ∣ a' l := by
    apply not_dvd_first_of_primitive (E'.isPrimitive_iff.mpr (q.charge_isPrimitive (labels l))) hn
    change (p.chargeIndex : ℤ) ∣ b' l
    rw [bt]
    exact (show (p.chargeIndex : ℤ) ∣ b l from ⟨c l, scaled l⟩).mul_left _
  obtain ⟨k, shift⟩ := normalized_slope_dvd source E a a' b c u t i
    (fun _ => rfl) (fun _ => rfl) bzero scaled slope bezout before after
  let F := E.trans ((signedShear s k).trans E'.symm)
  have charges (l : Fin p.labels.size) : F (p.charge l) = q.charge (labels l) := by
    apply E'.injective
    change E' (E'.symm (signedShear s k (E (p.charge l)))) = _
    rw [LinearEquiv.apply_symm_apply, signedShear_apply]
    change (a l + k * b l, (s : ℤ) * b l) = (a' l, b' l)
    rw [bt, slope, shift, scaled]
    congr 1
    ring
  have det (x y : ℤ × ℤ) : rayDet (F x) (F y) = (s : ℤ) * rayDet x y := by
    calc
      _ = rayDet (E' (F x)) (E' (F y)) :=
        (Fan.rayBasisCoordinates_preserves_det _ _ (q.det_chargeSuccessorRay (labels i)) _ _).symm
      _ = (s : ℤ) * rayDet (E x) (E y) := by
        change rayDet (E' (E'.symm (signedShear s k (E x))))
          (E' (E'.symm (signedShear s k (E y)))) = _
        rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply, signedShear_apply, signedShear_apply]
        simp only [rayDet, Matrix.det_fin_two_of]
        ring
      _ = _ := congrArg ((s : ℤ) * ·)
        (Fan.rayBasisCoordinates_preserves_det _ _ (p.det_chargeSuccessorRay i) _ _)
  refine ⟨F, ⟨charges, det⟩, fun F' h => ?_⟩
  have first_equal : F' (p.charge i) = F (p.charge i) := (h.1 i).trans (charges i).symm
  have second_equal : F' (p.chargeSuccessorRay i) = F (p.chargeSuccessorRay i) := by
    apply smul_right_injective (M := ℤ × ℤ) indep
    have coords := Fan.determinant_coordinates (p.charge i) (p.chargeSuccessorRay i) (p.charge j)
      (p.det_chargeSuccessorRay i)
    have fj := congrArg F coords
    have fj' := congrArg F' coords
    simp only [map_add, map_smul] at fj fj'
    rw [first_equal, h.1 j, ← charges j] at fj'
    exact add_left_cancel (fj'.trans fj.symm)
  apply LinearEquiv.ext
  intro x
  rw [← Fan.determinant_coordinates (p.charge i) (p.chargeSuccessorRay i) x (p.det_chargeSuccessorRay i)]
  simp only [map_add, map_smul, first_equal, second_equal]

end ClusterFactorization
