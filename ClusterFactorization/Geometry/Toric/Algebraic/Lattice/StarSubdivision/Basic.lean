/-
Copyright (c) 2026 The ClusterFactorization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ClusterFactorization contributors
-/

module

public import ClusterFactorization.Geometry.Toric.Algebraic.Fan.StarSubdivision.Basic
public import ClusterFactorization.Geometry.Toric.Algebraic.Lattice.Coordinates
import Mathlib.LinearAlgebra.Prod

/-!
# Integer coordinates for the auxiliary lattice under star subdivision

The new coefficient is the sum of the two endpoint coefficients plus the
coefficient of the exceptional class. Character relations have exceptional
coefficient zero in these coordinates.
-/

public section

namespace ClusterFactorization.Fan

private def insertGeneratorCoefficients (f : Fan) (j : Fin f.rays.size) (r : ℕ)
    (x : f.Generators r × ℤ) : (f.starSubdivide j).Generators r :=
  Sum.elim
    (fun i => Fin.insertNth (α := fun _ => ℤ) j.succ
      (x.1 (.inl j) + x.1 (.inl (finRotate _ j)) + x.2)
      (fun k => x.1 (.inl k)) (finCongr (f.starSubdivide_size j) i))
    (fun i => x.1 (.inr i))

private theorem insertGeneratorCoefficients_lift (f : Fan) (j k : Fin f.rays.size) (r : ℕ)
    (x : f.Generators r × ℤ) :
    f.insertGeneratorCoefficients j r x (.inl (f.starSubdivideLift j k)) = x.1 (.inl k) := by
  have hcast : finCongr (f.starSubdivide_size j) (f.starSubdivideLift j k) =
      j.succ.succAbove k := by
    apply Fin.ext
    rfl
  simp only [insertGeneratorCoefficients, Sum.elim_inl, hcast, Fin.insertNth_apply_succAbove]

private theorem insertGeneratorCoefficients_inserted (f : Fan) (j : Fin f.rays.size) (r : ℕ)
    (x : f.Generators r × ℤ) :
    f.insertGeneratorCoefficients j r x (.inl (f.starSubdivideInserted j)) =
      x.1 (.inl j) + x.1 (.inl (finRotate _ j)) + x.2 := by
  have hcast : finCongr (f.starSubdivide_size j) (f.starSubdivideInserted j) = j.succ := by
    apply Fin.ext
    rfl
  simp only [insertGeneratorCoefficients, Sum.elim_inl, hcast, Fin.insertNth_apply_same]

/-- In free generator coordinates, a star step adds one independent exceptional coefficient. -/
def starGeneratorEquiv (f : Fan) (j : Fin f.rays.size) (r : ℕ) :
    (f.Generators r × ℤ) ≃ₗ[ℤ] (f.starSubdivide j).Generators r where
  toFun := f.insertGeneratorCoefficients j r
  invFun x :=
    let old := Sum.elim (fun k => x (.inl (f.starSubdivideLift j k))) (fun k => x (.inr k))
    (old, x (.inl (f.starSubdivideInserted j)) - (old (.inl j) + old (.inl (finRotate _ j))))
  left_inv x := by
    apply Prod.ext
    · funext i
      cases i with
      | inl k => exact f.insertGeneratorCoefficients_lift j k r x
      | inr k => rfl
    · simp only [Sum.elim_inl, insertGeneratorCoefficients_lift,
        insertGeneratorCoefficients_inserted, add_sub_cancel_left]
  right_inv x := by
    funext i
    cases i with
    | inl k =>
      rcases f.starSubdivide_eq_inserted_or_lift j k with rfl | ⟨l, rfl⟩
      · simp only [insertGeneratorCoefficients_inserted, Sum.elim_inl, add_sub_cancel]
      · exact f.insertGeneratorCoefficients_lift j l r _
    | inr k => rfl
  map_add' x y := by
    funext i
    cases i with
    | inl k =>
      rcases f.starSubdivide_eq_inserted_or_lift j k with rfl | ⟨l, rfl⟩
      · simp only [Pi.add_apply, insertGeneratorCoefficients_inserted, Prod.fst_add, Prod.snd_add]
        abel
      · simp only [Pi.add_apply, insertGeneratorCoefficients_lift, Prod.fst_add]
    | inr k => rfl
  map_smul' a x := by
    funext i
    cases i with
    | inl k =>
      rcases f.starSubdivide_eq_inserted_or_lift j k with rfl | ⟨l, rfl⟩
      · simp only [Pi.smul_apply, insertGeneratorCoefficients_inserted, RingHom.id_apply]
        change a * x.1 (.inl j) + a * x.1 (.inl (finRotate _ j)) + a * x.2 =
          a * (x.1 (.inl j) + x.1 (.inl (finRotate _ j)) + x.2)
        ring
      · simp only [Pi.smul_apply, insertGeneratorCoefficients_lift, RingHom.id_apply]
        rfl
    | inr k => rfl

/-- An old boundary coefficient is read at the lifted position in the new array. -/
theorem starGeneratorEquiv_lift (f : Fan) (j k : Fin f.rays.size) (r : ℕ)
    (x : f.Generators r × ℤ) :
    f.starGeneratorEquiv j r x (.inl (f.starSubdivideLift j k)) = x.1 (.inl k) :=
  f.insertGeneratorCoefficients_lift j k r x

/-- The new coefficient is the endpoint sum plus the exceptional coordinate. -/
theorem starGeneratorEquiv_inserted (f : Fan) (j : Fin f.rays.size) (r : ℕ)
    (x : f.Generators r × ℤ) :
    f.starGeneratorEquiv j r x (.inl (f.starSubdivideInserted j)) =
      x.1 (.inl j) + x.1 (.inl (finRotate _ j)) + x.2 :=
  f.insertGeneratorCoefficients_inserted j r x

/-- Existing labeled exceptional coefficients are carried unchanged. -/
@[simp] theorem starGeneratorEquiv_label (f : Fan) (j : Fin f.rays.size) {r : ℕ} (k : Fin r)
    (x : f.Generators r × ℤ) :
    f.starGeneratorEquiv j r x (.inr k) = x.1 (.inr k) := by
  rfl

/-- A toric pullback adds one copy of the new class at each endpoint. -/
@[expose] def starEndpointCoefficient (f : Fan) (j k : Fin f.rays.size) : ℤ :=
  (if k = j then 1 else 0) + (if k = finRotate _ j then 1 else 0)

/-- The two endpoints are exactly the rays incident to the star center. -/
theorem starEndpointCoefficient_ne_zero_iff (f : Fan) (edge u : Fin f.rays.size) :
    f.starEndpointCoefficient edge u ≠ 0 ↔ u = edge ∨ u = finRotate _ edge := by
  unfold starEndpointCoefficient
  split_ifs with h h' <;> simp only [*, ne_eq, Int.reduceAdd, Int.reduceEq, not_true_eq_false,
    not_false_eq_true, true_or, or_true, or_false]

/-- Subdividing a different edge preserves the incidence of every lifted ray. -/
theorem starEndpointCoefficient_lift (f : Fan) (first edge u : Fin f.rays.size)
    (distinct : edge ≠ first) :
    (f.starSubdivide first).starEndpointCoefficient (f.starSubdivideLift first edge)
      (f.starSubdivideLift first u) = f.starEndpointCoefficient edge u := by
  simp only [starEndpointCoefficient, f.starSubdivide_succ_lift first edge distinct,
    (f.starSubdivideLift_injective first).eq_iff]

/-- A boundary generator lifts and adds the new class at the endpoints. -/
theorem starGeneratorEquiv_single_ray (f : Fan) (j k : Fin f.rays.size) (r : ℕ) :
    f.starGeneratorEquiv j r (Pi.single (.inl k) 1, 0) =
      Pi.single (.inl (f.starSubdivideLift j k)) 1 +
        f.starEndpointCoefficient j k • (Pi.single (.inl (f.starSubdivideInserted j)) 1) := by
  funext i
  cases i with
  | inl l =>
    rcases f.starSubdivide_eq_inserted_or_lift j l with rfl | ⟨l, rfl⟩
    · rw [starGeneratorEquiv_inserted, Pi.add_apply, Pi.smul_apply]
      simp [starEndpointCoefficient, Pi.single_apply,
        Ne.symm (f.starSubdivideLift_ne_inserted j k), eq_comm]
    · simp only [starGeneratorEquiv_lift, Pi.add_apply, Pi.smul_apply, Pi.single_apply, Sum.inl.injEq,
        (f.starSubdivideLift_injective j).eq_iff, ite_eq_right (f.starSubdivideLift_ne_inserted j l),
        smul_zero, add_zero]
  | inr l => simp

/-- A labeled exceptional generator lifts to the same label. -/
theorem starGeneratorEquiv_single_label (f : Fan) (j : Fin f.rays.size) {r : ℕ} (k : Fin r) :
    f.starGeneratorEquiv j r (Pi.single (.inr k) 1, 0) = Pi.single (.inr k) 1 := by
  funext i
  cases i with
  | inl l =>
    rcases f.starSubdivide_eq_inserted_or_lift j l with rfl | ⟨l, rfl⟩
    · simp [starGeneratorEquiv_inserted]
    · simp [starGeneratorEquiv_lift]
  | inr l => simp [Pi.single_apply]

/-- The pure exceptional coefficient is the generator of the inserted ray. -/
theorem starGeneratorEquiv_exceptional (f : Fan) (j : Fin f.rays.size) (r : ℕ) :
    f.starGeneratorEquiv j r (0, 1) = Pi.single (.inl (f.starSubdivideInserted j)) 1 := by
  funext i
  cases i with
  | inl l =>
    rcases f.starSubdivide_eq_inserted_or_lift j l with rfl | ⟨l, rfl⟩
    · simp [starGeneratorEquiv_inserted]
    · simp [starGeneratorEquiv_lift, f.starSubdivideLift_ne_inserted]
  | inr l => simp

/-- A star step carries a character relation to the same character on the refined fan. -/
theorem starGeneratorEquiv_character (f : Fan) (j : Fin f.rays.size) (r : ℕ) (m : ℤ × ℤ) :
    f.starGeneratorEquiv j r (f.characterRelations r m, 0) =
      (f.starSubdivide j).characterRelations r m := by
  funext i
  change f.insertGeneratorCoefficients j r _ i = _
  cases i with
  | inl k =>
    rcases f.starSubdivide_eq_inserted_or_lift j k with rfl | ⟨l, rfl⟩
    · simp only [insertGeneratorCoefficients_inserted, add_zero,
        characterRelations, LinearMap.coe_mk, AddHom.coe_mk, Sum.elim_inl,
        starSubdivide_get_inserted, Prod.fst_add, Prod.snd_add]
      ring
    · simp only [insertGeneratorCoefficients_lift, characterRelations, LinearMap.coe_mk,
        AddHom.coe_mk, Sum.elim_inl, starSubdivide_get_lift]
  | inr k => rfl

/-- The two reduced coordinate systems are related by a computable integer equivalence. -/
def starCoordinatesEquiv (f : Fan) (j : Fin f.rays.size) (r : ℕ) :
    (f.Coordinates r × ℤ) ≃ₗ[ℤ] (f.starSubdivide j).Coordinates r := by
  let g := f.starSubdivide j
  let e := f.starGeneratorEquiv j r
  let reduceProduct : f.Generators r × ℤ →ₗ[ℤ] f.Coordinates r × ℤ :=
    (f.reduce r).prodMap LinearMap.id
  let expandProduct : f.Coordinates r × ℤ →ₗ[ℤ] f.Generators r × ℤ :=
    (f.expand r).prodMap LinearMap.id
  refine LinearEquiv.ofLinearMap
    ((g.reduce r).comp (e.toLinearMap.comp expandProduct))
    (reduceProduct.comp (e.symm.toLinearMap.comp (g.expand r))) ?_ ?_
  · apply LinearMap.ext
    intro y
    change g.reduce r (e (expandProduct (reduceProduct (e.symm (g.expand r y))))) = y
    let x := e.symm (g.expand r y)
    obtain ⟨m, hm⟩ := f.exists_character_of_expand_reduce_sub r x.1
    have hdiff : expandProduct (reduceProduct x) - x = (f.characterRelations r m, 0) :=
      Prod.ext hm (sub_self x.2)
    have hchar : e (f.characterRelations r m, 0) = g.characterRelations r m :=
      f.starGeneratorEquiv_character j r m
    have hmap := congrArg (fun a => g.reduce r (e a)) hdiff
    simp only [map_sub, hchar, reduce_character] at hmap
    change g.reduce r (e (expandProduct (reduceProduct x))) = y
    exact (sub_eq_zero.mp hmap).trans (by
      rw [show e x = g.expand r y from e.apply_symm_apply _]
      exact g.reduce_expand r y)
  · apply LinearMap.ext
    intro y
    change reduceProduct (e.symm (g.expand r (g.reduce r (e (expandProduct y))))) = y
    let x := e (expandProduct y)
    obtain ⟨m, hm⟩ := g.exists_character_of_expand_reduce_sub r x
    have hback : e.symm (g.characterRelations r m) = (f.characterRelations r m, 0) := by
      rw [← f.starGeneratorEquiv_character j r m]
      exact e.symm_apply_apply _
    have hmap := congrArg (fun a => reduceProduct (e.symm a)) hm
    simp only [map_sub, hback] at hmap
    have hzero : reduceProduct (f.characterRelations r m, 0) = 0 :=
      Prod.ext (f.reduce_character r m) rfl
    rw [hzero] at hmap
    exact (sub_eq_zero.mp hmap).trans (by
      simp only [x, e.symm_apply_apply]
      exact Prod.ext (f.reduce_expand r y.1) rfl)

/-- Reindexing the edge of a star subdivision transports its coordinate equivalence. -/
theorem starCoordinatesEquiv_cast_edge (f : Fan) {i j : Fin f.rays.size} (h : i = j)
    (r : ℕ) (x : f.Coordinates r × ℤ) :
    (congrArg f.starSubdivide h ▸ f.starCoordinatesEquiv i r x :
      (f.starSubdivide j).Coordinates r) = f.starCoordinatesEquiv j r x := by
  cases h
  rfl

/-- Reducing the old coefficients commutes with the new coordinate equivalence. -/
theorem starCoordinatesEquiv_reduce (f : Fan) (j : Fin f.rays.size) (r : ℕ)
    (x : f.Generators r × ℤ) :
    f.starCoordinatesEquiv j r (f.reduce r x.1, x.2) =
      (f.starSubdivide j).reduce r (f.starGeneratorEquiv j r x) := by
  let g := f.starSubdivide j
  let e := f.starGeneratorEquiv j r
  change g.reduce r (e (f.expand r (f.reduce r x.1), x.2)) = g.reduce r (e x)
  obtain ⟨m, hm⟩ := f.exists_character_of_expand_reduce_sub r x.1
  have hdiff : (f.expand r (f.reduce r x.1), x.2) - x = (f.characterRelations r m, 0) :=
    Prod.ext hm (sub_self x.2)
  have hchar : e (f.characterRelations r m, 0) = g.characterRelations r m :=
    f.starGeneratorEquiv_character j r m
  have hmap := congrArg (fun a => g.reduce r (e a)) hdiff
  simp only [map_sub, hchar, reduce_character, sub_eq_zero] at hmap
  exact hmap

/-- The integer pullback of auxiliary lattice coordinates uses exceptional coefficient zero. -/
def starPullback (f : Fan) (j : Fin f.rays.size) (r : ℕ) :
    f.Coordinates r →ₗ[ℤ] (f.starSubdivide j).Coordinates r :=
  (f.starCoordinatesEquiv j r).toLinearMap.comp (LinearMap.inl ℤ _ _)

/-- The pullback sets the exceptional coefficient to zero. -/
theorem starPullback_apply (f : Fan) (j : Fin f.rays.size) (r : ℕ) (x : f.Coordinates r) :
    f.starPullback j r x = f.starCoordinatesEquiv j r (x, 0) := by
  rfl

/-- Reindexing the edge of a star subdivision transports its lattice pullback. -/
theorem starPullback_cast_edge (f : Fan) {i j : Fin f.rays.size} (h : i = j)
    (r : ℕ) (x : f.Coordinates r) :
    (congrArg f.starSubdivide h ▸ f.starPullback i r x :
      (f.starSubdivide j).Coordinates r) = f.starPullback j r x := by
  simpa only [starPullback_apply] using f.starCoordinatesEquiv_cast_edge h r (x, 0)

/-- The pullback is injective even before equipping the coordinates with the intersection form. -/
theorem starPullback_injective (f : Fan) (j : Fin f.rays.size) (r : ℕ) :
    Function.Injective (f.starPullback j r) := by
  intro x y h
  exact congrArg Prod.fst ((f.starCoordinatesEquiv j r).injective h)

/-- Project back to the old auxiliary lattice in integer coordinates. -/
def starProjection (f : Fan) (j : Fin f.rays.size) (r : ℕ) :
    (f.starSubdivide j).Coordinates r →ₗ[ℤ] f.Coordinates r :=
  (LinearMap.fst ℤ _ _).comp (f.starCoordinatesEquiv j r).symm.toLinearMap

/-- Projection is a left inverse of the auxiliary pullback. -/
@[simp] theorem starProjection_starPullback (f : Fan) (j : Fin f.rays.size) (r : ℕ)
    (x : f.Coordinates r) : f.starProjection j r (f.starPullback j r x) = x := by
  change ((f.starCoordinatesEquiv j r).symm (f.starCoordinatesEquiv j r (x, 0))).1 = x
  rw [LinearEquiv.symm_apply_apply]

/-- The toric coefficients for the pullback followed by subtracting the given
multiple of the new corner class. -/
def starCoefficients (f : Fan) (j : Fin f.rays.size) (a : Fin f.rays.size → ℤ)
    (m : ℤ) (k : Fin (f.starSubdivide j).rays.size) : ℤ :=
  f.starGeneratorEquiv j 0 (Sum.elim a Fin.elim0, -m) (.inl k)

@[simp] theorem starCoefficients_lift (f : Fan) (j k : Fin f.rays.size)
    (a : Fin f.rays.size → ℤ) (m : ℤ) :
    starCoefficients f j a m (f.starSubdivideLift j k) = a k :=
  f.starGeneratorEquiv_lift j k 0 (Sum.elim a Fin.elim0, -m)

@[simp] theorem starCoefficients_inserted (f : Fan) (j : Fin f.rays.size)
    (a : Fin f.rays.size → ℤ) (m : ℤ) :
    starCoefficients f j a m (f.starSubdivideInserted j) = a j + a (finRotate _ j) - m :=
  f.starGeneratorEquiv_inserted j 0 (Sum.elim a Fin.elim0, -m)

end ClusterFactorization.Fan
