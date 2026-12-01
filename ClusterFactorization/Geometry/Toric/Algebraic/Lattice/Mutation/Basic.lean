/-
Copyright (c) 2026 The ClusterFactorization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ClusterFactorization contributors
-/

module

public import ClusterFactorization.Geometry.Toric.Algebraic.Lattice.Fiber
public import ClusterFactorization.Geometry.Toric.Algebraic.Fan.Marked.Mutation

import ClusterFactorization.Algebra.Module.Torsion.Free
import ClusterFactorization.LinearAlgebra.FreeModule.Int.Coordinates
import Mathlib.Tactic.Ring

/-! # Auxiliary lattice action of a mutation -/

public section

namespace ClusterFactorization.PresentationShape

private def characterValue (m u : ℤ × ℤ) : ℤ := m.1 * u.1 + m.2 * u.2

private theorem characterValue_neg (m u : ℤ × ℤ) : characterValue m (-u) = -characterValue m u := by
  simp [characterValue]
  ring

private theorem characterValue_shear (m v u : ℤ × ℤ) :
    characterValue m (shearRay v u) = characterValue m u + (rayDet u v)⁺ * characterValue m v := by
  simp only [characterValue, shearRay_def, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

private theorem sum_character_toricBoundary (f : Fan) (n : ℕ) (m : ℤ × ℤ) :
    ∑ i : Fin f.rays.size, characterValue m f.rays[i] • f.toricBoundary n i = 0 := by
  simp only [Fan.toricBoundary_eq_reduce, ← map_smul, ← map_sum]
  convert f.reduce_character n m using 2
  funext i
  cases i with
  | inl j =>
    simp [characterValue, Fan.characterRelations, Finset.sum_apply, Pi.single_apply, mul_ite]
  | inr j => simp [Fan.characterRelations, Finset.sum_apply]

/-- The correspondence of cyclic ray positions, from the mutated fan to the original fan. -/
@[expose] def MutationResult.rayIndex {p : PresentationShape} {k : Fin p.labels.size}
    (r : MutationResult p k) : Fin r.shape.fan.rays.size ≃ Fin p.fan.rays.size :=
  finCongr (by rw [r.rays_eq, Array.size_map])

theorem MutationResult.shear_at {p : PresentationShape} {k : Fin p.labels.size}
    (r : MutationResult p k) (i : Fin p.fan.rays.size) :
    r.shape.fan.rays[r.rayIndex.symm i] = shearRay (p.charge k) p.fan.rays[i] := by
  have h := p.fan.shear_ray_at r.shape.fan (p.charge k) r.rays_eq i
  dsimp only at h
  have hi : r.rayIndex.symm i = finCongr (by rw [r.rays_eq, Array.size_map]) i := Fin.ext rfl
  exact (congrArg (fun j : Fin r.shape.fan.rays.size => r.shape.fan.rays[j.val]'j.isLt) hi).trans h

/-- The inverse label lies over precisely the original ray opposite the mutation charge. -/
theorem MutationResult.inverseLabel_eq_ray_iff {p : PresentationShape} {k : Fin p.labels.size}
    (r : MutationResult p k) (j : Fin p.fan.rays.size) :
    r.shape.labels[finCongr r.labels_size.symm k] = r.rayIndex.symm j ↔ p.fan.rays[j] = -p.charge k := by
  let e := finCongr r.labels_size.symm
  let v := p.charge k
  have onRay : r.shape.labels[e k] = r.rayIndex.symm j ↔
      r.shape.charge (e k) = r.shape.fan.rays[r.rayIndex.symm j] :=
    r.shape.fan.ray_index_injective.eq_iff.symm
  rw [onRay, r.charges_eq, r.shear_at, mutateCharges_apply, ite_eq_left rfl]
  calc
    -v = shearRay v p.fan.rays[j] ↔ shearRay v (-v) = shearRay v p.fan.rays[j] := by
      rw [shearRay_opposite]
    _ ↔ -v = p.fan.rays[j] := (shearRay_injective v).eq_iff
    _ ↔ _ := eq_comm

/-- The inverse label certifies that the original fan contained the opposite axis ray. -/
theorem MutationResult.exists_opposite {p : PresentationShape} {k : Fin p.labels.size}
    (r : MutationResult p k) : ∃ i : Fin p.fan.rays.size, p.fan.rays[i] = -p.charge k := by
  let j := r.shape.labels[finCongr r.labels_size.symm k]
  exact ⟨r.rayIndex j, (r.inverseLabel_eq_ray_iff _).mp (r.rayIndex.symm_apply_apply j).symm⟩

/-- Pullback of an individual toric or exceptional generator under the mutation. -/
def MutationResult.generatorImage {p : PresentationShape} {k : Fin p.labels.size}
    (r : MutationResult p k) :
    Fin r.shape.fan.rays.size ⊕ Fin r.shape.labels.size → p.LatticeCoordinates :=
  let v := p.charge k
  let F := p.fan.fiber p.labels.size v
  let E := p.exceptional k
  fun i => match i with
  | .inl j =>
    let old := r.rayIndex j
    let D := p.fan.toricBoundary p.labels.size old
    if old = p.labels[k] then D - E
    else if p.fan.rays[old] = -v then D + F - E
    else D
  | .inr i =>
    let old := finCongr r.labels_size i
    if old = k then F - E else p.exceptional old

/-- The toric image at the position of an original ray. -/
theorem MutationResult.generatorImage_toric {p : PresentationShape} {k : Fin p.labels.size}
    (r : MutationResult p k) (i : Fin p.fan.rays.size) :
    let v := p.charge k
    let D := p.fan.toricBoundary p.labels.size i
    let E := p.exceptional k
    let F := p.fan.fiber p.labels.size v
    r.generatorImage (.inl (r.rayIndex.symm i)) =
      if i = p.labels[k] then D - E else if p.fan.rays[i] = -v then D + F - E else D := by
  simp only [MutationResult.generatorImage, Equiv.apply_symm_apply]

/-- The toric image differs from the original generator by corrections supported
on the two axis rays. -/
theorem MutationResult.generatorImage_toric_additive {p : PresentationShape} {k : Fin p.labels.size}
    (r : MutationResult p k) (b : Fin p.fan.rays.size) (hb : p.fan.rays[b] = -p.charge k)
    (i : Fin p.fan.rays.size) :
    let E := p.exceptional k
    let F := p.fan.fiber p.labels.size (p.charge k)
    r.generatorImage (.inl (r.rayIndex.symm i)) =
      p.fan.toricBoundary p.labels.size i - (if i = p.labels[k] then E else 0) +
        (if i = b then F - E else 0) := by
  let a := p.labels[k]
  let v := p.charge k
  have ha : p.fan.rays[a] = v := rfl
  have opposite : p.fan.rays[i] = -v ↔ i = b := hb ▸ p.fan.ray_index_injective.eq_iff
  have distinct : a ≠ b := by
    rintro rfl
    exact Module.ne_neg_self_of_ne_zero (p.charge_ne_zero k) (ha.symm.trans hb)
  dsimp only
  rw [r.generatorImage_toric i]
  by_cases hi : i = a
  · rw [ite_eq_left hi, ite_eq_left hi, ite_eq_right (hi.trans_ne distinct), add_zero]
  · rw [ite_eq_right hi, ite_eq_right hi, sub_zero]
    by_cases hj : i = b
    · rw [ite_eq_left (opposite.mpr hj), ite_eq_left hj]
      abel
    · rw [ite_eq_right (fun h => hj (opposite.mp h)), ite_eq_right hj, add_zero]

/-- The exceptional image at the position of an original label. -/
theorem MutationResult.generatorImage_exceptional {p : PresentationShape} {k : Fin p.labels.size}
    (r : MutationResult p k) (i : Fin p.labels.size) :
    r.generatorImage (.inr (finCongr r.labels_size.symm i)) =
      if i = k then p.fan.fiber p.labels.size (p.charge k) - p.exceptional k else p.exceptional i := by
  simp only [MutationResult.generatorImage, show finCongr r.labels_size = (finCongr r.labels_size.symm).symm from rfl,
    Equiv.symm_apply_apply]

/-- An auxiliary generator, including those eliminated in the standard basis. -/
def generator (p : PresentationShape) :
    Fin p.fan.rays.size ⊕ Fin p.labels.size → p.LatticeCoordinates
  | .inl j => p.fan.toricBoundary p.labels.size j
  | .inr i => p.exceptional i

@[simp] theorem generator_inl (p : PresentationShape) (i : Fin p.fan.rays.size) :
    p.generator (.inl i) = p.fan.toricBoundary p.labels.size i := by rw [generator]

@[simp] theorem generator_inr (p : PresentationShape) (i : Fin p.labels.size) :
    p.generator (.inr i) = p.exceptional i := by rw [generator]

/-- Each auxiliary generator is the reduction of its free unit vector. -/
theorem generator_eq_reduce (p : PresentationShape)
    (i : Fin p.fan.rays.size ⊕ Fin p.labels.size) :
    generator p i = p.fan.reduce p.labels.size (Pi.single i 1) := by
  cases i with
  | inl j => exact p.fan.toricBoundary_eq_reduce p.labels.size j
  | inr j => exact (p.fan.reduce_exceptional_unit p.labels.size j).symm

private theorem piRing_generator_eq_reduce (p : PresentationShape)
    (x : p.fan.Generators p.labels.size) :
    (LinearEquiv.piRing ℤ _ _ ℤ).symm p.generator x = p.fan.reduce p.labels.size x := by
  simp only [LinearEquiv.piRing_symm_apply, generator_eq_reduce, ← map_smul, ← map_sum]
  congr 1
  simpa only [← Pi.single_smul', smul_eq_mul, mul_one] using Finset.univ_sum_single x

private theorem MutationResult.piRing_generatorImage_character {p : PresentationShape}
    {k : Fin p.labels.size} (r : MutationResult p k) (m : ℤ × ℤ) :
    (LinearEquiv.piRing ℤ _ _ ℤ).symm r.generatorImage
      (r.shape.fan.characterRelations r.shape.labels.size m) = 0 := by
  let v := p.charge k
  let F := p.fan.fiber p.labels.size v
  let E := p.exceptional k
  let D := p.fan.toricBoundary p.labels.size
  let a := p.labels[k]
  let value (i : Fin p.fan.rays.size) := characterValue m (shearRay v p.fan.rays[i])
  obtain ⟨b, hb⟩ := r.exists_opposite
  have hpos : shearRay v v = v := by
    have hd : rayDet v v = 0 := by simp [rayDet, Matrix.det_fin_two_of]
    simp only [shearRay_def, hd, posPart_zero, zero_smul, add_zero]
  have haVal : value a = characterValue m v := congrArg (characterValue m) hpos
  have hbVal : value b = -characterValue m v := by
    dsimp only [value]
    rw [hb, shearRay_opposite, characterValue_neg]
  have hsum : (∑ i : Fin p.fan.rays.size, value i • D i) = characterValue m v • F := by
    simp only [value, characterValue_shear, add_smul, Finset.sum_add_distrib]
    have hz : (∑ i : Fin p.fan.rays.size, characterValue m p.fan.rays[i] • D i) = 0 :=
      sum_character_toricBoundary p.fan p.labels.size m
    have hF : F = ∑ i : Fin p.fan.rays.size, (rayDet p.fan.rays[i] v)⁺ • D i := p.fan.fiber_eq_sum _ v
    rw [hz, zero_add, hF, Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [smul_smul, mul_comm]
  rw [LinearEquiv.piRing_symm_apply, Fintype.sum_sum_type]
  simp only [Fan.characterRelations, LinearMap.coe_mk, AddHom.coe_mk,
    Sum.elim_inr, zero_smul, Finset.sum_const_zero, add_zero]
  change (∑ i : Fin r.shape.fan.rays.size,
    characterValue m r.shape.fan.rays[i] • r.generatorImage (.inl i)) = 0
  rw [← r.rayIndex.symm.sum_comp (fun i : Fin r.shape.fan.rays.size =>
    characterValue m r.shape.fan.rays[i] • r.generatorImage (.inl i))]
  simp only [r.shear_at, r.generatorImage_toric_additive b hb]
  change (∑ i : Fin p.fan.rays.size,
    value i • (D i - (if i = a then E else 0) + (if i = b then F - E else 0))) = 0
  simp only [smul_add, smul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    smul_ite, smul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true, hsum, haVal, hbVal,
    neg_smul, smul_sub]
  abel

/-- The linear map read from the columns corresponding to the retained generators. -/
def MutationResult.pullbackCandidate {p : PresentationShape} {k : Fin p.labels.size}
    (r : MutationResult p k) : r.shape.LatticeCoordinates →ₗ[ℤ] p.LatticeCoordinates :=
  ((LinearEquiv.piRing ℤ _ _ ℤ).symm r.generatorImage).comp (r.shape.fan.expand r.shape.labels.size)

/-- Each prescribed generator image, including the two eliminated toric classes,
is the image under the computable pullback. -/
theorem MutationResult.pullbackCandidate_onGenerators {p : PresentationShape} {k : Fin p.labels.size}
    (r : MutationResult p k) (i : Fin r.shape.fan.rays.size ⊕ Fin r.shape.labels.size) :
    r.pullbackCandidate (r.shape.generator i) = r.generatorImage i := by
  let q := r.shape
  let x : q.fan.Generators q.labels.size := Pi.single i 1
  let L := (LinearEquiv.piRing ℤ _ _ ℤ).symm r.generatorImage
  rw [generator_eq_reduce]
  change L (q.fan.expand q.labels.size (q.fan.reduce q.labels.size x)) = _
  rw [q.fan.map_expand_reduce q.labels.size L r.piRing_generatorImage_character]
  change (LinearEquiv.piRing ℤ _ _ ℤ).symm r.generatorImage (Pi.single i 1) = _
  rw [← LinearEquiv.piRing_apply (S := ℤ), LinearEquiv.apply_symm_apply]

private theorem MutationResult.map_fiber {p : PresentationShape} {k : Fin p.labels.size}
    (r : MutationResult p k) (L : r.shape.LatticeCoordinates →ₗ[ℤ] p.LatticeCoordinates)
    (hL : ∀ i, L (generator r.shape i) = r.generatorImage i) :
    L (r.shape.fan.fiber r.shape.labels.size (p.charge k)) = p.fan.fiber p.labels.size (p.charge k) := by
  let v := p.charge k
  let e := r.rayIndex
  change L (r.shape.fan.fiber r.shape.labels.size v) = p.fan.fiber p.labels.size v
  rw [Fan.fiber_eq_sum, Fan.fiber_eq_sum, map_sum]
  apply Fintype.sum_equiv e
  intro i
  have hray : r.shape.fan.rays[i] = shearRay v p.fan.rays[e i] :=
    p.fan.shear_ray_at r.shape.fan v r.rays_eq (e i)
  have hcoef : rayDet r.shape.fan.rays[i] v = rayDet p.fan.rays[e i] v := by
    rw [hray, det_through_shear]
  rw [map_smul, hcoef]
  change (rayDet p.fan.rays[e i] v)⁺ • L (generator r.shape (.inl i)) = _
  rw [hL]
  change _ • (if e i = p.labels[k] then _ else if p.fan.rays[e i] = -v then _ else _) =
    (rayDet p.fan.rays[e i] v)⁺ • p.fan.toricBoundary p.labels.size (e i)
  have haxis : rayDet v v = 0 := by simp [rayDet, Matrix.det_fin_two_of]
  have hopposite : rayDet (-v) v = 0 := by simp [rayDet, Matrix.det_fin_two_of, mul_comm]
  by_cases h : e i = p.labels[k]
  · have he : p.fan.rays[e i] = v :=
      congrArg (fun j : Fin p.fan.rays.size => p.fan.rays[j.val]'j.isLt) h
    simp only [he, haxis, posPart_zero, zero_smul]
  · by_cases ho : p.fan.rays[e i] = -v
    · simp only [ho, hopposite, posPart_zero, zero_smul]
    · simp only [h, ho, ite_false]
      rfl

private def MutationResult.generatorPreimage {p : PresentationShape} {k : Fin p.labels.size}
    (r : MutationResult p k) : Fin p.fan.rays.size ⊕ Fin p.labels.size → r.shape.LatticeCoordinates :=
  let q := r.shape
  let e := finCongr r.labels_size.symm
  let F := q.fan.fiber q.labels.size (p.charge k)
  let E := q.exceptional (e k)
  fun i => match i with
  | .inl j =>
    let D := q.fan.toricBoundary q.labels.size (r.rayIndex.symm j)
    if j = p.labels[k] then D + (F - E)
    else if p.fan.rays[j] = -p.charge k then D - E
    else D
  | .inr j => if j = k then F - E else q.exceptional (e j)

private theorem MutationResult.pullbackCandidate_generatorPreimage {p : PresentationShape}
    {k : Fin p.labels.size} (r : MutationResult p k) (i : Fin p.fan.rays.size ⊕ Fin p.labels.size) :
    r.pullbackCandidate (r.generatorPreimage i) = p.generator i := by
  let L := r.pullbackCandidate
  let q := r.shape
  let e := finCongr r.labels_size.symm
  let v := p.charge k
  let F := q.fan.fiber q.labels.size v
  let E := q.exceptional (e k)
  have hF : L F = p.fan.fiber p.labels.size v := r.map_fiber L r.pullbackCandidate_onGenerators
  have hE (j : Fin p.labels.size) : L (q.exceptional (e j)) =
      if j = k then p.fan.fiber p.labels.size v - p.exceptional k else p.exceptional j := by
    change L (q.generator (.inr (e j))) = _
    exact (r.pullbackCandidate_onGenerators (.inr (e j))).trans (r.generatorImage_exceptional j)
  have hD (j : Fin p.fan.rays.size) : L (q.fan.toricBoundary q.labels.size (r.rayIndex.symm j)) =
      if j = p.labels[k] then p.fan.toricBoundary p.labels.size j - p.exceptional k
      else if p.fan.rays[j] = -v then p.fan.toricBoundary p.labels.size j + p.fan.fiber p.labels.size v - p.exceptional k
      else p.fan.toricBoundary p.labels.size j := by
    change L (q.generator (.inl (r.rayIndex.symm j))) = _
    exact (r.pullbackCandidate_onGenerators (.inl (r.rayIndex.symm j))).trans (r.generatorImage_toric j)
  cases i with
  | inl j =>
    let D := q.fan.toricBoundary q.labels.size (r.rayIndex.symm j)
    change L (if j = p.labels[k] then D + (F - E) else if p.fan.rays[j] = -v then D - E else D) = _
    have hD' := hD j
    have hE' : L E = p.fan.fiber p.labels.size v - p.exceptional k := by simpa only [ite_true] using hE k
    by_cases hj : j = p.labels[k]
    · rw [ite_eq_left hj, map_add, map_sub, hD', ite_eq_left hj, hF, hE']
      change _ = p.fan.toricBoundary p.labels.size j
      abel
    · rw [ite_eq_right hj]
      by_cases hn : p.fan.rays[j] = -v
      · rw [ite_eq_left hn, map_sub, hD, ite_eq_right hj, ite_eq_left hn, hE']
        change _ = p.fan.toricBoundary p.labels.size j
        abel
      · rw [ite_eq_right hn, hD, ite_eq_right hj, ite_eq_right hn]
        rfl
  | inr j =>
    change L (if j = k then F - E else q.exceptional (e j)) = p.exceptional j
    by_cases hj : j = k
    · subst j
      rw [ite_eq_left rfl, map_sub, hF, hE k, ite_eq_left rfl]
      abel
    · rw [ite_eq_right hj, hE, ite_eq_right hj]

private def MutationResult.inverseCandidate {p : PresentationShape} {k : Fin p.labels.size}
    (r : MutationResult p k) : p.LatticeCoordinates →ₗ[ℤ] r.shape.LatticeCoordinates :=
  ((LinearEquiv.piRing ℤ _ _ ℤ).symm r.generatorPreimage).comp (p.fan.expand p.labels.size)

private theorem MutationResult.pullback_rightInverse {p : PresentationShape} {k : Fin p.labels.size}
    (r : MutationResult p k) : Function.RightInverse r.inverseCandidate r.pullbackCandidate := by
  intro x
  let a := p.fan.expand p.labels.size x
  change r.pullbackCandidate ((LinearEquiv.piRing ℤ _ _ ℤ).symm r.generatorPreimage a) = x
  rw [LinearEquiv.piRing_symm_apply, map_sum]
  simp only [map_smul, r.pullbackCandidate_generatorPreimage]
  rw [← LinearEquiv.piRing_symm_apply ℤ, piRing_generator_eq_reduce]
  exact p.fan.reduce_expand p.labels.size x

private theorem MutationResult.pullback_injective {p : PresentationShape} {k : Fin p.labels.size}
    (r : MutationResult p k) : Function.Injective r.pullbackCandidate := by
  let n := p.fan.rays.size - 2 + p.labels.size
  have hn : r.shape.fan.rays.size - 2 + r.shape.labels.size = n := by
    have hrays : r.shape.fan.rays.size = p.fan.rays.size := (congrArg Array.size r.rays_eq).trans Array.size_map
    simp [n, hrays, r.labels_size]
  let e := LinearEquiv.piCongrLeft' ℤ (fun _ => ℤ) (p.fan.coordinateIndex p.labels.size)
  let e' := LinearEquiv.piCongrLeft' ℤ (fun _ => ℤ)
    ((r.shape.fan.coordinateIndex r.shape.labels.size).trans (finCongr hn))
  let L := e.toLinearMap.comp (r.pullbackCandidate.comp e'.symm.toLinearMap)
  have hs : Function.Surjective L :=
    e.surjective.comp (r.pullback_rightInverse.surjective.comp e'.symm.surjective)
  have hi := Module.End.injective_of_surjective_fin hs
  intro x y h
  apply e'.injective
  apply hi
  change e (r.pullbackCandidate (e'.symm (e' x))) = e (r.pullbackCandidate (e'.symm (e' y)))
  simp only [LinearEquiv.symm_apply_apply, h]

/-- The auxiliary mutation is an integral linear equivalence with an explicit inverse. -/
def MutationResult.auxiliaryEquivalence {p : PresentationShape} {k : Fin p.labels.size}
    (r : MutationResult p k) : r.shape.LatticeCoordinates ≃ₗ[ℤ] p.LatticeCoordinates :=
  let e : r.shape.LatticeCoordinates ≃ₗ[ℤ] p.LatticeCoordinates :=
    { toLinearMap := r.pullbackCandidate
      invFun := r.inverseCandidate
      left_inv := fun x => r.pullback_injective (r.pullback_rightInverse (r.pullbackCandidate x))
      right_inv := r.pullback_rightInverse }
  e.cacheReindexed (r.shape.fan.coordinateIndex r.shape.labels.size) (p.fan.coordinateIndex p.labels.size)

/-- Images of all auxiliary lattice generators under the integral equivalence. -/
theorem MutationResult.auxiliaryEquivalence_onGenerators {p : PresentationShape} {k : Fin p.labels.size}
    (r : MutationResult p k) (i : Fin r.shape.fan.rays.size ⊕ Fin r.shape.labels.size) :
    r.auxiliaryEquivalence (r.shape.generator i) = r.generatorImage i := by
  simp only [auxiliaryEquivalence, LinearEquiv.cacheReindexed_eq]
  exact r.pullbackCandidate_onGenerators i

/-- A checked auxiliary pullback, including the formulas on the eliminated generators. -/
structure MutationPullback {p : PresentationShape} {k : Fin p.labels.size} (r : MutationResult p k) where
  /-- The integral pullback from the mutated auxiliary lattice to the original one. -/
  equivalence : r.shape.LatticeCoordinates ≃ₗ[ℤ] p.LatticeCoordinates
  onGenerators : ∀ j, equivalence (generator r.shape j) = r.generatorImage j
  pairing : ∀ x y, (p.fan.gram p.labels.size).toBilin' (equivalence x) (equivalence y) =
    (r.shape.fan.gram r.shape.labels.size).toBilin' x y

/-- The inverse label pulls back to the fiber minus the chosen exceptional class. -/
theorem MutationPullback.inverseExceptional_eq {p : PresentationShape} {k : Fin p.labels.size}
    {r : MutationResult p k} (I : MutationPullback r) :
    I.equivalence (r.shape.exceptional (finCongr r.labels_size.symm k)) =
      p.fan.fiber p.labels.size (p.charge k) - p.exceptional k := by
  simpa [generator, MutationResult.generatorImage] using
    I.onGenerators (.inr (finCongr r.labels_size.symm k))

/-- Every other label keeps its exceptional class. -/
theorem MutationPullback.otherExceptional_eq {p : PresentationShape} {k : Fin p.labels.size}
    {r : MutationResult p k} (I : MutationPullback r) (i : Fin p.labels.size) (hi : i ≠ k) :
    I.equivalence (r.shape.exceptional (finCongr r.labels_size.symm i)) = p.exceptional i := by
  simpa [generator, MutationResult.generatorImage, hi] using
    I.onGenerators (.inr (finCongr r.labels_size.symm i))

/-- The toric class at the selected ray loses the chosen exceptional class. -/
theorem MutationPullback.selected_toric_eq {p : PresentationShape} {k : Fin p.labels.size}
    {r : MutationResult p k} (I : MutationPullback r) :
    let i : Fin r.shape.fan.rays.size := finCongr (by rw [r.rays_eq, Array.size_map]) p.labels[k]
    I.equivalence (r.shape.fan.toricBoundary r.shape.labels.size i) =
      p.fan.toricBoundary p.labels.size p.labels[k] - p.exceptional k := by
  dsimp only
  have hi : r.rayIndex.symm p.labels[k] = finCongr (by rw [r.rays_eq, Array.size_map]) p.labels[k] :=
    Fin.ext rfl
  rw [← hi]
  simpa only [generator, MutationResult.generatorImage, Equiv.apply_symm_apply, ite_true] using
    I.onGenerators (.inl (r.rayIndex.symm p.labels[k]))

/-- Off the shear axis, the mutation pullback sends the toric generator to its original position. -/
theorem MutationPullback.offAxis_toric_eq {p : PresentationShape} {k : Fin p.labels.size}
    {r : MutationResult p k} (I : MutationPullback r) (i : Fin p.fan.rays.size)
    (hi : rayDet p.fan.rays[i] (p.charge k) ≠ 0) :
    let index : Fin p.fan.rays.size ≃ Fin r.shape.fan.rays.size :=
      finCongr (by rw [r.rays_eq, Array.size_map])
    I.equivalence (r.shape.fan.toricBoundary r.shape.labels.size (index i)) =
      p.fan.toricBoundary p.labels.size i := by
  let index : Fin p.fan.rays.size ≃ Fin r.shape.fan.rays.size :=
    finCongr (by rw [r.rays_eq, Array.size_map])
  have hback : r.rayIndex (index i) = i := Fin.ext rfl
  have hselected : i ≠ p.labels[k] := by
    intro he
    have hr : p.fan.rays[i] = p.charge k :=
      congrArg (fun j : Fin p.fan.rays.size => p.fan.rays[j.val]'j.isLt) he
    apply hi
    rw [hr]
    simp [rayDet, Matrix.det_fin_two_of]
  have hnegative : p.fan.rays[i] ≠ -p.charge k := by
    intro he
    apply hi
    rw [he]
    simp [rayDet, Matrix.det_fin_two_of, mul_comm]
  change I.equivalence (generator r.shape (.inl (index i))) = _
  rw [I.onGenerators]
  simp only [MutationResult.generatorImage, hback, hselected, hnegative, ite_false]

/-- The mutation pullback preserves the fiber class of the shear axis. -/
theorem MutationPullback.fiber_eq {p : PresentationShape} {k : Fin p.labels.size}
    {r : MutationResult p k} (I : MutationPullback r) :
    I.equivalence (r.shape.fan.fiber r.shape.labels.size (p.charge k)) =
      p.fan.fiber p.labels.size (p.charge k) :=
  r.map_fiber I.equivalence.toLinearMap I.onGenerators

private theorem MutationPullback.exceptional_ray_sum_sub {p : PresentationShape} {k : Fin p.labels.size}
    {r : MutationResult p k} (I : MutationPullback r) (j : Fin p.fan.rays.size) :
    let e := finCongr r.labels_size.symm
    let j' := r.rayIndex.symm j
    let old (i : Fin p.labels.size) := if p.labels[i] = j then p.exceptional i else 0
    let moved (i : Fin p.labels.size) :=
      if r.shape.labels[e i] = j' then I.equivalence (r.shape.exceptional (e i)) else 0
    (∑ i, moved i) - ∑ i, old i = moved k - old k := by
  intro e j' old moved
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_eq_single k
  · intro i _ hi
    have sameRay : r.shape.labels[e i] = j' ↔ p.labels[i] = j := by
      rw [r.otherLabel_eq i hi]
      exact r.rayIndex.symm.apply_eq_iff_eq
    have sameClass : I.equivalence (r.shape.exceptional (e i)) = p.exceptional i := I.otherExceptional_eq i hi
    simp only [moved, old, sameRay, sameClass, sub_self]
  · simp

/-- The boundary cycle retains all of its strict classes under an auxiliary mutation. -/
theorem MutationPullback.boundaryClass_eq {p : PresentationShape} {k : Fin p.labels.size}
    {r : MutationResult p k} (I : MutationPullback r) (j : Fin p.fan.rays.size) :
    let j' := r.rayIndex.symm j
    I.equivalence (r.shape.boundaryClass j') = p.boundaryClass j := by
  let j' := r.rayIndex.symm j
  let e := finCongr r.labels_size.symm
  let v := p.charge k
  let E := p.exceptional k
  let F := p.fan.fiber p.labels.size v
  let D := p.fan.toricBoundary p.labels.size j
  let oldTerm (i : Fin p.labels.size) := if p.labels[i] = j then p.exceptional i else 0
  let newTerm (i : Fin p.labels.size) :=
    if r.shape.labels[e i] = j' then I.equivalence (r.shape.exceptional (e i)) else 0
  -- All unchanged label contributions cancel after transporting the label index.
  have correction : (∑ i, newTerm i) = (newTerm k - oldTerm k) + ∑ i, oldTerm i :=
    sub_eq_iff_eq_add.mp (I.exceptional_ray_sum_sub j)
  have hchosen : r.shape.labels[e k] = j' ↔ p.fan.rays[j] = -v := r.inverseLabel_eq_ray_iff j
  have htoric : I.equivalence (r.shape.fan.toricBoundary r.shape.labels.size j') =
      if j = p.labels[k] then D - E else if p.fan.rays[j] = -v then D + F - E else D := by
    simpa only [generator] using (I.onGenerators (.inl j')).trans (r.generatorImage_toric j)
  have hsum : (∑ i : Fin r.shape.labels.size,
      if r.shape.labels[i] = j' then I.equivalence (r.shape.exceptional i) else 0) = ∑ i, newTerm i := by
    rw [← e.sum_comp (fun i : Fin r.shape.labels.size =>
      if r.shape.labels[i] = j' then I.equivalence (r.shape.exceptional i) else 0)]
  dsimp only
  simp only [boundaryClass, Finset.sum_filter, map_sub, map_sum, apply_ite, map_zero]
  rw [htoric, hsum, correction]
  have haxis : p.fan.rays[j] = -v → j ≠ p.labels[k] := by
    intro opposite same
    subst j
    exact Module.ne_neg_self_of_ne_zero (p.charge_ne_zero k) opposite
  have hnew : newTerm k = if p.fan.rays[j] = -v then F - E else 0 := by
    have he : I.equivalence (r.shape.exceptional (e k)) = F - E := I.inverseExceptional_eq
    simp only [newTerm, hchosen, he]
  have hold : oldTerm k = if j = p.labels[k] then E else 0 := by
    simp only [oldTerm, E, eq_comm (a := p.labels[k]) (b := j)]
  -- The sole changed term cancels the correction on the corresponding axis ray.
  rw [hnew, hold]
  by_cases hj : j = p.labels[k]
  · have hn : p.fan.rays[j] ≠ -v := fun h => haxis h hj
    rw [ite_eq_left hj, ite_eq_left hj, ite_eq_right hn]
    abel
  · by_cases hn : p.fan.rays[j] = -v <;>
      simp only [hj, hn, ite_true, ite_false] <;> abel

end ClusterFactorization.PresentationShape
