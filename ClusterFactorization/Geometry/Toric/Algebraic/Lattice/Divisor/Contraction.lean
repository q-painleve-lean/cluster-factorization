/-
Copyright (c) 2026 The ClusterFactorization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ClusterFactorization contributors
-/

module

public import ClusterFactorization.Geometry.Toric.Algebraic.Lattice.Boundary.Coordinates.Basic
public import ClusterFactorization.Geometry.Toric.Algebraic.Lattice.Divisor.Basic

/-! # Principal divisor quotients after contracting the inserted boundary -/

public section

noncomputable section

namespace ClusterFactorization.PresentationShape

open TauCeti

variable (p : PresentationShape)

/-- A strict boundary ray is retained if its marked vertex belongs to the minimal cycle. -/
abbrev RetainedRay := {j : Fin p.fan.rays.size // p.cycle.vertices[(p.rayOfVertex.symm j).val].id < p.n}

/-- The retained boundary rays are exactly those of weight one. -/
theorem retainedRay_iff_weight_one (j : Fin p.fan.rays.size) :
    p.cycle.vertices[(p.rayOfVertex.symm j).val].id < p.n ↔
      p.cycle.vertices[(p.rayOfVertex.symm j).val].weight = 1 := by
  have weights := p.cycle.weights (p.cycle.vertices[(p.rayOfVertex.symm j).val])
    (List.getElem_mem (p.rayOfVertex.symm j).isLt)
  split at weights <;> omega

/-- The ray inserted by a star subdivision is omitted from the minimal divisor group. -/
theorem starSubdivide_insertedRay_not_retained (edge : Fin p.cycle.vertices.length) :
    let q := p.starSubdivide edge
    let j := p.fan.starSubdivideInserted (p.rayOfVertex edge)
    ¬ q.cycle.vertices[(q.rayOfVertex.symm j).val].id < q.n := by
  let q := p.starSubdivide edge
  let j := p.fan.starSubdivideInserted (p.rayOfVertex edge)
  let vertex := p.cycle.subdivideInserted p.history.minimal_le edge
  have ray : q.rayOfVertex vertex = j := p.starSubdivide_rayOfInsertedVertex edge
  have position : q.rayOfVertex.symm j = vertex := (q.rayOfVertex.symm_apply_eq).mpr ray.symm
  have identifier : q.cycle.vertices[(q.rayOfVertex.symm j).val].id = p.cycle.vertices.length :=
    (congrArg (fun i : Fin q.cycle.vertices.length => q.cycle.vertices[i.val].id) position).trans
      (p.cycle.subdivide_inserted_id p.history.minimal_le edge)
  exact fun less => (Nat.not_lt_of_ge p.history.minimal_le) (identifier ▸ less)

variable {K : Type*} [Field K]

local notation "Laurent" => LaurentRing K (Option Unit)
local notation "FunctionField" => FractionRing Laurent
local notation "PrimeOrders" => {a : Associates Laurent // Prime a} →₀ ℤ
local notation "FullDivisors" => p.fan.Generators p.labels.size × PrimeOrders

/-- Divisor coefficients on the retained boundary, the interior labels, and the Laurent primes.
The retained boundary coordinates use total transforms along the retained rays. -/
abbrev MinimalDivisors :=
  ((p.RetainedRay ⊕ Fin p.labels.size) → ℤ) × PrimeOrders

private def retainFinite :
    p.fan.Generators p.labels.size →ₗ[ℤ] ((p.RetainedRay ⊕ Fin p.labels.size) → ℤ) where
  toFun x := Sum.elim (fun j => x (.inl j.val)) fun i =>
    x (.inr i) + if p.cycle.vertices[(p.rayOfVertex.symm p.labels[i.val]).val].id < p.n then 0 else x (.inl p.labels[i.val])
  map_add' x y := by
    funext j
    cases j with
    | inl j => rfl
    | inr i =>
      dsimp only [Sum.elim_inr, Pi.add_apply]
      split <;> omega
  map_smul' a x := by
    funext j
    cases j with
    | inl j => rfl
    | inr i =>
      dsimp only [Sum.elim_inr, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
      split <;> simp [mul_add]

private def extendFinite :
    ((p.RetainedRay ⊕ Fin p.labels.size) → ℤ) →ₗ[ℤ] p.fan.Generators p.labels.size where
  toFun x := Sum.elim (fun j =>
    if hj : p.cycle.vertices[(p.rayOfVertex.symm j).val].id < p.n then x (.inl ⟨j, hj⟩) else 0)
    (fun i => x (.inr i))
  map_add' x y := by
    funext j
    cases j with
    | inl j => by_cases h : p.cycle.vertices[(p.rayOfVertex.symm j).val].id < p.n <;> simp [h]
    | inr j => rfl
  map_smul' a x := by
    funext j
    cases j with
    | inl j => by_cases h : p.cycle.vertices[(p.rayOfVertex.symm j).val].id < p.n <;> simp [h]
    | inr j => rfl

/-- Forget the coefficients of inserted strict boundary divisors. -/
def retainDivisors : FullDivisors →ₗ[ℤ] p.MinimalDivisors (K := K) :=
  p.retainFinite.prodMap LinearMap.id

private def extendDivisors : p.MinimalDivisors (K := K) →ₗ[ℤ] FullDivisors :=
  p.extendFinite.prodMap LinearMap.id

private theorem retain_extend (x : p.MinimalDivisors (K := K)) :
    p.retainDivisors (p.extendDivisors x) = x := by
  apply Prod.ext
  · funext j
    cases j with
    | inl j => simp [retainDivisors, extendDivisors, retainFinite, extendFinite, j.property]
    | inr i =>
      by_cases hi : p.cycle.vertices[(p.rayOfVertex.symm p.labels[i.val]).val].id < p.n <;>
        simp [retainDivisors, extendDivisors, retainFinite, extendFinite, hi]
  · rfl

private theorem retain_boundaryCoefficients (j : Fin p.fan.rays.size)
    (hj : p.n ≤ p.cycle.vertices[(p.rayOfVertex.symm j).val].id) :
    p.retainFinite (p.boundaryCoefficients j) = 0 := by
  funext index
  cases index with
  | inl k =>
    have diff : j ≠ k.val := by
      intro eq
      exact (Nat.not_lt_of_ge hj) (eq ▸ k.property)
    simp [retainFinite, Pi.single_apply, diff.symm]
  | inr i =>
    dsimp only [retainFinite, LinearMap.coe_mk, AddHom.coe_mk, Sum.elim_inr]
    by_cases eq : p.labels[i.val] = j
    · simp [eq, Nat.not_lt_of_ge hj]
    · simp [eq]

private theorem finite_expansion_of_retain_eq_zero
    (x : p.fan.Generators p.labels.size) (hx : p.retainFinite x = 0) :
    x = ∑ j : Fin p.fan.rays.size, x (.inl j) • p.boundaryCoefficients j := by
  funext index
  cases index with
  | inl j =>
    simp [Finset.sum_apply, Pi.single_apply, mul_ite]
  | inr i =>
    have coord := congrFun hx (.inr i)
    change x (.inr i) +
      (if p.cycle.vertices[(p.rayOfVertex.symm p.labels[i.val]).val].id < p.n then 0 else x (.inl p.labels[i.val])) = 0 at coord
    have value : x (.inr i) = -x (.inl p.labels[i.val]) := by
      by_cases hi : p.cycle.vertices[(p.rayOfVertex.symm p.labels[i.val]).val].id < p.n
      · have retained := congrFun hx (.inl ⟨p.labels[i.val], hi⟩)
        change x (.inl p.labels[i.val]) = 0 at retained
        simp [hi] at coord
        simp [retained, coord]
      · simp [hi] at coord
        omega
    simpa [Finset.sum_apply, Pi.smul_apply, mul_ite, Finset.sum_ite_eq'] using value

variable (centers : Fin p.labels.size → Kˣ)

private def fullDivisorClass : FullDivisors →ₗ[ℤ] p.LatticeCoordinates :=
  (p.principalDivisorQuotientEquiv centers).toLinearMap.comp (p.principalDivisor centers).range.mkQ

private theorem fullDivisorClass_finite (x : p.fan.Generators p.labels.size) :
    p.fullDivisorClass centers (x, 0) = p.fan.reduce p.labels.size x :=
  p.principalDivisorQuotientEquiv_mk_finite centers x

private theorem ker_fullDivisorClass :
    (p.fullDivisorClass centers).ker = (p.principalDivisor centers).range := by
  rw [fullDivisorClass, LinearMap.ker_comp, LinearEquiv.ker, Submodule.comap_bot, Submodule.ker_mkQ]

private theorem map_ker_retainDivisors :
    (p.retainDivisors (K := K)).ker.map (p.fullDivisorClass centers) = p.insertedBoundarySpan := by
  apply le_antisymm
  · rintro _ ⟨⟨x, s⟩, hz, rfl⟩
    have h := LinearMap.mem_ker.mp hz
    have hx : p.retainFinite x = 0 := congrArg Prod.fst h
    have hs : s = 0 := congrArg Prod.snd h
    subst s
    rw [fullDivisorClass_finite, p.finite_expansion_of_retain_eq_zero x hx, map_sum]
    apply Submodule.sum_mem
    intro j _
    by_cases hj : p.cycle.vertices[(p.rayOfVertex.symm j).val].id < p.n
    · have zero := congrFun hx (.inl ⟨j, hj⟩)
      change x (.inl j) = 0 at zero
      simp [zero]
    · rw [map_smul, ← p.boundaryClass_eq_reduce]
      apply Submodule.smul_mem _ _ (Submodule.subset_span ?_)
      let k := p.rayOfVertex.symm j
      have hk : p.n ≤ p.cycle.vertices[k.val].id := Nat.le_of_not_gt hj
      exact List.mem_map.mpr ⟨(p.cycle.vertices[k.val].id, p.boundaryClass j),
        List.mem_filter.mpr ⟨by
          unfold markedBoundaryClasses
          exact List.mem_map.mpr ⟨k, List.mem_finRange k, by simp [k]⟩, by simpa using hk⟩, rfl⟩
  · apply Submodule.span_le.mpr
    intro z hz
    obtain ⟨entry, hentry, rfl⟩ := List.mem_map.mp hz
    obtain ⟨hm, hj⟩ := List.mem_filter.mp hentry
    obtain ⟨k, _, rfl⟩ := List.mem_map.mp hm
    refine ⟨(p.boundaryCoefficients (p.rayOfVertex k), 0), LinearMap.mem_ker.mpr ?_, ?_⟩
    · change (p.retainFinite (p.boundaryCoefficients (p.rayOfVertex k)), (0 : PrimeOrders)) = 0
      rw [p.retain_boundaryCoefficients _ (by simpa using hj)]
      rfl
    · rw [fullDivisorClass_finite, ← p.boundaryClass_eq_reduce]

/-- The principal divisor with the inserted strict boundary terms omitted. -/
def minimalPrincipalDivisor : Additive FunctionFieldˣ →ₗ[ℤ] p.MinimalDivisors (K := K) :=
  p.retainDivisors.comp (p.principalDivisor centers)

variable (data : CoordinateData)

local notation "AuxiliaryDivisors" => data.shape.fan.Generators data.shape.labels.size × PrimeOrders

private def projectedDivisorClass (centers : Fin data.shape.labels.size → Kˣ) :
    AuxiliaryDivisors →ₗ[ℤ] (Fin 10 → ℤ) :=
  data.contracted.projection.comp (data.shape.fullDivisorClass centers)

private theorem ker_projectedDivisorClass (centers : Fin data.shape.labels.size → Kˣ) :
    (projectedDivisorClass data centers).ker =
      data.shape.retainDivisors.ker ⊔ (data.shape.principalDivisor centers).range := by
  rw [projectedDivisorClass, LinearMap.ker_comp, data.contracted.ker_projection, data.exceptionalSpan_eq,
    ← data.shape.map_ker_retainDivisors centers, Submodule.comap_map_eq, data.shape.ker_fullDivisorClass centers]

private def minimalDivisorClassMap (centers : Fin data.shape.labels.size → Kˣ) :
    data.shape.MinimalDivisors (K := K) →ₗ[ℤ] (Fin 10 → ℤ) :=
  (projectedDivisorClass data centers).comp data.shape.extendDivisors

private theorem minimalDivisorClassMap_comp (centers : Fin data.shape.labels.size → Kˣ) :
    (minimalDivisorClassMap data centers).comp data.shape.retainDivisors =
      projectedDivisorClass data centers := by
  apply LinearMap.ext
  intro x
  change projectedDivisorClass data centers (data.shape.extendDivisors (data.shape.retainDivisors x)) =
    projectedDivisorClass data centers x
  apply sub_eq_zero.mp
  rw [← map_sub]
  apply LinearMap.mem_ker.mp
  rw [ker_projectedDivisorClass]
  apply Submodule.mem_sup_left
  apply LinearMap.mem_ker.mpr
  rw [map_sub, data.shape.retain_extend, sub_self]

private theorem ker_minimalDivisorClassMap (centers : Fin data.shape.labels.size → Kˣ) :
    (minimalDivisorClassMap data centers).ker = (data.shape.minimalPrincipalDivisor centers).range := by
  have surj : Function.Surjective (data.shape.retainDivisors (K := K)) :=
    fun x => ⟨data.shape.extendDivisors x, data.shape.retain_extend x⟩
  rw [← Submodule.map_comap_eq_of_surjective surj (minimalDivisorClassMap data centers).ker,
    ← LinearMap.ker_comp,
    minimalDivisorClassMap_comp, ker_projectedDivisorClass, Submodule.map_sup, (LinearMap.le_ker_iff_map).mp le_rfl,
    bot_sup_eq, ← LinearMap.range_comp]
  rfl

private theorem minimalDivisorClassMap_surjective (centers : Fin data.shape.labels.size → Kˣ) :
    Function.Surjective (minimalDivisorClassMap data centers) := by
  intro x
  obtain ⟨a, ha⟩ := ((data.shape.principalDivisorQuotientEquiv centers).surjective.comp
    (data.shape.principalDivisor centers).range.mkQ_surjective) (data.contracted.embedding x)
  refine ⟨data.shape.retainDivisors a, ?_⟩
  change ((minimalDivisorClassMap data centers).comp data.shape.retainDivisors) a = x
  rw [minimalDivisorClassMap_comp]
  change data.contracted.projection ((data.shape.principalDivisorQuotientEquiv centers)
    ((data.shape.principalDivisor centers).range.mkQ a)) = x
  rw [Function.comp_apply] at ha
  rw [ha, data.contracted.project_embed]

/-- The principal divisor quotient on the retained labels is the contracted lattice. -/
def _root_.ClusterFactorization.CoordinateData.minimalDivisorQuotientEquiv
    (centers : Fin data.shape.labels.size → Kˣ) :
    (data.shape.MinimalDivisors (K := K) ⧸ (data.shape.minimalPrincipalDivisor centers).range) ≃ₗ[ℤ] (Fin 10 → ℤ) :=
  (Submodule.quotEquivOfEq _ _ (ker_minimalDivisorClassMap data centers).symm).trans
    ((minimalDivisorClassMap data centers).quotKerEquivOfSurjective
      (minimalDivisorClassMap_surjective data centers))

/-- The contracted class of a retained divisor is the projection of its full divisor class. -/
theorem _root_.ClusterFactorization.CoordinateData.minimalDivisorQuotientEquiv_retain
    (centers : Fin data.shape.labels.size → Kˣ) (x : AuxiliaryDivisors) :
    data.minimalDivisorQuotientEquiv centers (Submodule.Quotient.mk (data.shape.retainDivisors x)) =
      data.contracted.projection
        (data.shape.principalDivisorQuotientEquiv centers (Submodule.Quotient.mk x)) := by
  rw [CoordinateData.minimalDivisorQuotientEquiv, LinearEquiv.trans_apply, Submodule.quotEquivOfEq_mk,
    LinearMap.quotKerEquivOfSurjective_apply_mk]
  change ((minimalDivisorClassMap data centers).comp data.shape.retainDivisors) x = _
  rw [minimalDivisorClassMap_comp]
  rfl

end ClusterFactorization.PresentationShape
