/-
Copyright (c) 2026 The ClusterFactorization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ClusterFactorization contributors
-/

module

public import ClusterFactorization.Geometry.Toric.Algebraic.Lattice.PositiveFunctional
public import ClusterFactorization.Geometry.Toric.Algebraic.Lattice.Boundary.Coordinates.Identities
public import TauCeti.Algebra.Module.Primitive
public import ClusterFactorization.Geometry.Toric.Algebraic.Lattice.StarSubdivision.Incidence

import ClusterFactorization.Geometry.Toric.Algebraic.Lattice.Canonical
import ClusterFactorization.Algebra.Order.BigOperators.Finset.SumSquares
import ClusterFactorization.Geometry.Toric.Algebraic.Lattice.Signature
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Data.List.OfFn
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.Tactic.Linarith

/-! # Exceptional classes orthogonal to the total boundary -/

public section

namespace ClusterFactorization.Boundary

private theorem primitive_proportional {d : ℕ} {delta : Fin d → ℤ}
    (primitive : TauCeti.IsPrimitive delta) (x : Fin d → ℤ)
    (a b : ℤ) (ha : a ≠ 0) (h : a • x = b • delta) :
    ∃ t : ℤ, x = t • delta := by
  obtain ⟨L, one⟩ := TauCeti.isPrimitive_def.mp primitive
  have scale : a * L x = b := by
    simpa only [map_smul, smul_eq_mul, one, mul_one] using congrArg L h
  refine ⟨L x, funext fun i => ?_⟩
  apply mul_left_cancel₀ ha
  change a * x i = a * (L x * delta i)
  rw [← mul_assoc, scale]
  exact congrFun h i

/-- A square-minus-one class of canonical degree minus one and zero total-boundary
intersection is a contracted node class plus an integral multiple of the total boundary. -/
theorem Coordinates.exists_exceptional_eq_add_zsmul_of_boundary_orthogonal
    {p : PresentationShape} {d : ℕ} {s : Coordinates p d}
    (checked : coordinates p = .ok ⟨d, s⟩)
    (primitive : TauCeti.IsPrimitive (∑ j, s.boundaryAt j))
    (isotropic : s.gram.toBilin' (∑ j, s.boundaryAt j) (∑ j, s.boundaryAt j) = 0)
    (e : p.LatticeCoordinates)
    (sq : (p.fan.gram p.labels.size).toBilin' e e = -1)
    (canonical : (p.fan.gram p.labels.size).toBilin' p.canonicalClass e = -1)
    (zero : (p.fan.gram p.labels.size).toBilin' p.weightedBoundary e = 0) :
    ∃ (entry : ℕ × p.LatticeCoordinates) (_ : entry ∈ s.exceptional) (t : ℤ),
      e = entry.2 + t • p.weightedBoundary := by
  let delta := ∑ j, s.boundaryAt j
  have identities := coordinates_identities checked
  let B := (p.fan.gram p.labels.size).toBilin'
  let x := s.projection e
  let z := s.embedding delta
  let P (i : Fin s.exceptional.length) := s.exceptional[i].2
  let n (i : Fin s.exceptional.length) := -B e (P i)
  have hs : B.IsSymm := Matrix.isSymm_toBilin'_iff_isSymm.mpr (p.fan.gram_isSymm p.labels.size)
  have dec : s.embedding x = e + ∑ i, B e (P i) • P i := by
    rw [← Fin.sum_ofFn]
    exact (s.decomposition e).trans (congrArg (e + ·) (by
      exact congrArg List.sum (List.ofFn_getElem_eq_map s.exceptional
        (fun entry => B e entry.2 • entry.2)).symm))
  have hzval : z = p.weightedBoundary := identities.1
  have cz : B e z = 0 := by
    rw [hs.eq, hzval]
    exact zero
  have horth : B z (s.embedding x) = 0 := by
    rw [hs.eq, s.pairing, ← s.projection_pairing]
    exact cz
  have zsquare : B z z = 0 := (s.pairing _ _).trans isotropic
  have zne : z ≠ 0 := by
    intro h
    apply primitive.ne_zero
    have h' := congrArg s.projection h
    exact (s.project_embed delta).symm.trans (h'.trans s.projection.map_zero)
  obtain ⟨hnegative, hproportional⟩ :=
    p.fan.gram_isotropic_orthogonal p.labels.size z (s.embedding x) zne zsquare horth
  have hsum : (∑ i, n i) = 1 := by
    have hK : p.canonicalClass = -z + ∑ i, P i := by
      rw [← Fin.sum_ofFn, identities.2]
      congr 1
      exact congrArg List.sum (List.ofFn_getElem_eq_map s.exceptional Prod.snd).symm
    change B p.canonicalClass e = -1 at canonical
    rw [hK, hs.eq, map_add, map_neg, cz, neg_zero, zero_add, map_sum] at canonical
    simp only [n, Finset.sum_neg_distrib, canonical, neg_neg]
  have hsq : B (s.embedding x) (s.embedding x) = (∑ i, n i ^ 2) - 1 := calc
    _ = B e (s.embedding x) := (s.pairing x x).trans (s.projection_pairing e x).symm
    _ = _ := by
      change B e e = -1 at sq
      rw [dec, map_add, sq, map_sum]
      simp only [n, pow_two, neg_mul_neg, map_smul, smul_eq_mul, sub_eq_add_neg, add_comm (-1)]
  change B (s.embedding x) (s.embedding x) ≤ 0 at hnegative
  obtain ⟨i, hi, hz⟩ := Finset.exists_single_of_sum_eq_one_of_sum_sq_le_one n hsum (by omega)
  have hsumsq : (∑ j, n j ^ 2) = 1 := by
    have hn (j : Fin s.exceptional.length) : n j ^ 2 = if j = i then 1 else 0 := by
      by_cases h : j = i
      · simp [h, hi]
      · simp [h, hz j h]
    simp [hn]
  have hr : B (s.embedding x) (s.embedding x) = 0 := by rw [hsq, hsumsq, sub_self]
  obtain ⟨a, b, ha, hab⟩ := hproportional hr
  have hx : a • x = b • delta := by
    have hh := congrArg s.projection hab
    simpa only [z, map_smul, s.project_embed] using hh
  obtain ⟨t, ht⟩ := primitive_proportional primitive x a b ha hx
  have hsumP : (∑ j, B e (P j) • P j) = -P i := by
    have hn (j : Fin s.exceptional.length) : B e (P j) • P j = if j = i then -P i else 0 := by
      by_cases h : j = i
      · subst j
        have he : B e (P i) = -1 := by change -B e (P i) = 1 at hi; omega
        simp [he]
      · have he : B e (P j) = 0 := by have hj := hz j h; change -B e (P j) = 0 at hj; omega
        simp [h, he]
    simp [hn]
  rw [hsumP, ht, map_smul] at dec
  refine ⟨s.exceptional[i], List.getElem_mem i.isLt, t, ?_⟩
  have he := congrArg (· + P i) dec
  change e = P i + t • p.weightedBoundary
  rw [← hzval]
  calc
    e = t • z + P i := by simpa only [z, add_assoc, neg_add_cancel, add_zero] using he.symm
    _ = P i + t • z := add_comm _ _

private theorem nodeClass_lt_totalBoundary {p : PresentationShape} {d : ℕ} {s : Coordinates p d}
    (checked : coordinates p = .ok ⟨d, s⟩) (L : p.LatticeCoordinates →ₗ[ℤ] ℤ)
    (h : ∀ u, 0 < L (p.boundaryClass u)) (entry : ℕ × p.LatticeCoordinates)
    (hm : entry ∈ s.exceptional) : L entry.2 < L p.weightedBoundary := by
  let E := s.exceptional
  have identities := coordinates_identities checked
  have hn : ∀ v ∈ E, 0 ≤ L v.2 := (s.nonnegative_transforms L fun u => (h u).le).2
  have hlist : L entry.2 ≤ (E.map fun v => L v.2).sum := by
    apply List.single_le_sum _ _ (List.mem_map.mpr ⟨entry, hm, rfl⟩)
    intro v hv
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hv
    exact hn q hq
  have hK : L p.canonicalClass = -L p.weightedBoundary + (E.map fun v => L v.2).sum := by
    have hcan := identities.2
    rw [identities.1] at hcan
    change p.canonicalClass = -p.weightedBoundary + (E.map Prod.snd).sum at hcan
    rw [hcan, map_add, map_neg, map_list_sum, List.map_map, Function.comp_def]
  have hstrict : L p.canonicalClass < 0 := by
    simp only [PresentationShape.canonicalClass, map_neg, map_sum, neg_lt_zero]
    have : Nonempty (Fin p.fan.rays.size) := ⟨p.fan.first⟩
    exact Finset.sum_pos (fun u _ => h u) Finset.univ_nonempty
  change L entry.2 < L p.weightedBoundary
  omega

/-- A total-transform corner of zero boundary intersection has a nonnegative
translation along the total boundary in the contracted node basis. -/
theorem Coordinates.exists_cornerExceptional_eq_add_nsmul_of_boundary_orthogonal
    {p : PresentationShape} {d : ℕ} {s : Coordinates p d}
    (checked : coordinates p = .ok ⟨d, s⟩)
    (primitive : TauCeti.IsPrimitive (∑ j, s.boundaryAt j))
    (isotropic : s.gram.toBilin' (∑ j, s.boundaryAt j) (∑ j, s.boundaryAt j) = 0)
    {f : Fan} (path : Fan.StarPath f p.fan) (i : Fin path.edges.length)
    (zero : (p.fan.gram p.labels.size).toBilin' p.weightedBoundary
      (path.cornerExceptional p.labels.size i) = 0) :
    ∃ (entry : ℕ × p.LatticeCoordinates) (_ : entry ∈ s.exceptional) (t : ℕ),
      path.cornerExceptional p.labels.size i = entry.2 + (t : ℤ) • p.weightedBoundary := by
  let e := path.cornerExceptional p.labels.size i
  obtain ⟨entry, hm, t, he⟩ := Coordinates.exists_exceptional_eq_add_zsmul_of_boundary_orthogonal
    checked primitive isotropic e (path.cornerExceptional_square p.labels.size i)
    (p.canonicalClass_pair_corner path i) zero
  obtain ⟨L, htoric, hlabel⟩ := p.fan.exists_positive_toric_functional p.labels.size
  have hD (u : Fin p.fan.rays.size) : 0 < L (p.boundaryClass u) := by
    simpa only [PresentationShape.boundaryClass, PresentationShape.exceptional, map_sub, map_sum,
      hlabel, Finset.sum_const_zero, sub_zero] using htoric u
  have hstrict := nodeClass_lt_totalBoundary checked L hD entry hm
  have hentry : 0 ≤ L entry.2 :=
    (s.nonnegative_transforms L fun u => (hD u).le).2 entry hm
  have hdelta : 0 < L p.weightedBoundary := hentry.trans_lt hstrict
  have hepos : 0 < L e := path.positive_cornerExceptional p.labels.size L htoric i
  have ht : 0 ≤ t := by
    by_contra! ht
    have tle : t ≤ -1 := by omega
    have hmul := mul_le_mul_of_nonneg_right tle hdelta.le
    rw [he, map_add, map_smul, smul_eq_mul] at hepos
    change L entry.2 < L p.weightedBoundary at hstrict
    change 0 < L entry.2 + t * L p.weightedBoundary at hepos
    linarith
  exact ⟨entry, hm, t.toNat, by simpa only [Int.toNat_of_nonneg ht] using he⟩

end ClusterFactorization.Boundary
