/-
Copyright (c) 2026 The ClusterFactorization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ClusterFactorization contributors
-/

module

public import ClusterFactorization.Geometry.Toric.Algebraic.Lattice.Mutation.Basic

import ClusterFactorization.Geometry.Toric.Algebraic.Lattice.Mutation.Shear
import Mathlib.Tactic.Ring

/-! # Intersection pairing of the auxiliary mutation -/

public section

namespace ClusterFactorization.PresentationShape

private theorem gram_generator (p : PresentationShape)
    (i j : Fin p.fan.rays.size ⊕ Fin p.labels.size) :
    (p.fan.gram p.labels.size).toBilin' (p.generator i) (p.generator j) = p.fan.fullGram p.labels.size i j := by
  rw [generator_eq_reduce, generator_eq_reduce, ← Fan.fullGram_toBilin'_reduce, Matrix.toBilin'_single]

private def indicator {ι : Type*} [DecidableEq ι] (a i : ι) : ℤ := if i = a then 1 else 0

private theorem indicator_mul {ι : Type*} [DecidableEq ι] (a i j : ι) :
    indicator a i * indicator a j = if j = i then indicator a i else 0 := by
  by_cases hi : i = a
  · subst i
    simp [indicator]
  · simp [indicator, hi]

private theorem MutationResult.generatorImage_pairing {p : PresentationShape} {k : Fin p.labels.size}
    (r : MutationResult p k) (x y : Fin r.shape.fan.rays.size ⊕ Fin r.shape.labels.size) :
    (p.fan.gram p.labels.size).toBilin' (r.generatorImage x) (r.generatorImage y) =
      r.shape.fan.fullGram r.shape.labels.size x y := by
  let q := r.shape
  let tr := r.rayIndex.symm
  let tl := finCongr r.labels_size.symm
  let v := p.charge k
  let D := p.fan.toricBoundary p.labels.size
  let E := p.exceptional k
  let F := p.fan.fiber p.labels.size v
  let B := (p.fan.gram p.labels.size).toBilin'
  let a := p.labels[k]
  obtain ⟨b, hb⟩ := r.exists_opposite
  let P := indicator a
  let N := indicator b
  have hsymm (X Y : p.LatticeCoordinates) : B X Y = B Y X :=
    (Matrix.isSymm_toBilin'_iff_isSymm.mpr (p.fan.gram_isSymm p.labels.size)).eq X Y
  have hplus (i : Fin p.fan.rays.size) : p.fan.rays[i] = v ↔ i = a := p.fan.ray_index_injective.eq_iff
  have hminus (i : Fin p.fan.rays.size) : p.fan.rays[i] = -v ↔ i = b := hb ▸ p.fan.ray_index_injective.eq_iff
  have hab : a ≠ b := by
    intro h
    have he : v = -v := (hminus a).mpr h
    apply p.charge_ne_zero k
    apply Prod.ext
    · have hh := congrArg Prod.fst he
      change v.1 = -v.1 at hh
      change v.1 = 0
      omega
    · have hh := congrArg Prod.snd he
      change v.2 = -v.2 at hh
      change v.2 = 0
      omega
  have ht (i : Fin p.fan.rays.size) := p.fan.shear_wall_and_fiber q.fan a r.rays_eq i
  have hWall (i : Fin p.fan.rays.size) : q.fan.wallCoefficient (tr i) = p.fan.wallCoefficient i + P i - N i := by
    have hh := (ht i).1
    change q.fan.wallCoefficient (tr i) = p.fan.wallCoefficient i + (if p.fan.rays[i] = v then 1 else 0) -
      (if p.fan.rays[i] = -v then 1 else 0) at hh
    simp only [hplus, hminus] at hh
    exact hh
  have hDF (i : Fin p.fan.rays.size) : B (D i) F = P i + N i := by
    have hh := (ht i).2
    change _ = (if p.fan.rays[i] = v then (1 : ℤ) else 0) + (if p.fan.rays[i] = -v then 1 else 0) at hh
    simp only [hplus, hminus] at hh
    exact (p.fan.toricBoundary_pairing_fiber p.labels.size v i).trans hh
  have hFD (i : Fin p.fan.rays.size) : B F (D i) = P i + N i := (hsymm _ _).trans (hDF i)
  have hEF (i : Fin p.labels.size) : B (p.exceptional i) F = 0 := p.fan.exceptional_pairing_fiber p.labels.size v i
  have hFE (i : Fin p.labels.size) : B F (p.exceptional i) = 0 := (hsymm _ _).trans (hEF i)
  have hFF : B F F = 0 := by
    have hf : F = ∑ i : Fin p.fan.rays.size, (rayDet p.fan.rays[i] v)⁺ • D i := p.fan.fiber_eq_sum _ v
    conv_lhs => arg 2; rw [hf]
    rw [map_sum]
    apply Finset.sum_eq_zero
    intro i _
    rw [map_smul, hFD]
    change (rayDet p.fan.rays[i] v)⁺ * (P i + N i) = 0
    by_cases hp : i = a
    · have hd : rayDet p.fan.rays[i] v = 0 := by
        rw [(hplus i).mpr hp]
        simp [rayDet, Matrix.det_fin_two_of]
      rw [hd, posPart_zero, zero_mul]
    · by_cases hn : i = b
      · have hd : rayDet p.fan.rays[i] v = 0 := by
          rw [(hminus i).mpr hn]
          simp [rayDet, Matrix.det_fin_two_of, mul_comm]
        rw [hd, posPart_zero, zero_mul]
      · simp only [P, N, indicator, hp, hn, ite_false, add_zero, mul_zero]
  have hDE (i : Fin p.fan.rays.size) (j : Fin p.labels.size) : B (D i) (p.exceptional j) = 0 := by
    simpa only [generator_inl, generator_inr, Fan.fullGram] using gram_generator p (.inl i) (.inr j)
  have hED (i : Fin p.labels.size) (j : Fin p.fan.rays.size) : B (p.exceptional i) (D j) = 0 :=
    (hsymm _ _).trans (hDE j i)
  have hEE (i j : Fin p.labels.size) : B (p.exceptional i) (p.exceptional j) = if i = j then -1 else 0 := by
    simpa only [generator_inr, Fan.fullGram] using gram_generator p (.inr i) (.inr j)
  have hEEs : B E E = -1 := by simpa only [ite_true] using hEE k k
  have hDFE (i : Fin p.fan.rays.size) : B (D i) E = 0 := hDE i k
  have hEFD (i : Fin p.fan.rays.size) : B E (D i) = 0 := hED k i
  have hEFk : B E F = 0 := hEF k
  have hFEk : B F E = 0 := hFE k
  have hImageD (i : Fin p.fan.rays.size) : r.generatorImage (.inl (tr i)) =
      D i + N i • F - (P i + N i) • E := by
    have he := r.generatorImage_toric i
    change r.generatorImage (.inl (tr i)) =
      (if i = a then D i - E else if p.fan.rays[i] = -v then D i + F - E else D i) at he
    simp only [hminus] at he
    rw [he]
    by_cases hp : i = a
    · have hpv : P i = 1 := ite_eq_left hp
      have hnv : N i = 0 := ite_eq_right (hp.trans_ne hab)
      rw [ite_eq_left hp]
      simp only [hpv, hnv, zero_smul, add_zero, one_smul]
    · have hpv : P i = 0 := ite_eq_right hp
      rw [ite_eq_right hp]
      by_cases hn : i = b
      · have hnv : N i = 1 := ite_eq_left hn
        rw [ite_eq_left hn]
        simp only [hpv, hnv, zero_add, one_smul]
      · have hnv : N i = 0 := ite_eq_right hn
        rw [ite_eq_right hn]
        simp only [hpv, hnv, zero_smul, sub_zero, add_zero]
  have hlen : p.fan.rays.size = q.fan.rays.size := by rw [r.rays_eq, Array.size_map]
  have hnext (i : Fin p.fan.rays.size) : finRotate q.fan.rays.size (tr i) = tr (finRotate _ i) :=
    (Fin.finCongr_rotate hlen i).symm
  have hprev (i : Fin p.fan.rays.size) : (finRotate q.fan.rays.size).symm (tr i) = tr ((finRotate _).symm i) := by
    apply (finRotate _).injective
    rw [hnext, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  have hMixed (i : Fin p.fan.rays.size) (j : Fin p.labels.size) :
      B (r.generatorImage (.inl (tr i))) (r.generatorImage (.inr (tl j))) = 0 := by
    have hj := r.generatorImage_exceptional j
    change r.generatorImage (.inr (tl j)) = (if j = k then F - E else p.exceptional j) at hj
    rw [hImageD, hj]
    by_cases ht : j = k
    · rw [ite_eq_left ht]
      simp only [map_sub, map_add, map_smul, LinearMap.sub_apply, LinearMap.add_apply,
        LinearMap.smul_apply, hDF, hDFE, hFF, hFEk, hEFk, hEEs, smul_eq_mul]
      ring
    · have hEother : B E (p.exceptional j) = 0 := by simpa only [Ne.symm ht, ite_false] using hEE k j
      rw [ite_eq_right ht]
      simp only [map_sub, map_add, map_smul, LinearMap.sub_apply, LinearMap.add_apply,
        LinearMap.smul_apply, hDE, hFE, hEother, smul_eq_mul]
      ring
  change B (r.generatorImage x) (r.generatorImage y) = _
  rcases x with x | x <;> rcases y with y | y
  · obtain ⟨i, rfl⟩ := tr.surjective x
    obtain ⟨j, rfl⟩ := tr.surjective y
    have hDD : B (D i) (D j) = p.fan.fullGram p.labels.size (.inl i) (.inl j) := by
      simpa only [generator_inl] using gram_generator p (.inl i) (.inl j)
    simp only [hImageD, map_sub, map_add, map_smul, LinearMap.sub_apply, LinearMap.add_apply,
      LinearMap.smul_apply, hDF, hFD, hDFE, hEFD, hEFk, hFEk, hFF, hEEs, hDD, smul_eq_mul]
    have hchange : q.fan.fullGram q.labels.size (.inl (tr i)) (.inl (tr j)) =
        p.fan.fullGram p.labels.size (.inl i) (.inl j) - P i * P j + N i * N j := by
      simp only [Fan.fullGram, hprev, hnext, tr.apply_eq_iff_eq, hWall, P, N, indicator_mul]
      by_cases hji : j = i <;> simp only [hji, ite_true, ite_false] <;> ring
    rw [hchange]
    ring
  · obtain ⟨i, rfl⟩ := tr.surjective x
    obtain ⟨j, rfl⟩ := tl.surjective y
    exact hMixed i j
  · obtain ⟨i, rfl⟩ := tl.surjective x
    obtain ⟨j, rfl⟩ := tr.surjective y
    exact (hsymm _ _).trans (hMixed j i)
  · obtain ⟨i, rfl⟩ := tl.surjective x
    obtain ⟨j, rfl⟩ := tl.surjective y
    have hi := r.generatorImage_exceptional i
    have hj := r.generatorImage_exceptional j
    change r.generatorImage (.inr (tl i)) = (if i = k then F - E else p.exceptional i) at hi
    change r.generatorImage (.inr (tl j)) = (if j = k then F - E else p.exceptional j) at hj
    rw [hi, hj]
    change _ = (if tl i = tl j then -1 else 0)
    rw [show (if tl i = tl j then (-1 : ℤ) else 0) = (if i = j then -1 else 0) by
      simp only [tl.apply_eq_iff_eq]]
    by_cases hi' : i = k <;> by_cases hj' : j = k
    · subst i j
      simp only [ite_true, map_sub, LinearMap.sub_apply, hFF, hFEk, hEFk, hEEs]
      decide
    · subst i
      simp only [ite_true, hj', ite_false, Ne.symm hj', map_sub, LinearMap.sub_apply, hFE, E, hEE, sub_zero]
    · subst j
      simp only [ite_true, hi', ite_false, map_sub, hEF, E, hEE, sub_zero]
    · simpa only [hi', hj', ite_false] using hEE i j

/-- The integral mutation equivalence preserves the intersection form. -/
theorem MutationResult.auxiliaryEquivalence_pairing {p : PresentationShape} {k : Fin p.labels.size}
    (r : MutationResult p k) (x y : r.shape.LatticeCoordinates) :
    (p.fan.gram p.labels.size).toBilin' (r.auxiliaryEquivalence x) (r.auxiliaryEquivalence y) =
      (r.shape.fan.gram r.shape.labels.size).toBilin' x y := by
  let q := r.shape
  let L := r.auxiliaryEquivalence.toLinearMap.comp (q.fan.reduce q.labels.size)
  let B := (p.fan.gram p.labels.size).toBilin'
  have hf : B.comp L L = (q.fan.fullGram q.labels.size).toBilin' := by
    apply LinearMap.BilinForm.ext_basis (Pi.basisFun ℤ _)
    intro i j
    simp only [Pi.basisFun_apply, LinearMap.BilinForm.comp_apply, L, LinearMap.comp_apply,
      LinearEquiv.coe_coe, ← generator_eq_reduce, Matrix.toBilin'_single, B]
    change B (r.auxiliaryEquivalence (r.shape.generator i)) (r.auxiliaryEquivalence (r.shape.generator j)) = _
    rw [r.auxiliaryEquivalence_onGenerators, r.auxiliaryEquivalence_onGenerators]
    exact r.generatorImage_pairing i j
  let a := q.fan.expand q.labels.size x
  let b := q.fan.expand q.labels.size y
  have he := congrArg (fun form : LinearMap.BilinForm ℤ (q.fan.Generators q.labels.size) => form a b) hf
  change B (r.auxiliaryEquivalence (q.fan.reduce q.labels.size a))
    (r.auxiliaryEquivalence (q.fan.reduce q.labels.size b)) = (q.fan.fullGram q.labels.size).toBilin' a b at he
  rw [Fan.fullGram_toBilin'_reduce] at he
  simpa only [a, b, Fan.reduce_expand] using he

/-- Every legal change of fan and labels has a computable auxiliary isometry. -/
def MutationResult.auxiliaryPullback {p : PresentationShape} {k : Fin p.labels.size}
    (r : MutationResult p k) : MutationPullback r :=
  ⟨r.auxiliaryEquivalence, r.auxiliaryEquivalence_onGenerators, r.auxiliaryEquivalence_pairing⟩

end ClusterFactorization.PresentationShape
