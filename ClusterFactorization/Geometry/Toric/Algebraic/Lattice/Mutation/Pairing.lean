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

private theorem single_one_mul {ι : Type*} [DecidableEq ι] (a i j : ι) :
    (Pi.single a 1 : ι → ℤ) i * (Pi.single a 1 : ι → ℤ) j =
      if j = i then (Pi.single a 1 : ι → ℤ) i else 0 := by
  by_cases hi : i = a
  · subst i
    simp [Pi.single_apply]
  · simp [Pi.single_apply, hi]

private theorem MutationResult.generatorImage_toric_smul {p : PresentationShape} {k : Fin p.labels.size}
    (r : MutationResult p k) (b : Fin p.fan.rays.size) (hb : p.fan.rays[b] = -p.charge k)
    (i : Fin p.fan.rays.size) :
    let E := p.exceptional k
    let F := p.fan.fiber p.labels.size (p.charge k)
    r.generatorImage (.inl (r.rayIndex.symm i)) = p.fan.toricBoundary p.labels.size i +
      (Pi.single b 1 : Fin p.fan.rays.size → ℤ) i • F - ((Pi.single p.labels[k] 1 : Fin p.fan.rays.size → ℤ) i + (Pi.single b 1 : Fin p.fan.rays.size → ℤ) i) • E := by
  rw [r.generatorImage_toric_additive b hb i]
  by_cases axis : i = b <;> simp [Pi.single_apply, add_smul, ite_smul, axis]
  abel

private theorem MutationResult.fullGram_toric {p : PresentationShape} {k : Fin p.labels.size}
    (r : MutationResult p k) (b : Fin p.fan.rays.size) (hb : p.fan.rays[b] = -p.charge k)
    (i j : Fin p.fan.rays.size) :
    r.shape.fan.fullGram r.shape.labels.size (.inl (r.rayIndex.symm i)) (.inl (r.rayIndex.symm j)) =
      p.fan.fullGram p.labels.size (.inl i) (.inl j) -
        (Pi.single p.labels[k] 1 : Fin p.fan.rays.size → ℤ) i * (Pi.single p.labels[k] 1 : Fin p.fan.rays.size → ℤ) j + (Pi.single b 1 : Fin p.fan.rays.size → ℤ) i * (Pi.single b 1 : Fin p.fan.rays.size → ℤ) j := by
  let q := r.shape
  let tr := r.rayIndex.symm
  have next (i : Fin p.fan.rays.size) : finRotate q.fan.rays.size (tr i) = tr (finRotate _ i) :=
    (Fin.finCongr_rotate (by rw [r.rays_eq, Array.size_map]) i).symm
  have prev (i : Fin p.fan.rays.size) : (finRotate q.fan.rays.size).symm (tr i) =
      tr ((finRotate _).symm i) := by
    apply (finRotate _).injective
    rw [next, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  have positive : p.fan.rays[i] = p.charge k ↔ i = p.labels[k] :=
    p.fan.ray_index_injective.eq_iff
  have negative : p.fan.rays[i] = -p.charge k ↔ i = b :=
    hb ▸ p.fan.ray_index_injective.eq_iff
  have wall : q.fan.wallCoefficient (tr i) =
      p.fan.wallCoefficient i + (Pi.single p.labels[k] 1 : Fin p.fan.rays.size → ℤ) i - (Pi.single b 1 : Fin p.fan.rays.size → ℤ) i := by
    have formula := (p.fan.shear_wall_and_fiber q.fan p.labels[k] r.rays_eq i).1
    change q.fan.wallCoefficient (tr i) = p.fan.wallCoefficient i +
      (if p.fan.rays[i] = p.charge k then 1 else 0) -
      (if p.fan.rays[i] = -p.charge k then 1 else 0) at formula
    simpa only [positive, negative, Pi.single_apply] using formula
  change q.fan.fullGram q.labels.size (.inl (tr i)) (.inl (tr j)) = _
  simp only [Fan.fullGram, prev, next, tr.apply_eq_iff_eq, wall, single_one_mul]
  by_cases same : j = i <;> simp only [same, ite_true, ite_false] <;> ring

private theorem MutationResult.generatorImage_toric_pairing {p : PresentationShape} {k : Fin p.labels.size}
    (r : MutationResult p k) (b : Fin p.fan.rays.size) (hb : p.fan.rays[b] = -p.charge k)
    (i j : Fin p.fan.rays.size) :
    (p.fan.gram p.labels.size).toBilin' (r.generatorImage (.inl (r.rayIndex.symm i)))
      (r.generatorImage (.inl (r.rayIndex.symm j))) =
        r.shape.fan.fullGram r.shape.labels.size (.inl (r.rayIndex.symm i)) (.inl (r.rayIndex.symm j)) := by
  let B := (p.fan.gram p.labels.size).toBilin'
  let D := p.fan.toricBoundary p.labels.size
  let E := p.exceptional k
  let F := p.fan.fiber p.labels.size (p.charge k)
  have hDF (i : Fin p.fan.rays.size) : B (p.fan.toricBoundary p.labels.size i) F = (Pi.single p.labels[k] 1 : Fin p.fan.rays.size → ℤ) i + (Pi.single b 1 : Fin p.fan.rays.size → ℤ) i := by
    simpa only [B, F, Pi.single_apply] using
      p.fan.toricBoundary_pairing_fiber_eq p.labels.size (p.charge k) p.labels[k] b rfl hb i
  have hFD (i : Fin p.fan.rays.size) : B F (D i) = (Pi.single p.labels[k] 1 : Fin p.fan.rays.size → ℤ) i + (Pi.single b 1 : Fin p.fan.rays.size → ℤ) i :=
    (p.fan.gram_toBilin'_isSymm p.labels.size).eq F (D i) |>.trans (hDF i)
  have hDE (i : Fin p.fan.rays.size) : B (D i) E = 0 := p.fan.toricBoundary_pairing_exceptional p.labels.size i k
  have hED (i : Fin p.fan.rays.size) : B E (D i) = 0 :=
    (p.fan.gram_toBilin'_isSymm p.labels.size).eq E (D i) |>.trans (hDE i)
  have hEF : B E F = 0 := p.fan.exceptional_pairing_fiber p.labels.size (p.charge k) k
  have hFE : B F E = 0 := p.fan.fiber_pairing_exceptional p.labels.size (p.charge k) k
  have hFF : B F F = 0 :=
    p.fan.fiber_square_eq_zero_of_opposite_rays p.labels.size (p.charge k) p.labels[k] b rfl hb
  have hEE : B E E = -1 := p.exceptional_square k
  have hDD : B (D i) (D j) = p.fan.fullGram p.labels.size (.inl i) (.inl j) :=
    p.fan.toricBoundary_pairing_toricBoundary p.labels.size i j
  dsimp only [D, E, F] at hDF hFD hDE hED hEF hFE hFF hEE hDD
  rw [r.fullGram_toric b hb i j]
  change B _ _ = _
  simp only [r.generatorImage_toric_smul b hb, map_sub, map_add, map_smul, LinearMap.sub_apply,
    LinearMap.add_apply, LinearMap.smul_apply, hDF, hFD, hDE, hED, hEF, hFE, hFF, hEE, hDD, smul_eq_mul]
  ring

private theorem MutationResult.generatorImage_mixed_pairing {p : PresentationShape} {k : Fin p.labels.size}
    (r : MutationResult p k) (b : Fin p.fan.rays.size) (hb : p.fan.rays[b] = -p.charge k)
    (i : Fin p.fan.rays.size) (j : Fin p.labels.size) :
    (p.fan.gram p.labels.size).toBilin' (r.generatorImage (.inl (r.rayIndex.symm i)))
      (r.generatorImage (.inr (finCongr r.labels_size.symm j))) = 0 := by
  let B := (p.fan.gram p.labels.size).toBilin'
  let E := p.exceptional k
  let F := p.fan.fiber p.labels.size (p.charge k)
  have hDF : B (p.fan.toricBoundary p.labels.size i) F =
      (Pi.single p.labels[k] 1 : Fin p.fan.rays.size → ℤ) i + (Pi.single b 1 : Fin p.fan.rays.size → ℤ) i := by
    simpa only [B, F, Pi.single_apply] using
      p.fan.toricBoundary_pairing_fiber_eq p.labels.size (p.charge k) p.labels[k] b rfl hb i
  have hDE (j : Fin p.labels.size) : B (p.fan.toricBoundary p.labels.size i) (p.exceptional j) = 0 :=
    p.fan.toricBoundary_pairing_exceptional p.labels.size i j
  have hEF : B E F = 0 := p.fan.exceptional_pairing_fiber p.labels.size (p.charge k) k
  have hFE (j : Fin p.labels.size) : B F (p.exceptional j) = 0 :=
    p.fan.fiber_pairing_exceptional p.labels.size (p.charge k) j
  have hFF : B F F = 0 :=
    p.fan.fiber_square_eq_zero_of_opposite_rays p.labels.size (p.charge k) p.labels[k] b rfl hb
  have hEE (j : Fin p.labels.size) : B E (p.exceptional j) = if k = j then -1 else 0 :=
    p.fan.exceptional_pairing_exceptional p.labels.size k j
  dsimp only [E, F] at hDF hEF hFE hFF hEE
  change B _ _ = _
  rw [r.generatorImage_toric_smul b hb i, r.generatorImage_exceptional j]
  by_cases same : j = k
  · subst j
    simp only [ite_true, map_sub, map_add, map_smul, LinearMap.sub_apply, LinearMap.add_apply,
      LinearMap.smul_apply, hDF, hDE, hFF, hFE, hEF, hEE, smul_eq_mul]
    ring
  · simp only [same, Ne.symm same, ite_false, map_sub, map_add, map_smul, LinearMap.sub_apply,
      LinearMap.add_apply, LinearMap.smul_apply, hDE, hFE, hEE, smul_eq_mul, mul_zero, add_zero, sub_zero]

private theorem MutationResult.generatorImage_exceptional_pairing {p : PresentationShape} {k : Fin p.labels.size}
    (r : MutationResult p k) (b : Fin p.fan.rays.size) (hb : p.fan.rays[b] = -p.charge k)
    (i j : Fin p.labels.size) :
    (p.fan.gram p.labels.size).toBilin' (r.generatorImage (.inr (finCongr r.labels_size.symm i)))
      (r.generatorImage (.inr (finCongr r.labels_size.symm j))) =
        r.shape.fan.fullGram r.shape.labels.size (.inr (finCongr r.labels_size.symm i))
          (.inr (finCongr r.labels_size.symm j)) := by
  let B := (p.fan.gram p.labels.size).toBilin'
  let F := p.fan.fiber p.labels.size (p.charge k)
  have hEF (i : Fin p.labels.size) : B (p.exceptional i) F = 0 :=
    p.fan.exceptional_pairing_fiber p.labels.size (p.charge k) i
  have hFE (i : Fin p.labels.size) : B F (p.exceptional i) = 0 :=
    p.fan.fiber_pairing_exceptional p.labels.size (p.charge k) i
  have hFF : B F F = 0 :=
    p.fan.fiber_square_eq_zero_of_opposite_rays p.labels.size (p.charge k) p.labels[k] b rfl hb
  have hEE (i j : Fin p.labels.size) : B (p.exceptional i) (p.exceptional j) = if i = j then -1 else 0 :=
    p.fan.exceptional_pairing_exceptional p.labels.size i j
  dsimp only [F] at hEF hFE hFF
  change B _ _ = (if finCongr r.labels_size.symm i = finCongr r.labels_size.symm j then -1 else 0)
  rw [r.generatorImage_exceptional i, r.generatorImage_exceptional j]
  simp only [Equiv.apply_eq_iff_eq]
  by_cases hi : i = k <;> by_cases hj : j = k
  · subst i j
    simp only [ite_true, map_sub, LinearMap.sub_apply, hFF, hFE, hEF, hEE,
      zero_sub, neg_zero, sub_neg_eq_add, zero_add]
  · subst i
    simp only [ite_true, hj, ite_false, Ne.symm hj, map_sub, LinearMap.sub_apply, hFE, hEE, sub_zero]
  · subst j
    simp only [ite_true, hi, ite_false, map_sub, hEF, hEE, sub_zero]
  · simpa only [hi, hj, ite_false] using hEE i j

private theorem MutationResult.generatorImage_pairing {p : PresentationShape} {k : Fin p.labels.size}
    (r : MutationResult p k) (x y : Fin r.shape.fan.rays.size ⊕ Fin r.shape.labels.size) :
    (p.fan.gram p.labels.size).toBilin' (r.generatorImage x) (r.generatorImage y) =
      r.shape.fan.fullGram r.shape.labels.size x y := by
  obtain ⟨b, hb⟩ := r.exists_opposite
  let tr := r.rayIndex.symm
  let tl := finCongr r.labels_size.symm
  rcases x with x | x <;> rcases y with y | y
  · obtain ⟨i, rfl⟩ := tr.surjective x
    obtain ⟨j, rfl⟩ := tr.surjective y
    exact r.generatorImage_toric_pairing b hb i j
  · obtain ⟨i, rfl⟩ := tr.surjective x
    obtain ⟨j, rfl⟩ := tl.surjective y
    exact r.generatorImage_mixed_pairing b hb i j
  · obtain ⟨i, rfl⟩ := tl.surjective x
    obtain ⟨j, rfl⟩ := tr.surjective y
    exact ((p.fan.gram_toBilin'_isSymm p.labels.size).eq _ _).trans (r.generatorImage_mixed_pairing b hb j i)
  · obtain ⟨i, rfl⟩ := tl.surjective x
    obtain ⟨j, rfl⟩ := tl.surjective y
    exact r.generatorImage_exceptional_pairing b hb i j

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
