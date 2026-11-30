/-
Copyright (c) 2026 The ClusterFactorization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ClusterFactorization contributors
-/

module

public import ClusterFactorization.Geometry.Toric.Algebraic.Lattice.Charge.Basic
import Mathlib.Order.Interval.Finset.Fin

/-! # The intersection square of a class in the charge kernel -/

public section

namespace ClusterFactorization.Fan

open scoped Matrix

private theorem sum_Iio_finRotate {n : ℕ} {M : Type*} [AddCommMonoid M]
    (c : Fin n → M) (balanced : ∑ i, c i = 0) (i : Fin n) :
    (∑ j ∈ Finset.Iio (finRotate n i), c j) = (∑ j ∈ Finset.Iio i, c j) + c i := by
  cases n with
  | zero => exact i.elim0
  | succ n =>
    by_cases last : i = Fin.last n
    · subst i
      rw [finRotate_last]
      have start : Finset.Iio (0 : Fin n.succ) = ∅ := by ext j; simp
      rw [start, Finset.sum_empty]
      have split : (Finset.univ : Finset (Fin n.succ)) = insert (Fin.last n) (Finset.Iio (Fin.last n)) := by
        ext j
        simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_Iio, true_iff]
        exact eq_or_lt_of_le (Fin.le_last j)
      rw [split, Finset.sum_insert (by simp), add_comm] at balanced
      exact balanced.symm
    · have split : Finset.Iio (finRotate n.succ i) = insert i (Finset.Iio i) := by
        ext j
        simp only [Finset.mem_insert, Finset.mem_Iio]
        change j.val < (finRotate n.succ i).val ↔ j = i ∨ j.val < i.val
        rw [coe_finRotate_of_ne_last last, ← Fin.val_inj]
        omega
      rw [split, Finset.sum_insert (by simp), add_comm]

private def beta (f : Fan) (a : Fin f.rays.size → ℤ) (i : Fin f.rays.size) : ℤ :=
  rayDet (∑ j ∈ Finset.Iio i, a j • f.rays[j]) f.rays[i]

private theorem beta_wall (f : Fan) (a : Fin f.rays.size → ℤ)
    (balanced : ∑ i, a i • f.rays[i] = 0) (i : Fin f.rays.size) :
    beta f a ((finRotate f.rays.size).symm i) +
      beta f a (finRotate f.rays.size i) - f.wallCoefficient i * beta f a i = a i := by
  let next := finRotate f.rays.size
  let prev := next.symm i
  let t (j : Fin f.rays.size) := ∑ k ∈ Finset.Iio j, a k • f.rays[k]
  have succSum : t (next i) = t i + a i • f.rays[i] :=
    sum_Iio_finRotate (fun j => a j • f.rays[j]) balanced i
  have prevSum : t i = t prev + a prev • f.rays[prev] := by
    have h := sum_Iio_finRotate (fun j => a j • f.rays[j]) balanced prev
    change t (next prev) = _
      at h
    rwa [next.apply_symm_apply] at h
  have predDet : beta f a prev = rayDet (t i) f.rays[prev] := by
    change rayDet (t prev) f.rays[prev] = _
    rw [prevSum, rayDet_add_left, rayDet_smul_left, rayDet_self, mul_zero, add_zero]
  have succDet : beta f a (next i) = rayDet (t i) f.rays[next i] + a i := by
    change rayDet (t (next i)) f.rays[next i] = _
    rw [succSum, rayDet_add_left, rayDet_smul_left, f.smoothCycle.det_succ, mul_one]
  have wall := congrArg (rayDet (t i)) (f.wall i)
  simp only [rayDet_add_right, rayDet_smul_right] at wall
  change rayDet (t i) f.rays[prev] + rayDet (t i) f.rays[next i] =
    f.wallCoefficient i * beta f a i at wall
  change beta f a prev + beta f a (next i) - _ = _
  rw [predDet, succDet, ← add_assoc, wall]
  abel

private theorem beta_square (f : Fan) (r : ℕ) (a : Fin f.rays.size → ℤ)
    (balanced : ∑ i, a i • f.rays[i] = 0) (x : Fin r → ℤ) :
    let H := f.reduce r (Sum.elim (beta f a) (fun i => -x i))
    (f.gram r).toBilin' H H =
      (∑ i, ∑ j ∈ Finset.Iio i, a j * a i * rayDet f.rays[j] f.rays[i]) - ∑ i, x i ^ 2 := by
  dsimp only
  rw [← f.fullGram_toBilin'_reduce, Matrix.toBilin'_apply']
  simp only [dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
    PresentationShape.gram_toric_row, PresentationShape.gram_exceptional_row,
    beta_wall f a balanced, neg_neg, neg_mul, Finset.sum_neg_distrib, sub_eq_add_neg, pow_two]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  simp only [beta, rayDet, Matrix.det_fin_two_of, Prod.fst_sum, Prod.snd_sum, Prod.smul_fst,
    Prod.smul_snd, smul_eq_mul, Finset.sum_mul]
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  ring

end ClusterFactorization.Fan

namespace ClusterFactorization.PresentationShape

private def coefficientsAtRay (p : PresentationShape) (x : Fin p.labels.size → ℤ)
    (u : Fin p.fan.rays.size) : ℤ :=
  ∑ i with p.labels[i] = u, x i

private theorem sum_coefficientsAtRay (p : PresentationShape) (x : Fin p.labels.size → ℤ) :
    (∑ u : Fin p.fan.rays.size, p.coefficientsAtRay x u • p.fan.rays[u]) = chargeMap p.charge x := by
  simp only [coefficientsAtRay, Finset.sum_smul, chargeMap_apply]
  rw [← Finset.sum_fiberwise Finset.univ (fun i : Fin p.labels.size => p.labels[i])
    (fun i => x i • p.charge i)]
  apply Finset.sum_congr rfl
  intro u _
  apply Finset.sum_congr rfl
  intro i hi
  have eq := (Finset.mem_filter.mp hi).2
  simp only [PresentationShape.charge, eq]

private def orthogonalChargeRepresentative (p : PresentationShape) (x : Fin p.labels.size → ℤ) :
    p.LatticeCoordinates :=
  p.fan.reduce p.labels.size (Sum.elim (p.fan.beta (p.coefficientsAtRay x)) (fun i => -x i))

private theorem orthogonalChargeRepresentative_boundaryClass (p : PresentationShape)
    (x : (chargeMap p.charge).ker) (u : Fin p.fan.rays.size) :
    (p.fan.gram p.labels.size).toBilin' (p.boundaryClass u) (p.orthogonalChargeRepresentative x.val) = 0 := by
  have balance : ∑ v : Fin p.fan.rays.size, p.coefficientsAtRay x.val v • p.fan.rays[v] = 0 :=
    (p.sum_coefficientsAtRay x.val).trans x.property
  rw [orthogonalChargeRepresentative, p.boundaryClass_pairing_reduce, p.fan.beta_wall _ balance]
  simp only [coefficientsAtRay, Finset.sum_neg_distrib, add_neg_cancel]

end ClusterFactorization.PresentationShape

namespace ClusterFactorization

open scoped Matrix

private theorem PresentationShape.orthogonalChargeRepresentative_pair_exceptional (p : PresentationShape)
    (x : Fin p.labels.size → ℤ) (i : Fin p.labels.size) :
    (p.fan.gram p.labels.size).toBilin' (p.orthogonalChargeRepresentative x) (p.exceptional i) = x i := by
  have symm := Matrix.isSymm_toBilin'_iff_isSymm.mpr (p.fan.gram_isSymm p.labels.size)
  unfold PresentationShape.orthogonalChargeRepresentative
  rw [symm.eq, PresentationShape.exceptional, ← p.fan.reduce_exceptional_unit,
    ← p.fan.fullGram_toBilin'_reduce, Matrix.toBilin'_apply']
  change Pi.single (Sum.inr i) 1 ⬝ᵥ (p.fan.fullGram p.labels.size *ᵥ
    Sum.elim (p.fan.beta (p.coefficientsAtRay x)) (fun i => -x i)) = _
  rw [single_dotProduct, one_mul, PresentationShape.gram_exceptional_row, neg_neg]

private theorem PresentationShape.boundarySpan_pair_chargeRepresentative (p : PresentationShape)
    (x : (chargeMap p.charge).ker) (y : p.LatticeCoordinates) (hy : y ∈ p.boundarySpan) :
    (p.fan.gram p.labels.size).toBilin' y (p.orthogonalChargeRepresentative x.val) = 0 := by
  rw [p.boundarySpan_eq] at hy
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).mp hy
  simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply,
    p.orthogonalChargeRepresentative_boundaryClass, smul_zero, Finset.sum_const_zero]

private theorem Boundary.Coordinates.chargeKernelEquiv_embedding {p : PresentationShape} {d : ℕ} {data : Boundary.Coordinates p d}
    (checked : Boundary.coordinates p = .ok ⟨d, data⟩)
    (x : (chargeMap p.charge).ker) :
    data.embedding ((Boundary.Coordinates.chargeKernelEquiv checked) x).val =
      p.orthogonalChargeRepresentative x.val := by
  let C := data
  let Y := p.orthogonalChargeRepresentative x.val
  let B := (p.fan.gram p.labels.size).toBilin'
  have stays : C.embedding (C.projection Y) = Y := by
    rw [C.decomposition]
    suffices (C.exceptional.map fun a => B Y a.2 • a.2).sum = 0 by rw [this, add_zero]
    apply List.sum_eq_zero
    intro a ha
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
    have hmem : b.2 ∈ p.boundarySpan := by
      apply p.insertedBoundarySpan_le
      exact (Boundary.Coordinates.exceptionalSpan_eq checked) ▸ C.mem_exceptionalSpan hb
    have hpair : B Y b.2 = 0 := by
      rw [(Matrix.isSymm_toBilin'_iff_isSymm.mpr (p.fan.gram_isSymm p.labels.size)).eq]
      exact p.boundarySpan_pair_chargeRepresentative x b.2 hmem
    change B Y b.2 • b.2 = 0
    rw [hpair, zero_smul]
  have orth : C.projection Y ∈ C.gram.toBilin'.orthogonal data.boundarySpan := by
    apply C.gram.toBilin'.mem_orthogonal_iff.mpr
    intro b hb
    rw [← Boundary.Coordinates.boundarySpan_map_projection checked] at hb
    obtain ⟨z, hz, rfl⟩ := hb
    rw [← C.projection_pairing, stays]
    exact p.boundarySpan_pair_chargeRepresentative x z hz
  let y : C.gram.toBilin'.orthogonal data.boundarySpan := ⟨C.projection Y, orth⟩
  have back : (Boundary.Coordinates.chargeKernelEquiv checked).symm y = x := by
    apply Subtype.ext
    funext i
    rw [Boundary.Coordinates.chargeKernelEquiv_symm_apply checked]
    change B (C.embedding (C.projection Y)) (p.exceptional i) = _
    rw [stays]
    exact p.orthogonalChargeRepresentative_pair_exceptional x.val i
  have h : (Boundary.Coordinates.chargeKernelEquiv checked) x = y := by
    rw [← back, LinearEquiv.apply_symm_apply]
  rw [h]
  exact stays

end ClusterFactorization

namespace ClusterFactorization

private theorem PresentationShape.sum_ordered_charge_pairs (p : PresentationShape)
    (x : Fin p.labels.size → ℤ) :
    (∑ v, ∑ u ∈ Finset.Iio v,
        p.coefficientsAtRay x u * p.coefficientsAtRay x v * rayDet p.fan.rays[u] p.fan.rays[v]) =
      ∑ j, ∑ i with p.labels[i] < p.labels[j], x i * x j * rayDet (p.charge i) (p.charge j) := by
  rw [← Finset.sum_fiberwise Finset.univ (fun j : Fin p.labels.size => p.labels[j])
    (fun j => ∑ i with p.labels[i] < p.labels[j], x i * x j * rayDet (p.charge i) (p.charge j))]
  apply Finset.sum_congr rfl
  intro v _
  let atRay (u : Fin p.fan.rays.size) := Finset.univ.filter (fun i : Fin p.labels.size => p.labels[i] = u)
  calc
    _ = ∑ u ∈ Finset.Iio v, ∑ j ∈ atRay v, ∑ i ∈ atRay u, x i * x j * rayDet (p.charge i) (p.charge j) := by
      apply Finset.sum_congr rfl
      intro u _
      simp only [coefficientsAtRay, Finset.mul_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro j hj
      apply Finset.sum_congr rfl
      intro i hi
      rw [show p.charge i = p.fan.rays[u] from congrArg (fun k : Fin p.fan.rays.size => p.fan.rays[k])
          (Finset.mem_filter.mp hi).2,
        show p.charge j = p.fan.rays[v] from congrArg (fun k : Fin p.fan.rays.size => p.fan.rays[k])
          (Finset.mem_filter.mp hj).2]
    _ = ∑ j ∈ atRay v, ∑ i with p.labels[i] < p.labels[j], x i * x j * rayDet (p.charge i) (p.charge j) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j hj
      have label : p.labels[j] = v := (Finset.mem_filter.mp hj).2
      let smaller := Finset.univ.filter (fun i : Fin p.labels.size => p.labels[i] < v)
      let term (i : Fin p.labels.size) := x i * x j * rayDet (p.charge i) (p.charge j)
      have grouped := Finset.sum_fiberwise_of_maps_to
        (s := smaller) (t := Finset.Iio v) (g := fun i => p.labels[i])
        (fun i hi => Finset.mem_Iio.mpr (Finset.mem_filter.mp hi).2) term
      rw [label]
      refine Eq.trans ?_ grouped
      apply Finset.sum_congr rfl
      intro u hu
      congr 1
      ext i
      simp only [atRay, smaller, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h => ⟨h ▸ Finset.mem_Iio.mp hu, h⟩, And.right⟩

/-- The intersection square of a charge-kernel vector is the sum over pairs
of labels in positive cyclic ray order, minus the sum of the coefficient squares.
Pairs supported on the same ray contribute zero. -/
theorem Boundary.Coordinates.chargeKernelEquiv_square {p : PresentationShape} {d : ℕ} {data : Boundary.Coordinates p d}
    (checked : Boundary.coordinates p = .ok ⟨d, data⟩)
    (x : (chargeMap p.charge).ker) :
    let y := ((Boundary.Coordinates.chargeKernelEquiv checked) x).val
    data.gram.toBilin' y y =
      (∑ j, ∑ i with p.labels[i] < p.labels[j],
        x.val i * x.val j * rayDet (p.charge i) (p.charge j)) - ∑ i, x.val i ^ 2 := by
  dsimp only
  rw [← data.pairing, Boundary.Coordinates.chargeKernelEquiv_embedding checked]
  unfold PresentationShape.orthogonalChargeRepresentative
  rw [p.fan.beta_square _ (p.coefficientsAtRay x.val)
    ((p.sum_coefficientsAtRay x.val).trans x.property), p.sum_ordered_charge_pairs]

/-- A common divisor of the charge minors gives the negative sum of squares
as the intersection norm modulo that divisor. -/
theorem Boundary.Coordinates.chargeKernelEquiv_square_mod {p : PresentationShape} {d : ℕ} {data : Boundary.Coordinates p d}
    (checked : Boundary.coordinates p = .ok ⟨d, data⟩)
    (x : (chargeMap p.charge).ker) (modulus : ℤ)
    (divides : ∀ i j, modulus ∣ rayDet (p.charge i) (p.charge j)) :
    let y := ((Boundary.Coordinates.chargeKernelEquiv checked) x).val
    Int.ModEq modulus (- ∑ i, x.val i ^ 2) (data.gram.toBilin' y y) := by
  dsimp only
  rw [Boundary.Coordinates.chargeKernelEquiv_square checked, Int.modEq_iff_dvd]
  simp only [sub_neg_eq_add, sub_add_cancel]
  exact Finset.dvd_sum fun j _ => Finset.dvd_sum fun i _ => (divides i j).mul_left _

end ClusterFactorization
