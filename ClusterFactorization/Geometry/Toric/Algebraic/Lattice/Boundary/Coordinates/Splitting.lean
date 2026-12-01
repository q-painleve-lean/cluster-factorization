/-
Copyright (c) 2026 The ClusterFactorization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ClusterFactorization contributors
-/

module

public import ClusterFactorization.Geometry.Toric.Algebraic.Lattice.Boundary.Coordinates.Contraction

/-! # Orthogonal coordinates before and after boundary contraction -/

public section

namespace ClusterFactorization.Boundary

namespace Coordinates

variable {p : PresentationShape} {d : ℕ} (s : Coordinates p d)

private abbrev auxiliaryPairing (p : PresentationShape) := (p.fan.gram p.labels.size).toBilin'

/-- The total-transform classes form a negative unit basis for the removed summand. -/
theorem exceptional_pairing (i j : Fin s.exceptional.length) :
    (p.fan.gram p.labels.size).toBilin' s.exceptional[i].2 s.exceptional[j].2 =
      if i = j then -1 else 0 := by
  rcases lt_trichotomy i j with before | same | after
  · rw [ite_eq_right before.ne]
    exact s.exceptional_pairs.rel_getElem_of_lt i.isLt j.isLt before
  · subst j
    rw [ite_eq_left rfl]
    exact s.exceptional_squares _ (List.getElem_mem i.isLt)
  · rw [ite_eq_right after.ne']
    have symm := Matrix.isSymm_toBilin'_iff_isSymm.mpr (p.fan.gram_isSymm p.labels.size)
    exact (symm.eq _ _).trans (s.exceptional_pairs.rel_getElem_of_lt j.isLt i.isLt after)

private def splitForward : p.LatticeCoordinates →ₗ[ℤ] (Fin d → ℤ) × (Fin s.exceptional.length → ℤ) :=
  s.projection.prod (LinearMap.pi fun i => -(auxiliaryPairing p).flip s.exceptional[i].2)

private def splitInverse (x : (Fin d → ℤ) × (Fin s.exceptional.length → ℤ)) : p.LatticeCoordinates :=
  s.embedding x.1 + ∑ i : Fin s.exceptional.length, x.2 i • s.exceptional[i].2

private theorem split_left_inverse (x : p.LatticeCoordinates) : s.splitInverse (s.splitForward x) = x := by
  change s.embedding (s.projection x) + ∑ i : Fin s.exceptional.length,
    (-(auxiliaryPairing p) x s.exceptional[i].2) • s.exceptional[i].2 = x
  rw [s.decomposition]
  simp only [neg_smul, Finset.sum_neg_distrib]
  rw [← List.ofFn_getElem_eq_map, List.sum_ofFn]
  exact add_neg_cancel_right _ _

private theorem split_right_inverse (x : (Fin d → ℤ) × (Fin s.exceptional.length → ℤ)) :
    s.splitForward (s.splitInverse x) = x := by
  apply Prod.ext
  · change s.projection (s.embedding x.1 + ∑ i : Fin s.exceptional.length, x.2 i • s.exceptional[i].2) = x.1
    rw [map_add, s.project_embed, map_sum]
    have vanishes (i : Fin s.exceptional.length) :
        s.projection (x.2 i • s.exceptional[i].2) = 0 := by
      rw [map_smul]
      exact (congrArg (x.2 i • ·) (s.projection_exceptional _ (List.getElem_mem i.isLt))).trans (smul_zero _)
    simp only [vanishes, Finset.sum_const_zero, add_zero]
  · funext j
    let pair := (auxiliaryPairing p).flip s.exceptional[j].2
    change -pair (s.embedding x.1 + ∑ i : Fin s.exceptional.length, x.2 i • s.exceptional[i].2) = x.2 j
    have zero : pair (s.embedding x.1) = 0 := s.orthogonal _ (List.getElem_mem j.isLt) x.1
    rw [map_add, zero, zero_add, map_sum, Finset.sum_eq_single j]
    · rw [map_smul]
      have one : pair s.exceptional[j].2 = -1 :=
        s.exceptional_squares _ (List.getElem_mem j.isLt)
      rw [one, smul_eq_mul, mul_neg_one, neg_neg]
    · intro i _ different
      rw [map_smul]
      have zero : pair s.exceptional[i].2 = 0 := by
        exact (s.exceptional_pairing i j).trans (ite_eq_right different)
      rw [zero, smul_zero]
    · simp

/-- Split the auxiliary lattice into the contracted coordinates and the integer coordinates
on the ordered total-transform classes. -/
def orthogonalCoordinates : p.LatticeCoordinates ≃ₗ[ℤ] (Fin d → ℤ) × (Fin s.exceptional.length → ℤ) :=
  { toLinearMap := s.splitForward
    invFun := s.splitInverse
    left_inv := s.split_left_inverse
    right_inv := s.split_right_inverse }

@[simp] theorem orthogonalCoordinates_fst (x : p.LatticeCoordinates) :
    (s.orthogonalCoordinates x).1 = s.projection x := by
  rfl

@[simp] theorem orthogonalCoordinates_snd (x : p.LatticeCoordinates) (i : Fin s.exceptional.length) :
    (s.orthogonalCoordinates x).2 i = -(p.fan.gram p.labels.size).toBilin' x s.exceptional[i].2 := by
  rfl

/-- The inverse uses the known embedding and the chosen coefficients on the removed summand. -/
theorem orthogonalCoordinates_symm_apply (x : (Fin d → ℤ) × (Fin s.exceptional.length → ℤ)) :
    s.orthogonalCoordinates.symm x = s.embedding x.1 + ∑ i : Fin s.exceptional.length, x.2 i • s.exceptional[i].2 := by
  rfl

/-- Embedding a contracted coordinate gives zero on every exceptional coordinate. -/
@[simp] theorem orthogonalCoordinates_embedding (x : Fin d → ℤ) :
    s.orthogonalCoordinates (s.embedding x) = (x, 0) := by
  apply Prod.ext
  · rw [s.orthogonalCoordinates_fst, s.project_embed]
  · funext i
    rw [s.orthogonalCoordinates_snd]
    exact (congrArg Neg.neg (s.orthogonal _ (List.getElem_mem i.isLt) x)).trans neg_zero

/-- The intersection form in the split coordinates is the contracted Gram form minus the
ordinary dot product on the removed exceptional coordinates. -/
theorem orthogonalCoordinates_pairing (x y : p.LatticeCoordinates) :
    (p.fan.gram p.labels.size).toBilin' x y =
      s.gram.toBilin' (s.orthogonalCoordinates x).1 (s.orthogonalCoordinates y).1 -
        ∑ i : Fin s.exceptional.length, (s.orthogonalCoordinates x).2 i * (s.orthogonalCoordinates y).2 i := by
  conv_lhs =>
    rw [← s.orthogonalCoordinates.symm_apply_apply y, s.orthogonalCoordinates_symm_apply]
  let pair := auxiliaryPairing p x
  change pair (s.embedding (s.orthogonalCoordinates y).1 + ∑ i : Fin s.exceptional.length,
    (s.orthogonalCoordinates y).2 i • s.exceptional[i].2) = _
  rw [map_add, map_sum]
  have main : pair (s.embedding (s.orthogonalCoordinates y).1) =
      s.gram.toBilin' (s.orthogonalCoordinates x).1 (s.orthogonalCoordinates y).1 :=
    s.projection_pairing x _
  rw [main, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul, smul_eq_mul, s.orthogonalCoordinates_snd x i, neg_mul, neg_neg]
  exact mul_comm _ _

/-- Extend a map of contracted coordinates by a permutation of the exceptional basis. -/
def extendByExceptional {q : PresentationShape} {e : ℕ} (t : Coordinates q e)
    (minimal : (Fin e → ℤ) ≃ₗ[ℤ] (Fin d → ℤ)) (exceptionals : Fin t.exceptional.length ≃ Fin s.exceptional.length) :
    q.LatticeCoordinates ≃ₗ[ℤ] p.LatticeCoordinates :=
  t.orthogonalCoordinates.trans ((minimal.prodCongr (LinearEquiv.piCongrLeft' ℤ (fun _ => ℤ) exceptionals)).trans
    s.orthogonalCoordinates.symm)

@[simp] theorem orthogonalCoordinates_extendByExceptional {q : PresentationShape} {e : ℕ} (t : Coordinates q e)
    (minimal : (Fin e → ℤ) ≃ₗ[ℤ] (Fin d → ℤ)) (exceptionals : Fin t.exceptional.length ≃ Fin s.exceptional.length)
    (x : q.LatticeCoordinates) :
    s.orthogonalCoordinates (s.extendByExceptional t minimal exceptionals x) =
      (minimal (t.orthogonalCoordinates x).1, (t.orthogonalCoordinates x).2 ∘ exceptionals.symm) := by
  unfold extendByExceptional
  rw [LinearEquiv.trans_apply, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]
  rfl

/-- The extension projects to the prescribed map of the contracted lattices. -/
theorem projection_extendByExceptional {q : PresentationShape} {e : ℕ} (t : Coordinates q e)
    (minimal : (Fin e → ℤ) ≃ₗ[ℤ] (Fin d → ℤ))
    (exceptionals : Fin t.exceptional.length ≃ Fin s.exceptional.length) (x : q.LatticeCoordinates) :
    s.projection (s.extendByExceptional t minimal exceptionals x) = minimal (t.projection x) := by
  simpa only [s.orthogonalCoordinates_fst, t.orthogonalCoordinates_fst] using
    congrArg Prod.fst (s.orthogonalCoordinates_extendByExceptional t minimal exceptionals x)

/-- On the embedded minimal lattice the orthogonal extension is the prescribed map. -/
theorem extendByExceptional_embedding {q : PresentationShape} {e : ℕ} (t : Coordinates q e)
    (minimal : (Fin e → ℤ) ≃ₗ[ℤ] (Fin d → ℤ)) (exceptionals : Fin t.exceptional.length ≃ Fin s.exceptional.length)
    (x : Fin e → ℤ) :
    s.extendByExceptional t minimal exceptionals (t.embedding x) = s.embedding (minimal x) := by
  apply s.orthogonalCoordinates.injective
  rw [s.orthogonalCoordinates_extendByExceptional, t.orthogonalCoordinates_embedding, s.orthogonalCoordinates_embedding]
  rfl

/-- A form-preserving minimal map extends to an auxiliary isometry. -/
theorem extendByExceptional_pairing {q : PresentationShape} {e : ℕ} (t : Coordinates q e)
    (minimal : (Fin e → ℤ) ≃ₗ[ℤ] (Fin d → ℤ)) (exceptionals : Fin t.exceptional.length ≃ Fin s.exceptional.length)
    (isometry : ∀ u v, s.gram.toBilin' (minimal u) (minimal v) = t.gram.toBilin' u v)
    (x y : q.LatticeCoordinates) :
    (p.fan.gram p.labels.size).toBilin' (s.extendByExceptional t minimal exceptionals x)
      (s.extendByExceptional t minimal exceptionals y) = (q.fan.gram q.labels.size).toBilin' x y := by
  rw [s.orthogonalCoordinates_pairing, t.orthogonalCoordinates_pairing,
    s.orthogonalCoordinates_extendByExceptional, s.orthogonalCoordinates_extendByExceptional]
  simp only [isometry, Function.comp_apply]
  rw [Equiv.sum_comp exceptionals.symm (fun i => (t.orthogonalCoordinates x).2 i * (t.orthogonalCoordinates y).2 i)]

end Coordinates

end ClusterFactorization.Boundary
