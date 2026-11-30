/-
Copyright (c) 2026 The ClusterFactorization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ClusterFactorization contributors
-/

module

public import ClusterFactorization.Geometry.Toric.Algebraic.Lattice.Boundary.Coordinates.Contraction

/-! # Restriction of auxiliary isometries to contracted coordinates -/

public section

namespace ClusterFactorization.Boundary

/-- Test the action of an auxiliary map on the contracted basis and return the
matrix in the two independently computed coordinate systems. -/
def Coordinates.restrictionMatrix {p q : PresentationShape} {d e : ℕ}
    (s : Coordinates p d) (t : Coordinates q e)
    (J : q.LatticeCoordinates →ₗ[ℤ] p.LatticeCoordinates) : Option (Matrix (Fin d) (Fin e) ℤ) := do
  let sourceIndex := p.fan.coordinateIndex p.labels.size
  let targetIndex := q.fan.coordinateIndex q.labels.size
  let columns := Vector.ofFn fun i : Fin e =>
    let y := Vector.ofFn (t.embedding (Pi.single i (1 : ℤ)) ∘ targetIndex.symm)
    let x := Vector.ofFn (J (y.get ∘ targetIndex) ∘ sourceIndex.symm)
    let z := Vector.ofFn (s.projection (x.get ∘ sourceIndex))
    (x, z)
  if ∀ i : Fin e, s.embedding (columns.get i).2.get = (columns.get i).1.get ∘ sourceIndex then
    some (fun i j => (columns.get j).2.get i)
  else
    none

/-- The basis test is exact for an arbitrary integral matrix in the contracted coordinates. -/
theorem Coordinates.restrictionMatrix_eq_some {p q : PresentationShape} {d e : ℕ}
    (s : Coordinates p d) (t : Coordinates q e)
    (J : q.LatticeCoordinates →ₗ[ℤ] p.LatticeCoordinates) (A : Matrix (Fin d) (Fin e) ℤ) :
    s.restrictionMatrix t J = some A ↔ ∀ x, J (t.embedding x) = s.embedding (A.toLin' x) := by
  let M : Matrix (Fin d) (Fin e) ℤ := fun i j => s.projection (J (t.embedding (Pi.single j 1))) i
  simp only [Coordinates.restrictionMatrix, Vector.get_ofFn_eq, Function.comp_assoc,
    Equiv.symm_comp_self, Function.comp_id]
  change (if _ then some M else none) = some A ↔ _
  constructor
  · intro checked
    split at checked
    · rename_i contained
      obtain rfl := Option.some.inj checked
      have agree : J.comp t.embedding = s.embedding.comp M.toLin' := by
        apply (Pi.basisFun ℤ (Fin e)).ext
        intro j
        simp only [Pi.basisFun_apply, LinearMap.comp_apply, Matrix.toLin'_apply, Matrix.mulVec_single_one]
        exact (contained j).symm
      exact LinearMap.congr_fun agree
    · cases checked
  · intro agree
    have columns (j : Fin e) := agree (Pi.single j 1)
    have projected (j : Fin e) : s.projection (J (t.embedding (Pi.single j 1))) = A.col j := by
      rw [columns, s.project_embed, Matrix.toLin'_apply, Matrix.mulVec_single_one]
    have contained (j : Fin e) :
        s.embedding (s.projection (J (t.embedding (Pi.single j 1)))) = J (t.embedding (Pi.single j 1)) := by
      rw [projected, columns, Matrix.toLin'_apply, Matrix.mulVec_single_one]
    have entries : M = A := funext fun i => funext fun j => congrFun (projected j) i
    rw [ite_eq_left contained, entries]

private def Coordinates.restrictOrthogonal {p q : PresentationShape} {d e : ℕ}
    (s : Coordinates p d) (t : Coordinates q e)
    (L : q.LatticeCoordinates ≃ₗ[ℤ] p.LatticeCoordinates)
    (intoSource : ∀ x a, a ∈ s.exceptional →
      (p.fan.gram p.labels.size).toBilin' (L (t.embedding x)) a.2 = 0)
    (intoTarget : ∀ x a, a ∈ t.exceptional →
      (q.fan.gram q.labels.size).toBilin' (L.symm (s.embedding x)) a.2 = 0) :
    { g : (Fin e → ℤ) ≃ₗ[ℤ] (Fin d → ℤ) // ∀ x, s.embedding (g x) = L (t.embedding x) } := by
  let forward := s.projection.comp (L.toLinearMap.comp t.embedding)
  let inverse := t.projection.comp (L.symm.toLinearMap.comp s.embedding)
  have forward_eq (x : Fin e → ℤ) : forward x = s.projection (L (t.embedding x)) := by
    rfl
  have inverse_eq (x : Fin d → ℤ) : inverse x = t.projection (L.symm (s.embedding x)) := by
    rfl
  have hforward (x : Fin e → ℤ) : s.embedding (forward x) = L (t.embedding x) := by
    rw [forward_eq]
    exact s.embedding_project_of_orthogonal _ (intoSource x)
  have hinverse (x : Fin d → ℤ) : t.embedding (inverse x) = L.symm (s.embedding x) := by
    rw [inverse_eq]
    exact t.embedding_project_of_orthogonal _ (intoTarget x)
  refine ⟨{ toLinearMap := forward, invFun := inverse, left_inv := ?_, right_inv := ?_ }, hforward⟩
  · intro x
    change inverse (forward x) = x
    rw [inverse_eq, hforward, LinearEquiv.symm_apply_apply, t.project_embed]
  · intro x
    change forward (inverse x) = x
    rw [forward_eq, hinverse, LinearEquiv.apply_symm_apply, s.project_embed]

private theorem Coordinates.orthogonal_exceptionalSpan {p : PresentationShape} {d : ℕ} (s : Coordinates p d)
    (x : Fin d → ℤ) {y : p.LatticeCoordinates} (hy : y ∈ s.exceptionalSpan) :
    (p.fan.gram p.labels.size).toBilin' (s.embedding x) y = 0 := by
  let pairing := (p.fan.gram p.labels.size).toBilin' (s.embedding x)
  apply LinearMap.mem_ker.mp
  have h : s.exceptionalSpan ≤ pairing.ker := by
    apply Submodule.span_le.mpr
    intro z hz
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hz
    exact LinearMap.mem_ker.mpr (s.orthogonal a ha x)
  exact h hy

/-- Transporting the span of the contracted classes suffices to restrict an auxiliary isometry
to the remaining integer coordinates. The bases are calculated separately on each side. -/
def Coordinates.restrictEquivalenceOfSpan {p q : PresentationShape} {d e : ℕ}
    (s : Coordinates p d) (t : Coordinates q e)
    (L : q.LatticeCoordinates ≃ₗ[ℤ] p.LatticeCoordinates)
    (isometry : ∀ x y, (p.fan.gram p.labels.size).toBilin' (L x) (L y) =
      (q.fan.gram q.labels.size).toBilin' x y)
    (spanEq : t.exceptionalSpan.map L.toLinearMap = s.exceptionalSpan) :
    { g : (Fin e → ℤ) ≃ₗ[ℤ] (Fin d → ℤ) // ∀ x, s.embedding (g x) = L (t.embedding x) } := by
  apply s.restrictOrthogonal t L
  · intro x a ha
    have mem := s.mem_exceptionalSpan ha
    rw [← spanEq, Submodule.mem_map] at mem
    obtain ⟨b, hb, eq⟩ := mem
    change L b = a.2 at eq
    rw [← eq, isometry]
    exact t.orthogonal_exceptionalSpan x hb
  · intro x a ha
    have mem : L a.2 ∈ s.exceptionalSpan := by
      rw [← spanEq, Submodule.mem_map]
      exact ⟨_, t.mem_exceptionalSpan ha, rfl⟩
    rw [← isometry, LinearEquiv.apply_symm_apply]
    exact s.orthogonal_exceptionalSpan x mem

/-- Projection in either presentation gives corresponding minimal coordinates when the contracted spans agree. -/
theorem Coordinates.restrictEquivalenceOfSpan_projection {p q : PresentationShape} {d e : ℕ}
    (s : Coordinates p d) (t : Coordinates q e)
    (L : q.LatticeCoordinates ≃ₗ[ℤ] p.LatticeCoordinates)
    (isometry : ∀ x y, (p.fan.gram p.labels.size).toBilin' (L x) (L y) =
      (q.fan.gram q.labels.size).toBilin' x y)
    (spanEq : t.exceptionalSpan.map L.toLinearMap = s.exceptionalSpan) (x : q.LatticeCoordinates) :
    (s.restrictEquivalenceOfSpan t L isometry spanEq).val (t.projection x) = s.projection (L x) := by
  let R := s.restrictEquivalenceOfSpan t L isometry spanEq
  change R.val (t.projection x) = _
  rw [← s.project_embed (R.val (t.projection x)), R.property]
  apply sub_eq_zero.mp
  rw [← map_sub, ← map_sub]
  apply LinearMap.mem_ker.mp
  rw [s.ker_projection]
  rw [← spanEq, Submodule.mem_map]
  exact ⟨_, t.embed_project_sub_mem_exceptionalSpan x, rfl⟩

/-- An auxiliary isometry matching the contracted classes restricts to a
computable equivalence of the remaining integer coordinate spaces. -/
def Coordinates.restrictEquivalence {p q : PresentationShape} {d e : ℕ}
    (s : Coordinates p d) (t : Coordinates q e)
    (L : q.LatticeCoordinates ≃ₗ[ℤ] p.LatticeCoordinates)
    (isometry : ∀ x y, (p.fan.gram p.labels.size).toBilin' (L x) (L y) =
      (q.fan.gram q.labels.size).toBilin' x y)
    (rename : ℕ → ℕ)
    (h : t.exceptional.map (Prod.map rename L) = s.exceptional) :
    { g : (Fin e → ℤ) ≃ₗ[ℤ] (Fin d → ℤ) // ∀ x, s.embedding (g x) = L (t.embedding x) } := by
  apply s.restrictEquivalenceOfSpan t L isometry
  rw [Coordinates.exceptionalSpan, Coordinates.exceptionalSpan, Submodule.map_span, ← h, List.map_map]
  congr 1
  ext y
  simp only [Set.mem_image, Set.mem_ofPred_eq, List.mem_map]
  constructor
  · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩
    exact ⟨a, ha, rfl⟩
  · rintro ⟨a, ha, rfl⟩
    exact ⟨a.2, ⟨a, ha, rfl⟩, rfl⟩

/-- Restriction preserves the intersection form in the remaining coordinates. -/
theorem Coordinates.restrictEquivalence_pairing {p q : PresentationShape} {d e : ℕ}
    (s : Coordinates p d) (t : Coordinates q e)
    (L : q.LatticeCoordinates ≃ₗ[ℤ] p.LatticeCoordinates)
    (isometry : ∀ x y, (p.fan.gram p.labels.size).toBilin' (L x) (L y) =
      (q.fan.gram q.labels.size).toBilin' x y)
    (rename : ℕ → ℕ)
    (h : t.exceptional.map (Prod.map rename L) = s.exceptional)
    (x y : Fin e → ℤ) :
    let R := (s.restrictEquivalence t L isometry rename h).val
    s.gram.toBilin' (R x) (R y) = t.gram.toBilin' x y := by
  let R := s.restrictEquivalence t L isometry rename h
  change s.gram.toBilin' (R.val x) (R.val y) = t.gram.toBilin' x y
  rw [← s.pairing, R.property, R.property, isometry, t.pairing]

/-- Adjoining an orthogonal contracted component does not change the remaining
lattice. Compute inverse coordinate maps in the two standard bases. -/
def Coordinates.extendEquivalence {p q : PresentationShape} {d : ℕ}
    (s : Coordinates p d) (t : Coordinates q d)
    (J : p.LatticeCoordinates →ₗ[ℤ] q.LatticeCoordinates)
    (P : q.LatticeCoordinates →ₗ[ℤ] p.LatticeCoordinates) (left : Function.LeftInverse P J)
    (isometry : ∀ x y, (q.fan.gram q.labels.size).toBilin' (J x) (J y) =
      (p.fan.gram p.labels.size).toBilin' x y)
    (node : ℕ × q.LatticeCoordinates)
    (orthogonal : ∀ x, (q.fan.gram q.labels.size).toBilin' (J x) node.2 = 0)
    (h : s.exceptional.map (Prod.map id J) ++ [node] = t.exceptional) :
    { g : (Fin d → ℤ) ≃ₗ[ℤ] (Fin d → ℤ) // ∀ x, t.embedding (g.symm x) = J (s.embedding x) } := by
  let expanded := J.cacheReindexed (p.fan.coordinateIndex p.labels.size) (q.fan.coordinateIndex q.labels.size)
  let contracted := P.cacheReindexed (q.fan.coordinateIndex q.labels.size) (p.fan.coordinateIndex p.labels.size)
  let forward := (t.projection.comp (expanded.comp s.embedding)).cache
  let project := (s.projection.comp (contracted.comp t.embedding)).cache
  have forward_eq (x : Fin d → ℤ) : forward x = t.projection (J (s.embedding x)) := by
    simp only [forward, expanded, LinearMap.cache_eq, LinearMap.cacheReindexed_eq, LinearMap.comp_apply]
  have project_eq (x : Fin d → ℤ) : project x = s.projection (P (t.embedding x)) := by
    simp only [project, contracted, LinearMap.cache_eq, LinearMap.cacheReindexed_eq, LinearMap.comp_apply]
  have hinclude (x : Fin d → ℤ) : t.embedding (forward x) = J (s.embedding x) := by
    rw [forward_eq]
    apply Coordinates.embedding_project_of_orthogonal
    intro b hb
    rw [← h, List.mem_append] at hb
    rcases hb with hold | hnew
    · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hold
      change (q.fan.gram q.labels.size).toBilin' (J (s.embedding x)) (J a.2) = 0
      rw [isometry]
      exact s.orthogonal a ha x
    · rw [List.mem_singleton] at hnew
      rw [hnew]
      exact orthogonal (s.embedding x)
  have hleft : Function.LeftInverse project forward := by
    intro x
    rw [project_eq, hinclude, left, s.project_embed]
  have hinj := Module.End.injective_of_surjective_fin hleft.surjective
  have hright : Function.RightInverse project forward := fun x => hinj (hleft (project x))
  exact ⟨{ toLinearMap := project, invFun := forward, left_inv := hright, right_inv := hleft }, hinclude⟩

end ClusterFactorization.Boundary
