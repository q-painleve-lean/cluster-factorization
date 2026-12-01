/-
Copyright (c) 2026 The ClusterFactorization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ClusterFactorization contributors
-/

module

public import ClusterFactorization.Geometry.Toric.Algebraic.Fan.StarSubdivision.Shear
public import ClusterFactorization.Geometry.Toric.Algebraic.Fan.Marked.Contraction
public import ClusterFactorization.Algebra.Cluster.ExchangeMatrix.Charges.Shear

/-!
# Mutation of a decorated fan

With both rays of the shear axis present, the fan is transported in
the same cyclic indexing. The chosen label moves to the opposite ray.
-/

public section

namespace ClusterFactorization.PresentationShape

/-- Failed conditions when executing a fan mutation. -/
inductive MutationError
  | missingOppositeRay
  | invalidShearedFan (error : Fan.InputError)
  deriving DecidableEq, Repr

/-- A mutation with its boundary and label correspondences. -/
structure MutationResult (p : PresentationShape) (k : Fin p.labels.size) where
  shape : PresentationShape
  rays_eq : shape.fan.rays = p.fan.rays.map (shearRay (p.charge k))
  labels_size : shape.labels.size = p.labels.size
  charges_eq : ∀ i, shape.charge (finCongr labels_size.symm i) = mutateCharges p.charge k i
  n_eq : shape.n = p.n
  cycle_eq : HEq shape.cycle p.cycle
  history_eq : HEq shape.history p.history
  offset_eq : shape.offset.val = p.offset.val

/-- Every unselected label remains on the same cyclic ray position. -/
theorem MutationResult.otherLabel_eq {p : PresentationShape} {k : Fin p.labels.size}
    (r : MutationResult p k) (i : Fin p.labels.size) (other : i ≠ k) :
    r.shape.labels[finCongr r.labels_size.symm i] =
      finCongr (by rw [r.rays_eq, Array.size_map]) p.labels[i] := by
  apply r.shape.fan.ray_index_injective
  change r.shape.charge (finCongr r.labels_size.symm i) = _
  rw [r.charges_eq, mutateCharges_apply, ite_eq_right other]
  exact (p.fan.shear_ray_at r.shape.fan (p.charge k) r.rays_eq p.labels[i]).symm

private theorem vertexList_of_heq {n m : ℕ} {a : Boundary.Cycle n} {b : Boundary.Cycle m}
    (h : n = m) (he : HEq a b) : a.vertices = b.vertices := by
  cases h
  cases eq_of_heq he
  rfl

private theorem reverseInsertions_of_heq {n m : ℕ} {a : Boundary.Cycle n} {b : Boundary.Cycle m}
    {A : Boundary.History n a} {B : Boundary.History m b}
    (h : n = m) (he : HEq a b) (hh : HEq A B) :
    A.reverseInsertions = B.reverseInsertions := by
  cases h
  cases eq_of_heq he
  cases eq_of_heq hh
  rfl

/-- The full list of marked vertices is unchanged by mutation. -/
theorem MutationResult.vertices_eq {p : PresentationShape} {k : Fin p.labels.size}
    (r : MutationResult p k) : r.shape.cycle.vertices = p.cycle.vertices :=
  vertexList_of_heq r.n_eq r.cycle_eq

/-- The node history for the successive marked contractions is unchanged by mutation. -/
theorem MutationResult.reverseInsertions_eq {p : PresentationShape} {k : Fin p.labels.size}
    (r : MutationResult p k) : r.shape.history.reverseInsertions = p.history.reverseInsertions :=
  reverseInsertions_of_heq r.n_eq r.cycle_eq r.history_eq

/-- A mutation preserves the length of the directed boundary. -/
theorem MutationResult.cycleSize_eq {p : PresentationShape} {k : Fin p.labels.size}
    (r : MutationResult p k) : r.shape.cycle.vertices.length = p.cycle.vertices.length := by
  rw [r.shape.cycle_length, p.cycle_length, r.rays_eq, Array.size_map]

/-- A mutation preserves the correspondence of cyclic boundary and fan positions. -/
theorem MutationResult.rayOfVertex_eq {p : PresentationShape} {k : Fin p.labels.size}
    (r : MutationResult p k) (i : Fin p.cycle.vertices.length) :
    r.shape.rayOfVertex (finCongr r.cycleSize_eq.symm i) =
      finCongr (by rw [r.rays_eq, Array.size_map]) (p.rayOfVertex i) := by
  apply Fin.ext
  have hs : r.shape.fan.rays.size = p.fan.rays.size := by rw [r.rays_eq, Array.size_map]
  simp only [PresentationShape.rayOfVertex_val, finCongr_apply, Fin.val_cast, r.offset_eq, hs]

/-- Mutation shears the contraction rays in their original order. -/
theorem MutationResult.contractionRays_eq {p : PresentationShape} {k : Fin p.labels.size}
    (r : MutationResult p k) :
    r.shape.contractionRays = p.contractionRays.map (shearRay (p.charge k)) := by
  apply contractionRays_map_of_history r.n_eq r.vertices_eq r.history_eq
  intro i
  have atRay := congrArg (fun j : Fin r.shape.fan.rays.size => r.shape.fan.rays[j]) (r.rayOfVertex_eq i)
  exact atRay.trans (p.fan.shear_ray_at r.shape.fan (p.charge k) r.rays_eq (p.rayOfVertex i))

/-- Execute the integer fan mutation and transport the label on the chosen ray. -/
def mutate (p : PresentationShape) (k : Fin p.labels.size) :
    Except MutationError (MutationResult p k) := do
  let v := p.charge k
  let positions := List.finRange p.fan.rays.size
  match hop : positions.find? (fun i => p.fan.rays[i] == -v) with
  | none => throw .missingOppositeRay
  | some opposite =>
    have hOpposite : p.fan.rays[opposite] = -v := by simpa using List.find?_some hop
    match hf : Fan.validate (p.fan.rays.map (shearRay v)) with
    | .error error => throw (.invalidShearedFan error)
    | .ok f =>
      have hrays := Fan.validate_rays hf
      have hsize : f.rays.size = p.fan.rays.size := by rw [hrays, Array.size_map]
      let lift := finCongr hsize.symm
      let labels := Array.ofFn fun i : Fin p.labels.size =>
        lift (if i = k then opposite else p.labels[i])
      let q : PresentationShape :=
        ⟨f, labels, p.n, p.cycle, p.history, p.cycle_length.trans hsize.symm, lift p.offset⟩
      have hlabels : labels.size = p.labels.size := Array.size_ofFn
      return ⟨q, hrays, hlabels, by
        intro i
        have hlabel : labels[(finCongr hlabels.symm i)] =
            lift (if i = k then opposite else p.labels[i]) := Array.getElem_ofFn _
        have hRay (j : Fin p.fan.rays.size) :
            f.rays[lift j] = shearRay v p.fan.rays[j] := by
          change f.rays[j.val]'(hsize.symm ▸ j.isLt) = _
          simp [hrays]
        change f.rays[labels[(finCongr hlabels.symm i)]] = _
        simp only [hlabel, hRay, mutateCharges_apply]
        split
        · rw [hOpposite, shearRay_opposite]
        · rfl, rfl, HEq.rfl, HEq.rfl, rfl⟩

/-- A certified sheared fan and the opposite ray are sufficient for the
computable mutation to succeed. -/
theorem mutate_succeeds (p : PresentationShape) (k : Fin p.labels.size)
    (hop : ∃ i : Fin p.fan.rays.size, p.fan.rays[i] = -p.charge k)
    (hs : IsSmoothCycle (p.fan.rays.map (shearRay (p.charge k)))) :
    ∃ r : MutationResult p k, p.mutate k = .ok r := by
  unfold mutate
  dsimp only
  split
  · rename_i h
    obtain ⟨i, hi⟩ := hop
    have hn := (List.find?_eq_none.mp h) i (List.mem_finRange _)
    simp [hi] at hn
  · split
    · rename_i h
      rw [Fan.validate_complete hs] at h
      contradiction
    · exact ⟨_, rfl⟩

/-- Execute the same mutation with its geometric checks already discharged. -/
def mutateCertified (p : PresentationShape) (k : Fin p.labels.size)
    (hop : ∃ i : Fin p.fan.rays.size, p.fan.rays[i] = -p.charge k)
    (hs : IsSmoothCycle (p.fan.rays.map (shearRay (p.charge k)))) :
    {r : MutationResult p k // p.mutate k = .ok r} :=
  match h : p.mutate k with
  | .ok r => ⟨r, rfl⟩
  | .error _ => False.elim (by
    obtain ⟨r, hr⟩ := p.mutate_succeeds k hop hs
    rw [h] at hr
    contradiction)

/-- Carry the refinement to the actual mutated presentation, with the same
chronological positions of its corner centers. -/
@[expose] def MutationResult.transportRefinement {p : PresentationShape} {k : Fin p.labels.size}
    (r : MutationResult p k) {f : Fan} (path : Fan.StarPath f p.fan) (base : Fan)
    (h : base.rays = f.rays.map (shearRay (p.charge k))) :
    { q : Fan.StarPath base r.shape.fan // q.edges = path.edges } := by
  let result := path.shear base (p.charge k) h
  have endpoint : result.fan = r.shape.fan := Fan.ext (result.rays_eq.trans r.rays_eq.symm)
  let pathAt := result.refinement.toEndpoint endpoint
  exact ⟨pathAt.val, pathAt.property.trans result.edges_eq⟩

/-- The selected charge remains independent of any charge which was transverse to it. -/
theorem MutationResult.hasRankTwoCharges {p : PresentationShape} {k : Fin p.labels.size}
    (r : MutationResult p k) (rankTwo : p.HasRankTwoCharges) : r.shape.HasRankTwoCharges := by
  let v := p.charge k
  let a := p.fan.rays[(finRotate p.fan.rays.size).symm p.labels[k]]
  have ha : rayDet a v = 1 := by
    simpa only [a, v, charge, Equiv.apply_symm_apply] using
      p.fan.smoothCycle.det_succ ((finRotate p.fan.rays.size).symm p.labels[k])
  have transverse : ∃ i, rayDet (p.charge i) v ≠ 0 := by
    obtain ⟨i, j, independent⟩ := (p.hasRankTwoCharges_iff).mp rankTwo
    by_contra! h
    have parallel (l : Fin p.labels.size) : p.charge l = rayDet a (p.charge l) • v := by
      have coords := Fan.determinant_coordinates a v (p.charge l) ha
      rw [h l, zero_smul, zero_add] at coords
      exact coords.symm
    apply independent
    conv_lhs => arg 1; rw [parallel i]
    conv_lhs => arg 2; rw [parallel j]
    rw [rayDet_smul_left, rayDet_smul_right, rayDet_self, mul_zero, mul_zero]
  obtain ⟨i, transverse⟩ := transverse
  have other : i ≠ k := fun eq => transverse (by subst i; exact rayDet_self _)
  let e := finCongr r.labels_size.symm
  apply r.shape.hasRankTwoCharges_iff.mpr
  refine ⟨e i, e k, ?_⟩
  have ith := r.charges_eq i
  have kth := r.charges_eq k
  rw [mutateCharges_apply, ite_eq_right other] at ith
  rw [mutateCharges_apply, ite_eq_left rfl] at kth
  rw [ith, kth, ← neg_one_zsmul (p.charge k), rayDet_smul_right, det_through_shear, neg_one_mul]
  exact neg_ne_zero.mpr transverse

end ClusterFactorization.PresentationShape
