/-
Copyright (c) 2026 The ClusterFactorization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ClusterFactorization contributors
-/

module

public import ClusterFactorization.Geometry.Toric.Algebraic.Lattice.Boundary.Basic
public import ClusterFactorization.Geometry.Toric.Algebraic.Lattice.Intersection
public import ClusterFactorization.Geometry.Toric.Algebraic.Fan.Marked.Contraction

/-! # Reflection of a marked fan and its auxiliary lattice -/

public section

namespace ClusterFactorization.PresentationShape

/-- Transport a presentation along the reflected ray order. Its fan and labels determine the indexed generators. -/
@[expose] def reflectedPresentation (p : PresentationShape) (f : Fan) (size : p.fan.rays.size = f.rays.size) (_rays : f.rays = p.fan.reflectedRays) : PresentationShape :=
  haveI := p.offset.neZero
  let lift := Fin.reflectIndices size
  let reflected := p.history.reflect
  ⟨f, p.labels.map lift, p.n, reflected.cycle, reflected.history,
    reflected.length_eq.trans (p.cycle_length.trans size), lift p.offset⟩

theorem reflectedPresentation_reverseInsertions (p : PresentationShape) (f : Fan)
    (size : p.fan.rays.size = f.rays.size) (rays : f.rays = p.fan.reflectedRays) :
    (p.reflectedPresentation f size rays).history.reverseInsertions = p.history.reflect.history.reverseInsertions := by
  rfl

/-- Each reflected interior label keeps its index and its charge is the reflected vector. -/
theorem reflectedPresentation_charge (p : PresentationShape) (f : Fan)
    (size : p.fan.rays.size = f.rays.size) (rays : f.rays = p.fan.reflectedRays)
    (i : Fin (p.reflectedPresentation f size rays).labels.size) :
    (p.reflectedPresentation f size rays).charge i = Fan.reflectRay (p.charge (finCongr Array.size_map i)) := by
  have := p.offset.neZero
  let q := p.reflectedPresentation f size rays
  let labels : Fin q.labels.size ≃ Fin p.labels.size := finCongr Array.size_map
  have label : q.labels[i] = Fin.reflectIndices size p.labels[labels i] := Array.getElem_map _ _
  unfold PresentationShape.charge
  -- The transported presentation has `f` as its underlying fan.
  change f.rays[q.labels[i]] = _
  rw [label]
  exact p.fan.reflectedRays_at size rays p.labels[labels i]

/-- Reflection preserves the existence of two independent charges. -/
theorem reflectedPresentation_hasRankTwoCharges (p : PresentationShape) (f : Fan)
    (size : p.fan.rays.size = f.rays.size) (rays : f.rays = p.fan.reflectedRays)
    (charges : p.HasRankTwoCharges) : (p.reflectedPresentation f size rays).HasRankTwoCharges := by
  let q := p.reflectedPresentation f size rays
  let labels : Fin q.labels.size ≃ Fin p.labels.size := finCongr Array.size_map
  have charge (i : Fin q.labels.size) : q.charge i = Fan.reflectRay (p.charge (labels i)) :=
    p.reflectedPresentation_charge f size rays i
  obtain ⟨i, j, independent⟩ := (p.hasRankTwoCharges_iff).mp charges
  apply q.hasRankTwoCharges_iff.mpr
  refine ⟨labels.symm i, labels.symm j, ?_⟩
  rw [charge, charge, Equiv.apply_symm_apply, Equiv.apply_symm_apply, rayDet_reflectRay]
  exact neg_ne_zero.mpr independent

private def reflectedGeneratorIndex (p : PresentationShape) (f : Fan)
    (size : p.fan.rays.size = f.rays.size) (rays : f.rays = p.fan.reflectedRays) :
    let q := p.reflectedPresentation f size rays
    (Fin q.fan.rays.size ⊕ Fin q.labels.size) ≃ (Fin p.fan.rays.size ⊕ Fin p.labels.size) :=
  haveI := p.offset.neZero
  (Fin.reflectIndices size).symm.sumCongr (finCongr Array.size_map)

/-- Pull back a reflected fan in the respective auxiliary bases. -/
def reflectedPullback (p : PresentationShape) (f : Fan)
    (size : p.fan.rays.size = f.rays.size) (rays : f.rays = p.fan.reflectedRays) :
    (p.reflectedPresentation f size rays).LatticeCoordinates →ₗ[ℤ] p.LatticeCoordinates :=
  Fan.reindexCoordinates (p.reflectedGeneratorIndex f size rays)

private theorem reflectedGeneratorIndex_kills (p : PresentationShape) (f : Fan)
    (size : p.fan.rays.size = f.rays.size) (rays : f.rays = p.fan.reflectedRays) (m : ℤ × ℤ) :
    let q := p.reflectedPresentation f size rays
    p.fan.reduce p.labels.size ((LinearEquiv.piCongrLeft' ℤ (fun _ => ℤ) (p.reflectedGeneratorIndex f size rays))
      (q.fan.characterRelations q.labels.size m)) = 0 := by
  let q := p.reflectedPresentation f size rays
  let _ := p.offset.neZero
  let _ : NeZero f.rays.size := size ▸ p.offset.neZero
  let forward := Fin.reflectIndices size
  let labels : Fin q.labels.size ≃ Fin p.labels.size := finCongr Array.size_map
  -- Expose the generator permutation and the new fan for the character-relation lemma.
  change p.fan.reduce p.labels.size ((LinearEquiv.piCongrLeft' ℤ (fun _ => ℤ) (forward.symm.sumCongr labels))
    (f.characterRelations q.labels.size m)) = 0
  rw [Fan.reindex_characterRelations_reflect forward labels (p.fan.reflectedRays_at size rays), p.fan.reduce_character]

private theorem reflectedGeneratorIndex_symm_kills (p : PresentationShape) (f : Fan)
    (size : p.fan.rays.size = f.rays.size) (rays : f.rays = p.fan.reflectedRays) (m : ℤ × ℤ) :
    let q := p.reflectedPresentation f size rays
    q.fan.reduce q.labels.size ((LinearEquiv.piCongrLeft' ℤ (fun _ => ℤ) (p.reflectedGeneratorIndex f size rays).symm)
      (p.fan.characterRelations p.labels.size m)) = 0 := by
  let q := p.reflectedPresentation f size rays
  let _ := p.offset.neZero
  let _ : NeZero f.rays.size := size ▸ p.offset.neZero
  let forward := Fin.reflectIndices size
  let labels : Fin q.labels.size ≃ Fin p.labels.size := finCongr Array.size_map
  -- The inverse permutation exchanges the source and reflected fan in the relation lemma.
  change f.reduce q.labels.size ((LinearEquiv.piCongrLeft' ℤ (fun _ => ℤ) (forward.symm.sumCongr labels).symm)
    (p.fan.characterRelations p.labels.size m)) = 0
  have h := Fan.reindex_characterRelations_reflect forward.symm labels.symm (p.fan.reflectedRays_back f size rays) m
  rw [Equiv.symm_symm] at h
  rw [Equiv.sumCongr_symm, Equiv.symm_symm, h, f.reduce_character]

/-- The pullback of a reflected marked fan is an equivalence of auxiliary lattices. -/
def reflectedPullbackEquiv (p : PresentationShape) (f : Fan)
    (size : p.fan.rays.size = f.rays.size) (rays : f.rays = p.fan.reflectedRays) :
    (p.reflectedPresentation f size rays).LatticeCoordinates ≃ₗ[ℤ] p.LatticeCoordinates :=
  Fan.reindexCoordinatesEquiv (p.reflectedGeneratorIndex f size rays)
    (reflectedGeneratorIndex_kills p f size rays) (reflectedGeneratorIndex_symm_kills p f size rays)

/-- The equivalence and linear map use the same generator reindexing. -/
@[simp] theorem reflectedPullbackEquiv_toLinearMap (p : PresentationShape) (f : Fan)
    (size : p.fan.rays.size = f.rays.size) (rays : f.rays = p.fan.reflectedRays) :
    (p.reflectedPullbackEquiv f size rays).toLinearMap = p.reflectedPullback f size rays := by
  unfold reflectedPullbackEquiv
  rfl

/-- The pullback of a reflected marked fan preserves the auxiliary intersection pairing. -/
theorem reflectedPullback_pairing (p : PresentationShape) (f : Fan)
    (size : p.fan.rays.size = f.rays.size) (rays : f.rays = p.fan.reflectedRays) :
    let q := p.reflectedPresentation f size rays
    ∀ x y, (p.fan.gram p.labels.size).toBilin' (p.reflectedPullback f size rays x)
      (p.reflectedPullback f size rays y) = (q.fan.gram q.labels.size).toBilin' x y := by
  let q := p.reflectedPresentation f size rays
  let _ := p.offset.neZero
  let _ : NeZero f.rays.size := size ▸ p.offset.neZero
  let forward := Fin.reflectIndices size
  let labels : Fin q.labels.size ≃ Fin p.labels.size := finCongr Array.size_map
  have frame (i : Fin f.rays.size) :
      forward.symm (finRotate _ i) = (finRotate _).symm (forward.symm i) := by
    -- State the inverse permutation explicitly to apply the cyclic successor law.
    change (Fin.reflectIndices size).symm (finRotate _ i) = _
    rw [Fin.reflectIndices_symm, Fin.reflectIndices_succ]
  exact Fan.reindexCoordinates_pairing (p.reflectedGeneratorIndex f size rays)
    (Fan.fullGram_reflect forward.symm labels frame (p.fan.reflectedRays_back f size rays))

/-- Match each reflected boundary vertex to its original fan ray. -/
theorem reflectedPresentation_rayOfVertex (p : PresentationShape) (f : Fan) (size : p.fan.rays.size = f.rays.size) (rays : f.rays = p.fan.reflectedRays)
    (i : Fin p.history.reflect.cycle.vertices.length) :
    haveI := p.offset.neZero
    (p.reflectedPresentation f size rays).rayOfVertex i = Fin.reflectIndices size (p.rayOfVertex (p.history.reflect.indices i)) := by
  let r := p.history.reflect
  let q := p.reflectedPresentation f size rays
  let _ := p.offset.neZero
  let _ : NeZero q.cycle.vertices.length := ⟨q.cycle.positive_length.ne'⟩
  exact Fin.reflectIndices_cycleIndices p.cycle_length q.cycle_length size r.length_eq p.offset i

/-- Reflection maps every contraction ray and preserves their order. -/
theorem reflectedPresentation_contractionRays (p : PresentationShape) (f : Fan)
    (size : p.fan.rays.size = f.rays.size) (rays : f.rays = p.fan.reflectedRays) :
    (p.reflectedPresentation f size rays).contractionRays = p.contractionRays.map Fan.reflectRay := by
  apply contractionRays_map_of_reindex p.history.reflect.indices Fan.reflectRay
  · rw [p.reflectedPresentation_reverseInsertions, p.history.reflect_reverseInsertions, List.map_map]
    exact List.map_congr_left (fun _ _ => rfl)
  · intro i inserted
    exact (congrArg Boundary.Vertex.id (p.history.reflect_vertices_at i)).trans
      (Boundary.History.reflectId_ge inserted)
  · intro i
    exact (congrArg (fun j : Fin f.rays.size => f.rays[j])
      (p.reflectedPresentation_rayOfVertex f size rays i)).trans
      (p.fan.reflectedRays_at size rays (p.rayOfVertex (p.history.reflect.indices i)))

/-- The reflected pullback sends a toric generator to the matching original ray. -/
theorem reflectedPullback_toric (p : PresentationShape) (f : Fan) (size : p.fan.rays.size = f.rays.size)
    (rays : f.rays = p.fan.reflectedRays)
    (i : Fin f.rays.size) :
    haveI := p.offset.neZero
    let q := p.reflectedPresentation f size rays
    p.reflectedPullback f size rays (f.toricBoundary q.labels.size i) =
      p.fan.toricBoundary p.labels.size ((Fin.reflectIndices size).symm i) := by
  let q := p.reflectedPresentation f size rays
  have := p.offset.neZero
  let go := Fin.reflectIndices size
  let labels : Fin q.labels.size ≃ Fin p.labels.size := finCongr Array.size_map
  let e := go.symm.sumCongr labels
  -- The quotient formula acts on reindexed free generators before reduction.
  change Fan.reindexCoordinates e (f.toricBoundary q.labels.size i) = _
  rw [Fan.toricBoundary_eq_reduce, Fan.reindexCoordinates_reduce e (reflectedGeneratorIndex_kills p f size rays),
    LinearEquiv.piCongrLeft'_single]
  exact (Fan.toricBoundary_eq_reduce _ _ _).symm

/-- The reflected pullback keeps the original interior label index. -/
theorem reflectedPullback_exceptional (p : PresentationShape) (f : Fan) (size : p.fan.rays.size = f.rays.size) (rays : f.rays = p.fan.reflectedRays)
    (i : Fin (p.reflectedPresentation f size rays).labels.size) :
    p.reflectedPullback f size rays ((p.reflectedPresentation f size rays).exceptional i) =
      p.exceptional (finCongr Array.size_map i) := by
  unfold reflectedPullback PresentationShape.exceptional
  rw [Fan.reindexCoordinates_single]
  exact p.fan.reduce_exceptional_unit _ _

/-- Applying the marked reflection twice restores the presentation. -/
theorem reflectedPresentation_twice (p : PresentationShape) (f : Fan)
    (size : p.fan.rays.size = f.rays.size) (rays : f.rays = p.fan.reflectedRays) :
    (p.reflectedPresentation f size rays).reflectedPresentation p.fan size.symm (p.fan.reflectedRays_twice size rays).symm = p := by
  let q := p.reflectedPresentation f size rays
  have := p.offset.neZero
  have : NeZero f.rays.size := size ▸ p.offset.neZero
  let forward := Fin.reflectIndices size
  let back := Fin.reflectIndices size.symm
  have restore (i : Fin p.fan.rays.size) : back (forward i) = i := by
    change Fin.reflectIndices size.symm (forward i) = _
    rw [← Fin.reflectIndices_symm size, Equiv.symm_apply_apply]
  have labels : (p.labels.map forward).map back = p.labels := by
    rw [Array.map_map]
    simp [Function.comp_def, restore]
  -- Expand the two reflections to compare their labels, history, and origin separately.
  change (⟨p.fan, (p.labels.map forward).map back, p.n, q.history.reflect.cycle, q.history.reflect.history,
    _, back (forward p.offset)⟩ : PresentationShape) = p
  rw [labels, restore p.offset]
  exact eq_of_restored_history p _ _ p.history.reflect_reflect

private theorem reflectedGeneratorIndex_twice (p : PresentationShape) (f : Fan)
    (size : p.fan.rays.size = f.rays.size) (rays : f.rays = p.fan.reflectedRays) :
    HEq ((p.reflectedPresentation f size rays).reflectedGeneratorIndex p.fan size.symm (p.fan.reflectedRays_twice size rays).symm)
      (p.reflectedGeneratorIndex f size rays).symm := by
  let q := p.reflectedPresentation f size rays
  have := p.offset.neZero
  have : NeZero f.rays.size := size ▸ p.offset.neZero
  let forward := Fin.reflectIndices size
  let back := Fin.reflectIndices size.symm
  have inverse : back.symm = forward := Fin.reflectIndices_symm size.symm
  have equalLabels : (q.reflectedPresentation p.fan size.symm (p.fan.reflectedRays_twice size rays).symm).labels.size = p.labels.size :=
    congrArg (fun t : PresentationShape => t.labels.size) (p.reflectedPresentation_twice f size rays)
  have compare {n : ℕ} (same : n = p.labels.size) (reindex : n = q.labels.size) :
      HEq (back.symm.sumCongr (finCongr reindex))
        (forward.symm.sumCongr (finCongr (Array.size_map :
          q.labels.size = p.labels.size))).symm := by
    subst n
    apply heq_of_eq
    rw [Equiv.sumCongr_symm, Equiv.symm_symm, inverse]
    rfl
  exact compare equalLabels Array.size_map

/-- The second reflection pulls back by the inverse of the first reflection's lattice equivalence. -/
theorem reflectedPullback_twice (p : PresentationShape) (f : Fan)
    (size : p.fan.rays.size = f.rays.size) (rays : f.rays = p.fan.reflectedRays) :
    HEq ((p.reflectedPresentation f size rays).reflectedPullback p.fan size.symm
      (p.fan.reflectedRays_twice size rays).symm) (p.reflectedPullbackEquiv f size rays).symm.toLinearMap := by
  let q := p.reflectedPresentation f size rays
  let index := reflectedGeneratorIndex p f size rays
  have reindex (b : PresentationShape) (same : b = p)
      (e : (Fin b.fan.rays.size ⊕ Fin b.labels.size) ≃ (Fin q.fan.rays.size ⊕ Fin q.labels.size))
      (inverse : HEq e index.symm) :
      HEq (Fan.reindexCoordinates e : b.LatticeCoordinates →ₗ[ℤ] q.LatticeCoordinates)
        (p.reflectedPullbackEquiv f size rays).symm.toLinearMap := by
    subst b
    rw [eq_of_heq inverse]
    unfold reflectedPullbackEquiv
    rfl
  unfold reflectedPullback
  exact reindex _ (p.reflectedPresentation_twice f size rays) _ (reflectedGeneratorIndex_twice p f size rays)

end ClusterFactorization.PresentationShape
