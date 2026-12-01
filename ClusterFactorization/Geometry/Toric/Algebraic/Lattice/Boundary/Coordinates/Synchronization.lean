/-
Copyright (c) 2026 The ClusterFactorization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ClusterFactorization contributors
-/

module

public import ClusterFactorization.Geometry.Toric.Algebraic.Lattice.Boundary.Coordinates.Splitting
public import ClusterFactorization.Geometry.Toric.Algebraic.Lattice.Boundary.Coordinates.Quotient
public import ClusterFactorization.Combinatorics.Graph.Cycle.Addresses

/-! # Synchronization of contracted lattice coordinates -/

public section

namespace ClusterFactorization.Boundary

private theorem exceptional_count {p : PresentationShape} {d : ℕ} {data : Coordinates p d}
    (checked : coordinates p = .ok ⟨d, data⟩) :
    data.exceptional.length = p.history.addressed.splits.length := by
  have ids := (coordinates_exceptionalIds checked).trans p.history.reverseInsertions_ids
  simpa only [List.length_map] using congrArg List.length ids

private theorem exceptional_boundary_pairing {p : PresentationShape} {d : ℕ} {data : Coordinates p d}
    (checked : coordinates p = .ok ⟨d, data⟩)
    (i : Fin p.cycle.vertices.length) (k : Fin data.exceptional.length) :
      let a := p.history.addressed.splits[finCongr (exceptional_count checked) k].1
    (p.fan.gram p.labels.size).toBilin' (p.boundaryClass (p.rayOfVertex i)) data.exceptional[k].2 =
      a.boundaryPairing p.n (p.history.vertexAddressAt i) := by
  let entry := data.exceptional[k]
  let index := finCongr (exceptional_count checked) k
  let split := p.history.addressed.splits[index]
  obtain ⟨r, hr, id, incidence⟩ := coordinates_exceptionalIncidence checked entry (List.getElem_mem k.isLt)
  have ids := (coordinates_exceptionalIds checked).trans p.history.reverseInsertions_ids
  have sameId : entry.1 = split.2 := by
    have atIndex := List.getElem_of_eq ids (i := k.val) (by simpa only [List.length_map] using k.isLt)
    change data.exceptional[k.val].1 =
      (p.history.addressed.splits[k.val]'(by rw [← exceptional_count checked]; exact k.isLt)).2
    simpa only [List.getElem_map] using atIndex
  have eq : split = (split.1, r.insertedId) := Prod.ext rfl (sameId.symm.trans id)
  have recorded : (split.1, r.insertedId) ∈ p.history.addressed.splits := by
    rw [← eq]
    exact List.getElem_mem index.isLt
  exact (incidence i).trans (p.history.insertion_boundaryPairing hr recorded i)

private theorem history_projected_boundary {p q : PresentationShape} {d e : ℕ}
    {source : Coordinates p d} {target : Coordinates q e}
    (hs : coordinates p = .ok ⟨d, source⟩) (ht : coordinates q = .ok ⟨e, target⟩)
    (minimal : (Fin e → ℤ) ≃ₗ[ℤ] (Fin d → ℤ)) (base : q.n = p.n)
    (size : q.cycle.vertices.length = p.cycle.vertices.length)
    (leaves : q.history.addressed.leaves = p.history.addressed.leaves)
    (preserves : ∀ j, minimal (target.boundaryAt j) = source.boundaryAt (finCongr base j))
    (i : Fin q.cycle.vertices.length) :
    minimal (target.projection (q.boundaryClass (q.rayOfVertex i))) =
      source.projection (p.boundaryClass (p.rayOfVertex (finCongr size i))) := by
  let j := finCongr size i
  have tags := congrArg (List.map Address.minimalTail) leaves
  rw [q.history.addressed_minimalIds, p.history.addressed_minimalIds] at tags
  have tagsAt : q.cycle.vertices[i].minimalId q.n =
      p.cycle.vertices[j].minimalId p.n := by
    have atIndex := List.getElem_of_eq tags (i := i.val) (by simpa only [List.length_map] using i.isLt)
    simpa only [List.getElem_map, Fin.getElem_fin, j, finCongr_apply, Fin.val_cast] using atIndex
  cases tag : q.cycle.vertices[i].minimalId q.n with
  | none =>
    rw [tag] at tagsAt
    have inserted := (Vertex.minimalId_eq_none_iff _ _).mp tag
    have insertedSource := (Vertex.minimalId_eq_none_iff _ _).mp tagsAt.symm
    rw [Coordinates.boundary_projection_inserted ht i inserted,
      Coordinates.boundary_projection_inserted hs j insertedSource, map_zero]
  | some id =>
    rw [tag] at tagsAt
    have onTarget := (Vertex.minimalId_eq_some_iff _ _).mp tag
    have onSource := (Vertex.minimalId_eq_some_iff _ _).mp tagsAt.symm
    let boundary : Fin q.n := ⟨id, onTarget.2 ▸ onTarget.1⟩
    rw [Coordinates.boundary_projection ht i boundary onTarget.2,
      Coordinates.boundary_projection hs j (finCongr base boundary) onSource.2]
    exact preserves boundary

/-- The matching of contracted classes by address, with its strict boundary action. -/
structure Coordinates.HistoryExtension {p q : PresentationShape} {d e : ℕ}
    (source : Coordinates p d) (target : Coordinates q e)
    (minimal : (Fin e → ℤ) ≃ₗ[ℤ] (Fin d → ℤ))
    (cycleSize : q.cycle.vertices.length = p.cycle.vertices.length) where
  /-- The correspondence from target to source exceptional classes in the contraction histories. -/
  exceptionals : Fin target.exceptional.length ≃ Fin source.exceptional.length
  boundary : ∀ i, source.extendByExceptional target minimal exceptionals
    (q.boundaryClass (q.rayOfVertex i)) = p.boundaryClass (p.rayOfVertex (finCongr cycleSize i))

/-- Extend an aligned map by matching the total transforms at equal addresses.
The strict boundary images are recovered from their projections and incidences. -/
def Coordinates.extendByHistory {p q : PresentationShape} {d e : ℕ}
    {source : Coordinates p d} {target : Coordinates q e}
    (hs : coordinates p = .ok ⟨d, source⟩) (ht : coordinates q = .ok ⟨e, target⟩)
    (minimal : (Fin e → ℤ) ≃ₗ[ℤ] (Fin d → ℤ)) (base : q.n = p.n)
    (cycleSize : q.cycle.vertices.length = p.cycle.vertices.length)
    (leaves : q.history.addressed.leaves = p.history.addressed.leaves)
    (sameSplits : ∀ a : Address, a ∈ q.history.addressed.splits.map Prod.fst ↔
      a ∈ p.history.addressed.splits.map Prod.fst)
    (preserves : ∀ j, minimal (target.boundaryAt j) = source.boundaryAt (finCongr base j)) :
    source.HistoryExtension target minimal cycleSize := by
  let targetIndices := finCongr (exceptional_count ht)
  let sourceIndices := finCongr (exceptional_count hs)
  let matched := q.history.splitIndexEquiv p.history sameSplits
  let exceptionals := targetIndices.trans (matched.val.trans sourceIndices.symm)
  let pullback := source.extendByExceptional target minimal exceptionals
  let Ds (i : Fin p.cycle.vertices.length) := p.boundaryClass (p.rayOfVertex i)
  let Dt (i : Fin q.cycle.vertices.length) := q.boundaryClass (q.rayOfVertex i)
  have hn (i : Fin q.cycle.vertices.length) (k : Fin source.exceptional.length) :
      (target.orthogonalCoordinates (Dt i)).2 (exceptionals.symm k) =
        (source.orthogonalCoordinates (Ds (finCongr cycleSize i))).2 k := by
    let j := targetIndices (exceptionals.symm k)
    have matchIndex : matched.val j = sourceIndices k := by
      apply sourceIndices.symm.injective
      exact (exceptionals.apply_symm_apply k).trans (sourceIndices.symm_apply_apply k).symm
    have address : p.history.addressed.splits[sourceIndices k].1 = q.history.addressed.splits[j].1 :=
      (congrArg (fun idx : Fin p.history.addressed.splits.length => p.history.addressed.splits[idx].1)
        matchIndex).symm.trans (matched.property j)
    have vertex := q.history.vertexAddressAt_eq_of_leaves p.history base leaves cycleSize i
    unfold Dt Ds
    rw [Coordinates.orthogonalCoordinates_snd, Coordinates.orthogonalCoordinates_snd,
      exceptional_boundary_pairing ht, exceptional_boundary_pairing hs]
    change -(q.history.addressed.splits[j].1.boundaryPairing q.n (q.history.vertexAddressAt i)) =
      -(p.history.addressed.splits[sourceIndices k].1.boundaryPairing p.n (p.history.vertexAddressAt (finCongr cycleSize i)))
    rw [address, vertex]
    exact congrArg (fun m => -(q.history.addressed.splits[j].1.boundaryPairing m
      (p.history.vertexAddressAt (finCongr cycleSize i)))) base
  have hb (i : Fin q.cycle.vertices.length) : pullback (Dt i) = Ds (finCongr cycleSize i) := by
    apply source.orthogonalCoordinates.injective
    change source.orthogonalCoordinates (source.extendByExceptional
      target minimal exceptionals (Dt i)) = _
    rw [source.orthogonalCoordinates_extendByExceptional]
    apply Prod.ext
    · simpa only [Coordinates.orthogonalCoordinates_fst] using
        history_projected_boundary hs ht minimal base cycleSize leaves preserves i
    · exact funext (hn i)
  exact ⟨exceptionals, hb⟩

end ClusterFactorization.Boundary
