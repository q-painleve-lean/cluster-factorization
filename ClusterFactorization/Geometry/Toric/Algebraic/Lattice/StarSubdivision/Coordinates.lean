/-
Copyright (c) 2026 The ClusterFactorization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ClusterFactorization contributors
-/

module

public import ClusterFactorization.Geometry.Toric.Algebraic.Lattice.Boundary.Coordinates.Basic
public import ClusterFactorization.Geometry.Toric.Algebraic.Lattice.StarSubdivision.Presentation

import ClusterFactorization.Geometry.Toric.Algebraic.Lattice.Boundary.Coordinates.Restriction

/-! # Standard boundary coordinates under a star subdivision -/

public section

namespace ClusterFactorization.PresentationShape

private def starInsertion (p : PresentationShape) (edge : Fin p.cycle.vertices.length) : Boundary.Insertion :=
  ⟨p.cycle.vertices[edge].id, p.cycle.vertices[finRotate _ edge].id, p.cycle.vertices.length⟩

private def starNode (p : PresentationShape) (edge : Fin p.cycle.vertices.length) :
    (p.starSubdivide edge).LatticeCoordinates := p.starSplitting edge (0, 1)

private theorem markedBoundaryClasses_star (p : PresentationShape) (edge : Fin p.cycle.vertices.length) :
    let ins := p.starInsertion edge
    let J := p.starInclusion edge
    let node := p.starNode edge
    (p.starSubdivide edge).markedBoundaryClasses =
      (p.markedBoundaryClasses.map (fun v => (v.1, J v.2 - ins.expectedIntersection v.1 • node))).insertIdx
        (edge.val + 1) (ins.insertedId, node) := by
  let q := p.starSubdivide edge
  let hn := p.history.minimal_le
  let ins := p.starInsertion edge
  let J := p.starInclusion edge
  let node := p.starNode edge
  let term (i : Fin q.cycle.vertices.length) := (q.cycle.vertices[i].id, q.boundaryClass (q.rayOfVertex i))
  have hold (i : Fin p.cycle.vertices.length) : term (p.cycle.subdivideLift hn edge i) =
      (p.cycle.vertices[i].id, J (p.boundaryClass (p.rayOfVertex i)) -
        ins.expectedIntersection p.cycle.vertices[i].id • node) := by
    apply Prod.ext
    · change ((p.cycle.subdivide hn edge).vertices[p.cycle.subdivideLift hn edge i]).id = _
      rw [p.cycle.subdivide_get_lift]
    · have he : ins.expectedIntersection p.cycle.vertices[i].id =
          (if i = edge then 1 else 0) + (if i = finRotate _ edge then 1 else 0) := by
        simp only [ins, starInsertion, Boundary.Insertion.expectedIntersection, p.cycle.vertexId_injective.eq_iff]
      change q.boundaryClass (q.rayOfVertex (p.cycle.subdivideLift hn edge i)) = _
      rw [← p.starSplitting_marked_old edge i]
      dsimp only
      rw [← he]
      change p.starSplitting edge (p.boundaryClass (p.rayOfVertex i), -ins.expectedIntersection p.cycle.vertices[i].id) =
        p.starInclusion edge (p.boundaryClass (p.rayOfVertex i)) -
          ins.expectedIntersection p.cycle.vertices[i].id • p.starSplitting edge (0, 1)
      rw [p.starInclusion_apply, ← map_smul, ← map_sub]
      congr 1
      apply Prod.ext <;> simp
  have hnode : term (p.cycle.subdivideInserted hn edge) = (ins.insertedId, node) := by
    apply Prod.ext
    · change ((p.cycle.subdivide hn edge).vertices[p.cycle.subdivideInserted hn edge]).id = _
      exact p.cycle.subdivide_inserted_id hn edge
    · exact (p.starSplitting_marked_inserted edge).symm
  have hmap := p.cycle.map_subdivide hn edge term
  change q.markedBoundaryClasses = _ at hmap
  change q.markedBoundaryClasses = _
  rw [hmap, hnode, PresentationShape.markedBoundaryClasses, List.map_map]
  simp only [hold]
  rfl

private theorem findAndFilter_insert {A : Type*} (l : List A) (k : ℕ) (x : A)
    (predicate : A → Bool) (hk : k ≤ l.length) (hx : predicate x = true)
    (old : ∀ y ∈ l, predicate y = false) :
    (l.insertIdx k x).find? predicate = some x ∧ (l.insertIdx k x).filter (fun y => !predicate y) = l := by
  induction k generalizing l with
  | zero =>
    have hfilter : l.filter (fun y => !predicate y) = l :=
      List.filter_eq_self.mpr fun y hy => by simp only [old y hy, Bool.not_false]
    simp [hx, hfilter]
  | succ k ih =>
    cases l with
    | nil => simp at hk
    | cons head rest =>
      have hh := old head (List.mem_cons_self ..)
      have hrest : k ≤ rest.length := Nat.le_of_succ_le_succ hk
      obtain ⟨hf, hg⟩ := ih rest hrest (fun y hy => old y (List.mem_cons_of_mem _ hy))
      simp [hh, hf, hg]

private theorem star_find_survivors (p : PresentationShape) (edge : Fin p.cycle.vertices.length) :
    let ins := p.starInsertion edge
    let q := p.starSubdivide edge
    let J := p.starInclusion edge
    let node := p.starNode edge
    q.markedBoundaryClasses.find? (fun v => v.1 == ins.insertedId) = some (ins.insertedId, node) ∧
    q.markedBoundaryClasses.filter (fun v => v.1 != ins.insertedId) =
      p.markedBoundaryClasses.map (fun v => (v.1, J v.2 - ins.expectedIntersection v.1 • node)) := by
  let ins := p.starInsertion edge
  let node := p.starNode edge
  let original := p.markedBoundaryClasses.map
    (fun v => (v.1, p.starInclusion edge v.2 - ins.expectedIntersection v.1 • node))
  have hb : edge.val + 1 ≤ original.length := by
    simpa only [original, markedBoundaryClasses, List.length_map, List.length_finRange] using
      Nat.succ_le_of_lt edge.isLt
  have hne : ∀ y ∈ original, (y.1 == ins.insertedId) = false := by
    intro y hy
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hy
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hv
    have h := p.cycle.ids_lt p.cycle.vertices[i] (List.getElem_mem i.isLt)
    have h' : p.cycle.vertices[i].id ≠ ins.insertedId := Nat.ne_of_lt h
    change (p.cycle.vertices[i].id == ins.insertedId) = false
    exact beq_eq_false_iff_ne.mpr h'
  dsimp only
  rw [markedBoundaryClasses_star]
  exact findAndFilter_insert original (edge.val + 1) (ins.insertedId, node) (fun v => v.1 == ins.insertedId)
    hb (beq_self_eq_true _) hne

/-- The refined presentation has standard coordinates when the original presentation does. -/
theorem starCoordinates_transport (p : PresentationShape) (edge : Fin p.cycle.vertices.length)
    (source : { c : CoordinateData // c.shape = p }) :
    let q := p.starSubdivide edge
    ∃ target : { c : CoordinateData // c.shape = q }, q.coordinatesWithShape = .ok target ∧
      let s : Boundary.Coordinates p 10 := source.property ▸ source.val.contracted
      let t : Boundary.Coordinates q 10 := target.property ▸ target.val.contracted
      s.boundaryClasses.map (Prod.map id (p.starInclusion edge)) = t.boundaryClasses ∧
        s.exceptional.map (Prod.map id (p.starInclusion edge)) ++ [(p.cycle.vertices.length, p.starSplitting edge (0, 1))] =
          t.exceptional := by
  let q := p.starSubdivide edge
  let ins := p.starInsertion edge
  let J := p.starInclusion edge
  let node := p.starNode edge
  have rank : q.fan.rays.size - 2 + q.labels.size = (p.fan.rays.size - 2 + p.labels.size) + 1 := by
    have hfan : q.fan.rays.size = p.fan.rays.size + 1 := p.fan.starSubdivide_size (p.rayOfVertex edge)
    have hlabel : q.labels.size = p.labels.size := p.starSubdivide_labelCount edge
    have hsize := p.fan.smoothCycle.three_le
    omega
  have history : q.history.reverseInsertions = ins :: p.history.reverseInsertions :=
    p.history.reverseInsertions_insert p.history.minimal_le edge
  have square : (q.fan.gram q.labels.size).toBilin' node node = -1 := by
    change (q.fan.gram q.labels.size).toBilin' (p.starSplitting edge (0, 1)) (p.starSplitting edge (0, 1)) = _
    rw [p.starSplitting_pairing]
    simp
  obtain ⟨found, surviving⟩ := p.star_find_survivors edge
  have weighted : J p.weightedBoundary = q.weightedBoundary :=
    (p.starInclusion_apply edge p.weightedBoundary).trans (p.starSplitting_weightedBoundary edge)
  have canonical : q.canonicalClass = J p.canonicalClass + node := by
    change q.canonicalClass = p.starInclusion edge p.canonicalClass + p.starSplitting edge (0, 1)
    rw [p.starInclusion_apply, ← map_add, ← p.starSplitting_canonicalClass]
    congr 1
    apply Prod.ext <;> simp
  exact p.coordinatesWithShape_insert J (p.starProjection edge) (p.starProjection_starInclusion edge)
    (p.starInclusion_pairing edge) rank rfl ins history node square (p.starInclusion_orthogonal edge)
    found surviving weighted canonical source

end ClusterFactorization.PresentationShape
