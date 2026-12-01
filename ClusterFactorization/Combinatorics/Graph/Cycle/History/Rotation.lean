/-
Copyright (c) 2026 The ClusterFactorization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ClusterFactorization contributors
-/

module

public import ClusterFactorization.Combinatorics.Graph.Cycle.History.Basic

import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.List.Forall2
import Mathlib.Data.List.Rotate
import ClusterFactorization.Data.List.FinRange

/-! # Changing the cyclic origin of a subdivision history -/

public section

namespace ClusterFactorization.Boundary.History

/-- Shift the minimal IDs, with all exceptional vertex IDs fixed. -/
def rotateId {n : ℕ} (shift : Fin n) : Equiv.Perm ℕ :=
  haveI := shift.neZero
  (finCycle (-shift)).extendDomain Fin.equivSubtype

/-- The minimal IDs use subtraction in the finite cyclic group. -/
theorem rotateId_lt {n : ℕ} (shift : Fin n) {id : ℕ} (bound : id < n) :
    rotateId shift id = (⟨id, bound⟩ - shift).val := by
  have := shift.neZero
  unfold rotateId
  rw [Equiv.Perm.extendDomain_apply_subtype (p := fun i : ℕ => i < n) (b := id) _ _ bound]
  exact congrArg Fin.val (by rw [finCycle_apply, Fin.equivSubtype_symm_apply, Fin.sub_eq_add_neg])

/-- Insertion IDs are unchanged by moving the minimal origin. -/
theorem rotateId_ge {n : ℕ} (shift : Fin n) {id : ℕ} (bound : n ≤ id) :
    rotateId shift id = id := by
  unfold rotateId
  exact Equiv.Perm.extendDomain_apply_not_subtype _ _ (Nat.not_lt.mpr bound)

theorem rotateId_neg {n : ℕ} (shift : Fin n) (id : ℕ) :
    haveI := shift.neZero
    rotateId (-shift) (rotateId shift id) = id := by
  have := shift.neZero
  by_cases h : id < n
  · let old : Fin n := ⟨id, h⟩
    rw [rotateId_lt shift h, rotateId_lt (-shift) (old - shift).isLt]
    change ((old - shift) - (-shift)).val = id
    rw [sub_neg_eq_add, sub_add_cancel]
  · rw [rotateId_ge shift (Nat.le_of_not_gt h), rotateId_ge (-shift) (Nat.le_of_not_gt h)]

private theorem rotateId_zero {n : ℕ} (shift : Fin n) :
    haveI := shift.neZero
    rotateId shift 0 = (-shift).val := by
  have := shift.neZero
  rw [rotateId_lt shift (Nat.zero_lt_of_lt shift.isLt)]
  change ((0 : Fin n) - shift).val = (-shift).val
  rw [zero_sub]

/-- A rotation carries the indexed history and the cyclic list of weighted vertices. -/
structure Rotation {n : ℕ} {c : Cycle n} (h : History n c) (shift : Fin n) where
  /-- The cycle reindexed from the new origin. -/
  cycle : Cycle n
  /-- The contraction history carried to the rotated cycle. -/
  history : History n cycle
  /-- The original vertex that becomes the new origin. -/
  origin : Fin c.vertices.length
  length_eq : cycle.vertices.length = c.vertices.length
  origin_id : c.vertices[origin].id = shift.val
  vertices_eq : cycle.vertices = (c.vertices.rotate origin.val).map (fun v => { v with id := rotateId shift v.id })
  endpoints_eq : history.insertionEndpoints = h.insertionEndpoints.map (Prod.map (rotateId shift) (rotateId shift))

private def rotateAt {n : ℕ} {c : Cycle n} (h : History n c) (shift : Fin n)
    (origin : Fin c.vertices.length) (originId : c.vertices[origin].id = shift.val) : Option (Rotation h shift) :=
  let records := h.insertionEndpoints.map (Prod.map (rotateId shift) (rotateId shift))
  match hr : replayEndpoints n h.base_pos records with
  | none => none
  | some ⟨cycle, history⟩ =>
    let expected := (c.vertices.rotate origin.val).map (fun v => { v with id := rotateId shift v.id })
    if heq : cycle.vertices = expected then
      some ⟨cycle, history, origin, by rw [heq, List.length_map, List.length_rotate],
        originId, heq, replayEndpoints_records h.base_pos hr⟩
    else
      none

/-- Move the marked origin to the specified old minimal vertex, retaining the directed edges. -/
def rotate {n : ℕ} {c : Cycle n} (h : History n c) (shift : Fin n) :
    Option (Rotation h shift) :=
  let id := Fin.castLE h.minimal_le shift
  rotateAt h shift (c.vertexIdEquiv.symm id) (c.vertexIdEquiv_symm_get id)

/-- Read new positions in the original cyclic order. -/
@[expose] def Rotation.indices {n : ℕ} {c : Cycle n} {h : History n c} {shift : Fin n}
    (r : Rotation h shift) : Fin r.cycle.vertices.length ≃ Fin c.vertices.length :=
  Fin.cycleIndices r.length_eq r.origin

private theorem rotatedVerts_at {n : ℕ} (c : Cycle n) (shift : Fin n) (origin : Fin c.vertices.length)
    {m : ℕ} (size : m = c.vertices.length) (i : Fin m) :
    ((c.vertices.rotate origin.val).map (fun v => { v with id := rotateId shift v.id }))[i.val]'(by
      rw [List.length_map, List.length_rotate, ← size]
      exact i.isLt) =
      { c.vertices[Fin.cycleIndices size origin i] with
        id := rotateId shift c.vertices[Fin.cycleIndices size origin i].id } := by
  rw [List.getElem_map, List.getElem_rotate]
  rfl

/-- Rotation changes the minimal ID and preserves the weight at corresponding positions. -/
theorem Rotation.vertices_at {n : ℕ} {c : Cycle n} {h : History n c} {shift : Fin n}
    (r : Rotation h shift) (i : Fin r.cycle.vertices.length) :
    r.cycle.vertices[i] = { c.vertices[r.indices i] with id := rotateId shift c.vertices[r.indices i].id } :=
  (getElem_congr_coll r.vertices_eq (i := i.val) (w := i.isLt)).trans
    (rotatedVerts_at c shift r.origin r.length_eq i)

/-- The contraction records keep their chronological IDs and rename both endpoints. -/
theorem Rotation.reverseInsertions_eq {n : ℕ} {c : Cycle n} {h : History n c} {shift : Fin n}
    (r : Rotation h shift) :
    r.history.reverseInsertions = h.reverseInsertions.map (fun step =>
      ⟨rotateId shift step.tailId, rotateId shift step.headId, step.insertedId⟩) := by
  have pairs := congrArg List.reverse r.endpoints_eq
  simp only [insertionEndpoints_eq, List.map_map, ← List.map_reverse, List.reverse_reverse] at pairs
  have len : r.history.reverseInsertions.length = h.reverseInsertions.length := by
    rw [r.history.reverseInsertions_length, h.reverseInsertions_length, r.length_eq]
  apply List.ext_getElem (by rw [List.length_map, len])
  intro i hi hi'
  have other : i < h.reverseInsertions.length := len ▸ hi
  have entry := getElem_congr pairs (i := i) rfl (by simpa only [List.length_map] using hi)
  simp only [List.getElem_map, Function.comp_apply] at entry
  have id := (r.history.reverseInsertions_insertedId i hi).trans
    ((congrArg (fun x : ℕ => x - (i + 1)) r.length_eq).trans (h.reverseInsertions_insertedId i other).symm)
  have tail := congrArg Prod.fst entry
  have head := congrArg Prod.snd entry
  simp only [List.getElem_map]
  generalize r.history.reverseInsertions[i] = step at tail head id ⊢
  cases step
  simp only [Prod.map_fst] at tail
  simp only [Prod.map_snd] at head
  dsimp only at tail head id
  rw [← tail, ← head, ← id]

/-- Rotation preserves the expected intersections in the contraction history. -/
theorem Rotation.reverseInsertions_reindexed {n : ℕ} {c : Cycle n} {h : History n c} {shift : Fin n}
    (r : Rotation h shift) :
    List.Forall₂ (Insertion.ReindexedBy (rotateId shift)) h.reverseInsertions r.history.reverseInsertions := by
  rw [r.reverseInsertions_eq, List.forall₂_map_right_iff, List.forall₂_same]
  intro a ha
  exact Insertion.ReindexedBy.of_endpoints (rotateId_ge shift (h.reverseInsertions_id_ge ha)) rfl rfl

private theorem rotatedVerts_of_pointwise {n : ℕ} (c d : Cycle n) (shift : Fin n)
    (origin : Fin c.vertices.length) (size : d.vertices.length = c.vertices.length)
    (point : ∀ i : Fin d.vertices.length, d.vertices[i] =
      { c.vertices[Fin.cycleIndices size origin i] with id := rotateId shift c.vertices[Fin.cycleIndices size origin i].id }) :
    d.vertices = (c.vertices.rotate origin.val).map (fun v => { v with id := rotateId shift v.id }) := by
  apply List.ext_getElem
  · rw [List.length_map, List.length_rotate, size]
  · intro i bound _
    exact (point ⟨i, bound⟩).trans (rotatedVerts_at c shift origin size ⟨i, bound⟩).symm

private theorem Rotation.subdivideIndices {n : ℕ} {c : Cycle n} {previous : History n c} {shift : Fin n}
    (r : Rotation previous shift) (lower : n ≤ c.vertices.length) (edge : Fin c.vertices.length) :
    let j := r.indices.symm edge
    let low := r.history.minimal_le
    let source := c.subdivide lower edge
    let target := r.cycle.subdivide low j
    let origin := c.subdivideLift lower edge r.origin
    let size : target.vertices.length = source.vertices.length :=
      (r.cycle.length_subdivide low j).trans ((congrArg (· + 1) r.length_eq).trans
        (c.length_subdivide lower edge).symm)
    let e := Fin.cycleIndices size origin
    (∀ i, e (r.cycle.subdivideLift low j i) = c.subdivideLift lower edge (r.indices i)) ∧
      e (r.cycle.subdivideInserted low j) = c.subdivideInserted lower edge := by
  let j := r.indices.symm edge
  let low := r.history.minimal_le
  let source := c.subdivide lower edge
  let target := r.cycle.subdivide low j
  let origin := c.subdivideLift lower edge r.origin
  let nsize := c.length_subdivide lower edge
  let msize := r.cycle.length_subdivide low j
  let size : target.vertices.length = source.vertices.length :=
    msize.trans ((congrArg (· + 1) r.length_eq).trans nsize.symm)
  let e := Fin.cycleIndices size origin
  have edge_eq : r.indices j = edge := r.indices.apply_symm_apply edge
  have eLift (i : Fin r.cycle.vertices.length) :
      e (r.cycle.subdivideLift low j i) = c.subdivideLift lower edge (r.indices i) := by
    apply (finCongr nsize).injective
    unfold e
    rw [Fin.finCongr_cycleIndices msize nsize]
    have agree := Fin.cycleIndices_subdivide_lift r.length_eq r.origin j i
    -- Cancel the rank casts to apply the cyclic successor insertion formula.
    change Fin.cycleIndices _ (edge.succ.succAbove r.origin) (j.succ.succAbove i) =
      edge.succ.succAbove (r.indices i)
    change Fin.cycleIndices _ ((r.indices j).succ.succAbove r.origin) (j.succ.succAbove i) =
      (r.indices j).succ.succAbove (r.indices i) at agree
    rw [edge_eq] at agree
    exact agree
  have eInserted : e (r.cycle.subdivideInserted low j) = c.subdivideInserted lower edge := by
    apply (finCongr nsize).injective
    unfold e
    rw [Fin.finCongr_cycleIndices msize nsize]
    have agree := Fin.cycleIndices_subdivide_inserted r.length_eq r.origin j
    -- Cancel the rank casts on the two distinguished inserted positions.
    change Fin.cycleIndices _ (edge.succ.succAbove r.origin) j.succ = edge.succ
    change Fin.cycleIndices _ ((r.indices j).succ.succAbove r.origin) j.succ = (r.indices j).succ at agree
    rw [edge_eq] at agree
    exact agree
  exact ⟨eLift, eInserted⟩

private def Rotation.insert {n : ℕ} {c : Cycle n} {previous : History n c} {shift : Fin n}
    (r : Rotation previous shift) (lower : n ≤ c.vertices.length) (edge : Fin c.vertices.length) :
    Rotation (previous.insert lower edge) shift := by
  let j := r.indices.symm edge
  let low := r.history.minimal_le
  let source := c.subdivide lower edge
  let target := r.cycle.subdivide low j
  let origin := c.subdivideLift lower edge r.origin
  let nsize := c.length_subdivide lower edge
  let msize := r.cycle.length_subdivide low j
  let size : target.vertices.length = source.vertices.length :=
    msize.trans ((congrArg (· + 1) r.length_eq).trans nsize.symm)
  let e := Fin.cycleIndices size origin
  have edge_eq : r.indices j = edge := r.indices.apply_symm_apply edge
  obtain ⟨eLift, eInserted⟩ := r.subdivideIndices lower edge
  -- At the inserted vertex, the new weight depends on the two old endpoints.
  have next : r.indices (finRotate _ j) = finRotate _ edge :=
    (Fin.cycleIndices_succ r.length_eq r.origin j).trans (congrArg (finRotate _) edge_eq)
  have atTail :
      r.cycle.vertices[j] = { c.vertices[edge] with id := rotateId shift c.vertices[edge].id } := by
    have atIndex := r.vertices_at j
    exact atIndex.trans (congrArg (fun k : Fin c.vertices.length =>
      { c.vertices[k] with id := rotateId shift c.vertices[k].id }) edge_eq)
  have atHead : r.cycle.vertices[finRotate _ j] =
      { c.vertices[finRotate _ edge] with id := rotateId shift c.vertices[finRotate _ edge].id } := by
    have atIndex := r.vertices_at (finRotate _ j)
    exact atIndex.trans (congrArg (fun k : Fin c.vertices.length =>
      { c.vertices[k] with id := rotateId shift c.vertices[k].id }) next)
  have points (i : Fin target.vertices.length) : target.vertices[i] =
      { source.vertices[e i] with id := rotateId shift source.vertices[e i].id } := by
    by_cases new : finCongr msize i = j.succ
    · have idx : i = r.cycle.subdivideInserted low j := (finCongr msize).eq_symm_apply.mpr new
      have atSource := congrArg (fun k : Fin source.vertices.length => source.vertices[k]) eInserted
      rw [idx, atSource, r.cycle.subdivide_get_inserted, c.subdivide_get_inserted,
        r.cycle.insertedVertex_eq, c.insertedVertex_eq, atTail, atHead]
      simp only [r.length_eq, rotateId_ge shift lower]
    · obtain ⟨k, same⟩ := Fin.exists_succAbove_eq new
      have idx : i = r.cycle.subdivideLift low j k := (finCongr msize).eq_symm_apply.mpr same.symm
      have atSource := congrArg (fun i : Fin source.vertices.length => source.vertices[i]) (eLift k)
      rw [idx, atSource, r.cycle.subdivide_get_lift, c.subdivide_get_lift]
      exact r.vertices_at k
  refine ⟨target, r.history.insert low j, origin, size, ?_,
    rotatedVerts_of_pointwise source target shift origin size points, ?_⟩
  · exact (congrArg Vertex.id (c.subdivide_get_lift lower edge r.origin)).trans r.origin_id
  · rw [r.history.insertionEndpoints_insert, previous.insertionEndpoints_insert, List.map_append,
      r.endpoints_eq, List.map_singleton]
    simp only [Cycle.endpoints_eq, atTail, atHead]
    rfl

private theorem rotation_exists {n : ℕ} {c : Cycle n} (h : History n c) (shift : Fin n) :
    Nonempty (Rotation h shift) := by
  induction h with
  | initial positive =>
    let c := Cycle.initial n positive
    let origin := finCongr (Cycle.length_initial n positive).symm shift
    have vertex (i : Fin c.vertices.length) :
        c.vertices[i] = ⟨i.val, 1⟩ := by
      simp [c, Cycle.vertices_initial]
    have points (i : Fin c.vertices.length) :
        c.vertices[i] = { c.vertices[Fin.cycleIndices rfl origin i] with
          id := rotateId shift c.vertices[Fin.cycleIndices rfl origin i].id } := by
      have := shift.neZero
      have iSize := Cycle.length_initial n positive
      let k := finCongr iSize i
      have moved : finCongr iSize (Fin.cycleIndices rfl origin i) = k + shift := by
        have := origin.neZero
        apply Fin.ext
        simp only [Fin.cycleIndices_apply, finCongr_refl, Equiv.refl_apply, Fin.val_add,
          finCongr_apply, Fin.val_cast, k, origin]
        exact congrArg ((i.val + shift.val) % ·) iSize
      have bound : (Fin.cycleIndices rfl origin i).val < n := by
        exact Nat.lt_of_lt_of_eq (Fin.cycleIndices rfl origin i).isLt iSize
      simp only [vertex]
      apply congrArg (fun j : ℕ => (⟨j, 1⟩ : Vertex))
      rw [rotateId_lt shift bound]
      have s : (⟨(Fin.cycleIndices rfl origin i).val, bound⟩ : Fin n) = k + shift := moved
      rw [s, add_sub_cancel_right]
      rfl
    exact ⟨⟨c, .initial positive, origin, rfl, (congrArg Vertex.id (vertex origin)).trans rfl,
      rotatedVerts_of_pointwise c c shift origin rfl points, by simp⟩⟩
  | @insert _ _ lower edge ih =>
    obtain ⟨r⟩ := ih
    exact ⟨r.insert lower edge⟩

private theorem Rotation.rotate_eq_some {n : ℕ} {c : Cycle n} {h : History n c} {shift : Fin n}
    (r : Rotation h shift) : h.rotate shift = some r := by
  have endpoints := replayEndpoints_insertionEndpoints r.history
  rw [r.endpoints_eq] at endpoints
  have atOrigin (i : Fin c.vertices.length) (id : c.vertices[i].id = shift.val) :
      rotateAt h shift i id = some r := by
    have same := c.vertexId_injective (id.trans r.origin_id.symm)
    subst i
    unfold rotateAt
    dsimp only
    split
    · rename_i absent
      rw [absent] at endpoints
      contradiction
    · rename_i cycle history replayed
      obtain ⟨sameCycle, sameHistory⟩ := Sigma.mk.inj_iff.mp
        (Option.some.inj (replayed.symm.trans endpoints))
      subst cycle
      have same := eq_of_heq sameHistory
      subst history
      rw [dite_eq_left r.vertices_eq]
  exact atOrigin _ _

/-- Rotating a checked history is defined for every marked minimal vertex. -/
theorem rotate_isSome {n : ℕ} {c : Cycle n} (history : History n c) (shift : Fin n) :
    (history.rotate shift).isSome := by
  obtain ⟨r⟩ := rotation_exists history shift
  rw [r.rotate_eq_some]
  rfl

/-- Reversing a checked change of origin restores the original indexed history. -/
theorem Rotation.rotate_neg {n : ℕ} {c : Cycle n} {h : History n c} {shift : Fin n}
    (r : Rotation h shift) :
    haveI := shift.neZero
    ∃ back : Rotation r.history (-shift), r.history.rotate (-shift) = some back ∧
      (⟨back.cycle, back.history⟩ : Σ d : Cycle n, History n d) = ⟨c, h⟩ ∧
      (r.origin.val + back.origin.val) % c.vertices.length = 0 := by
  have := shift.neZero
  let other := -shift
  let j : Fin r.cycle.vertices.length := ⟨(c.vertices.length - r.origin.val) % c.vertices.length, by
    rw [r.length_eq]
    exact Nat.mod_lt _ c.positive_length⟩
  have closed : (r.origin.val + j.val) % c.vertices.length = 0 := by
    change (r.origin.val + (c.vertices.length - r.origin.val) % c.vertices.length) % c.vertices.length = 0
    rw [Nat.add_mod_mod, Nat.add_sub_of_le r.origin.isLt.le, Nat.mod_self]
  have backId : r.cycle.vertices[j].id = other.val := by
    change (r.cycle.vertices[j.val]'j.isLt).id = other.val
    have rotatedBound : j.val < (c.vertices.rotate r.origin.val).length := by
      rw [List.length_rotate, ← r.length_eq]
      exact j.isLt
    have atOrigin : (c.vertices.rotate r.origin.val)[j.val]'rotatedBound = c.vertices[0]'c.positive_length := by
      rw [List.getElem_rotate]
      exact getElem_congr rfl ((congrArg (fun x : ℕ => x % c.vertices.length)
        (Nat.add_comm j.val r.origin.val)).trans closed) _
    rw [getElem_congr r.vertices_eq rfl j.isLt, List.getElem_map, atOrigin, h.first_vertex_id, rotateId_zero]
  have records : r.history.insertionEndpoints.map (Prod.map (rotateId other) (rotateId other)) =
      h.insertionEndpoints := by
    rw [r.endpoints_eq, List.map_map]
    have cancel : Prod.map (rotateId other) (rotateId other) ∘ Prod.map (rotateId shift) (rotateId shift) =
        (id : (ℕ × ℕ) → ℕ × ℕ) := by
      funext pair
      exact Prod.ext (rotateId_neg shift pair.1) (rotateId_neg shift pair.2)
    rw [cancel, List.map_id]
  have restored : ((r.cycle.vertices.rotate j.val).map (fun v => { v with id := rotateId other v.id })) =
      c.vertices := by
    have turn := congrArg (fun vertices : List Vertex =>
      (vertices.rotate j.val).map (fun v => { v with id := rotateId other v.id })) r.vertices_eq
    rw [turn, ← List.map_rotate, List.rotate_rotate, ← List.rotate_mod c.vertices
      (r.origin.val + j.val), closed, List.rotate_zero, List.map_map]
    have cancel : (fun v : Vertex => { v with id := rotateId other v.id }) ∘
        (fun v : Vertex => { v with id := rotateId shift v.id }) = id := by
      funext v
      obtain ⟨identifier, weight⟩ := v
      exact congrArg (fun id => Vertex.mk id weight) (rotateId_neg shift identifier)
    rw [cancel, List.map_id]
  let back : Rotation r.history other := ⟨c, h, j, r.length_eq.symm, backId, restored.symm, records.symm⟩
  exact ⟨back, back.rotate_eq_some, rfl, closed⟩

end ClusterFactorization.Boundary.History
