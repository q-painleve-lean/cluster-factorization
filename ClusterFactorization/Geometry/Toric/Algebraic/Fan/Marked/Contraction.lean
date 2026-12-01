/-
Copyright (c) 2026 The ClusterFactorization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ClusterFactorization contributors
-/

module

public import ClusterFactorization.Geometry.Toric.Algebraic.Fan.Marked.Basic

import ClusterFactorization.Combinatorics.Graph.Cycle.Erasure

/-! # A marked fan specified by its contraction order -/

public section

namespace ClusterFactorization.PresentationShape

/-- The rays removed by the specified history, in contraction order. -/
def contractionRays (p : PresentationShape) : List (ℤ × ℤ) :=
  p.history.erasurePositions.map fun position => p.fan.rays[p.rayOfVertex position]

@[simp] theorem length_contractionRays (p : PresentationShape) :
    p.contractionRays.length = p.history.reverseInsertions.length := by
  simp [contractionRays]

/-- Read a contraction ray at its original history position. -/
theorem contractionRays_getElem? (p : PresentationShape) (k : ℕ) (bound : k < p.history.reverseInsertions.length) :
    let id : Fin p.cycle.vertices.length :=
      ⟨p.history.reverseInsertions[k].insertedId, p.history.reverseInsertions_id_lt (List.getElem_mem bound)⟩
    p.contractionRays[k]? = some p.fan.rays[p.rayOfVertex (p.cycle.vertexIdEquiv.symm id)] := by
  rw [contractionRays, List.getElem?_map, p.history.erasurePositions_getElem? k bound, Option.map_some]

/-- A reindexing that preserves the ordered inserted IDs maps the contraction rays pointwise. -/
theorem contractionRays_map_of_reindex {p q : PresentationShape}
    (indices : Fin q.cycle.vertices.length ≃ Fin p.cycle.vertices.length) (f : (ℤ × ℤ) → (ℤ × ℤ))
    (order : q.history.reverseInsertions.map Boundary.Insertion.insertedId =
      p.history.reverseInsertions.map Boundary.Insertion.insertedId)
    (ids : ∀ i, p.n ≤ p.cycle.vertices[indices i].id →
      q.cycle.vertices[i].id = p.cycle.vertices[indices i].id)
    (rays : ∀ i, q.fan.rays[q.rayOfVertex i] = f p.fan.rays[p.rayOfVertex (indices i)]) :
    q.contractionRays = p.contractionRays.map f := by
  have lengths : q.history.reverseInsertions.length = p.history.reverseInsertions.length := by
    simpa only [List.length_map] using congrArg List.length order
  apply List.ext_getElem?
  intro k
  by_cases hp : k < p.history.reverseInsertions.length
  · have hq : k < q.history.reverseInsertions.length := lengths.symm ▸ hp
    let sourceId : Fin p.cycle.vertices.length :=
      ⟨p.history.reverseInsertions[k].insertedId, p.history.reverseInsertions_id_lt (List.getElem_mem hp)⟩
    let targetId : Fin q.cycle.vertices.length :=
      ⟨q.history.reverseInsertions[k].insertedId, q.history.reverseInsertions_id_lt (List.getElem_mem hq)⟩
    let j := p.cycle.vertexIdEquiv.symm sourceId
    let i := indices.symm j
    have ji : indices i = j := indices.apply_symm_apply j
    have old : p.cycle.vertices[indices i].id = sourceId.val := by
      exact (congrArg (fun v : Fin p.cycle.vertices.length => p.cycle.vertices[v].id) ji).trans
        (p.cycle.vertexIdEquiv_symm_get sourceId)
    have inserted := p.history.reverseInsertions_id_ge (List.getElem_mem hp)
    have idValue : targetId.val = sourceId.val := by
      have seen := congrArg (fun l : List ℕ => l[k]?) order
      simpa only [targetId, sourceId, List.getElem?_map, List.getElem?_eq_getElem hq,
        List.getElem?_eq_getElem hp, Option.map_some, Option.some.injEq] using seen
    have matchIndex : q.cycle.vertexIdEquiv.symm targetId = i := by
      apply q.cycle.vertexId_injective
      exact (q.cycle.vertexIdEquiv_symm_get targetId).trans
        (idValue.trans (old.symm.trans (ids i (old.symm ▸ inserted)).symm))
    rw [List.getElem?_map, p.contractionRays_getElem? k hp, q.contractionRays_getElem? k hq]
    change some q.fan.rays[q.rayOfVertex (q.cycle.vertexIdEquiv.symm targetId)] =
      some (f p.fan.rays[p.rayOfVertex j])
    apply congrArg some
    exact (congrArg (fun v : Fin q.cycle.vertices.length => q.fan.rays[q.rayOfVertex v]) matchIndex).trans
      ((rays i).trans (congrArg (fun v => f p.fan.rays[p.rayOfVertex v]) ji))
  · have left : q.contractionRays.length ≤ k := by
      simpa only [length_contractionRays, lengths] using Nat.le_of_not_gt hp
    have right : (p.contractionRays.map f).length ≤ k := by
      simpa only [List.length_map, length_contractionRays] using Nat.le_of_not_gt hp
    rw [List.getElem?_eq_none left, List.getElem?_eq_none right]

/-- A star subdivision puts the new ray first in the specified contraction order. -/
@[simp] theorem starSubdivide_contractionRays (p : PresentationShape) (edge : Fin p.cycle.vertices.length) :
    (p.starSubdivide edge).contractionRays =
      (p.fan.rays[p.rayOfVertex edge] + p.fan.rays[p.rayOfVertex (finRotate _ edge)]) :: p.contractionRays := by
  let q := p.starSubdivide edge
  let ord := p.history
  let lower := ord.minimal_le
  let ray := p.rayOfVertex edge
  let named (i : Fin (p.cycle.subdivide lower edge).vertices.length) := q.fan.rays[q.rayOfVertex i]
  change (ord.insert lower edge).erasurePositions.map named = _
  rw [Boundary.History.erasurePositions_insert, List.map_cons, List.map_map]
  congr 1
  · have atRay := congrArg (fun i : Fin q.fan.rays.size => q.fan.rays[i]) (p.starSubdivide_rayOfInsertedVertex edge)
    exact atRay.trans ((p.fan.starSubdivide_get_inserted ray).trans
      (congrArg (fun v => p.fan.rays[ray] + p.fan.rays[v]) (p.rayOfVertex_succ edge).symm))
  · apply List.map_congr_left
    intro i _
    have atRay := congrArg (fun j : Fin q.fan.rays.size => q.fan.rays[j]) (p.starSubdivide_rayOfVertex edge i)
    exact atRay.trans (p.fan.starSubdivide_get_lift ray (p.rayOfVertex i))

private def cyclicRayIndices (f : Fan) (origin : Fin f.rays.size) : List (Fin f.rays.size) :=
  List.ofFn (Fin.cycleIndices rfl origin)

private theorem cyclicRayIndices_cons (f : Fan) (origin : Fin f.rays.size) :
    origin :: (cyclicRayIndices f origin).tail = cyclicRayIndices f origin := by
  apply List.cons_head?_tail
  rw [cyclicRayIndices, List.head?_eq_getElem?, List.getElem?_ofFn]
  simp only [origin.pos, dite_true]
  exact congrArg some (Fin.cycleIndices_first rfl origin ⟨0, origin.pos⟩ rfl)

private theorem contractions_subset_tail (f : Fan) (origin : Fin f.rays.size)
    {order : List (Fin f.rays.size)} (retained : origin ∉ order) :
    order ⊆ (cyclicRayIndices f origin).tail := by
  intro i hi
  have mem : i ∈ cyclicRayIndices f origin :=
    List.mem_ofFn.mpr ⟨(Fin.cycleIndices rfl origin).symm i, Equiv.apply_symm_apply _ _⟩
  rw [← cyclicRayIndices_cons f origin] at mem
  exact (List.mem_cons.mp mem).resolve_left (fun eq => retained (eq ▸ hi))

private theorem cyclicRayIndices_tail_length (f : Fan) (origin : Fin f.rays.size) :
    (cyclicRayIndices f origin).tail.length + 1 = f.rays.size := by
  rw [List.length_tail, cyclicRayIndices, List.length_ofFn]
  exact Nat.sub_add_cancel origin.pos

private theorem contractionCount_lt (f : Fan) (origin : Fin f.rays.size)
    {order : List (Fin f.rays.size)} (distinct : order.Nodup) (retained : origin ∉ order) :
    order.length < f.rays.size := by
  have le := distinct.length_le_of_subset (contractions_subset_tail f origin retained)
  exact (Nat.lt_succ_of_le le).trans_eq (cyclicRayIndices_tail_length f origin)

/-- Read a directed subdivision history from the ray positions removed in contraction order.
The origin is the first surviving boundary ray. This constructs the marked fan; `validate`
checks the intersection-lattice and charge-rank conditions on the returned shape. -/
def ofContractions (f : Fan) (labels : Array (Fin f.rays.size)) (origin : Fin f.rays.size)
    (order : List (Fin f.rays.size)) (distinct : order.Nodup) (retained : origin ∉ order) :
    PresentationShape :=
  let count := contractionCount_lt f origin distinct retained
  let h := Boundary.History.ofTailErasures (n := f.rays.size - order.length) (Nat.sub_pos_of_lt count)
    order (cyclicRayIndices f origin).tail distinct (contractions_subset_tail f origin retained)
    ((cyclicRayIndices_tail_length f origin).trans (Nat.sub_add_cancel count.le).symm)
  ⟨f, labels, f.rays.size - order.length, h.val.1, h.val.2,
    h.property.trans (cyclicRayIndices_tail_length f origin), origin⟩

variable {f : Fan} {labels : Array (Fin f.rays.size)} {origin : Fin f.rays.size}
  {order : List (Fin f.rays.size)} (distinct : order.Nodup) (retained : origin ∉ order)

@[simp] theorem ofContractions_fan : (ofContractions f labels origin order distinct retained).fan = f :=
  (rfl)

@[simp] theorem ofContractions_labels :
    (ofContractions f labels origin order distinct retained).labels.map Fin.val = labels.map Fin.val :=
  (rfl)

@[simp] theorem ofContractions_offset :
    (ofContractions f labels origin order distinct retained).offset.val = origin.val :=
  (rfl)

@[simp] theorem ofContractions_n :
    (ofContractions f labels origin order distinct retained).n = f.rays.size - order.length :=
  (rfl)

/-- Each reconstructed history record erases the supplied ray at the same position in the
contraction order. Both edge incidences remain in the history record. -/
private theorem ofContractions_reverseInsertions :
    let p := ofContractions f labels origin order distinct retained
    List.Forall₂ (fun record (u : Fin f.rays.size) => ∃ j : Fin p.cycle.vertices.length,
      p.cycle.vertices[j].id = record.insertedId ∧ (p.rayOfVertex j).val = u.val)
      p.history.reverseInsertions order := by
  let p := ofContractions f labels origin order distinct retained
  let count := contractionCount_lt f origin distinct retained
  have reconstructed := Boundary.History.ofTailErasures_labels (Nat.sub_pos_of_lt count) origin order
    (cyclicRayIndices f origin).tail distinct (contractions_subset_tail f origin retained)
    ((cyclicRayIndices_tail_length f origin).trans (Nat.sub_add_cancel count.le).symm)
  refine List.Forall₂.imp ?_ reconstructed
  intro record u h
  obtain ⟨index, id, label⟩ := h
  let j : Fin p.cycle.vertices.length := index
  change (origin :: (cyclicRayIndices f origin).tail)[j.val]? = some u at label
  rw [cyclicRayIndices_cons] at label
  have size : p.cycle.vertices.length = f.rays.size := p.cycle_length
  have bound : j.val < f.rays.size := j.isLt.trans_eq size
  simp only [cyclicRayIndices, List.getElem?_ofFn, bound, dite_true] at label
  have expected := congrArg Fin.val (Option.some.inj label)
  change ((Fin.cycleIndices rfl origin) ⟨j.val, bound⟩).val = u.val at expected
  have indexValue := p.rayOfVertex_val j
  change (p.rayOfVertex j).val = (j.val + origin.val) % f.rays.size at indexValue
  refine ⟨j, id, indexValue.trans ?_⟩
  simpa only [Fin.cycleIndices_apply, finCongr_refl, Equiv.refl_apply, Fin.val_add] using expected

/-- The constructed history contracts exactly the named rays in the supplied order. -/
@[simp] theorem ofContractions_contractionRays :
    (ofContractions f labels origin order distinct retained).contractionRays = order.map (fun i => f.rays[i]) := by
  let p := ofContractions f labels origin order distinct retained
  change p.contractionRays = _
  have reconstructed := ofContractions_reverseInsertions (labels := labels) distinct retained
  have steps : p.history.reverseInsertions.length = order.length := reconstructed.length_eq
  apply List.ext_getElem?
  intro k
  by_cases bound : k < order.length
  · have stepBound := bound.trans_eq steps.symm
    obtain ⟨j, id, index⟩ := reconstructed.get stepBound bound
    have atId : p.cycle.vertexIdEquiv.symm
        ⟨p.history.reverseInsertions[k].insertedId, p.history.reverseInsertions_id_lt (List.getElem_mem stepBound)⟩ = j := by
      exact p.cycle.vertexId_injective ((p.cycle.vertexIdEquiv_symm_get _).trans id.symm)
    let rayAt (v : Fin p.cycle.vertices.length) := p.fan.rays[p.rayOfVertex v]
    have rays : p.fan.rays = f.rays := congrArg Fan.rays (ofContractions_fan (labels := labels) distinct retained)
    have named : rayAt j = f.rays[order[k]] := getElem_congr rays index _
    refine (p.contractionRays_getElem? k stepBound).trans ((congrArg (some ∘ rayAt) atId).trans ?_)
    simpa only [Function.comp_apply, List.getElem?_map, List.getElem?_eq_getElem bound, Option.map_some] using congrArg some named

  · have beyond : p.contractionRays.length ≤ k := by
      simpa only [length_contractionRays, steps] using Nat.le_of_not_gt bound
    rw [List.getElem?_eq_none beyond, List.getElem?_eq_none (by simpa using Nat.le_of_not_gt bound)]

private def cycleRayNames (p : PresentationShape) : Fin p.cycle.vertices.length ↪ (ℤ × ℤ) :=
  ⟨fun i => p.fan.rays[p.rayOfVertex i], fun _ _ eq =>
    p.rayOfVertex.injective (p.fan.ray_index_injective eq)⟩

/-- If the directed history is kept, a pointwise map on the rays of its vertices induces
the same map on the ordered names of the contractions. -/
theorem contractionRays_map_of_history {p q : PresentationShape} (size : q.n = p.n)
    (vertices : q.cycle.vertices = p.cycle.vertices) (history : HEq q.history p.history)
    (f : (ℤ × ℤ) → ℤ × ℤ)
    (rays : ∀ i : Fin p.cycle.vertices.length,
      q.fan.rays[q.rayOfVertex (finCongr (congrArg List.length vertices).symm i)] = f p.fan.rays[p.rayOfVertex i]) :
    q.contractionRays = p.contractionRays.map f := by
  unfold contractionRays
  rw [Boundary.History.erasurePositions_eq_map_of_heq size vertices history, List.map_map, List.map_map]
  exact List.map_congr_left (fun i _ => rays i)

/-- A successful inverse subdivision removes just the selected ray from the named contraction
order. The surviving contractions keep their relative order, including for a non-newest leaf. -/
theorem unstarSubdivide_contractionRays {p : PresentationShape} {q : Fin p.fan.rays.size}
    {r : UnstarResult p q} (checked : p.unstarSubdivide q = .ok r) :
    r.shape.contractionRays = p.contractionRays.erase p.fan.rays[q] := by
  obtain ⟨erased, remaining⟩ := unstarSubdivide_erasure checked
  have inserted := p.history.erase_inserted_id erased
  have exactRays := (Fan.unstarSubdivide_sound r.fan_ok).1
  have surviving (i : Fin r.erasure.cycle.vertices.length) :
      r.shape.cycleRayNames (finCongr (congrArg List.length r.cycle_eq).symm i) =
        p.cycleRayNames (r.erasure.oldPosition i) := by
    let j := r.shape.rayOfVertex (finCongr (congrArg List.length r.cycle_eq).symm i)
    let old := p.rayOfVertex (r.erasure.oldPosition i)
    have aligned : old.val = rayIndexBeforeErase q.val j.val := r.alignment i
    rw [rayIndexBeforeErase_def] at aligned
    have bound : j.val < (p.fan.rays.eraseIdx q.val).size := exactRays ▸ j.isLt
    change r.shape.fan.rays[j] = p.fan.rays[old]
    refine (getElem_congr exactRays rfl j.isLt).trans ?_
    change (p.fan.rays.eraseIdx q.val)[j.val]'bound = p.fan.rays[old.val]'old.isLt
    rw [Array.getElem_eraseIdx q.isLt bound]
    split
    · rename_i earlier
      rw [ite_eq_left earlier] at aligned
      exact getElem_congr rfl aligned.symm _
    · rename_i later
      rw [ite_eq_right later] at aligned
      exact getElem_congr rfl aligned.symm _
  change r.shape.history.erasurePositions.map r.shape.cycleRayNames =
    (p.history.erasurePositions.map p.cycleRayNames).erase p.fan.rays[q]
  rw [Boundary.History.erasurePositions_eq_map_of_heq r.n_eq r.cycle_eq remaining, List.map_map]
  calc
    _ = (r.erasure.history.erasurePositions.map r.erasure.oldPosition).map p.cycleRayNames := by
      rw [List.map_map]
      exact List.map_congr_left (fun i _ => surviving i)
    _ = _ := by
      rw [r.erasure.erasurePositions_map p.history inserted, List.map_erase p.cycleRayNames.injective]
      apply congrArg ((p.history.erasurePositions.map p.cycleRayNames).erase)
      change p.fan.rays[p.rayOfVertex (p.rayOfVertex.symm q)] = p.fan.rays[q]
      exact congrArg (fun i : Fin p.fan.rays.size => p.fan.rays[i]) (p.rayOfVertex.apply_symm_apply q)

/-- A contraction ray has an inserted vertex as its position in the marked cycle. -/
theorem mem_contractionRays_iff {p : PresentationShape} {u : ℤ × ℤ} :
    u ∈ p.contractionRays ↔ ∃ i : Fin p.cycle.vertices.length,
      p.n ≤ p.cycle.vertices[i].id ∧ p.fan.rays[p.rayOfVertex i] = u := by
  simp only [contractionRays, List.mem_map, p.history.mem_erasurePositions_iff]

/-- A ray occurs in the contraction list exactly when its vertex was inserted. -/
theorem ray_mem_contractionRays (p : PresentationShape) (i : Fin p.cycle.vertices.length) :
    p.fan.rays[p.rayOfVertex i] ∈ p.contractionRays ↔ p.n ≤ p.cycle.vertices[i].id := by
  rw [mem_contractionRays_iff]
  constructor
  · rintro ⟨j, inserted, eq⟩
    exact p.rayOfVertex.injective (p.fan.ray_index_injective eq) ▸ inserted
  · intro inserted
    exact ⟨i, inserted, rfl⟩

/-- A removable decorated ray belongs to the contraction list. -/
theorem unstarSubdivide_mem_contractionRays {p : PresentationShape} {i : Fin p.fan.rays.size}
    {r : p.UnstarResult i} (checked : p.unstarSubdivide i = .ok r) :
    p.fan.rays[i] ∈ p.contractionRays := by
  obtain ⟨erased, _⟩ := PresentationShape.unstarSubdivide_erasure checked
  have id := p.history.erase_inserted_id erased
  have m := (ray_mem_contractionRays p (p.rayOfVertex.symm i)).mpr id
  have eq := congrArg (fun j : Fin p.fan.rays.size => p.fan.rays[j]) (p.rayOfVertex.apply_symm_apply i)
  exact eq ▸ m

private theorem cycleRayNames_eq (p : PresentationShape) :
    List.ofFn p.cycleRayNames = (cyclicRayIndices p.fan p.offset).map (fun i => p.fan.rays[i]) := by
  apply List.ext_getElem (by simpa only [cyclicRayIndices, List.length_ofFn, List.length_map] using p.cycle_length)
  intro j hj hk
  rw [List.getElem_ofFn, List.getElem_map]
  have kj : j < (List.ofFn (Fin.cycleIndices rfl p.offset)).length := by
    simpa only [List.length_map, cyclicRayIndices] using hk
  change p.fan.rays[p.rayOfVertex ⟨j, by simpa only [List.length_ofFn] using hj⟩] =
    p.fan.rays[(List.ofFn (Fin.cycleIndices rfl p.offset))[j]'kj]
  have atRay : (List.ofFn (Fin.cycleIndices rfl p.offset))[j]'kj =
      p.rayOfVertex ⟨j, by simpa only [List.length_ofFn] using hj⟩ := by
    rw [List.getElem_ofFn]
    apply Fin.ext
    rfl
  exact congrArg (fun i : Fin p.fan.rays.size => p.fan.rays[i]) atRay.symm

/-- Every named contraction ray occurs in the fan. -/
theorem contractionRays_subset (p : PresentationShape) : p.contractionRays ⊆ p.fan.rays.toList := by
  intro u mem
  obtain ⟨j, _, rfl⟩ := List.mem_map.mp mem
  exact Array.getElem_mem_toList (p.rayOfVertex j).isLt

/-- The recorded history deletes each ray at most once. -/
theorem contractionRays_nodup (p : PresentationShape) : p.contractionRays.Nodup :=
  p.history.erasurePositions_nodup.map p.cycleRayNames.injective

/-- The marked origin survives every contraction in the history. -/
theorem origin_not_mem_contractionRays (p : PresentationShape) : p.fan.rays[p.offset] ∉ p.contractionRays := by
  intro mem
  obtain ⟨j, erased, atOrigin⟩ := List.mem_map.mp mem
  let first : Fin p.cycle.vertices.length := ⟨0, p.cycle.positive_length⟩
  have atFirst : p.rayOfVertex first = p.offset := Fin.cycleIndices_first p.cycle_length p.offset first rfl
  have same := p.rayOfVertex.injective ((p.fan.ray_index_injective atOrigin).trans atFirst.symm)
  have erasedFirst : first ∈ p.history.erasurePositions := same ▸ erased
  have id := p.history.mem_erasurePositions_iff.mp erasedFirst
  change p.n ≤ (p.cycle.vertices[0]'p.cycle.positive_length).id at id
  rw [p.history.first_vertex_id] at id
  exact (Nat.not_le_of_lt p.history.base_pos) id

private theorem contractionRays_subset_namedTail (p : PresentationShape) :
    p.contractionRays ⊆ (List.ofFn p.cycleRayNames).tail := by
  intro ray mem
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp mem
  have named : p.cycleRayNames i ∈ List.ofFn p.cycleRayNames := List.mem_ofFn.mpr ⟨i, rfl⟩
  have anchor : p.fan.rays[p.offset] :: (List.ofFn p.cycleRayNames).tail = List.ofFn p.cycleRayNames := by
    rw [p.cycleRayNames_eq, ← cyclicRayIndices_cons p.fan p.offset, List.map_cons, List.tail_cons]
  rw [← anchor] at named
  refine (List.mem_cons.mp named).resolve_left ?_
  intro equal
  apply p.origin_not_mem_contractionRays
  exact equal ▸ mem

private theorem cycleRayNames_tail_count (p : PresentationShape) :
    (List.ofFn p.cycleRayNames).tail.length + 1 = p.n + p.contractionRays.length := by
  rw [List.length_tail, List.length_ofFn, length_contractionRays, p.history.reverseInsertions_length]
  have := p.cycle.positive_length
  have := p.history.minimal_le
  omega

/-- The fan, labels in order, named contractions in order, and boundary origin determine
all of the directed history and the marked presentation. -/
theorem eq_of_contractionData {p q : PresentationShape}
    (rays : p.fan.rays = q.fan.rays)
    (labels : p.labels.toList.map (fun i => p.fan.rays[i]) = q.labels.toList.map (fun i => q.fan.rays[i]))
    (order : p.contractionRays = q.contractionRays)
    (origin : p.fan.rays[p.offset] = q.fan.rays[q.offset]) : p = q := by
  have count := congrArg List.length order
  rw [length_contractionRays, length_contractionRays, p.history.reverseInsertions_length,
    q.history.reverseInsertions_length, p.cycle_length, q.cycle_length] at count
  have pBounds := p.history.minimal_le.trans_eq p.cycle_length
  have qBounds := q.history.minimal_le.trans_eq q.cycle_length
  have minimal : p.n = q.n := by
    have same := congrArg Array.size rays
    omega
  have sameFan := Fan.ext rays
  cases p with
  | mk fan a n c h ca r =>
    cases q with
    | mk fan' b m d k cb s =>
      dsimp only at sameFan minimal labels origin
      subst fan' m
      have sameLabels : a = b := Array.toList_inj.mp (fan.ray_index_injective.list_map labels)
      have sameOrigin : r = s := fan.ray_index_injective origin
      subst b s
      let p : PresentationShape := ⟨fan, a, n, c, h, ca, r⟩
      let q : PresentationShape := ⟨fan, a, n, d, k, cb, r⟩
      change p.contractionRays = q.contractionRays at order
      have names : (List.ofFn p.cycleRayNames).tail = (List.ofFn q.cycleRayNames).tail := by
        rw [p.cycleRayNames_eq, q.cycleRayNames_eq]
      let tail := (List.ofFn p.cycleRayNames).tail
      have left := h.ofTailErasures_erasurePositions p.cycleRayNames p.contractionRays tail rfl rfl
        p.contractionRays_nodup p.contractionRays_subset_namedTail p.cycleRayNames_tail_count
      have right := k.ofTailErasures_erasurePositions q.cycleRayNames p.contractionRays tail order names
        p.contractionRays_nodup p.contractionRays_subset_namedTail p.cycleRayNames_tail_count
      obtain ⟨cycles, histories⟩ := Sigma.mk.inj_iff.mp (left.symm.trans right)
      subst d
      cases eq_of_heq histories
      rfl

end ClusterFactorization.PresentationShape

namespace ClusterFactorization.RawPresentation

/-- Finite input errors when the history is specified by the names of the contracted rays. -/
inductive ContractionShapeError
  | fan (error : Fan.InputError)
  | unknownLabel
  | unknownContraction
  | unknownOrigin
  | repeatedContraction
  | contractedOrigin
  deriving DecidableEq, Repr

private def rayPosition (f : Fan) (u : ℤ × ℤ) (present : u ∈ f.rays.toList) : Fin f.rays.size :=
  ⟨f.rays.toList.idxOf u, by simpa only [Array.length_toList] using List.idxOf_lt_length_iff.mpr present⟩

private theorem rayPosition_ray (f : Fan) (u : ℤ × ℤ) (present : u ∈ f.rays.toList) :
    f.rays[rayPosition f u present] = u := by
  have found := List.getElem_idxOf (List.idxOf_lt_length_iff.mpr present)
  rwa [Array.getElem_toList] at found

private def rayPositions (f : Fan) (names : List (ℤ × ℤ))
    (present : ∀ u ∈ names, u ∈ f.rays.toList) :
    List (Fin f.rays.size) :=
  names.pmap (rayPosition f) present

private theorem rayPositions_rays (f : Fan) (names : List (ℤ × ℤ))
    (present : ∀ u ∈ names, u ∈ f.rays.toList) :
    (rayPositions f names present).map (fun i => f.rays[i]) = names := by
  apply List.ext_getElem (by simp only [rayPositions, List.length_map, List.length_pmap])
  intro i hi hj
  rw [List.getElem_map]
  have bound : i < (names.pmap (rayPosition f) present).length := List.length_pmap.symm ▸ hj
  exact (congrArg (fun j : Fin f.rays.size => f.rays[j]) (List.getElem_pmap (rayPosition f) present bound)).trans
    (rayPosition_ray f names[i] _)

private def contractionShape (f : Fan) (labels order : List (ℤ × ℤ)) (origin : ℤ × ℤ)
    (knownLabels : labels ⊆ f.rays.toList) (knownOrder : order ⊆ f.rays.toList)
    (knownOrigin : origin ∈ f.rays.toList) (distinct : order.Nodup) (retained : origin ∉ order) :
    PresentationShape := by
  let positions := rayPositions f order (fun _ hu => knownOrder hu)
  let first := rayPosition f origin knownOrigin
  have decoded := rayPositions_rays f order (fun _ hu => knownOrder hu)
  have positionsNodup : positions.Nodup := List.Nodup.of_map (fun i => f.rays[i]) (decoded.symm ▸ distinct)
  have firstRetained : first ∉ positions := by
    intro removed
    have named := List.mem_map_of_mem (f := fun i : Fin f.rays.size => f.rays[i]) removed
    rw [decoded, rayPosition_ray] at named
    exact retained named
  exact PresentationShape.ofContractions f (rayPositions f labels (fun _ hu => knownLabels hu)).toArray first positions
    positionsNodup firstRetained

/-- Validate named rays and construct the directed history in the supplied contraction order.
Use `PresentationShape.validate` afterwards to check the contracted intersection lattice. -/
def validateContractionShape (rays : Array (ℤ × ℤ)) (labels order : List (ℤ × ℤ)) (origin : ℤ × ℤ) :
    Except ContractionShapeError PresentationShape := do
  let fan ← (Fan.validate rays).mapError .fan
  if knownLabels : labels ⊆ fan.rays.toList then
    if knownOrder : order ⊆ fan.rays.toList then
      if knownOrigin : origin ∈ fan.rays.toList then
        if distinct : order.Nodup then
          if retained : origin ∉ order then
            return contractionShape fan labels order origin knownLabels knownOrder knownOrigin distinct retained
          else throw .contractedOrigin
        else throw .repeatedContraction
      else throw .unknownOrigin
    else throw .unknownContraction
  else throw .unknownLabel

private theorem contractionShape_fields (f : Fan) (labels order : List (ℤ × ℤ)) (origin : ℤ × ℤ)
    (hl : labels ⊆ f.rays.toList) (ho : order ⊆ f.rays.toList) (h0 : origin ∈ f.rays.toList)
    (distinct : order.Nodup) (retained : origin ∉ order) :
    let p := contractionShape f labels order origin hl ho h0 distinct retained
    p.fan.rays = f.rays ∧ p.labels.toList.map (fun i => p.fan.rays[i]) = labels ∧
      p.contractionRays = order ∧ p.fan.rays[p.offset] = origin := by
  dsimp only [contractionShape]
  refine ⟨rfl, ?_, ?_, ?_⟩
  · change (rayPositions f labels (fun _ hu => hl hu)).map (fun i => f.rays[i]) = labels
    exact rayPositions_rays f labels (fun _ hu => hl hu)
  · rw [PresentationShape.ofContractions_contractionRays, rayPositions_rays]
  · exact rayPosition_ray f origin h0

/-- A successful decode retains the supplied rays, label order, contraction order, and origin. -/
theorem validateContractionShape_serializes {rays : Array (ℤ × ℤ)} {labels order : List (ℤ × ℤ)}
    {origin : ℤ × ℤ} {p : PresentationShape} (checked : validateContractionShape rays labels order origin = .ok p) :
    p.fan.rays = rays ∧ p.labels.toList.map (fun i => p.fan.rays[i]) = labels ∧
      p.contractionRays = order ∧ p.fan.rays[p.offset] = origin := by
  unfold validateContractionShape at checked
  cases fanChecked : Fan.validate rays with
  | error err => simp only [fanChecked, Except.mapError, bind, Except.bind] at checked; cases checked
  | ok f =>
    simp only [fanChecked, Except.mapError, bind, Except.bind] at checked
    split at checked
    next hl =>
      split at checked
      next ho =>
        split at checked
        next h0 =>
          split at checked
          next distinct =>
            split at checked
            next retained =>
              change Except.ok _ = .ok p at checked
              cases Except.ok.inj checked
              obtain ⟨rf, lf, of', af⟩ := contractionShape_fields f labels order origin hl ho h0 distinct retained
              exact ⟨rf.trans (Fan.validate_rays fanChecked), lf, of', af⟩
            next => cases checked
          next => cases checked
        next => cases checked
      next => cases checked
    next => cases checked

/-- The finite decoder accepts precisely a smooth ray cycle and existing label and contraction
names, with distinct contractions and a surviving origin. -/
theorem validateContractionShape_exists_iff {rays : Array (ℤ × ℤ)} {labels order : List (ℤ × ℤ)}
    {origin : ℤ × ℤ} :
    (∃ p, validateContractionShape rays labels order origin = .ok p) ↔
      IsSmoothCycle rays ∧ labels ⊆ rays.toList ∧ order ⊆ rays.toList ∧
        origin ∈ rays.toList ∧ order.Nodup ∧ origin ∉ order := by
  cases fanChecked : Fan.validate rays with
  | error err =>
    refine iff_of_false ?_ ?_
    · simp [validateContractionShape, fanChecked, Except.mapError, bind, Except.bind]
    · rintro ⟨smooth, _⟩
      rw [Fan.validate_complete smooth] at fanChecked
      cases fanChecked
  | ok f =>
    have fRays := Fan.validate_rays fanChecked
    have smooth : IsSmoothCycle rays := fRays ▸ f.smoothCycle
    unfold validateContractionShape
    simp only [fanChecked, Except.mapError, bind, Except.bind]
    have aligned : (IsSmoothCycle rays ∧ labels ⊆ rays.toList ∧ order ⊆ rays.toList ∧
        origin ∈ rays.toList ∧ order.Nodup ∧ origin ∉ order) ↔
        labels ⊆ f.rays.toList ∧ order ⊆ f.rays.toList ∧ origin ∈ f.rays.toList ∧
          order.Nodup ∧ origin ∉ order := by
      simp [fRays, smooth]
    rw [aligned]
    split
    · rename_i hl
      split
      · rename_i ho
        split
        · rename_i h0
          split
          · rename_i distinct
            split
            · rename_i retained
              exact iff_of_true ⟨_, rfl⟩ ⟨hl, ho, h0, distinct, retained⟩
            · simp_all [throw]
          · simp_all [throw]
        · simp_all [throw]
      · simp_all [throw]
    · simp_all [throw]

/-- Decoding the named contractions of a marked presentation returns that exact presentation. -/
@[simp] theorem validateContractionShape_ofPresentation (p : PresentationShape) :
    validateContractionShape p.fan.rays (p.labels.toList.map (fun i => p.fan.rays[i.val]'i.isLt))
      p.contractionRays (p.fan.rays[p.offset.val]'p.offset.isLt) = .ok p := by
  have labelRays : p.labels.toList.map (fun i => p.fan.rays[i]) ⊆ p.fan.rays.toList := by
    intro ray mem
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp mem
    exact Array.getElem_mem_toList i.isLt
  obtain ⟨q, checked⟩ := validateContractionShape_exists_iff.mpr
    ⟨p.fan.smoothCycle, labelRays, p.contractionRays_subset, Array.getElem_mem_toList p.offset.isLt,
      p.contractionRays_nodup, p.origin_not_mem_contractionRays⟩
  obtain ⟨rays, labels, order, origin⟩ := validateContractionShape_serializes checked
  exact checked.trans (congrArg Except.ok (PresentationShape.eq_of_contractionData rays labels order origin))

end ClusterFactorization.RawPresentation
