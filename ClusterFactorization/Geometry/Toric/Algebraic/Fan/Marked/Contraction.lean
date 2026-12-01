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
  let position := p.cycle.vertexIdEquiv.symm
  p.history.reverseInsertions.attach.map fun step =>
    let vertex := position ⟨step.val.insertedId, p.history.reverseInsertions_id_lt step.property⟩
    p.fan.rays[p.rayOfVertex vertex]

@[simp] theorem length_contractionRays (p : PresentationShape) :
    p.contractionRays.length = p.history.reverseInsertions.length := by
  simp [contractionRays]

/-- Read a contraction ray at its original history position. -/
theorem contractionRays_getElem? (p : PresentationShape) (k : ℕ) (bound : k < p.history.reverseInsertions.length) :
    let id : Fin p.cycle.vertices.length :=
      ⟨p.history.reverseInsertions[k].insertedId, p.history.reverseInsertions_id_lt (List.getElem_mem bound)⟩
    p.contractionRays[k]? = some p.fan.rays[p.rayOfVertex (p.cycle.vertexIdEquiv.symm id)] := by
  unfold contractionRays
  rw [List.getElem?_eq_getElem (by simpa using bound), List.getElem_map, List.getElem_attach]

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

end ClusterFactorization.RawPresentation
