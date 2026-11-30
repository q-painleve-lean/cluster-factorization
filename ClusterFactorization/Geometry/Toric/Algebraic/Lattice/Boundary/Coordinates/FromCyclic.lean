/-
Copyright (c) 2026 The ClusterFactorization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ClusterFactorization contributors
-/

module

public import ClusterFactorization.Geometry.Toric.Algebraic.Fan.Marked.FromCyclic
public import ClusterFactorization.Geometry.Toric.Algebraic.Lattice.Boundary.Coordinates.Contraction

import Mathlib.Data.List.Forall2

/-! # Certification of the challenge's contraction in the integer validator -/

public section

namespace QPainleveChallenge.Toric

open ClusterFactorization ClusterFactorization.Boundary

variable {r : ℕ} {m : ℕ}

private def namedVertices (cycle : Cycle m) (name : Fin cycle.vertices.length ↪ ZMod r) :
    List (ℕ × ZMod r) :=
  (List.finRange cycle.vertices.length).map (fun i => ((cycle.vertices.get i).id, name i))

private def nameBeforeInsert (cycle : Cycle m) (lower : m ≤ cycle.vertices.length)
    (edge : Fin cycle.vertices.length) (name : Fin (cycle.subdivide lower edge).vertices.length ↪ ZMod r) :
    Fin cycle.vertices.length ↪ ZMod r :=
  ⟨fun i => name (cycle.subdivideLift lower edge i),
    fun _ _ eq => Fin.succAbove_right_inj.mp ((finCongr (cycle.length_subdivide lower edge).symm).injective
      (name.injective eq))⟩

private theorem subdivideLift_ne (cycle : Cycle m) (lower : m ≤ cycle.vertices.length)
    (edge i : Fin cycle.vertices.length) :
    cycle.subdivideLift lower edge i ≠ cycle.subdivideInserted lower edge :=
  fun eq => Fin.succAbove_ne _ _ ((finCongr (cycle.length_subdivide lower edge).symm).injective eq)

private theorem subdivide_cases (cycle : Cycle m) (lower : m ≤ cycle.vertices.length)
    (edge : Fin cycle.vertices.length) (i : Fin (cycle.subdivide lower edge).vertices.length) :
    i = cycle.subdivideInserted lower edge ∨ ∃ j, cycle.subdivideLift lower edge j = i := by
  let resize := finCongr (cycle.length_subdivide lower edge)
  by_cases inserted : resize i = edge.succ
  · exact Or.inl (resize.eq_symm_apply.mpr inserted)
  · obtain ⟨j, lifted⟩ := Fin.exists_succAbove_eq inserted
    exact Or.inr ⟨j, (resize.eq_symm_apply.mpr lifted.symm).symm⟩

private theorem namedVertices_insert (cycle : Cycle m) (lower : m ≤ cycle.vertices.length)
    (edge : Fin cycle.vertices.length) (name : Fin (cycle.subdivide lower edge).vertices.length ↪ ZMod r) :
    namedVertices (cycle.subdivide lower edge) name =
      (namedVertices cycle (nameBeforeInsert cycle lower edge name)).insertIdx
        (edge.val + 1) (cycle.vertices.length, name (cycle.subdivideInserted lower edge)) := by
  unfold namedVertices
  rw [cycle.map_subdivide lower edge]
  have old :
      ((List.finRange cycle.vertices.length).map
        (fun i => (((cycle.subdivide lower edge).vertices.get (cycle.subdivideLift lower edge i)).id,
          name (cycle.subdivideLift lower edge i)))) =
      (List.finRange cycle.vertices.length).map (fun i => ((cycle.vertices.get i).id,
        nameBeforeInsert cycle lower edge name i)) := by
    apply List.map_congr_left
    intro i _
    exact congrArg (fun v => (v.id, name (cycle.subdivideLift lower edge i)))
      (cycle.subdivide_get_lift lower edge i)
  rw [old]
  have insertedId : ((cycle.subdivide lower edge).vertices.get
      (cycle.subdivideInserted lower edge)).id = cycle.vertices.length :=
    cycle.subdivide_inserted_id lower edge
  rw [insertedId]

private theorem filter_insertIdx_of_false {A : Type*} (test : A → Bool) (x : A)
    (no : test x = false) (values : List A) (i : ℕ) :
    (values.insertIdx i x).filter test = values.filter test := by
  induction i generalizing values with
  | zero => simp [no]
  | succ i ih =>
    cases values with
    | nil => simp
    | cons y values =>
      rw [List.insertIdx_succ_cons, List.filter_cons, ih, List.filter_cons]

private theorem namedVertices_insert_filter (cycle : Cycle m) (lower : m ≤ cycle.vertices.length)
    (edge : Fin cycle.vertices.length) (name : Fin (cycle.subdivide lower edge).vertices.length ↪ ZMod r)
    (keep : ℕ × ZMod r → Bool)
    (inserted : keep (cycle.vertices.length, name (cycle.subdivideInserted lower edge)) = false)
    (survives : ∀ i, keep ((cycle.vertices.get i).id, name (cycle.subdivideLift lower edge i)) = true) :
    (namedVertices (cycle.subdivide lower edge) name).filter keep =
      namedVertices cycle (nameBeforeInsert cycle lower edge name) := by
  rw [namedVertices_insert, filter_insertIdx_of_false _ _ inserted]
  apply List.filter_eq_self.mpr
  intro v mem
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp mem
  exact survives i

private theorem vertex_id_lt (cycle : Cycle m) (i : Fin cycle.vertices.length) :
    (cycle.vertices.get i).id < cycle.vertices.length :=
  cycle.ids_lt _ (List.getElem_mem i.isLt)

private theorem lift_cyclic_intersection (cycle : Cycle m) (lower : m ≤ cycle.vertices.length)
    (edge i : Fin cycle.vertices.length) :
    cyclePairing (cycle.subdivide lower edge).vertices.length
      (cycle.subdivideLift lower edge i) (cycle.subdivideInserted lower edge) =
      (if i = edge then 1 else 0) + (if i = finRotate _ edge then 1 else 0) :=
  (cyclePairing_cast (cycle.length_subdivide lower edge).symm _ _).trans
    (cyclePairing_subdivide_inserted edge i)

variable [NeZero r] {u : ZMod r → ℤ × ℤ}
variable {I : Type} [Fintype I] [DecidableEq I]

private theorem contractStep_named_pairing (hu : IsSmoothCompleteFan u) (cycle : Cycle m)
    (lower : m ≤ cycle.vertices.length) (edge : Fin cycle.vertices.length)
    (name : Fin (cycle.subdivide lower edge).vertices.length ↪ ZMod r)
    (D : ZMod r → V (r := r) I)
    (square : form₀ u I (D (name (cycle.subdivideInserted lower edge)))
      (D (name (cycle.subdivideInserted lower edge))) = -1)
    (incidence : ∀ i j, i ≠ j → form₀ u I (D (name i)) (D (name j)) = cyclePairing _ i j)
    (i j : Fin cycle.vertices.length) (different : i ≠ j) :
    let next := contractStep u D (name (cycle.subdivideInserted lower edge))
    let before := nameBeforeInsert cycle lower edge name
    form₀ u I (next (before i)) (next (before j)) = cyclePairing _ i j := by
  let resize := finCongr (cycle.length_subdivide lower edge).symm
  have nextIncidence (i j : Fin (cycle.vertices.length + 1)) (different : i ≠ j) :
      form₀ u I (D (name (resize i))) (D (name (resize j))) = cyclePairing _ i j :=
    (incidence _ _ (fun eq => different (resize.injective eq))).trans
      (cyclePairing_cast (cycle.length_subdivide lower edge).symm i j)
  exact contractStep_cyclePairing hu D (resize.toEmbedding.trans name) edge square nextIncidence different

private def classesByName (p : PresentationShape) (A : V (r := r) I →ₗ[ℤ] p.LatticeCoordinates)
    (D : ZMod r → V (r := r) I) (names : List (ℕ × ZMod r)) : List (ℕ × p.LatticeCoordinates) :=
  names.map (fun v => (v.1, A (D v.2)))

private def namesMatch {cycle : Cycle m} (name : Fin cycle.vertices.length ↪ ZMod r)
    (records : List Insertion) (labels : List (ZMod r)) : Prop :=
  List.Forall₂ (fun step label => ∃ i : Fin cycle.vertices.length,
    (cycle.vertices.get i).id = step.insertedId ∧ name i = label) records labels

omit [NeZero r] in
private theorem namedVertices_names (cycle : Cycle m) (name : Fin cycle.vertices.length ↪ ZMod r) :
    (namedVertices cycle name).map Prod.snd = List.ofFn name := by
  rw [namedVertices, List.map_map, List.ofFn_eq_map]
  rfl

private def hasOffDiagonalPairing (D : ZMod r → V (r := r) I) (names : List (ZMod r)) : Prop :=
  ∀ i j : Fin names.length, i ≠ j →
    form₀ u I (D names[i]) (D names[j]) = cyclePairing _ i j

private theorem hasOffDiagonalPairing_ofFn {n : ℕ} (D : ZMod r → V (r := r) I)
    (f : Fin n → ZMod r)
    (incidence : ∀ i j, i ≠ j → form₀ u I (D (f i)) (D (f j)) = cyclePairing _ i j) :
    hasOffDiagonalPairing (u := u) D (List.ofFn f) := by
  intro i j different
  let resize := finCongr (List.length_ofFn (f := f))
  have eq := incidence (resize i) (resize j) (fun h => different (resize.injective h))
  have lookup (a : Fin (List.ofFn f).length) :
      (List.ofFn f)[a.val]'a.isLt = f (resize a) := List.getElem_ofFn a.isLt
  change form₀ u I (D ((List.ofFn f)[i.val]'i.isLt)) (D ((List.ofFn f)[j.val]'j.isLt)) = _
  rw [lookup i, lookup j]
  exact eq.trans (cyclePairing_cast (List.length_ofFn (f := f)) i j)

private theorem trace_of_named_history (p : PresentationShape) (hu : IsSmoothCompleteFan u)
    (A : V (r := r) I →ₗ[ℤ] p.LatticeCoordinates)
    (pairing : ∀ x y, (p.fan.gram p.labels.size).toBilin' (A x) (A y) = form₀ u I x y)
    {cycle : Cycle m} (history : History m cycle)
    (name : Fin cycle.vertices.length ↪ ZMod r) (D : ZMod r → V (r := r) I) (labels : List (ZMod r))
    (ordered : namesMatch name history.reverseInsertions labels)
    (squares : ∀ C ∈ (contract u labels D).2, form₀ u I C C = -1)
    (incidence : ∀ i j, i ≠ j → form₀ u I (D (name i)) (D (name j)) = cyclePairing _ i j) :
    ∃ removed,
      ContractionTrace p history.reverseInsertions (classesByName p A D (namedVertices cycle name))
        (classesByName p A (contract u labels D).1
          ((namedVertices cycle name).filter (fun v => v.2 ∉ labels))) removed ∧
      removed.map Prod.snd = (contract u labels D).2.map A ∧
      hasOffDiagonalPairing (u := u) (contract u labels D).1
        (((namedVertices cycle name).filter (fun v => v.2 ∉ labels)).map Prod.snd) := by
  induction history generalizing D labels with
  | initial positive =>
    have empty : labels = [] := List.forall₂_nil_left_iff.mp (by simpa only [namesMatch,
      History.reverseInsertions_initial] using ordered)
    subst labels
    simp only [contract_nil, List.not_mem_nil, not_false_eq_true, decide_true, List.filter_true,
      History.reverseInsertions_initial, List.map_nil]
    rw [namedVertices_names]
    exact ⟨[], .nil _, rfl, hasOffDiagonalPairing_ofFn D name incidence⟩
  | @insert cycle history lower edge ih =>
    let ins := Insertion.mk cycle.vertices[edge].id cycle.vertices[finRotate _ edge].id cycle.vertices.length
    let new := cycle.subdivide lower edge
    let inserted := cycle.subdivideInserted lower edge
    let before := nameBeforeInsert cycle lower edge name
    let lift := cycle.subdivideLift lower edge
    unfold namesMatch at ordered
    rw [History.reverseInsertions_insert] at ordered
    obtain ⟨first, rest, ⟨position, positionId, positionName⟩, restNames, rfl⟩ :=
      List.forall₂_cons_left_iff.mp ordered
    have firstName : name inserted = first := by
      rcases subdivide_cases cycle lower edge position with hit | ⟨j, atOld⟩
      · exact (congrArg name hit.symm).trans positionName
      · have smaller := vertex_id_lt cycle j
        have same : (new.vertices.get (lift j)).id = (cycle.vertices.get j).id :=
          congrArg Vertex.id (cycle.subdivide_get_lift lower edge j)
        have bad : (cycle.vertices.get j).id = cycle.vertices.length :=
          same.symm.trans ((congrArg (fun k => (new.vertices.get k).id) atOld).trans positionId)
        exact (smaller.ne bad).elim
    have laterIds : List.Forall₂ (fun step label => step.insertedId < cycle.vertices.length ∧
        ∃ i : Fin new.vertices.length, (new.vertices.get i).id = step.insertedId ∧ name i = label)
        history.reverseInsertions rest :=
      (List.forall₂_and_left ..).mpr
        ⟨fun _ mem => history.reverseInsertions_id_lt mem, restNames⟩
    have later : namesMatch before history.reverseInsertions rest := by
      apply List.Forall₂.imp _ laterIds
      rintro step label ⟨old, j, id, same⟩
      rcases subdivide_cases cycle lower edge j with hit | ⟨i, pos⟩
      · have bad : step.insertedId = cycle.vertices.length := by
          rw [← id, hit]
          exact cycle.subdivide_inserted_id lower edge
        exact (old.ne bad).elim
      · refine ⟨i, ?_, ?_⟩
        · have hLift : (new.vertices.get (lift i)).id = (cycle.vertices.get i).id :=
            congrArg Vertex.id (cycle.subdivide_get_lift lower edge i)
          exact hLift.symm.trans ((congrArg (fun k => (new.vertices.get k).id) pos).trans id)
        · exact (congrArg name pos).trans same
    have erasedIds :
        (namedVertices new name).filter (fun v => v.1 != ins.insertedId) = namedVertices cycle before := by
      apply namedVertices_insert_filter
      · simp [ins]
      · intro i
        exact bne_iff_ne.mpr (vertex_id_lt cycle i).ne
    have erasedNames :
        (namedVertices new name).filter (fun v => v.2 != first) = namedVertices cycle before := by
      apply namedVertices_insert_filter
      · simp [← firstName, inserted]
      · intro i
        exact bne_iff_ne.mpr (fun eq => subdivideLift_ne cycle lower edge i (name.injective (eq.trans firstName.symm)))
    have survivors :
        (namedVertices cycle before).filter (fun v => v.2 ∉ rest) =
          (namedVertices new name).filter (fun v => v.2 ∉ first :: rest) := by
      rw [← erasedNames, List.filter_filter]
      congr 1
      funext v
      apply Bool.eq_iff_iff.mpr
      simp [List.mem_cons, and_comm]
    simp only [contract_cons, List.mem_cons, forall_eq_or_imp] at squares
    let next := contractStep u D first
    have next_pairing (i j : Fin cycle.vertices.length) (different : i ≠ j) :
        form₀ u I (next (before i)) (next (before j)) = cyclePairing _ i j := by
      have square : form₀ u I (D (name inserted)) (D (name inserted)) = -1 := firstName.symm ▸ squares.1
      have result := contractStep_named_pairing hu cycle lower edge name D square incidence i j different
      change form₀ u I (contractStep u D (name inserted) (before i))
        (contractStep u D (name inserted) (before j)) = _ at result
      rw [firstName] at result
      exact result
    obtain ⟨removed, trace, comparison, finalPairing⟩ := ih before next rest later squares.2 next_pairing
    have updated :
        (((classesByName p A D (namedVertices new name)).filter (fun v => v.1 != ins.insertedId)).map
          (fun v => (v.1, v.2 + (p.fan.gram p.labels.size).toBilin' v.2 (A (D first)) • A (D first)))) =
        classesByName p A next (namedVertices cycle before) := by
      unfold classesByName
      rw [List.filter_map]
      change (((namedVertices new name).filter (fun v => v.1 != ins.insertedId)).map _).map _ = _
      rw [erasedIds, List.map_map]
      apply List.map_congr_left
      intro v _
      change (v.1, A (D v.2) + (p.fan.gram p.labels.size).toBilin' (A (D v.2)) (A (D first)) • A (D first)) =
        (v.1, A (contractStep u D first v.2))
      rw [pairing, contractStep_apply, map_add, map_smul]
    have head_mem : (ins.insertedId, A (D first)) ∈ classesByName p A D (namedVertices new name) := by
      apply List.mem_map.mpr
      refine ⟨(ins.insertedId, first), ?_, rfl⟩
      apply List.mem_map.mpr
      refine ⟨inserted, List.mem_finRange _, ?_⟩
      exact Prod.ext (Cycle.subdivide_inserted_id cycle lower edge) firstName
    have step_incidence (v) (mem : v ∈ classesByName p A D (namedVertices new name))
        (distinct : v.1 ≠ ins.insertedId) :
        (p.fan.gram p.labels.size).toBilin' v.2 (A (D first)) = ins.expectedIntersection v.1 := by
      obtain ⟨entry, he, rfl⟩ := List.mem_map.mp mem
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp he
      rcases subdivide_cases cycle lower edge i with hit | ⟨j, pos⟩
      · apply (distinct ?_).elim
        rw [hit]
        exact cycle.subdivide_inserted_id lower edge
      · change (p.fan.gram p.labels.size).toBilin' (A (D (name i))) (A (D first)) =
          ins.expectedIntersection ((new.vertices.get i).id)
        have separates : i ≠ inserted := fun eq => subdivideLift_ne cycle lower edge j (pos.trans eq)
        rw [pairing, ← firstName, incidence i inserted separates, ← pos]
        change cyclePairing _ (lift j) inserted = _
        rw [lift_cyclic_intersection, show (new.vertices.get (lift j)).id = (cycle.vertices.get j).id from
          congrArg Vertex.id (cycle.subdivide_get_lift lower edge j)]
        have test (k : Fin cycle.vertices.length) :
            (cycle.vertices.get j).id = (cycle.vertices.get k).id ↔ j = k :=
          cycle.vertexId_injective.eq_iff
        change (if j = edge then (1 : ℤ) else 0) + (if j = finRotate _ edge then 1 else 0) =
          (if (cycle.vertices.get j).id = (cycle.vertices.get edge).id then 1 else 0) +
            (if (cycle.vertices.get j).id = (cycle.vertices.get (finRotate _ edge)).id then 1 else 0)
        simp only [test]
    have tail : ContractionTrace p history.reverseInsertions
        (((classesByName p A D (namedVertices new name)).filter (fun v => v.1 != ins.insertedId)).map
          (fun v => (v.1, v.2 + (p.fan.gram p.labels.size).toBilin' v.2 (A (D first)) • A (D first))))
        (classesByName p A (contract u rest next).1
          ((namedVertices new name).filter (fun v => v.2 ∉ first :: rest))) removed := by
      rw [updated, ← survivors]
      exact trace
    refine ⟨(ins.insertedId, A (D first)) :: removed, ?_, ?_, ?_⟩
    · rw [history.reverseInsertions_insert, contract_cons]
      exact .cons _ head_mem ((pairing _ _).trans squares.1) step_incidence tail
    · simp only [contract_cons, List.map_cons, comparison, next]
    · rw [contract_cons, ← survivors]
      exact finalPairing

private theorem original_ray_order {ρ : I → ZMod r} {c : List (ZMod r)}
    (hc : IsContraction u ρ c) (hu : IsSmoothCompleteFan u) {k : ℕ} (e : Fin k ≃ I) :
    let p := hc.toPresentation hu e
    let name := (p.rayOfVertex.trans (hc.rayIndex hu e)).toEmbedding
    (namedVertices p.cycle name).map Prod.snd =
      (remaining ([] : List (ZMod r))).rotate hc.firstRemaining.val := by
  let p := hc.toPresentation hu e
  let name := (p.rayOfVertex.trans (hc.rayIndex hu e)).toEmbedding
  let left := (namedVertices p.cycle name).map Prod.snd
  let right := (remaining ([] : List (ZMod r))).rotate hc.firstRemaining.val
  have leftLength : left.length = p.cycle.vertices.length := by simp [left, namedVertices]
  have rightLength : right.length = r := by
    simpa only [right, List.length_rotate, List.length_nil, Nat.add_zero] using
      (remaining_length (r := r) (c := []) List.nodup_nil)
  have rays : p.fan.rays.size = r :=
    (congrArg (fun f : Fan => f.rays.size) (hc.toPresentation_fan hu e)).trans hu.toFan_size
  change left = right
  apply List.ext_getElem (leftLength.trans ((p.cycle_length.trans rays).trans rightLength.symm))
  intro i hi hj
  let pos : Fin p.cycle.vertices.length := ⟨i, hi.trans_eq leftLength⟩
  have got : right[pos.val]? = some (name pos) := hc.toPresentation_rayOfVertex hu e pos
  have lookup : right[i] = name pos := Option.some.inj ((List.getElem?_eq_getElem hj).symm.trans got)
  have mapped : left = (List.finRange p.cycle.vertices.length).map name := by
    simp only [left, namedVertices, List.map_map]
    rfl
  have entry := getElem_congr mapped (i := i) rfl hi
  simp only [List.getElem_map, List.getElem_finRange] at entry
  exact entry.trans lookup.symm

/-- The original contraction hypotheses certify the native coordinate computation.
The resulting boundary and exceptional classes are the original classes in the auxiliary
quotient, in the order used by the coordinate API. -/
theorem IsContraction.coordinates {ρ : I → ZMod r} {c : List (ZMod r)}
    (hc : IsContraction u ρ c) (hu : IsSmoothCompleteFan u) {k : ℕ} (e : Fin k ≃ I) :
    let p := hc.toPresentation hu e
    let A := fun x : V (r := r) I => hc.auxiliaryEquiv hu e (Submodule.Quotient.mk x)
    ∃ (d : ℕ) (s : Coordinates p d), Boundary.coordinates p = .ok ⟨d, s⟩ ∧
      s.boundaryClasses.map Prod.snd = (remaining c).map (A ∘ finalBoundary u ρ c) ∧
      s.exceptional.map Prod.snd = ((contractedClasses u ρ c).map A).reverse ∧
      ∀ i j : Fin (remaining c).length, i ≠ j →
        form₀ u I (finalBoundary u ρ c (remaining c)[i]) (finalBoundary u ρ c (remaining c)[j]) =
          cyclePairing _ i j := by
  let p := hc.toPresentation hu e
  let A : V (r := r) I →ₗ[ℤ] p.LatticeCoordinates :=
    (hc.auxiliaryEquiv hu e).toLinearMap.comp (relations u I).mkQ
  let name := (p.rayOfVertex.trans (hc.rayIndex hu e)).toEmbedding
  let D := blowupBoundary ρ
  have form (x y : V (r := r) I) :
      (p.fan.gram p.labels.size).toBilin' (A x) (A y) = form₀ u I x y := by
    have eq := hc.auxiliaryEquiv_pairing hu e (Submodule.Quotient.mk x) (Submodule.Quotient.mk y)
    rw [picBlowupForm_mk_mk] at eq
    exact eq.symm
  have ordered : namesMatch name p.history.reverseInsertions c := hc.toPresentation_reverseInsertions hu e
  have square : ∀ C ∈ (contract u c D).2, form₀ u I C C = -1 := by
    simpa only [contractedClasses_eq, D] using hc.sq
  have incidence (i j : Fin p.cycle.vertices.length) (different : i ≠ j) :
      form₀ u I (D (name i)) (D (name j)) = cyclePairing _ i j :=
    hc.blowupBoundary_pairing hu e different
  obtain ⟨removed, trace, he, finalPairing⟩ := trace_of_named_history p hu A form p.history name D c ordered square incidence
  have initial : classesByName p A D (namedVertices p.cycle name) = p.markedBoundaryClasses := by
    unfold classesByName namedVertices PresentationShape.markedBoundaryClasses
    rw [List.map_map]
    apply List.map_congr_left
    intro i _
    exact Prod.ext rfl (hc.auxiliaryEquiv_boundaryClass hu e (p.rayOfVertex i))
  rw [initial] at trace
  obtain ⟨d, s, checked, hb, hx⟩ := coordinates_of_trace trace
  have remainingOrder : ((namedVertices p.cycle name).filter (fun v => v.2 ∉ c)).map Prod.snd = remaining c := by
    change ((namedVertices p.cycle name).filter ((fun j : ZMod r => decide (j ∉ c)) ∘ Prod.snd)).map
      Prod.snd = _
    rw [← List.filter_map, original_ray_order hc hu e, hc.filter_rotated_rays]
  refine ⟨d, s, checked, ?_, ?_, ?_⟩
  · rw [hb, classesByName, List.map_map, finalBoundary_eq]
    change (((namedVertices p.cycle name).filter (fun v => v.2 ∉ c)).map
      ((A ∘ (contract u c D).1) ∘ Prod.snd)) = _
    rw [← List.map_map, remainingOrder]
    rfl
  · rw [hx, List.map_reverse, he, contractedClasses_eq]
    rfl
  · rw [remainingOrder] at finalPairing
    rw [finalBoundary_eq]
    exact finalPairing

section MinimalLattice

variable {ρ : I → ZMod r} {c : List (ZMod r)}
variable (hc : IsContraction u ρ c) (hu : IsSmoothCompleteFan u) {k d : ℕ} (e : Fin k ≃ I)
variable (s : Coordinates (hc.toPresentation hu e) d)

private theorem mem_pic_iff_auxiliaryPairing
    (exceptionals : s.exceptional.map Prod.snd =
      ((contractedClasses u ρ c).map
        (fun C => hc.auxiliaryEquiv hu e (Submodule.Quotient.mk C))).reverse)
    (x : PicBlowup u I) :
    x ∈ pic u ρ hu c ↔ ∀ a ∈ s.exceptional,
      ((hc.toPresentation hu e).fan.gram (hc.toPresentation hu e).labels.size).toBilin'
        (hc.auxiliaryEquiv hu e x) a.2 = 0 := by
  rw [mem_pic_iff]
  constructor
  · intro hx a ha
    have mem := List.mem_map_of_mem (f := Prod.snd) ha
    rw [exceptionals, List.mem_reverse] at mem
    obtain ⟨C, hC, hclass⟩ := List.mem_map.mp mem
    rw [← hclass, ← hc.auxiliaryEquiv_pairing hu e]
    exact hx C hC
  · intro hx C hC
    have mem : hc.auxiliaryEquiv hu e (Submodule.Quotient.mk C) ∈ s.exceptional.map Prod.snd := by
      rw [exceptionals, List.mem_reverse]
      exact List.mem_map_of_mem hC
    obtain ⟨a, ha, hclass⟩ := List.mem_map.mp mem
    rw [hc.auxiliaryEquiv_pairing hu e, ← hclass]
    exact hx a ha

/-- The projection and embedding of a matching contraction give linear coordinates
on the original minimal lattice. -/
noncomputable def IsContraction.picEquiv
    (exceptionals : s.exceptional.map Prod.snd =
      ((contractedClasses u ρ c).map
        (fun C => hc.auxiliaryEquiv hu e (Submodule.Quotient.mk C))).reverse) :
    pic u ρ hu c ≃ₗ[ℤ] (Fin d → ℤ) := by
  let a := hc.auxiliaryEquiv hu e
  let forward := s.projection.comp (a.toLinearMap.comp (pic u ρ hu c).subtype)
  let inverse := (a.symm.toLinearMap.comp s.embedding).codRestrict (pic u ρ hu c) (by
    intro x
    apply (mem_pic_iff_auxiliaryPairing hc hu e s exceptionals _).mpr
    change ∀ q ∈ s.exceptional,
      ((hc.toPresentation hu e).fan.gram (hc.toPresentation hu e).labels.size).toBilin'
        (a (a.symm (s.embedding x))) q.2 = 0
    rw [a.apply_symm_apply]
    exact fun q hq => s.orthogonal q hq x)
  apply LinearEquiv.ofLinearMap forward inverse
  · apply LinearMap.ext
    intro x
    change s.projection (a (a.symm (s.embedding x))) = x
    rw [a.apply_symm_apply, s.project_embed]
  · apply LinearMap.ext
    intro x
    apply Subtype.ext
    change a.symm (s.embedding (s.projection (a x))) = (x : PicBlowup u I)
    rw [s.embedding_project_of_orthogonal _ ((mem_pic_iff_auxiliaryPairing hc hu e s exceptionals _).mp x.prop),
      a.symm_apply_apply]

@[simp] theorem IsContraction.picEquiv_apply {exceptionals}
    (x : pic u ρ hu c) :
    hc.picEquiv hu e s exceptionals x = s.projection (hc.auxiliaryEquiv hu e x) := (rfl)

/-- Projecting the original minimal lattice preserves its intersection form. -/
theorem IsContraction.picEquiv_pairing {exceptionals} (x y : pic u ρ hu c) :
    picForm u ρ hu c x y = s.gram.toBilin' (hc.picEquiv hu e s exceptionals x)
      (hc.picEquiv hu e s exceptionals y) := by
  rw [picForm_apply, hc.auxiliaryEquiv_pairing hu e, hc.picEquiv_apply, hc.picEquiv_apply, ← s.pairing,
    s.embedding_project_of_orthogonal _ ((mem_pic_iff_auxiliaryPairing hc hu e s exceptionals _).mp x.prop),
    s.embedding_project_of_orthogonal _ ((mem_pic_iff_auxiliaryPairing hc hu e s exceptionals _).mp y.prop)]

end MinimalLattice

end QPainleveChallenge.Toric
