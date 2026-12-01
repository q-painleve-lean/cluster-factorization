/-
Copyright (c) 2026 The ClusterFactorization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ClusterFactorization contributors
-/

module

public import ClusterFactorization.Combinatorics.Graph.Cycle.History.Basic

import Mathlib.Data.List.Basic
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.Forall2
import Mathlib.Data.List.InsertIdx
import Mathlib.Data.List.Nodup

/-! # Reconstructing directed boundary insertions from erasures -/

public section

namespace ClusterFactorization.Boundary.History

/-- Positions in the final cycle of the vertices to erase, in contraction order. -/
def erasurePositions {n : ℕ} {c : Cycle n} (h : History n c) : List (Fin c.vertices.length) :=
  let position := c.vertexIdEquiv.symm
  h.reverseInsertions.attach.map fun step => position ⟨step.val.insertedId, h.reverseInsertions_id_lt step.property⟩

@[simp] theorem length_erasurePositions {n : ℕ} {c : Cycle n} (h : History n c) :
    h.erasurePositions.length = h.reverseInsertions.length := by
  simp [erasurePositions]

/-- Read the position belonging to the persistent ID of the specified contraction. -/
theorem erasurePositions_getElem? {n : ℕ} {c : Cycle n} (h : History n c)
    (i : ℕ) (bound : i < h.reverseInsertions.length) :
    let id : Fin c.vertices.length :=
      ⟨h.reverseInsertions[i].insertedId, h.reverseInsertions_id_lt (List.getElem_mem bound)⟩
    h.erasurePositions[i]? = some (c.vertexIdEquiv.symm id) := by
  unfold erasurePositions
  rw [List.getElem?_eq_getElem (by simpa using bound), List.getElem_map, List.getElem_attach]

@[simp] theorem erasurePositions_initial {n : ℕ} (positive : 0 < n) :
    (History.initial positive).erasurePositions = [] := by
  simp [erasurePositions]

/-- The newly inserted vertex is erased first; the old erasure positions are lifted. -/
@[simp] theorem erasurePositions_insert {n : ℕ} {c : Cycle n} (h : History n c)
    (lower : n ≤ c.vertices.length) (edge : Fin c.vertices.length) :
    (h.insert lower edge).erasurePositions =
      c.subdivideInserted lower edge :: h.erasurePositions.map (c.subdivideLift lower edge) := by
  let next := h.insert lower edge
  have length : next.reverseInsertions.length = h.reverseInsertions.length + 1 := by
    rw [reverseInsertions_insert, List.length_cons]
  change next.erasurePositions = _
  apply List.ext_getElem?
  intro i
  cases i with
  | zero =>
    have bound : 0 < next.reverseInsertions.length := by rw [length]; omega
    rw [next.erasurePositions_getElem? 0 bound, List.getElem?_cons_zero]
    apply congrArg some
    apply (c.subdivide lower edge).vertexId_injective
    dsimp only
    have newest : next.reverseInsertions[0].insertedId = c.vertices.length := by
      simp [next, reverseInsertions_insert]
    exact ((c.subdivide lower edge).vertexIdEquiv_symm_get _).trans
      (newest.trans (c.subdivide_inserted_id lower edge).symm)
  | succ i =>
    rw [List.getElem?_cons_succ, List.getElem?_map]
    by_cases bound : i < h.reverseInsertions.length
    · have stepBound : i + 1 < next.reverseInsertions.length := by rw [length]; omega
      rw [next.erasurePositions_getElem? (i + 1) stepBound, h.erasurePositions_getElem? i bound, Option.map_some]
      apply congrArg some
      apply (c.subdivide lower edge).vertexId_injective
      dsimp only
      have same : next.reverseInsertions[i+1].insertedId = h.reverseInsertions[i].insertedId := by
        simp [next, reverseInsertions_insert]
      let id : Fin c.vertices.length := ⟨h.reverseInsertions[i].insertedId,
        h.reverseInsertions_id_lt (List.getElem_mem bound)⟩
      exact ((c.subdivide lower edge).vertexIdEquiv_symm_get _).trans
        (same.trans ((c.vertexIdEquiv_symm_get id).symm.trans
          (congrArg Vertex.id (c.subdivide_get_lift lower edge (c.vertexIdEquiv.symm id))).symm))
    · have stop : h.erasurePositions.length ≤ i := by
        simpa using Nat.le_of_not_gt bound
      have stopNext : next.erasurePositions.length ≤ i + 1 := by
        simp only [length_erasurePositions, length]
        exact Nat.succ_le_succ (Nat.le_of_not_gt bound)
      rw [List.getElem?_eq_none stopNext, List.getElem?_eq_none stop]
      rfl

/-- Erasure positions have inserted IDs, outside the original minimal boundary. -/
private theorem le_id_of_mem_erasurePositions {n : ℕ} {c : Cycle n} (h : History n c)
    {i : Fin c.vertices.length} (mem : i ∈ h.erasurePositions) : n ≤ c.vertices[i].id := by
  obtain ⟨step, _, rfl⟩ := List.mem_map.mp mem
  simpa only [Fin.getElem_fin, c.vertexIdEquiv_symm_get] using h.reverseInsertions_id_ge step.property

/-- Each vertex appears at most once in the specified erasures. -/
theorem erasurePositions_nodup {n : ℕ} {c : Cycle n} (h : History n c) : h.erasurePositions.Nodup := by
  induction h with
  | initial positive => simp
  | @insert old prior lower edge ih =>
    rw [erasurePositions_insert, List.nodup_cons]
    constructor
    · intro present
      obtain ⟨i, _, equal⟩ := List.mem_map.mp present
      have ids := congrArg (fun j : Fin (old.subdivide lower edge).vertices.length =>
        (old.subdivide lower edge).vertices[j].id) equal
      have smaller := old.ids_lt _ (List.getElem_mem i.isLt)
      have atLift := congrArg Vertex.id (old.subdivide_get_lift lower edge i)
      change (old.subdivide lower edge).vertices[old.subdivideLift lower edge i].id =
        (old.subdivide lower edge).vertices[old.subdivideInserted lower edge].id at ids
      rw [atLift, old.subdivide_inserted_id] at ids
      exact (Nat.ne_of_lt smaller) ids
    · exact ih.map (fun _ _ eq => Fin.succAbove_right_injective ((finCongr _).injective eq))

private theorem id_getElem_erasurePositions {n : ℕ} {c : Cycle n} (h : History n c)
    (i : ℕ) (bound : i < h.erasurePositions.length) :
    c.vertices[h.erasurePositions[i]].id = c.vertices.length - (i + 1) := by
  have atRecord : i < h.reverseInsertions.length := by simpa only [length_erasurePositions] using bound
  have atPosition := h.erasurePositions_getElem? i atRecord
  rw [List.getElem?_eq_getElem bound] at atPosition
  exact (congrArg (fun j : Fin c.vertices.length => c.vertices[j].id) (Option.some.inj atPosition)).trans
    ((c.vertexIdEquiv_symm_get _).trans (h.reverseInsertions_insertedId i atRecord))

/-- The erasures visit exactly the vertices with a nonminimal ID. -/
theorem mem_erasurePositions_iff {n : ℕ} {c : Cycle n} (h : History n c)
    {i : Fin c.vertices.length} : i ∈ h.erasurePositions ↔ n ≤ c.vertices[i].id := by
  refine ⟨h.le_id_of_mem_erasurePositions, fun inserted => ?_⟩
  let id := c.vertices[i].id
  change n ≤ id at inserted
  let k := c.vertices.length - (id + 1)
  have below : id < c.vertices.length := c.ids_lt _ (List.getElem_mem i.isLt)
  have bound : k < h.erasurePositions.length := by
    rw [length_erasurePositions, h.reverseInsertions_length]
    change c.vertices.length - (id + 1) < c.vertices.length - n
    omega
  have atId := h.id_getElem_erasurePositions k bound
  have rank : c.vertices.length - (k + 1) = id := by
    change c.vertices.length - (c.vertices.length - (id + 1) + 1) = id
    omega
  exact (c.vertexId_injective (atId.trans rank)) ▸ List.getElem_mem bound

private theorem erasurePositions_decreasing {n : ℕ} {c : Cycle n} (h : History n c) :
    h.erasurePositions.Pairwise (fun i j => c.vertices[j].id < c.vertices[i].id) := by
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj before
  rw [h.id_getElem_erasurePositions j hj, h.id_getElem_erasurePositions i hi]
  rw [length_erasurePositions, h.reverseInsertions_length] at hj
  omega

/-- Removing an inserted vertex deletes exactly its position from the erasure order.
The survivor map transports the other positions back into the original cycle. -/
theorem Erasure.erasurePositions_map {n : ℕ} {c : Cycle n} {q : Fin c.vertices.length}
    (e : Erasure c q) (h : History n c) (inserted : n ≤ c.vertices[q].id) :
    e.history.erasurePositions.map e.oldPosition = h.erasurePositions.erase q := by
  have inserted_iff (i : Fin e.cycle.vertices.length) :
      n ≤ e.cycle.vertices[i].id ↔ n ≤ c.vertices[e.oldPosition i].id := by
    rw [e.vertex_id]
    rw [idAfterErase_def]
    split <;> omega
  have newNodup : (e.history.erasurePositions.map e.oldPosition).Nodup :=
    e.history.erasurePositions_nodup.map e.oldPosition_injective
  have perm : (e.history.erasurePositions.map e.oldPosition).Perm (h.erasurePositions.erase q) := by
    apply (List.perm_ext_iff_of_nodup newNodup (h.erasurePositions_nodup.erase q)).mpr
    intro j
    rw [h.erasurePositions_nodup.mem_erase_iff, h.mem_erasurePositions_iff]
    constructor
    · rintro found
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp found
      exact ⟨e.oldPosition_ne i, (inserted_iff i).mp (e.history.mem_erasurePositions_iff.mp hi)⟩
    · rintro ⟨survives, bound⟩
      obtain ⟨i, rfl⟩ := e.exists_oldPosition survives
      exact List.mem_map.mpr ⟨i, e.history.mem_erasurePositions_iff.mpr ((inserted_iff i).mpr bound), rfl⟩
  refine List.Perm.eq_of_pairwise (le := fun i j => c.vertices[j].id < c.vertices[i].id)
    (fun _ _ _ _ ab ba => (Nat.lt_asymm ab ba).elim) ?_ (h.erasurePositions_decreasing.erase q) perm
  apply List.pairwise_map.mpr
  apply e.history.erasurePositions_decreasing.imp
  intro i j ordered
  rw [e.vertex_id i, e.vertex_id j] at ordered
  simp only [idAfterErase_def] at ordered
  split at ordered <;> split at ordered <;> omega

/-- Transport the erasures between equal directed histories without exposing the lookup. -/
theorem erasurePositions_eq_map_of_heq {n m : ℕ} {c : Cycle n} {d : Cycle m}
    {h : History n c} {k : History m d} (n_eq : m = n)
    (vertices : d.vertices = c.vertices) (histories : HEq k h) :
    k.erasurePositions = h.erasurePositions.map (finCongr (congrArg List.length vertices).symm) := by
  subst m
  have cycles : d = c := by
    cases d
    cases c
    cases vertices
    rfl
  subst d
  cases eq_of_heq histories
  simp

variable {A : Type*} [BEq A] [LawfulBEq A]

/-- Read erasures backwards as subdivisions. The cyclic order starts at a vertex
that survives every erasure. The list `tail` gives all other vertices in order. -/
def ofTailErasures {n : ℕ} (positive : 0 < n) :
    (removed tail : List A) → removed.Nodup → removed ⊆ tail →
    tail.length + 1 = n + removed.length →
      { h : Sigma (History n) // h.1.vertices.length = tail.length + 1 }
  | [], tail, _, _, count =>
    ⟨⟨Cycle.initial n positive, .initial positive⟩, by simpa using count.symm⟩
  | a :: later, tail, distinct, included, count => by
    have ha : a ∈ tail := included (List.mem_cons_self)
    have erased : (tail.erase a).length + 1 = tail.length := List.length_erase_add_one ha
    have includesLater : later ⊆ tail.erase a := by
      intro x hx
      have different : x ≠ a := fun same => (List.nodup_cons.mp distinct).1 (same ▸ hx)
      exact (List.mem_erase_of_ne different).mpr (included (List.mem_cons_of_mem _ hx))
    let prior := ofTailErasures positive later (tail.erase a) distinct.of_cons includesLater
      (by rw [erased]; simp only [List.length_cons] at count; omega)
    have someEdge : tail.idxOf a < prior.val.1.vertices.length := by
      rw [prior.property, erased]
      exact List.idxOf_lt_length_iff.mpr ha
    let edge : Fin prior.val.1.vertices.length := ⟨tail.idxOf a, someEdge⟩
    have size := prior.val.2.minimal_le
    exact ⟨⟨_, .insert prior.val.2 size edge⟩, by rw [Cycle.length_subdivide, prior.property, erased]⟩

theorem ofTailErasures_nil {n : ℕ} (positive : 0 < n) (tail : List A)
    (count : tail.length + 1 = n + ([] : List A).length) :
    (ofTailErasures positive [] tail List.nodup_nil (List.nil_subset _) count).val =
      ⟨Cycle.initial n positive, .initial positive⟩ :=
  (rfl)

/-- The last subdivision is at the position vacated by the first erasure. -/
theorem ofTailErasures_cons {n : ℕ} (positive : 0 < n) (a : A) (later tail : List A)
    (distinct : (a :: later).Nodup) (included : a :: later ⊆ tail)
    (count : tail.length + 1 = n + (a :: later).length)
    (laterIncluded : later ⊆ tail.erase a)
    (laterCount : (tail.erase a).length + 1 = n + later.length) :
    let prior := ofTailErasures positive later (tail.erase a) distinct.of_cons laterIncluded laterCount
    let edge : Fin prior.val.1.vertices.length := ⟨tail.idxOf a, by
      have mem : a ∈ tail := included List.mem_cons_self
      rw [prior.property, List.length_erase_add_one mem]
      exact List.idxOf_lt_length_iff.mpr mem⟩
    (ofTailErasures positive (a :: later) tail distinct included count).val =
      ⟨_, .insert prior.val.2 prior.val.2.minimal_le edge⟩ :=
  (rfl)

/-- The reverse insertion list removes precisely the given names, in order. -/
theorem ofTailErasures_labels {n : ℕ} (positive : 0 < n) (anchor : A)
    (removed tail : List A) (distinct : removed.Nodup) (included : removed ⊆ tail)
    (count : tail.length + 1 = n + removed.length) :
    let h := (ofTailErasures positive removed tail distinct included count).val
    List.Forall₂ (fun step label => ∃ i : Fin h.1.vertices.length,
      (h.1.vertices.get i).id = step.insertedId ∧ (anchor :: tail)[i.val]? = some label)
      h.2.reverseInsertions removed := by
  induction removed generalizing tail with
  | nil =>
    dsimp only
    rw [ofTailErasures_nil, reverseInsertions_initial]
    exact .nil
  | cons a later ih =>
    have ha : a ∈ tail := included List.mem_cons_self
    have hix : tail.idxOf a < tail.length := List.idxOf_lt_length_iff.mpr ha
    have erased : (tail.erase a).length + 1 = tail.length := List.length_erase_add_one ha
    have includesLater : later ⊆ tail.erase a := by
      intro x hx
      have different : x ≠ a := fun same => (List.nodup_cons.mp distinct).1 (same ▸ hx)
      exact (List.mem_erase_of_ne different).mpr (included (List.mem_cons_of_mem _ hx))
    have smaller : (tail.erase a).length + 1 = n + later.length := by
      rw [erased]
      simp only [List.length_cons] at count
      omega
    let prior := ofTailErasures positive later (tail.erase a) distinct.of_cons includesLater smaller
    let edge : Fin prior.val.1.vertices.length := ⟨tail.idxOf a, by
      rw [prior.property, erased]
      exact hix⟩
    let lower := prior.val.2.minimal_le
    have equations : (ofTailErasures positive (a :: later) tail distinct included count).val =
        ⟨_, .insert prior.val.2 lower edge⟩ :=
      ofTailErasures_cons positive a later tail distinct included count includesLater smaller
    have reinsert : (anchor :: tail.erase a).insertIdx (edge.val + 1) a = anchor :: tail := by
      change (anchor :: tail.erase a).insertIdx (tail.idxOf a + 1) a = anchor :: tail
      rw [List.insertIdx_succ_cons, List.erase_eq_eraseIdx_of_idxOf rfl]
      have eq := List.insertIdx_eraseIdx_getElem hix
      rw [List.getElem_idxOf hix] at eq
      rw [eq]
    dsimp only
    rw [equations, reverseInsertions_insert]
    apply List.Forall₂.cons
    · refine ⟨prior.val.1.subdivideInserted lower edge, ?_, ?_⟩
      · exact prior.val.1.subdivide_inserted_id lower edge
      · change (anchor :: tail)[edge.val + 1]? = _
        rw [← reinsert, List.getElem?_insertIdx_self]
        have hl : (anchor :: tail.erase a).length = prior.val.1.vertices.length := prior.property.symm
        rw [hl, ite_eq_left (Nat.succ_le_of_lt edge.isLt)]
    · apply List.Forall₂.imp _ (ih (tail.erase a) distinct.of_cons includesLater smaller)
      rintro step label ⟨i, key, name⟩
      refine ⟨prior.val.1.subdivideLift lower edge i, ?_, ?_⟩
      · exact (congrArg Vertex.id (prior.val.1.subdivide_get_lift lower edge i)).trans key
      · have index : (prior.val.1.subdivideLift lower edge i).val =
            if i.val ≤ edge.val then i.val else i.val + 1 := by
          simp only [Cycle.subdivideLift, finCongr_apply, Fin.val_cast, Fin.succAbove_succ_val]
        rw [index, ← reinsert]
        by_cases h : i.val ≤ edge.val
        · rw [ite_eq_left h, List.getElem?_insertIdx_of_lt (by omega)]
          exact name
        · rw [ite_eq_right h, List.getElem?_insertIdx_of_gt (by omega)]
          simpa using name

/-- Reconstruct the original directed history from its erasures read in any injective naming
of the vertices of the final cycle. -/
theorem ofTailErasures_erasurePositions {n : ℕ} {c : Cycle n} (h : History n c)
    (name : Fin c.vertices.length ↪ A) (removed tail : List A)
    (erasures : removed = h.erasurePositions.map name) (cyclic : tail = (List.ofFn name).tail)
    (distinct : removed.Nodup) (included : removed ⊆ tail)
    (count : tail.length + 1 = n + removed.length) :
    (ofTailErasures h.base_pos removed tail distinct included count).val = ⟨c, h⟩ := by
  induction h generalizing removed tail with
  | initial positive =>
    cases removed with
    | nil => exact ofTailErasures_nil positive tail count
    | cons a rest => simp at erasures
  | @insert old prior lower edge ih =>
    let oldName : Fin old.vertices.length ↪ A :=
      ⟨fun i => name (old.subdivideLift lower edge i), fun _ _ he =>
        Fin.succAbove_right_injective ((finCongr _).injective (name.injective he))⟩
    let newName := name (old.subdivideInserted lower edge)
    have full : List.ofFn name = (List.ofFn oldName).insertIdx (edge.val + 1) newName := by
      change List.ofFn name =
        (List.ofFn (fun i => name (old.subdivideLift lower edge i))).insertIdx (edge.val + 1)
          (name (old.subdivideInserted lower edge))
      simpa only [List.ofFn_eq_map] using old.map_subdivide lower edge name
    have tailInsert : tail = (List.ofFn oldName).tail.insertIdx edge.val newName := by
      rw [cyclic, full]
      cases hs : List.ofFn oldName with
      | nil => have := old.positive_length; simp only [List.ofFn_eq_nil_iff] at hs; omega
      | cons a rest => rw [List.insertIdx_succ_cons]; rfl
    have cons : removed = newName :: prior.erasurePositions.map oldName := by
      rw [erasurePositions_insert, List.map_cons, List.map_map] at erasures
      exact erasures
    cases removed with
    | nil => cases cons
    | cons a later =>
      have ha := (List.cons.inj cons).1
      have laterNames := (List.cons.inj cons).2
      have priorLength : (List.ofFn oldName).tail.length = old.vertices.length - 1 := by
        simp only [List.length_tail, List.length_ofFn]
      have indexLe : edge.val ≤ (List.ofFn oldName).tail.length := by
        rw [priorLength]
        exact Nat.le_sub_one_of_lt edge.isLt
      have newBound : edge.val < tail.length := by
        rw [tailInsert, List.length_insertIdx_of_le_length indexLe]
        omega
      have atEdge : tail[edge.val] = a :=
        (getElem_congr tailInsert rfl newBound).trans ((List.getElem_insertIdx_self _).trans ha.symm)
      have tailDistinct : tail.Nodup := by
        rw [cyclic]
        exact (List.nodup_ofFn_ofInjective name.injective).tail
      have idx : tail.idxOf a = edge.val := by
        rw [← atEdge, tailDistinct.idxOf_getElem]
      have cut : tail.erase a = (List.ofFn oldName).tail := by
        have erased := tailDistinct.erase_getElem edge.val newBound
        have erasedA : tail.erase a = tail.eraseIdx edge.val := (congrArg tail.erase atEdge).symm.trans erased
        exact erasedA.trans ((congrArg (fun l : List A => l.eraseIdx edge.val) tailInsert).trans
          (List.eraseIdx_insertIdx_self _))
      have includesLater : later ⊆ tail.erase a := by
        intro x hx
        have different : x ≠ a := fun same => (List.nodup_cons.mp distinct).1 (same ▸ hx)
        exact (List.mem_erase_of_ne different).mpr (included (List.mem_cons_of_mem _ hx))
      have priorCount : (tail.erase a).length + 1 = n + later.length := by
        have removedLength := List.length_erase_add_one (included List.mem_cons_self)
        simp only [List.length_cons] at count
        omega
      have recovered := ih oldName later (tail.erase a) laterNames cut distinct.of_cons includesLater priorCount
      rw [ofTailErasures_cons prior.base_pos a later tail distinct included count includesLater priorCount]
      have rebuild (s : Sigma (History n)) (same : s = ⟨old, prior⟩) (j : Fin s.1.vertices.length)
          (jval : j.val = edge.val) :
          (⟨_, .insert s.2 s.2.minimal_le j⟩ : Sigma (History n)) = ⟨_, .insert prior lower edge⟩ := by
        subst s
        have sameEdge : j = edge := Fin.ext jval
        subst j
        rfl
      exact rebuild _ recovered _ idx

end ClusterFactorization.Boundary.History
