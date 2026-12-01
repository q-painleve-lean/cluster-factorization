/-
Copyright (c) 2026 The ClusterFactorization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ClusterFactorization contributors
-/

module

public import ClusterFactorization.Logic.Equiv.Fin.Rotate

import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.List.InsertIdx
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.Perm.Basic
import Mathlib.Data.List.Rotate

/-!
# Directed boundary subdivisions

An edge is indexed by the position of its tail. The head is the next vertex
in the directed cycle. This includes the two ends of a self-loop and the two
distinct directed edges of a cycle of length two.
-/

public section

namespace ClusterFactorization.Boundary

/-- A boundary vertex with a persistent identifier and a total-transform weight. -/
structure Vertex where
  /-- The ID assigned when the vertex first appears. -/
  id : ℕ
  /-- The coefficient of this vertex in the total transform of the minimal boundary. -/
  weight : ℕ
  deriving DecidableEq, Repr

/-- A cycle with persistent vertex IDs. The original `n` vertices have weight one. -/
structure Cycle (n : ℕ) where
  /-- Vertices in cyclic order. The last edge returns to the first vertex. -/
  vertices : List Vertex
  positive_length : 0 < vertices.length
  ids_lt : ∀ v ∈ vertices, v.id < vertices.length
  distinct_ids : (vertices.map Vertex.id).Nodup
  weights : ∀ v ∈ vertices, if v.id < n then v.weight = 1 else 2 ≤ v.weight

namespace Cycle

/-- Start with `n` vertices in ascending order of their IDs. -/
def initial (n : ℕ) (hn : 0 < n) : Cycle n where
  vertices := (List.range n).map fun id => ⟨id, 1⟩
  positive_length := by simpa using hn
  ids_lt := by
    intro v hv
    obtain ⟨id, hi, rfl⟩ := List.mem_map.mp hv
    simpa using hi
  distinct_ids := by simpa [List.map_map, Function.comp_def] using List.nodup_range (n := n)
  weights := by
    intro v hv
    obtain ⟨id, hi, rfl⟩ := List.mem_map.mp hv
    simp [List.mem_range.mp hi]

@[simp] theorem length_initial (n : ℕ) (hn : 0 < n) :
    (initial n hn).vertices.length = n := by
  simp [initial]

theorem vertices_initial (n : ℕ) (hn : 0 < n) :
    (initial n hn).vertices = (List.range n).map (fun id => ⟨id, 1⟩) := by
  rfl

/-- A persistent vertex ID identifies its position in the cycle. -/
theorem vertexId_injective {n : ℕ} (c : Cycle n) :
    Function.Injective (fun i : Fin c.vertices.length => c.vertices[i].id) := by
  intro i j same
  apply Fin.ext
  have hi : i.val < (c.vertices.map Vertex.id).length := by simp
  have hj : j.val < (c.vertices.map Vertex.id).length := by simp
  exact c.distinct_ids.eq_of_getElem_eq hi hj (by
    rw [List.getElem_map, List.getElem_map]
    exact same)

private def vertexId {n : ℕ} (c : Cycle n) (i : Fin c.vertices.length) : Fin c.vertices.length :=
  ⟨c.vertices[i].id, c.ids_lt _ (List.getElem_mem i.isLt)⟩

private theorem vertexId_position {n : ℕ} (c : Cycle n) (id : Fin c.vertices.length) :
    id.val ∈ c.vertices.map Vertex.id := by
  have injective : Function.Injective c.vertexId :=
    fun _ _ same => c.vertexId_injective (congrArg Fin.val same)
  obtain ⟨i, hi⟩ := Finite.surjective_of_injective injective id
  exact List.mem_map.mpr ⟨c.vertices[i], List.getElem_mem i.isLt, congrArg Fin.val hi⟩

/-- The bijection from cycle positions to persistent IDs, with a finite lookup as its inverse. -/
def vertexIdEquiv {n : ℕ} (c : Cycle n) : Fin c.vertices.length ≃ Fin c.vertices.length :=
  let ids := c.vertices.map Vertex.id
  let position (id : Fin c.vertices.length) : Fin c.vertices.length :=
    ⟨ids.idxOf id.val, by
      simpa only [List.length_map] using List.idxOf_lt_length_iff.mpr (c.vertexId_position id)⟩
  have get (id : Fin c.vertices.length) : c.vertexId (position id) = id := by
    apply Fin.ext
    have bound : (c.vertices.map Vertex.id).idxOf id.val < (c.vertices.map Vertex.id).length :=
      List.idxOf_lt_length_iff.mpr (c.vertexId_position id)
    have found := List.getElem_idxOf bound
    rw [List.getElem_map] at found
    exact found
  ⟨c.vertexId, position, fun i => c.vertexId_injective (congrArg Fin.val (get (c.vertexId i))), get⟩

@[simp] theorem vertexIdEquiv_apply_val {n : ℕ} (c : Cycle n) (i : Fin c.vertices.length) :
    (c.vertexIdEquiv i).val = c.vertices[i].id :=
  (rfl)

/-- The position recovered by a persistent ID has that ID in the cycle. -/
@[simp] theorem vertexIdEquiv_symm_get {n : ℕ} (c : Cycle n) (id : Fin c.vertices.length) :
    c.vertices[(c.vertexIdEquiv.symm id).val].id = id.val := by
  change (c.vertexIdEquiv (c.vertexIdEquiv.symm id)).val = id.val
  rw [Equiv.apply_symm_apply]

/-- The ordered endpoint vertices of an edge. -/
def endpoints {n : ℕ} (c : Cycle n) (edge : Fin c.vertices.length) : Vertex × Vertex :=
  (c.vertices[edge], c.vertices[finRotate c.vertices.length edge])

/-- The inserted vertex receives the sum of both endpoint weights. -/
def insertedVertex {n : ℕ} (c : Cycle n) (edge : Fin c.vertices.length) : Vertex :=
  let (tail, head) := c.endpoints edge
  ⟨c.vertices.length, tail.weight + head.weight⟩

/-- The inserted vertex has the next identifier and the combined endpoint weight. -/
theorem insertedVertex_eq {n : ℕ} (c : Cycle n) (edge : Fin c.vertices.length) :
    c.insertedVertex edge = ⟨c.vertices.length, c.vertices[edge].weight +
      c.vertices[finRotate _ edge].weight⟩ := by
  rw [insertedVertex, endpoints]

theorem weight_pos {n : ℕ} (c : Cycle n) {v : Vertex} (hv : v ∈ c.vertices) :
    0 < v.weight := by
  have h := c.weights v hv
  split at h <;> omega

/-- Insert a vertex immediately after the edge's tail, keeping position zero fixed. -/
@[expose] def subdivide {n : ℕ} (c : Cycle n) (hn : n ≤ c.vertices.length)
    (edge : Fin c.vertices.length) : Cycle n where
  vertices := c.vertices.insertIdx (edge.val + 1) (c.insertedVertex edge)
  positive_length := by
    rw [List.length_insertIdx_of_le_length edge.isLt]
    omega
  ids_lt := by
    intro v hv
    rw [List.length_insertIdx_of_le_length edge.isLt]
    rcases List.eq_or_mem_of_mem_insertIdx hv with rfl | hv
    · exact Nat.lt_succ_self _
    · exact Nat.lt_succ_of_lt (c.ids_lt v hv)
  distinct_ids := by
    apply ((List.perm_insertIdx _ _ edge.isLt).map Vertex.id).nodup_iff.mpr
    refine List.nodup_cons.mpr ⟨?_, c.distinct_ids⟩
    intro h
    obtain ⟨v, hv, heq⟩ := List.mem_map.mp h
    have hlt := c.ids_lt v hv
    change v.id = c.vertices.length at heq
    omega
  weights := by
    intro v hv
    rcases List.eq_or_mem_of_mem_insertIdx hv with rfl | hv
    · have ha : 0 < c.vertices[edge].weight := c.weight_pos (List.getElem_mem edge.isLt)
      have hb : 0 < c.vertices[finRotate c.vertices.length edge].weight :=
        c.weight_pos (List.getElem_mem (finRotate c.vertices.length edge).isLt)
      simp only [insertedVertex, endpoints, not_lt.mpr hn, ite_false]
      exact Nat.add_le_add ha hb
    · exact c.weights v hv

@[simp] theorem length_subdivide {n : ℕ} (c : Cycle n) (hn : n ≤ c.vertices.length)
    (edge : Fin c.vertices.length) :
    (c.subdivide hn edge).vertices.length = c.vertices.length + 1 :=
  List.length_insertIdx_of_le_length edge.isLt _

/-- The position occupied by an old vertex after the subdivision. -/
@[expose] def subdivideLift {n : ℕ} (c : Cycle n) (hn : n ≤ c.vertices.length)
    (edge i : Fin c.vertices.length) : Fin (c.subdivide hn edge).vertices.length :=
  finCongr (c.length_subdivide hn edge).symm (edge.succ.succAbove i)

/-- The position occupied by the inserted boundary vertex. -/
@[expose] def subdivideInserted {n : ℕ} (c : Cycle n) (hn : n ≤ c.vertices.length)
    (edge : Fin c.vertices.length) : Fin (c.subdivide hn edge).vertices.length :=
  finCongr (c.length_subdivide hn edge).symm edge.succ

/-- An old vertex retains its identifier and weight after subdivision. -/
theorem subdivide_get_lift {n : ℕ} (c : Cycle n) (hn : n ≤ c.vertices.length)
    (edge i : Fin c.vertices.length) :
    (c.subdivide hn edge).vertices[c.subdivideLift hn edge i] = c.vertices[i] := by
  have hlist : (c.subdivide hn edge).vertices =
      c.vertices.insertIdx (edge.val + 1) (c.insertedVertex edge) := rfl
  change (c.subdivide hn edge).vertices[(c.subdivideLift hn edge i).val]'(c.subdivideLift hn edge i).isLt =
    c.vertices[i.val]'i.isLt
  rw [getElem_congr hlist rfl (c.subdivideLift hn edge i).isLt]
  by_cases h : i.val ≤ edge.val
  · have hl : (c.subdivideLift hn edge i).val = i.val := by
      simp only [subdivideLift, finCongr_apply, Fin.val_cast]
      rw [Fin.succAbove_of_castSucc_lt _ _ (show i.castSucc < edge.succ by
        exact Fin.lt_def.mpr (Nat.lt_succ_of_le h))]
      rfl
    have hp : (c.subdivideLift hn edge i).val < edge.val + 1 := hl ▸ (Nat.lt_succ_of_le h)
    rw [List.getElem_insertIdx_of_lt hp]
    exact getElem_congr rfl hl _
  · have hl : (c.subdivideLift hn edge i).val = i.val + 1 := by
      simp only [subdivideLift, finCongr_apply, Fin.val_cast]
      rw [Fin.succAbove_of_le_castSucc _ _ (show edge.succ ≤ i.castSucc by
        exact Fin.le_def.mpr (show edge.val + 1 ≤ i.val by omega))]
      rfl
    have hp : edge.val + 1 < (c.subdivideLift hn edge i).val := by rw [hl]; omega
    rw [List.getElem_insertIdx_of_gt hp]
    exact getElem_congr rfl (by rw [hl]; omega) _

/-- Read the new vertex at its marked position. -/
theorem subdivide_get_inserted {n : ℕ} (c : Cycle n) (hn : n ≤ c.vertices.length)
    (edge : Fin c.vertices.length) :
    (c.subdivide hn edge).vertices[c.subdivideInserted hn edge] = c.insertedVertex edge := by
  have hlist : (c.subdivide hn edge).vertices =
      c.vertices.insertIdx (edge.val + 1) (c.insertedVertex edge) := rfl
  change (c.subdivide hn edge).vertices[(c.subdivideInserted hn edge).val]'(c.subdivideInserted hn edge).isLt = _
  have hi : (c.subdivideInserted hn edge).val = edge.val + 1 := rfl
  rw [getElem_congr hlist hi (c.subdivideInserted hn edge).isLt]
  rw [List.getElem_insertIdx_self]

/-- The inserted vertex receives the next unused ID. -/
theorem subdivide_inserted_id {n : ℕ} (c : Cycle n) (hn : n ≤ c.vertices.length)
    (edge : Fin c.vertices.length) :
    (c.subdivide hn edge).vertices[c.subdivideInserted hn edge].id = c.vertices.length := by
  rw [c.subdivide_get_inserted, c.insertedVertex_eq]

private theorem finRange_insert_succAbove {n : ℕ} (k : Fin (n + 1)) :
    List.finRange (n + 1) = ((List.finRange n).map k.succAbove).insertIdx k.val k := by
  apply List.ext_getElem
  · rw [List.length_insertIdx_of_le_length (by simpa using Nat.le_of_lt_succ k.isLt), List.length_map,
      List.length_finRange, List.length_finRange]
  · intro i hi hnew
    have hi' : i < n + 1 := by simpa using hi
    rcases lt_trichotomy i k.val with h | rfl | h
    · rw [List.getElem_insertIdx_of_lt h, List.getElem_map, List.getElem_finRange, List.getElem_finRange]
      have h' (j : Fin n) (hval : j.val = i) : j.castSucc < k := by
        apply Fin.lt_def.mpr
        change j.val < k.val
        rw [hval]
        exact h
      rw [Fin.succAbove_of_castSucc_lt _ _ (h' _ rfl)]
      exact Fin.ext rfl
    · rw [List.getElem_insertIdx_self, List.getElem_finRange]
      exact Fin.ext rfl
    · rw [List.getElem_insertIdx_of_gt h, List.getElem_map, List.getElem_finRange, List.getElem_finRange]
      rw [Fin.succAbove_of_le_castSucc _ _ (Fin.le_def.mpr (by change k.val ≤ i - 1; omega))]
      apply Fin.ext
      change i = i - 1 + 1
      omega

/-- Map a function over the refined vertex positions in cyclic order. -/
theorem map_subdivide {n : ℕ} (c : Cycle n) (hn : n ≤ c.vertices.length)
    (edge : Fin c.vertices.length) {A : Type*}
    (f : Fin (c.subdivide hn edge).vertices.length → A) :
    (List.finRange (c.subdivide hn edge).vertices.length).map f =
      ((List.finRange c.vertices.length).map (fun i => f (c.subdivideLift hn edge i))).insertIdx
        (edge.val + 1) (f (c.subdivideInserted hn edge)) := by
  let h := (c.length_subdivide hn edge).symm
  have he {a b : ℕ} (h : a = b) : (List.finRange a).map (finCongr h) = List.finRange b := by
    cases h
    exact List.map_id _
  rw [← he h, finRange_insert_succAbove edge.succ]
  simp only [List.map_insertIdx, List.map_map]
  rfl

end Cycle

/-- An insertion records both endpoints even when their IDs coincide. -/
structure Insertion where
  /-- The ID at the tail of the subdivided edge. -/
  tailId : ℕ
  /-- The ID at the head of the subdivided edge. -/
  headId : ℕ
  /-- The ID assigned to the inserted vertex. -/
  insertedId : ℕ
  deriving DecidableEq, Repr

/-- The intersection with the inserted component counts the incidences with both endpoints. -/
@[expose] def Insertion.expectedIntersection (insertion : Insertion) (id : ℕ) : ℤ :=
  (if id = insertion.tailId then 1 else 0) + (if id = insertion.headId then 1 else 0)

/-- A subdivision history indexed by its final cycle. -/
inductive History (n : ℕ) : Cycle n → Type where
  | initial (hn : 0 < n) : History n (Cycle.initial n hn)
  | insert {c : Cycle n} (previous : History n c) (hn : n ≤ c.vertices.length)
      (edge : Fin c.vertices.length) : History n (c.subdivide hn edge)

namespace History

theorem minimal_le {n : ℕ} {c : Cycle n} (history : History n c) : n ≤ c.vertices.length := by
  cases history with
  | initial => simp [Cycle.initial]
  | insert _ hn edge => simpa using hn.step

/-- The insertions in the order used for contracting the auxiliary boundary. -/
def reverseInsertions {n : ℕ} {c : Cycle n} : History n c → List Insertion
  | .initial _ => []
  | @insert _ old history _ edge =>
    let (tail, head) := old.endpoints edge
    ⟨tail.id, head.id, old.vertices.length⟩ :: history.reverseInsertions

@[simp] theorem reverseInsertions_initial {n : ℕ} (positive : 0 < n) :
    (History.initial positive).reverseInsertions = [] := by
  rfl

theorem reverseInsertions_insert {n : ℕ} {c : Cycle n} (history : History n c)
    (hn : n ≤ c.vertices.length) (edge : Fin c.vertices.length) :
    (history.insert hn edge).reverseInsertions =
      ⟨c.vertices[edge].id, c.vertices[finRotate _ edge].id, c.vertices.length⟩ :: history.reverseInsertions := by
  rw [reverseInsertions, Cycle.endpoints]

/-- Contracting the whole history removes exactly the vertices added to the minimal cycle. -/
theorem reverseInsertions_length {n : ℕ} {c : Cycle n} (history : History n c) :
    history.reverseInsertions.length = c.vertices.length - n := by
  induction history with
  | initial positive => simp [reverseInsertions]
  | insert prior lower edge ih =>
    rw [reverseInsertions_insert, List.length_cons, ih, Cycle.length_subdivide]
    omega

/-- Every recorded insertion is indexed after the minimal vertices. -/
theorem reverseInsertions_id_ge {n : ℕ} {c : Cycle n} (history : History n c)
    {record : Insertion} (mem : record ∈ history.reverseInsertions) : n ≤ record.insertedId := by
  induction history with
  | initial positive => simp [reverseInsertions] at mem
  | insert prior lower edge ih =>
    rw [reverseInsertions_insert] at mem
    rcases List.mem_cons.mp mem with rfl | previous
    · exact lower
    · exact ih previous

/-- A recorded insertion refers to a vertex ID in the final cycle. -/
theorem reverseInsertions_id_lt {n : ℕ} {c : Cycle n} (history : History n c)
    {r : Insertion} (mem : r ∈ history.reverseInsertions) : r.insertedId < c.vertices.length := by
  induction history with
  | initial positive => simp at mem
  | insert previous lower edge ih =>
    rw [previous.reverseInsertions_insert] at mem
    rw [Cycle.length_subdivide]
    rcases List.mem_cons.mp mem with rfl | mem
    · exact Nat.lt_succ_self _
    · exact Nat.lt_succ_of_lt (ih mem)

/-- The IDs of the removed vertices decrease in contraction order. -/
theorem reverseInsertions_decreasing {n : ℕ} {c : Cycle n} (history : History n c) :
    history.reverseInsertions.Pairwise (fun a b => b.insertedId < a.insertedId) := by
  induction history with
  | initial positive => simp
  | insert previous lower edge ih =>
    rw [previous.reverseInsertions_insert, List.pairwise_cons]
    exact ⟨fun _ mem => previous.reverseInsertions_id_lt mem, ih⟩

/-- Both endpoints of a subdivided edge existed before the inserted vertex. -/
theorem reverseInsertions_endpoints_lt {n : ℕ} {c : Cycle n} (history : History n c)
    {r : Insertion} (mem : r ∈ history.reverseInsertions) :
    r.tailId < r.insertedId ∧ r.headId < r.insertedId := by
  induction history with
  | initial positive => simp at mem
  | @insert previous earlier lower edge ih =>
    rw [earlier.reverseInsertions_insert] at mem
    rcases List.mem_cons.mp mem with rfl | mem
    · exact ⟨previous.ids_lt _ (List.getElem_mem edge.isLt),
        previous.ids_lt _ (List.getElem_mem (finRotate _ edge).isLt)⟩
    · exact ih mem

/-- The newest insertion is recorded first, with IDs decreasing to the minimal size. -/
theorem reverseInsertions_insertedId {n : ℕ} {c : Cycle n} (h : History n c)
    (i : ℕ) (bound : i < h.reverseInsertions.length) :
    h.reverseInsertions[i].insertedId = c.vertices.length - (i + 1) := by
  induction h generalizing i with
  | initial positive => simp at bound
  | @insert old prev lower edge ih =>
    cases i with
    | zero =>
      simp [reverseInsertions_insert]
    | succ i =>
      have hbound : i < prev.reverseInsertions.length := by
        rw [reverseInsertions_insert, List.length_cons] at bound
        exact Nat.lt_of_succ_lt_succ bound
      have step := ih i hbound
      simp only [reverseInsertions_insert, List.getElem_cons_succ, Cycle.length_subdivide]
      rw [step]
      omega

/-- Erasing the inserted IDs in contraction order leaves the original minimal
boundary in ascending ID order. -/
theorem erase_reverseInsertions {n : ℕ} {c : Cycle n} (h : History n c) :
    h.reverseInsertions.foldl (fun ids i => ids.erase i.insertedId) (c.vertices.map Vertex.id) =
      List.range n := by
  induction h with
  | initial positive =>
    simp [Cycle.vertices_initial, List.map_map, Function.comp_def]
  | @insert old h lower edge ih =>
    rw [h.reverseInsertions_insert, List.foldl_cons]
    let ids := old.vertices.map Vertex.id
    let new := ids.insertIdx (edge.val + 1) old.vertices.length
    have arranged : (old.subdivide lower edge).vertices.map Vertex.id = new := by
      rw [Cycle.subdivide, List.map_insertIdx, old.insertedVertex_eq]
    have bound : edge.val + 1 < new.length := by
      dsimp [new, ids]
      rw [List.length_insertIdx_of_le_length (by rw [List.length_map]; exact edge.isLt), List.length_map]
      exact Nat.succ_lt_succ edge.isLt
    have distinct : new.Nodup := arranged ▸ (old.subdivide lower edge).distinct_ids
    have cut : new.erase old.vertices.length = ids := by
      have remove := distinct.erase_getElem (edge.val + 1) bound
      change new.erase (new[edge.val + 1]'bound) = _ at remove
      rw [show new[edge.val + 1]'bound = old.vertices.length from List.getElem_insertIdx_self bound] at remove
      exact remove.trans (List.eraseIdx_insertIdx_self _)
    rw [arranged]
    change h.reverseInsertions.foldl _ (new.erase old.vertices.length) = _
    rw [cut]
    exact ih

/-- A history with all directed edges reflected and the final cycle length preserved. -/
structure Reflection {n : ℕ} (c : Cycle n) where
  cycle : Cycle n
  history : History n cycle
  length_eq : cycle.vertices.length = c.vertices.length

/-- Reverse a directed history while anchoring vertex zero. Edge `i` becomes the
edge at `length - 1 - i`, so the directed edge data also survives for lengths one and two. -/
def reflect {n : ℕ} {c : Cycle n} : History n c → Reflection c
  | .initial hn => ⟨Cycle.initial n hn, .initial hn, rfl⟩
  | @insert _ _ h _ edge =>
    let reflected := h.reflect
    let revEdge := finCongr reflected.length_eq.symm edge.rev
    let lower := reflected.history.minimal_le
    ⟨reflected.cycle.subdivide lower revEdge, .insert reflected.history lower revEdge, by
      rw [Cycle.length_subdivide, Cycle.length_subdivide, reflected.length_eq]⟩

/-- A recorded history starts from a nonempty minimal boundary. -/
theorem base_pos {n : ℕ} {c : Cycle n} (h : History n c) : 0 < n := by
  induction h with
  | initial hn => exact hn
  | insert _ _ _ ih => exact ih

/-- The vertex at position zero is the original boundary origin. -/
theorem first_vertex_id {n : ℕ} {c : Cycle n} (h : History n c) :
    (c.vertices[0]'c.positive_length).id = 0 := by
  induction h with
  | initial hn => simp [Cycle.initial]
  | @insert old prev lower edge ih =>
    let vertices := old.vertices.insertIdx (edge.val + 1) (old.insertedVertex edge)
    have bound : 0 < vertices.length := by
      rw [show vertices = _ from rfl, List.length_insertIdx_of_le_length edge.isLt]
      omega
    change (vertices[0]'bound).id = 0
    exact (congrArg Vertex.id (List.getElem_insertIdx_of_lt
      (l := old.vertices) (x := old.insertedVertex edge) (Nat.zero_lt_succ edge.val) bound)).trans ih

/-- On minimal IDs, reflection is negation modulo the length of the minimal cycle. -/
def reflectId (n : ℕ) : Equiv.Perm ℕ :=
  (Equiv.neg (Fin n)).extendDomain Fin.equivSubtype

theorem reflectId_lt {n id : ℕ} (h : id < n) :
    reflectId n id = (-(⟨id, h⟩ : Fin n)).val := by
  unfold reflectId
  rw [Equiv.Perm.extendDomain_apply_subtype (p := fun i : ℕ => i < n) (b := id) _ _ h]
  rfl

theorem reflectId_ge {n id : ℕ} (h : n ≤ id) :
    reflectId n id = id := by
  apply Equiv.Perm.extendDomain_apply_not_subtype
  omega

/-- From the reflected boundary positions to the original positions. -/
@[expose] def Reflection.indices {n : ℕ} {c : Cycle n} (r : Reflection c) :
    Fin r.cycle.vertices.length ≃ Fin c.vertices.length :=
  letI : NeZero r.cycle.vertices.length := ⟨r.cycle.positive_length.ne'⟩
  Fin.reflectIndices r.length_eq

private theorem reflect_vertex_data {n : ℕ} {c : Cycle n} (h : History n c) :
    let r := h.reflect
    (∀ i : Fin r.cycle.vertices.length,
      r.cycle.vertices[i] = { c.vertices[r.indices i] with id := reflectId n c.vertices[r.indices i].id }) ∧
    r.history.reverseInsertions = h.reverseInsertions.map (fun ins =>
      ⟨reflectId n ins.headId, reflectId n ins.tailId, ins.insertedId⟩) := by
  induction h with
  | initial pos =>
    let c := Cycle.initial n pos
    let r : Reflection c := ⟨c, .initial pos, rfl⟩
    change (∀ i : Fin c.vertices.length, c.vertices[i] =
        { c.vertices[r.indices i] with id := reflectId n c.vertices[r.indices i].id }) ∧ [] = []
    refine ⟨?_, rfl⟩
    intro i
    let _ : NeZero n := ⟨pos.ne'⟩
    let _ : NeZero c.vertices.length := ⟨c.positive_length.ne'⟩
    have vertex (j : Fin c.vertices.length) : c.vertices[j] = ⟨j.val, 1⟩ := by
      simp [c, Cycle.vertices_initial]
    simp only [vertex]
    have index : finCongr (Cycle.length_initial n pos) (r.indices i) =
        -(finCongr (Cycle.length_initial n pos) i) := by
      exact Fin.finCongr_neg (Cycle.length_initial n pos) i
    have upper : (r.indices i).val < n :=
      (finCongr (Cycle.length_initial n pos) (r.indices i)).isLt
    apply congrArg (fun id : ℕ => (⟨id, 1⟩ : Vertex))
    symm
    rw [reflectId_lt upper]
    change (-(finCongr (Cycle.length_initial n pos) (r.indices i))).val = i.val
    rw [index, neg_neg]
    rfl
  | @insert old prior lower edge ih =>
    let r := prior.reflect
    let j := finCongr r.length_eq.symm edge.rev
    let lo := r.history.minimal_le
    let p := old.subdivide lower edge
    let q := r.cycle.subdivide lo j
    let s : Reflection p := ⟨q, r.history.insert lo j,
      (r.cycle.length_subdivide lo j).trans ((congrArg (· + 1) r.length_eq).trans
        (old.length_subdivide lower edge).symm)⟩
    let _ : NeZero r.cycle.vertices.length := ⟨r.cycle.positive_length.ne'⟩
    let _ : NeZero old.vertices.length := ⟨old.positive_length.ne'⟩
    let _ : NeZero q.vertices.length := ⟨q.positive_length.ne'⟩
    have tail : r.indices j = finRotate _ edge := Fin.reflectIndices_rev r.length_eq edge
    have head : r.indices (finRotate _ j) = edge := by
      change Fin.reflectIndices r.length_eq (finRotate _ j) = edge
      rw [Fin.reflectIndices_succ]
      change (finRotate _).symm (r.indices j) = edge
      rw [tail, Equiv.symm_apply_apply]
    let vertex (i : Fin old.vertices.length) : Vertex :=
      { old.vertices[i] with id := reflectId n old.vertices[i].id }
    have atTail : r.cycle.vertices[j] = vertex (finRotate _ edge) :=
      (ih.1 j).trans (congrArg vertex tail)
    have atHead : r.cycle.vertices[finRotate _ j] = vertex edge :=
      (ih.1 (finRotate _ j)).trans (congrArg vertex head)
    have eLift (i : Fin r.cycle.vertices.length) :
        s.indices (r.cycle.subdivideLift lo j i) = old.subdivideLift lower edge (r.indices i) := by
      apply (finCongr (old.length_subdivide lower edge)).injective
      change finCongr (old.length_subdivide lower edge) (Fin.reflectIndices s.length_eq
        (r.cycle.subdivideLift lo j i)) = edge.succ.succAbove (r.indices i)
      rw [Fin.reflectIndices_cast s.length_eq (r.cycle.length_subdivide lo j) (old.length_subdivide lower edge)]
      exact Fin.reflectIndices_succAbove r.length_eq edge i
    have eInserted : s.indices (r.cycle.subdivideInserted lo j) = old.subdivideInserted lower edge := by
      apply (finCongr (old.length_subdivide lower edge)).injective
      change finCongr (old.length_subdivide lower edge) (Fin.reflectIndices s.length_eq
        (r.cycle.subdivideInserted lo j)) = edge.succ
      rw [Fin.reflectIndices_cast s.length_eq (r.cycle.length_subdivide lo j) (old.length_subdivide lower edge)]
      exact Fin.reflectIndices_inserted r.length_eq edge
    change (∀ i : Fin q.vertices.length, q.vertices[i] =
        { p.vertices[s.indices i] with id := reflectId n p.vertices[s.indices i].id }) ∧
      (s.history.reverseInsertions = (prior.insert lower edge).reverseInsertions.map _)
    constructor
    · intro i
      let size := r.cycle.length_subdivide lo j
      by_cases new : finCongr size i = j.succ
      · have idx : i = r.cycle.subdivideInserted lo j := (finCongr size).eq_symm_apply.mpr new
        have atInserted := congrArg (fun k : Fin p.vertices.length => p.vertices[k]) eInserted
        rw [idx, atInserted, r.cycle.subdivide_get_inserted, old.subdivide_get_inserted,
          r.cycle.insertedVertex_eq, old.insertedVertex_eq, atTail, atHead]
        simp only [vertex, r.length_eq, reflectId_ge lower]
        exact congrArg (Vertex.mk _) (Nat.add_comm _ _)
      · obtain ⟨k, same⟩ := Fin.exists_succAbove_eq new
        have idx : i = r.cycle.subdivideLift lo j k := (finCongr size).eq_symm_apply.mpr same.symm
        have atLift := congrArg (fun i : Fin p.vertices.length => p.vertices[i]) (eLift k)
        rw [idx, atLift, r.cycle.subdivide_get_lift, old.subdivide_get_lift]
        exact ih.1 k
    · change (r.history.insert lo j).reverseInsertions = _
      rw [r.history.reverseInsertions_insert, prior.reverseInsertions_insert, List.map_cons,
        atTail, atHead, r.length_eq]
      exact congrArg (_ :: ·) ih.2

/-- Reflection transports IDs and weights at every boundary position. -/
theorem reflect_vertices_at {n : ℕ} {c : Cycle n} (h : History n c)
    (i : Fin h.reflect.cycle.vertices.length) :
    h.reflect.cycle.vertices[i] = { c.vertices[h.reflect.indices i] with
      id := reflectId n c.vertices[h.reflect.indices i].id } :=
  (reflect_vertex_data h).1 i

/-- Each contraction keeps its inserted ID and exchanges its two reindexed endpoints. -/
theorem reflect_reverseInsertions {n : ℕ} {c : Cycle n} (h : History n c) :
    h.reflect.history.reverseInsertions = h.reverseInsertions.map (fun ins =>
      ⟨reflectId n ins.headId, reflectId n ins.tailId, ins.insertedId⟩) :=
  (reflect_vertex_data h).2

/-- The insertion edges in chronological order, using the indexing at each step. -/
def edgeIndices {n : ℕ} {c : Cycle n} : History n c → List ℕ
  | .initial _ => []
  | .insert h _ edge => h.edgeIndices ++ [edge.val]

/-- Errors raised when replaying the edge indices of a subdivision history. -/
inductive InputError
  | emptyMinimalBoundary
  | badEdge (edge : ℕ)
  deriving DecidableEq, Repr

private def validateEdge {n : ℕ} (state : Σ c : Cycle n, History n c) (edge : ℕ) :
    Except InputError (Σ c : Cycle n, History n c) :=
  let ⟨c, history⟩ := state
  if h : edge < c.vertices.length then
    .ok ⟨_, .insert history history.minimal_le ⟨edge, h⟩⟩
  else
    .error (.badEdge edge)

/-- Replay the input edge indices to construct a certificate for the final cycle. -/
def validate (n : ℕ) (edges : Array ℕ) : Except InputError (Σ c : Cycle n, History n c) :=
  if hn : 0 < n then
    edges.foldlM validateEdge ⟨_, .initial hn⟩
  else
    .error .emptyMinimalBoundary

private theorem validateEdges_edgeIndices {n : ℕ} {c : Cycle n} (h : History n c) (hn : 0 < n) :
    h.edgeIndices.foldlM validateEdge ⟨_, .initial hn⟩ = .ok ⟨c, h⟩ := by
  induction h with
  | initial _ => rfl
  | @insert c h lower edge ih =>
    rw [edgeIndices, List.foldlM_append, ih]
    change [edge.val].foldlM validateEdge ⟨c, h⟩ = .ok ⟨c.subdivide lower edge, h.insert lower edge⟩
    rw [List.foldlM_cons]
    simp only [validateEdge, dite_eq_left edge.isLt]
    rfl

/-- Serialized edge indices reconstruct the original directed history. -/
theorem validate_edgeIndices {n : ℕ} {c : Cycle n} (h : History n c) :
    validate n h.edgeIndices.toArray = .ok ⟨c, h⟩ := by
  rw [validate, dite_eq_left h.base_pos, List.foldlM_toArray]
  exact h.validateEdges_edgeIndices h.base_pos

private theorem validateEdges_serializes {n : ℕ} (edges : List ℕ)
    {start finish : Σ c : Cycle n, History n c}
    (checked : edges.foldlM validateEdge start = .ok finish) :
    finish.2.edgeIndices = start.2.edgeIndices ++ edges := by
  induction edges generalizing start with
  | nil =>
    have same : start = finish := Except.ok.inj checked
    subst finish
    rw [List.append_nil]
  | cons edge next ih =>
    obtain ⟨c, prior⟩ := start
    rw [List.foldlM_cons] at checked
    by_cases valid : edge < c.vertices.length
    · simp only [validateEdge, dite_eq_left valid, Except.bind, bind] at checked
      have result := ih (start := ⟨c.subdivide prior.minimal_le ⟨edge, valid⟩,
        prior.insert prior.minimal_le ⟨edge, valid⟩⟩) checked
      rw [result, edgeIndices, List.append_assoc]
      rfl
    · simp only [validateEdge, dite_eq_right valid, Except.bind, bind] at checked
      cases checked

/-- Validation records exactly the sequence of submitted edge indices. -/
theorem validate_serializes {n : ℕ} {edges : Array ℕ} {c : Cycle n} {h : History n c}
    (checked : validate n edges = .ok ⟨c, h⟩) : h.edgeIndices.toArray = edges := by
  unfold validate at checked
  split at checked
  · rename_i positive
    rw [← Array.toArray_toList (xs := edges), List.foldlM_toArray] at checked
    have result := validateEdges_serializes edges.toList checked
    change h.edgeIndices = [] ++ edges.toList at result
    rw [result, List.nil_append, Array.toArray_toList]
  · cases checked

private theorem reflect_reflect_edgeIndices {n : ℕ} {c : Cycle n} (h : History n c) :
    h.reflect.history.reflect.history.edgeIndices = h.edgeIndices := by
  induction h with
  | initial _ => rfl
  | @insert old prior lower edge ih =>
    let first := prior.reflect
    let second := first.history.reflect
    let once := finCongr first.length_eq.symm edge.rev
    let twice := finCongr second.length_eq.symm once.rev
    change second.history.edgeIndices ++ [twice.val] = prior.edgeIndices ++ [edge.val]
    rw [ih]
    congr 2
    simp only [twice, once, Fin.val_rev, finCongr_apply, Fin.val_cast, first.length_eq]
    have := edge.isLt
    omega

/-- Reflecting twice restores the recorded cycle and its indexed history. -/
theorem reflect_reflect {n : ℕ} {c : Cycle n} (h : History n c) :
    (⟨h.reflect.history.reflect.cycle, h.reflect.history.reflect.history⟩ : Σ c : Cycle n, History n c) =
      ⟨c, h⟩ := by
  have restored := validate_edgeIndices h.reflect.history.reflect.history
  rw [reflect_reflect_edgeIndices, validate_edgeIndices h] at restored
  exact (Except.ok.inj restored).symm

/-- Failures when removing an inserted vertex while retaining the other insertions. -/
inductive EraseError
  | minimalVertex
  | missingInsertion
  | usedByLaterInsertion
  | invalidEndpoints
  | inconsistentCycle
  deriving DecidableEq, Repr

/-- Removing the insertion with ID `removed` closes the gap in the chronological IDs. -/
def idAfterErase (removed id : ℕ) : ℕ :=
  if removed < id then id - 1 else id

theorem idAfterErase_def (removed id : ℕ) :
    idAfterErase removed id = if removed < id then id - 1 else id :=
  (rfl)

/-- A surviving vertex keeps its weight when its chronological ID is compacted. -/
def vertexAfterErase (removed : ℕ) (v : Vertex) : Vertex :=
  { v with id := idAfterErase removed v.id }

/-- The remaining cycle, with its weights and directed order certified. -/
structure Erasure {n : ℕ} (c : Cycle n) (q : Fin c.vertices.length) where
  cycle : Cycle n
  history : History n cycle
  vertices_eq : cycle.vertices =
    (c.vertices.eraseIdx q.val).map (vertexAfterErase c.vertices[q].id)

/-- The surviving cycle loses exactly one vertex. -/
theorem Erasure.length_eq {n : ℕ} {c : Cycle n} {q : Fin c.vertices.length}
    (e : Erasure c q) : e.cycle.vertices.length = c.vertices.length - 1 := by
  rw [e.vertices_eq, List.length_map, List.length_eraseIdx_of_lt q.isLt]

/-- The original position of a surviving vertex. -/
def Erasure.oldPosition {n : ℕ} {c : Cycle n} {q : Fin c.vertices.length}
    (e : Erasure c q) (i : Fin e.cycle.vertices.length) : Fin c.vertices.length :=
  let lift := finCongr (show c.vertices.length = e.cycle.vertices.length + 1 from by
    have hs := e.length_eq
    have hq := q.isLt
    omega)
  lift.symm ((lift q).succAbove i)
/-- Skipping the removed position gives the original cyclic index. -/
theorem Erasure.oldPosition_val {n : ℕ} {c : Cycle n} {q : Fin c.vertices.length}
    (e : Erasure c q) (i : Fin e.cycle.vertices.length) :
    (e.oldPosition i).val = if i.val < q.val then i.val else i.val + 1 := by
  simp [oldPosition, Fin.succAbove, Fin.lt_def]
  split <;> rfl

/-- The survivor map is injective. -/
theorem Erasure.oldPosition_injective {n : ℕ} {c : Cycle n} {q : Fin c.vertices.length}
    (e : Erasure c q) : Function.Injective e.oldPosition := by
  intro i j same
  exact Fin.succAbove_right_injective (Equiv.injective (finCongr _).symm same)

/-- A surviving position never maps to the erased vertex. -/
theorem Erasure.oldPosition_ne {n : ℕ} {c : Cycle n} {q : Fin c.vertices.length}
    (e : Erasure c q) (i : Fin e.cycle.vertices.length) : e.oldPosition i ≠ q := by
  intro eq
  have vals := congrArg Fin.val eq
  rw [e.oldPosition_val] at vals
  split at vals <;> omega

/-- Every old position except the erased vertex is a surviving position. -/
theorem Erasure.exists_oldPosition {n : ℕ} {c : Cycle n} {q : Fin c.vertices.length}
    (e : Erasure c q) {j : Fin c.vertices.length} (survives : j ≠ q) : ∃ i, e.oldPosition i = j := by
  let shift := finCongr (show c.vertices.length = e.cycle.vertices.length + 1 from by
    have hs := e.length_eq
    have hq := q.isLt
    omega)
  obtain ⟨i, hi⟩ := Fin.exists_succAbove_eq (fun eq : shift j = shift q => survives (shift.injective eq))
  exact ⟨i, (congrArg shift.symm hi).trans (shift.symm_apply_apply j)⟩

/-- The new ID is obtained from the surviving old ID by closing the one gap. -/
theorem Erasure.vertex_id {n : ℕ} {c : Cycle n} {q : Fin c.vertices.length}
    (e : Erasure c q) (i : Fin e.cycle.vertices.length) :
    e.cycle.vertices[i].id = idAfterErase c.vertices[q].id c.vertices[e.oldPosition i].id := by
  simp only [Fin.getElem_fin]
  rw [getElem_congr e.vertices_eq rfl i.isLt, List.getElem_map]
  have survivors : i.val < (c.vertices.eraseIdx q.val).length := by
    rw [List.length_eraseIdx_of_lt q.isLt, ← e.length_eq]
    exact i.isLt
  change idAfterErase c.vertices[q].id ((c.vertices.eraseIdx q.val)[i.val]'survivors).id = _
  apply congrArg (idAfterErase c.vertices[q].id)
  apply congrArg Vertex.id
  have index := e.oldPosition_val i
  by_cases before : i.val < q.val
  · rw [ite_eq_left before] at index
    rw [List.getElem_eraseIdx_of_lt _ before]
    exact getElem_congr rfl index.symm _
  · rw [ite_eq_right before] at index
    rw [List.getElem_eraseIdx_of_ge _ (Nat.le_of_not_gt before)]
    exact getElem_congr rfl index.symm _

private def insertAtEndpoints {n : ℕ} (state : Σ c : Cycle n, History n c) (ends : ℕ × ℕ) :
    Option (Σ c : Cycle n, History n c) :=
  let ⟨c, h⟩ := state
  match (List.finRange c.vertices.length).find? (fun i =>
    let actual := c.endpoints i
    actual.1.id == ends.1 && actual.2.id == ends.2) with
  | none => none
  | some edge => some ⟨_, .insert h h.minimal_le edge⟩

private def replayEndpoints (n : ℕ) (hn : 0 < n) (records : List (ℕ × ℕ)) :
    Option (Σ c : Cycle n, History n c) :=
  records.foldlM insertAtEndpoints ⟨_, .initial hn⟩

/-- The ordered endpoint identifiers of all the insertions in chronological order. -/
def insertionEndpoints {n : ℕ} {c : Cycle n} (h : History n c) : List (ℕ × ℕ) :=
  h.reverseInsertions.reverse.map fun step => (step.tailId, step.headId)

private theorem insertionEndpoints_insert {n : ℕ} {c : Cycle n} (h : History n c)
    (lower : n ≤ c.vertices.length) (edge : Fin c.vertices.length) :
    (h.insert lower edge).insertionEndpoints =
      h.insertionEndpoints ++ [((c.endpoints edge).1.id, (c.endpoints edge).2.id)] := by
  unfold insertionEndpoints
  rw [reverseInsertions_insert, List.reverse_cons, List.map_append, List.map_singleton]
  rfl

private theorem insertAtEndpoints_at {n : ℕ} {c : Cycle n} (h : History n c)
    (edge : Fin c.vertices.length) :
    insertAtEndpoints ⟨c, h⟩ ((c.endpoints edge).1.id, (c.endpoints edge).2.id) =
      some ⟨_, h.insert h.minimal_le edge⟩ := by
  let test (i : Fin c.vertices.length) :=
    (c.endpoints i).1.id == (c.endpoints edge).1.id &&
      (c.endpoints i).2.id == (c.endpoints edge).2.id
  have atEdge : test edge = true := by simp [test]
  have unique (i : Fin c.vertices.length) (hi : test i = true) : i = edge := by
    have first : c.vertices[i].id = c.vertices[edge].id := eq_of_beq (Bool.and_eq_true_iff.mp hi).1
    exact c.vertexId_injective first
  have existsEdge : ((List.finRange c.vertices.length).find? test).isSome :=
    List.find?_isSome.mpr ⟨edge, List.mem_finRange edge, atEdge⟩
  obtain ⟨found, he⟩ := Option.isSome_iff_exists.mp existsEdge
  have exactEdge := he.trans (congrArg some (unique found (List.find?_some he)))
  change (match (List.finRange c.vertices.length).find? test with
    | none => none
    | some i => some (⟨_, .insert h h.minimal_le i⟩ : Σ d : Cycle n, History n d)) = _
  rw [exactEdge]

private theorem replayEndpoints_reverseInsertions {n : ℕ} {c : Cycle n} (h : History n c) :
    replayEndpoints n h.base_pos h.insertionEndpoints = some ⟨c, h⟩ := by
  induction h with
  | initial _ => rfl
  | @insert old h lower edge ih =>
    rw [insertionEndpoints_insert]
    unfold replayEndpoints at ih ⊢
    rw [List.foldlM_append, ih]
    simp only [show (some ⟨old, h⟩ : Option (Σ c : Cycle n, History n c)) = pure ⟨old, h⟩ from rfl,
      pure_bind, List.foldlM_cons, List.foldlM_nil, bind_pure]
    exact insertAtEndpoints_at h edge

private theorem insertAtEndpoints_endpoints {n : ℕ} {before after : Σ c : Cycle n, History n c}
    {ends : ℕ × ℕ} (inserted : insertAtEndpoints before ends = some after) :
    after.2.insertionEndpoints = before.2.insertionEndpoints ++ [ends] := by
  obtain ⟨c, h⟩ := before
  let test (i : Fin c.vertices.length) :=
    (c.endpoints i).1.id == ends.1 && (c.endpoints i).2.id == ends.2
  have result : (match (List.finRange c.vertices.length).find? test with
    | none => none
    | some edge => some (⟨_, h.insert h.minimal_le edge⟩ : Σ d : Cycle n, History n d)) = some after := inserted
  cases found : (List.finRange c.vertices.length).find? test with
  | none =>
    rw [found] at result
    contradiction
  | some edge =>
    rw [found] at result
    have exactState := Option.some.inj result
    subst after
    have matched : test edge = true := List.find?_some found
    have pair := Bool.and_eq_true_iff.mp matched
    have endpoints : ((c.endpoints edge).1.id, (c.endpoints edge).2.id) = ends :=
      Prod.ext (eq_of_beq pair.1) (eq_of_beq pair.2)
    rw [insertionEndpoints_insert, endpoints]

private theorem replayEndpoints_records {n : ℕ} (hn : 0 < n) {records : List (ℕ × ℕ)}
    {result : Σ c : Cycle n, History n c} (played : replayEndpoints n hn records = some result) :
    result.2.insertionEndpoints = records := by
  have all {first last : Σ c : Cycle n, History n c} (word : List (ℕ × ℕ))
      (play : word.foldlM insertAtEndpoints first = some last) :
      last.2.insertionEndpoints = first.2.insertionEndpoints ++ word := by
    induction word generalizing first with
    | nil =>
      have same : first = last := Option.some.inj play
      subst last
      exact (List.append_nil _).symm
    | cons ends rest ih =>
      rw [List.foldlM_cons] at play
      cases next : insertAtEndpoints first ends with
      | none =>
        rw [next] at play
        contradiction
      | some middle =>
        rw [next] at play
        have continuation : rest.foldlM insertAtEndpoints middle = some last := play
        rw [ih continuation, insertAtEndpoints_endpoints next, List.append_assoc]
        rfl
  exact all records played

/-- Removing the most recent insertion recovers the stored previous history. -/
@[expose] def eraseNewest {n : ℕ} {c : Cycle n} (h : History n c) (lower : n ≤ c.vertices.length)
    (edge : Fin c.vertices.length) : Erasure (c.subdivide lower edge) (c.subdivideInserted lower edge) := by
  refine ⟨c, h, ?_⟩
  have identity : (c.vertices.map (vertexAfterErase c.vertices.length)) = c.vertices := by
    calc
      _ = c.vertices.map id := List.map_congr_left fun v hv => by
        simp only [vertexAfterErase, idAfterErase, id_eq, ite_eq_right (Nat.not_lt_of_ge (c.ids_lt v hv).le)]
      _ = c.vertices := List.map_id _
  have erased : (c.subdivide lower edge).vertices.eraseIdx (c.subdivideInserted lower edge).val =
      c.vertices := by
    change (c.vertices.insertIdx (edge.val + 1) (c.insertedVertex edge)).eraseIdx (edge.val + 1) = _
    exact List.eraseIdx_insertIdx_self _
  rw [erased, c.subdivide_inserted_id lower edge, identity]

/-- Remove an inserted vertex with no later insertion on either of its two incident edges.
Replay the surviving insertions by ordered endpoints, and check the resulting order and weights. -/
private def eraseRecorded {n : ℕ} {c : Cycle n} (h : History n c) (q : Fin c.vertices.length) :
    Except EraseError (Erasure c q) := do
  let id := c.vertices[q].id
  if id < n then throw .minimalVertex
  let (later, atRemoval) := h.reverseInsertions.span (fun step => step.insertedId != id)
  match atRemoval with
  | [] => throw .missingInsertion
  | _ :: earlier =>
    if later.any (fun step => step.tailId == id || step.headId == id) then
      throw .usedByLaterInsertion
    let records := ((later ++ earlier).reverse).map (fun step =>
      (idAfterErase id step.tailId, idAfterErase id step.headId))
    let some ⟨cycle, history⟩ := replayEndpoints n h.base_pos records | throw .invalidEndpoints
    if heq : cycle.vertices = (c.vertices.eraseIdx q.val).map (vertexAfterErase id) then
      return ⟨cycle, history, heq⟩
    else
      throw .inconsistentCycle

/-- Remove a recorded subdivision, using the stored parent for the latest split. -/
def erase {n : ℕ} {c : Cycle n} (h : History n c) (q : Fin c.vertices.length) :
    Except EraseError (Erasure c q) := by
  cases h with
  | initial hn => exact eraseRecorded (.initial hn) q
  | @insert before prior lower edge =>
    if newest : q = before.subdivideInserted lower edge then
      exact .ok (newest.symm ▸ eraseNewest prior lower edge)
    else
      exact eraseRecorded (.insert prior lower edge) q

private theorem eraseRecorded_inserted_id {n : ℕ} {c : Cycle n} (h : History n c)
    {q : Fin c.vertices.length} {e : Erasure c q} (checked : h.eraseRecorded q = .ok e) :
    n ≤ c.vertices[q].id := by
  apply Nat.le_of_not_gt
  intro minimal
  unfold eraseRecorded at checked
  dsimp only at checked
  rw [ite_eq_left minimal] at checked
  cases checked

/-- A successful erasure removes a recorded inserted vertex. -/
theorem erase_inserted_id {n : ℕ} {c : Cycle n} (h : History n c)
    {q : Fin c.vertices.length} {e : Erasure c q} (checked : h.erase q = .ok e) :
    n ≤ c.vertices[q].id := by
  cases h with
  | initial positive => exact (History.initial positive).eraseRecorded_inserted_id checked
  | @insert old prior lower edge =>
    by_cases newest : q = old.subdivideInserted lower edge
    · subst q
      rw [old.subdivide_inserted_id]
      exact lower
    · change (if equal : q = old.subdivideInserted lower edge then
          .ok (equal.symm ▸ prior.eraseNewest lower edge)
        else (prior.insert lower edge).eraseRecorded q) = .ok e at checked
      rw [dite_eq_right newest] at checked
      exact (prior.insert lower edge).eraseRecorded_inserted_id checked

/-- The inverse of an appended history step restores the original cycle and history. -/
theorem erase_inserted {n : ℕ} {c : Cycle n} (h : History n c) (lower : n ≤ c.vertices.length)
    (edge : Fin c.vertices.length) :
    (h.insert lower edge).erase (c.subdivideInserted lower edge) = .ok (h.eraseNewest lower edge) := by
  let q := c.subdivideInserted lower edge
  change (if newest : q = q then .ok (newest.symm ▸ eraseNewest h lower edge)
    else eraseRecorded (.insert h lower edge) q) = .ok (eraseNewest h lower edge)
  rw [dite_eq_left rfl]

/-- The surviving positions for the inverse of a newest insertion are the forward lifts. -/
theorem eraseNewest_oldPosition {n : ℕ} {c : Cycle n} (h : History n c) (lower : n ≤ c.vertices.length)
    (edge i : Fin c.vertices.length) :
    (h.eraseNewest lower edge).oldPosition i = c.subdivideLift lower edge i := by
  unfold Erasure.oldPosition Cycle.subdivideLift
  rfl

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
  cycle : Cycle n
  history : History n cycle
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
  let endpoint (s : Insertion) := (s.tailId, s.headId)
  have pairs := congrArg List.reverse r.endpoints_eq
  change (r.history.reverseInsertions.reverse.map endpoint).reverse =
    ((h.reverseInsertions.reverse.map endpoint).map (Prod.map (rotateId shift) (rotateId shift))).reverse at pairs
  simp only [List.map_map, ← List.map_reverse, List.reverse_reverse] at pairs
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
  dsimp [endpoint] at tail head id
  rw [← tail, ← head, ← id]

private theorem rotatedVerts_of_pointwise {n : ℕ} (c d : Cycle n) (shift : Fin n)
    (origin : Fin c.vertices.length) (size : d.vertices.length = c.vertices.length)
    (point : ∀ i : Fin d.vertices.length, d.vertices[i] =
      { c.vertices[Fin.cycleIndices size origin i] with id := rotateId shift c.vertices[Fin.cycleIndices size origin i].id }) :
    d.vertices = (c.vertices.rotate origin.val).map (fun v => { v with id := rotateId shift v.id }) := by
  apply List.ext_getElem
  · rw [List.length_map, List.length_rotate, size]
  · intro i bound _
    exact (point ⟨i, bound⟩).trans (rotatedVerts_at c shift origin size ⟨i, bound⟩).symm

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
      rotatedVerts_of_pointwise c c shift origin rfl points, by simp [insertionEndpoints]⟩⟩
  | @insert c previous lower edge ih =>
    obtain ⟨r⟩ := ih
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
      change Fin.cycleIndices _ (edge.succ.succAbove r.origin) j.succ = edge.succ
      change Fin.cycleIndices _ ((r.indices j).succ.succAbove r.origin) j.succ = (r.indices j).succ at agree
      rw [edge_eq] at agree
      exact agree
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
    refine ⟨⟨target, r.history.insert low j, origin, size, ?_,
      rotatedVerts_of_pointwise source target shift origin size points, ?_⟩⟩
    · exact (congrArg Vertex.id (c.subdivide_get_lift lower edge r.origin)).trans r.origin_id
    · rw [r.history.insertionEndpoints_insert, previous.insertionEndpoints_insert, List.map_append,
        r.endpoints_eq, List.map_singleton]
      simp only [Cycle.endpoints, atTail, atHead]
      rfl

private theorem Rotation.rotate_eq_some {n : ℕ} {c : Cycle n} {h : History n c} {shift : Fin n}
    (r : Rotation h shift) : h.rotate shift = some r := by
  have endpoints := replayEndpoints_reverseInsertions r.history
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

end History

end ClusterFactorization.Boundary
