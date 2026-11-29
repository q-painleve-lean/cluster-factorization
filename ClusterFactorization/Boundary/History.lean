/-
Copyright (c) 2026 The ClusterFactorization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ClusterFactorization contributors
-/

module

public import Mathlib.Data.Fin.SuccPred

import Mathlib.Data.List.Nodup
import Mathlib.Data.List.Perm.Basic
import Mathlib.Logic.Equiv.Fin.Rotate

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

/-- The ordered endpoint vertices of an edge. -/
def endpoints {n : ℕ} (c : Cycle n) (edge : Fin c.vertices.length) : Vertex × Vertex :=
  (c.vertices[edge], c.vertices[finRotate c.vertices.length edge])

/-- The inserted vertex receives the sum of both endpoint weights. -/
def insertedVertex {n : ℕ} (c : Cycle n) (edge : Fin c.vertices.length) : Vertex :=
  let (tail, head) := c.endpoints edge
  ⟨c.vertices.length, tail.weight + head.weight⟩

private theorem weight_pos {n : ℕ} (c : Cycle n) {v : Vertex} (hv : v ∈ c.vertices) :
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

/-- Errors raised when replaying the edge indices of a subdivision history. -/
inductive InputError
  | emptyMinimalBoundary
  | badEdge (edge : ℕ)
  deriving DecidableEq, Repr

/-- Replay the input edge indices to construct a certificate for the final cycle. -/
def validate (n : ℕ) (edges : Array ℕ) : Except InputError (Σ c : Cycle n, History n c) :=
  if hn : 0 < n then
    edges.foldlM (fun ⟨c, history⟩ edge =>
      if h : edge < c.vertices.length then
        .ok ⟨_, .insert history history.minimal_le ⟨edge, h⟩⟩
      else .error (.badEdge edge)) ⟨_, .initial hn⟩
  else .error .emptyMinimalBoundary

end History

end ClusterFactorization.Boundary
