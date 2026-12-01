/-
Copyright (c) 2026 The ClusterFactorization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ClusterFactorization contributors
-/

module

public import ClusterFactorization.Combinatorics.Graph.Cycle.History.Basic

import Mathlib.Data.List.InsertIdx
import Mathlib.Data.List.Lex
import Mathlib.Data.List.Nodup

/-!
# Addresses of subdivision edges

Each original directed edge has its own binary subdivision tree. This
representation also distinguishes the two ends of an original self-loop.
-/

public section

namespace ClusterFactorization.Boundary

/-- An edge of the minimal cycle and a path of left and right subdivisions. -/
structure Address where
  /-- The index of the edge in the original boundary cycle. -/
  root : ℕ
  /-- The successive choices of child edges below the original edge. -/
  path : List Bool
  deriving DecidableEq, Repr

/-- The first child edge of a split. -/
def Address.left (a : Address) : Address := { a with path := a.path ++ [false] }

/-- The second child edge of a split. -/
def Address.right (a : Address) : Address := { a with path := a.path ++ [true] }

/-- The original vertex at the tail of the first remaining edge in a root. -/
def Address.minimalTail (a : Address) : Option ℕ :=
  if a.path.all (! ·) then some a.root else none

@[simp] theorem Address.minimalTail_left (a : Address) : a.left.minimalTail = a.minimalTail := by
  simp [Address.minimalTail, Address.left]

@[simp] theorem Address.minimalTail_right (a : Address) : a.right.minimalTail = none := by
  simp [Address.minimalTail, Address.right]

/-- The ID of a minimal boundary vertex, omitting vertices created by subdivision. -/
def Vertex.minimalId (n : ℕ) (v : Vertex) : Option ℕ :=
  if v.id < n then some v.id else none

theorem Vertex.minimalId_eq_some_iff (n : ℕ) (v : Vertex) {i : ℕ} :
    v.minimalId n = some i ↔ v.id < n ∧ v.id = i := by
  by_cases h : v.id < n <;> simp [Vertex.minimalId, h]

theorem Vertex.minimalId_eq_none_iff (n : ℕ) (v : Vertex) :
    v.minimalId n = none ↔ n ≤ v.id := by
  by_cases h : v.id < n
  · simp [Vertex.minimalId, h, Nat.not_le.mpr h]
  · simp [Vertex.minimalId, h, Nat.le_of_not_gt h]

/-- Local coordinates of the inserted vertex in the first quadrant of its original edge. -/
def Address.point (a : Address) : ℕ × ℕ :=
  let (u, v) := a.path.foldl (fun (u, v) right =>
    let w := (u.1 + v.1, u.2 + v.2)
    if right then (w, v) else (u, w)) ((1, 0), (0, 1))
  (u.1 + v.1, u.2 + v.2)

private def addressEndpointStep (root : ℕ)
    (state : List Bool × (Sum ℕ Address × Sum ℕ Address)) (right : Bool) :
    List Bool × (Sum ℕ Address × Sum ℕ Address) :=
  let vertex := Sum.inr (⟨root, state.1⟩ : Address)
  (state.1 ++ [right], if right then (vertex, state.2.2) else (state.2.1, vertex))

private theorem addressEndpointStep_prefix (root : ℕ) (path : List Bool)
    (state : List Bool × (Sum ℕ Address × Sum ℕ Address)) :
    (path.foldl (addressEndpointStep root) state).1 = state.1 ++ path := by
  induction path generalizing state with
  | nil => simp
  | cons bit rest ih =>
    rw [List.foldl_cons, ih]
    simp [addressEndpointStep, List.append_assoc]

/-- The endpoints of an edge address, named by minimal vertex ID or by the address at
which the vertex was inserted. These names are independent of insertion order. -/
def Address.endpoints (a : Address) (n : ℕ) : Sum ℕ Address × Sum ℕ Address :=
  (a.path.foldl (addressEndpointStep a.root) ([], (.inl a.root, .inl ((a.root + 1) % n)))).2

@[simp] theorem Address.endpoints_root (n r : ℕ) :
    (⟨r, []⟩ : Address).endpoints n = (.inl r, .inl ((r + 1) % n)) := by
  rfl

@[simp] theorem Address.endpoints_left (a : Address) (n : ℕ) :
    a.left.endpoints n = ((a.endpoints n).1, .inr a) := by
  have prefix_eq := addressEndpointStep_prefix a.root a.path ([], (.inl a.root, .inl ((a.root + 1) % n)))
  rw [List.nil_append] at prefix_eq
  simp only [Address.left, Address.endpoints, List.foldl_append, List.foldl_cons, List.foldl_nil,
    addressEndpointStep, prefix_eq, Bool.false_eq_true, ite_false]

@[simp] theorem Address.endpoints_right (a : Address) (n : ℕ) :
    a.right.endpoints n = (.inr a, (a.endpoints n).2) := by
  have prefix_eq := addressEndpointStep_prefix a.root a.path ([], (.inl a.root, .inl ((a.root + 1) % n)))
  rw [List.nil_append] at prefix_eq
  simp only [Address.right, Address.endpoints, List.foldl_append, List.foldl_cons, List.foldl_nil,
    addressEndpointStep, prefix_eq, ite_true]

/-- Addresses of current edges and a chronological association of split addresses to vertex IDs. -/
structure Addressed {n : ℕ} (c : Cycle n) where
  /-- The addresses of the current edges, in cyclic order. -/
  leaves : List Address
  /-- The split edge addresses paired with the inserted vertex IDs, in insertion order. -/
  splits : List (Address × ℕ)
  length_eq : leaves.length = c.vertices.length

/-- Read the abstract subdivision addresses from the history. -/
def History.addressed {n : ℕ} {c : Cycle n} : History n c → Addressed c
  | .initial hn => ⟨(List.range n).map (fun i => ⟨i, []⟩), [], by simp⟩
  | @History.insert _ old previous lower edge =>
    let a := previous.addressed
    let position := finCongr a.length_eq.symm edge
    let address := a.leaves[position]
    let updated := a.leaves.set position.val address.left
    ⟨updated.insertIdx (position.val + 1) address.right,
      a.splits ++ [(address, old.vertices.length)], by
        have he := position.isLt
        have hu : updated.length = a.leaves.length := List.length_set
        rw [List.length_insertIdx_of_le_length (by omega), hu, a.length_eq, Cycle.length_subdivide]⟩

@[simp] theorem History.addressed_initial_splits (n : ℕ) (positive : 0 < n) :
    (History.initial positive).addressed.splits = [] := by
  rfl

/-- Splitting an edge replaces its leaf by its two consecutive child addresses. -/
theorem History.addressed_insert_leaves {n : ℕ} {c : Cycle n} (history : History n c)
    (lower : n ≤ c.vertices.length) (edge : Fin c.vertices.length) :
    let leaves := history.addressed.leaves
    let i := finCongr history.addressed.length_eq.symm edge
    (history.insert lower edge).addressed.leaves =
      (leaves.set i.val leaves[i].left).insertIdx (i.val + 1) leaves[i].right := by
  simp only [History.addressed]

theorem History.addresses_of_heq {n m : ℕ} {c : Cycle n} {d : Cycle m}
    {h : History n c} {k : History m d} (base : n = m) (cycles : HEq c d) (histories : HEq h k) :
    h.addressed.leaves = k.addressed.leaves ∧ h.addressed.splits = k.addressed.splits := by
  cases base
  cases eq_of_heq cycles
  cases eq_of_heq histories
  exact ⟨rfl, rfl⟩

/-- The ordered leaf addresses determine the positions and the IDs of the minimal vertices. -/
theorem History.addressed_minimalIds {n : ℕ} {c : Cycle n} (history : History n c) :
    history.addressed.leaves.map Address.minimalTail = c.vertices.map (Vertex.minimalId n) := by
  induction history with
  | initial positive =>
    simp only [History.addressed, Cycle.vertices_initial, List.map_map]
    apply List.map_congr_left
    intro i hi
    have lt := List.mem_range.mp hi
    simp [Address.minimalTail, Vertex.minimalId, lt]
  | @insert old prior lower edge ih =>
    let leaves := prior.addressed.leaves
    let i := finCongr prior.addressed.length_eq.symm edge
    let selected := leaves[i]
    rw [prior.addressed_insert_leaves, List.map_insertIdx, List.map_set,
      Address.minimalTail_left, Address.minimalTail_right]
    have get : (leaves.map Address.minimalTail)[i.val]'(by rw [List.length_map]; exact i.isLt) = selected.minimalTail :=
      List.getElem_map ..
    have restored :
        (leaves.map Address.minimalTail).set i.val selected.minimalTail = leaves.map Address.minimalTail := by
      rw [← get, List.set_getElem_self]
    change ((leaves.map Address.minimalTail).set i.val selected.minimalTail).insertIdx (i.val + 1) none =
      ((old.vertices.insertIdx (edge.val + 1) (old.insertedVertex edge)).map (Vertex.minimalId n))
    rw [restored, ih, List.map_insertIdx, old.insertedVertex_eq,
      show (⟨old.vertices.length, _⟩ : Vertex).minimalId n = none by
        simp [Vertex.minimalId, Nat.not_lt_of_ge lower]]
    rfl

/-- A split appends the selected leaf to the previous list of split addresses. -/
theorem History.addressed_insert_splits {n : ℕ} {c : Cycle n} (history : History n c)
    (lower : n ≤ c.vertices.length) (edge : Fin c.vertices.length) :
    (History.insert history lower edge).addressed.splits.map Prod.fst =
      history.addressed.splits.map Prod.fst ++
        [history.addressed.leaves[finCongr history.addressed.length_eq.symm edge]] := by
  simp only [History.addressed, List.map_append, List.map_singleton]

/-- Splitting equally positioned leaves of two matching histories preserves their leaf correspondence. -/
theorem History.addressed_insert_matching {n m : ℕ} {c : Cycle n} {d : Cycle m}
    (left : History n c) (right : History m d) (leaves : left.addressed.leaves = right.addressed.leaves)
    (i : Fin c.vertices.length) (j : Fin d.vertices.length) (position : i.val = j.val) :
    (left.insert left.minimal_le i).addressed.leaves = (right.insert right.minimal_le j).addressed.leaves ∧
      left.addressed.leaves[finCongr left.addressed.length_eq.symm i] =
        right.addressed.leaves[finCongr right.addressed.length_eq.symm j] := by
  rw [left.addressed_insert_leaves, right.addressed_insert_leaves]
  have compare {a b : List Address} (h : a = b) (x : Fin a.length) (y : Fin b.length) (same : x.val = y.val) :
      (a.set x.val a[x].left).insertIdx (x.val + 1) a[x].right =
        (b.set y.val b[y].left).insertIdx (y.val + 1) b[y].right ∧ a[x] = b[y] := by
    subst b
    cases Fin.ext same
    exact ⟨rfl, rfl⟩
  exact compare leaves _ _ position

/-- The addresses of the inserted vertices carry exactly the chronological IDs from the history. -/
theorem History.addressed_splitIds {n : ℕ} {c : Cycle n} (history : History n c) :
    history.addressed.splits.map Prod.snd = List.range' n (c.vertices.length - n) := by
  induction history with
  | initial hn => simp [History.addressed]
  | @insert old earlier lower edge ih =>
    change (earlier.addressed.splits ++ [(_, old.vertices.length)]).map Prod.snd = _
    rw [List.map_append, ih, List.map_singleton, Cycle.length_subdivide]
    rw [show old.vertices.length + 1 - n = (old.vertices.length - n) + 1 by omega,
      ← List.range'_append_1, Nat.add_sub_of_le lower]
    rfl

/-- Reading the contraction records backwards gives the same inserted IDs as the address log. -/
theorem History.reverseInsertions_ids {n : ℕ} {c : Cycle n} (history : History n c) :
    history.reverseInsertions.reverse.map Insertion.insertedId = history.addressed.splits.map Prod.snd := by
  induction history with
  | initial positive => simp
  | insert prior lower edge ih =>
    rw [History.reverseInsertions_insert, List.reverse_cons, List.map_append, ih]
    simp only [History.addressed, List.map_append, List.map_singleton]

private theorem History.addressed_insert_preserves {n : ℕ} {c : Cycle n}
    (history : History n c) (lower : n ≤ c.vertices.length) (edge : Fin c.vertices.length) {address : Address}
    (present : address ∈ history.addressed.leaves ∨ address ∈ history.addressed.splits.map Prod.fst) :
    address ∈ (History.insert history lower edge).addressed.leaves ∨
      address ∈ (History.insert history lower edge).addressed.splits.map Prod.fst := by
  let old := history.addressed
  let p := finCongr old.length_eq.symm edge
  let selected := old.leaves[p]
  let updated := old.leaves.set p.val selected.left
  change address ∈ updated.insertIdx (p.val + 1) selected.right ∨ address ∈
    (old.splits ++ [(selected, c.vertices.length)]).map Prod.fst
  rcases present with leaf | split
  · by_cases same : address = selected
    · exact .inr (by simp [same])
    · apply Or.inl
      apply List.subset_insertIdx
      obtain ⟨i, hi, atIndex⟩ := List.mem_iff_getElem.mp leaf
      have different : p.val ≠ i := by
        intro eq
        apply same
        exact atIndex.symm.trans (getElem_congr rfl eq.symm hi)
      apply List.mem_iff_getElem.mpr
      refine ⟨i, by simpa only [updated, List.length_set] using hi, ?_⟩
      simpa only [updated, List.getElem_set_ne different] using atIndex
  · exact .inr (by simp only [List.map_append, List.mem_append]; exact .inl split)

private def History.vertexAddresses {n : ℕ} {c : Cycle n} (history : History n c) : List (Sum ℕ Address) :=
  (List.range n).map Sum.inl ++ (history.addressed.splits.map Prod.fst).map Sum.inr

private theorem History.vertexAddresses_length {n : ℕ} {c : Cycle n} (history : History n c) :
    history.vertexAddresses.length = c.vertices.length := by
  have count := congrArg List.length history.addressed_splitIds
  simp only [List.length_map, List.length_range'] at count
  simp only [History.vertexAddresses, List.length_append, List.length_map, List.length_range, count,
    Nat.add_sub_of_le history.minimal_le]

/-- Name a vertex by its original ID or by the address at which it was inserted. -/
def History.vertexAddress {n : ℕ} {c : Cycle n} (history : History n c) (id : Fin c.vertices.length) :
    Sum ℕ Address :=
  history.vertexAddresses[finCongr history.vertexAddresses_length.symm id]

private theorem History.vertexAddresses_insert {n : ℕ} {c : Cycle n} (history : History n c)
    (lower : n ≤ c.vertices.length) (edge : Fin c.vertices.length) :
    (history.insert lower edge).vertexAddresses =
      history.vertexAddresses ++ [.inr history.addressed.leaves[finCongr history.addressed.length_eq.symm edge]] := by
  simp only [History.vertexAddresses, history.addressed_insert_splits, List.map_append, List.map_singleton,
    List.append_assoc]

/-- A subdivision preserves the addresses of existing vertex IDs. -/
theorem History.vertexAddress_insert_old {n : ℕ} {c : Cycle n} (history : History n c)
    (lower : n ≤ c.vertices.length) (edge : Fin c.vertices.length) (id : Fin c.vertices.length) :
    (history.insert lower edge).vertexAddress (finCongr (c.length_subdivide lower edge).symm id.castSucc) =
      history.vertexAddress id := by
  unfold History.vertexAddress
  have hk : id.val < history.vertexAddresses.length := by rw [history.vertexAddresses_length]; exact id.isLt
  have atIndex := getElem_congr_coll (history.vertexAddresses_insert lower edge)
    (i := id.val) (w := (by rw [History.vertexAddresses_length, Cycle.length_subdivide]; omega))
  simpa only [Fin.getElem_fin, finCongr_apply, Fin.val_cast, Fin.val_castSucc,
    List.getElem_append_left hk] using atIndex

/-- The new chronological vertex ID is named by the edge that was split. -/
theorem History.vertexAddress_insert_new {n : ℕ} {c : Cycle n} (history : History n c)
    (lower : n ≤ c.vertices.length) (edge : Fin c.vertices.length) :
    (history.insert lower edge).vertexAddress
      (finCongr (c.length_subdivide lower edge).symm (Fin.last c.vertices.length)) =
      .inr history.addressed.leaves[finCongr history.addressed.length_eq.symm edge] := by
  unfold History.vertexAddress
  have atIndex := getElem_congr_coll (history.vertexAddresses_insert lower edge)
    (i := c.vertices.length) (w := (by rw [History.vertexAddresses_length, Cycle.length_subdivide]; omega))
  rw [List.getElem_append_right (by rw [history.vertexAddresses_length])] at atIndex
  simpa only [Fin.getElem_fin, finCongr_apply, Fin.val_cast, Fin.val_last, history.vertexAddresses_length,
    Nat.sub_self, List.getElem_cons_zero] using atIndex

/-- Read the persistent address of the vertex at a given position in the directed cycle. -/
def History.vertexAddressAt {n : ℕ} {c : Cycle n} (history : History n c) (i : Fin c.vertices.length) :
    Sum ℕ Address :=
  history.vertexAddress ⟨c.vertices[i].id, c.ids_lt _ (List.getElem_mem i.isLt)⟩

private theorem History.vertexAddress_initial {n : ℕ} (positive : 0 < n)
    (id : Fin (Cycle.initial n positive).vertices.length) :
    (History.initial positive).vertexAddress id = .inl id.val := by
  simp [History.vertexAddress, History.vertexAddresses]
  rfl

/-- Read the address of the current edge at a directed cycle position. -/
def History.edgeAddress {n : ℕ} {c : Cycle n} (history : History n c) (i : Fin c.vertices.length) : Address :=
  history.addressed.leaves[finCongr history.addressed.length_eq.symm i]

private theorem History.vertexAddressAt_lift {n : ℕ} {c : Cycle n} (history : History n c)
    (lower : n ≤ c.vertices.length) (edge i : Fin c.vertices.length) :
    (history.insert lower edge).vertexAddressAt (c.subdivideLift lower edge i) = history.vertexAddressAt i := by
  unfold History.vertexAddressAt
  have key :
      (⟨(c.subdivide lower edge).vertices[c.subdivideLift lower edge i].id,
        (c.subdivide lower edge).ids_lt _ (List.getElem_mem (c.subdivideLift lower edge i).isLt)⟩ :
          Fin (c.subdivide lower edge).vertices.length) =
      finCongr (c.length_subdivide lower edge).symm
        (⟨c.vertices[i].id, c.ids_lt _ (List.getElem_mem i.isLt)⟩ : Fin c.vertices.length).castSucc := by
    apply Fin.ext
    exact congrArg Vertex.id (c.subdivide_get_lift lower edge i)
  rw [key, history.vertexAddress_insert_old]

private theorem History.vertexAddressAt_inserted {n : ℕ} {c : Cycle n} (history : History n c)
    (lower : n ≤ c.vertices.length) (edge : Fin c.vertices.length) :
    (history.insert lower edge).vertexAddressAt (c.subdivideInserted lower edge) = .inr (history.edgeAddress edge) := by
  unfold History.vertexAddressAt
  have key :
      (⟨(c.subdivide lower edge).vertices[c.subdivideInserted lower edge].id,
        (c.subdivide lower edge).ids_lt _ (List.getElem_mem (c.subdivideInserted lower edge).isLt)⟩ :
          Fin (c.subdivide lower edge).vertices.length) =
      finCongr (c.length_subdivide lower edge).symm (Fin.last c.vertices.length) := by
    apply Fin.ext
    exact c.subdivide_inserted_id lower edge
  rw [key, history.vertexAddress_insert_new]
  rfl

private theorem History.edgeAddress_lift {n : ℕ} {c : Cycle n} (history : History n c)
    (lower : n ≤ c.vertices.length) (edge i : Fin c.vertices.length) :
    (history.insert lower edge).edgeAddress (c.subdivideLift lower edge i) =
      if i = edge then (history.edgeAddress edge).left else history.edgeAddress i := by
  let leaves := history.addressed.leaves
  let p := finCongr history.addressed.length_eq.symm edge
  let a := leaves[p]
  let out := (leaves.set p.val a.left).insertIdx (p.val + 1) a.right
  have equal : (history.insert lower edge).addressed.leaves = out := history.addressed_insert_leaves lower edge
  let lift := c.subdivideLift lower edge i
  have val : lift.val = if i.val ≤ edge.val then i.val else i.val + 1 := by
    simp only [lift, Cycle.subdivideLift, finCongr_apply, Fin.val_cast, Fin.succAbove_succ_val]
  have atLift := getElem_congr_coll equal
    (i := lift.val) (w := (by rw [(history.insert lower edge).addressed.length_eq]; exact lift.isLt))
  have result : (history.insert lower edge).edgeAddress lift = out[lift.val]'(by
      rw [← equal, (history.insert lower edge).addressed.length_eq]; exact lift.isLt) := atLift
  rw [result]
  rcases lt_trichotomy i edge with before | same | after
  · have eq : lift.val = i.val := val.trans (ite_eq_left before.le)
    have lt : lift.val < p.val + 1 := by change i.val < edge.val at before; change lift.val < edge.val + 1; omega
    have neq : p.val ≠ lift.val := by change i.val < edge.val at before; change edge.val ≠ lift.val; omega
    simp only [out, List.getElem_insertIdx_of_lt lt, List.getElem_set_ne neq, ite_eq_right before.ne]
    apply getElem_congr_idx
    exact eq
  · have eq : lift.val = edge.val := (val.trans (ite_eq_left same.le)).trans (congrArg Fin.val same)
    rw [ite_eq_left same]
    change out[lift.val]'_ = a.left
    have move := getElem_congr_idx (c := out) (show lift.val = p.val from eq)
      (w := (by rw [← equal, (history.insert lower edge).addressed.length_eq]; exact lift.isLt))
    simpa only [out, List.getElem_insertIdx_of_lt (Nat.lt_succ_self p.val), List.getElem_set_self] using move
  · have eq : lift.val = i.val + 1 := val.trans (ite_eq_right (not_le_of_gt after))
    have lt : p.val + 1 < lift.val := by change edge.val < i.val at after; change edge.val + 1 < lift.val; omega
    have neq : p.val ≠ lift.val - 1 := by
      change edge.val < i.val at after
      change edge.val ≠ lift.val - 1
      omega
    simp only [out, List.getElem_insertIdx_of_gt lt, List.getElem_set_ne neq, ite_eq_right after.ne']
    apply getElem_congr_idx
    change lift.val - 1 = i.val
    omega

private theorem History.edgeAddress_inserted {n : ℕ} {c : Cycle n} (history : History n c)
    (lower : n ≤ c.vertices.length) (edge : Fin c.vertices.length) :
    (history.insert lower edge).edgeAddress (c.subdivideInserted lower edge) = (history.edgeAddress edge).right := by
  let leaves := history.addressed.leaves
  let p := finCongr history.addressed.length_eq.symm edge
  let a := leaves[p]
  let out := (leaves.set p.val a.left).insertIdx (p.val + 1) a.right
  have equal : (history.insert lower edge).addressed.leaves = out := history.addressed_insert_leaves lower edge
  have atInserted := getElem_congr_coll equal
    (i := p.val + 1) (w := (by
      rw [(history.insert lower edge).addressed.length_eq]
      exact (c.subdivideInserted lower edge).isLt))
  exact atInserted.trans (List.getElem_insertIdx_self _)

/-- The two addresses computed from a leaf agree with the vertices at the corresponding
directed edge. -/
theorem History.edgeAddress_endpoints {n : ℕ} {c : Cycle n} (history : History n c) (i : Fin c.vertices.length) :
    (history.edgeAddress i).endpoints n =
      (history.vertexAddressAt i, history.vertexAddressAt (finRotate _ i)) := by
  induction history with
  | initial positive =>
    have rayId (j : Fin (Cycle.initial n positive).vertices.length) :
        (Cycle.initial n positive).vertices[j].id = j.val := by simp [Cycle.vertices_initial]
    have root : (History.initial positive).edgeAddress i = ⟨i.val, []⟩ := by
      simp [History.edgeAddress, History.addressed]
      rfl
    have modulus : (finRotate _ i).val = (i.val + 1) % n := by
      have := i.neZero
      rw [finRotate_apply, Fin.val_add, Fin.val_one', Nat.add_mod_mod]
      exact congrArg ((i.val + 1) % ·) (Cycle.length_initial n positive)
    simp only [root, Address.endpoints_root, History.vertexAddressAt, History.vertexAddress_initial, rayId, modulus]
  | @insert old previous lower edge ih =>
    let resize := finCongr (old.length_subdivide lower edge)
    by_cases new : resize i = edge.succ
    · have position : i = old.subdivideInserted lower edge := resize.eq_symm_apply.mpr new
      have next : finRotate _ (old.subdivideInserted lower edge) = old.subdivideLift lower edge (finRotate _ edge) := by
        simp only [Cycle.subdivideInserted, Cycle.subdivideLift, ← Fin.finCongr_rotate, Fin.rotate_inserted_succ]
      rw [position, previous.edgeAddress_inserted, next, Address.endpoints_right,
        previous.vertexAddressAt_inserted, previous.vertexAddressAt_lift, ih]
    · obtain ⟨j, lifted⟩ := Fin.exists_succAbove_eq new
      have position : i = old.subdivideLift lower edge j := resize.eq_symm_apply.mpr lifted.symm
      rw [position, previous.edgeAddress_lift, previous.vertexAddressAt_lift]
      by_cases split : j = edge
      · subst j
        have next : finRotate _ (old.subdivideLift lower edge edge) = old.subdivideInserted lower edge := by
          simp only [Cycle.subdivideInserted, Cycle.subdivideLift, ← Fin.finCongr_rotate, Fin.rotate_succAbove_self]
        rw [ite_eq_left rfl, Address.endpoints_left, next, previous.vertexAddressAt_inserted, ih]
      · have next : finRotate _ (old.subdivideLift lower edge j) = old.subdivideLift lower edge (finRotate _ j) := by
          simp only [Cycle.subdivideLift, ← Fin.finCongr_rotate, Fin.rotate_succAbove_of_ne split]
        rw [ite_eq_right split, next, previous.vertexAddressAt_lift, ih]

/-- The vertex at a corresponding position has the same address in two aligned histories. -/
theorem History.vertexAddressAt_eq_of_leaves {n m : ℕ} {c : Cycle n} {d : Cycle m}
    (history : History n c) (other : History m d) (base : n = m)
    (leaves : history.addressed.leaves = other.addressed.leaves)
    (size : c.vertices.length = d.vertices.length) (i : Fin c.vertices.length) :
    history.vertexAddressAt i = other.vertexAddressAt (finCongr size i) := by
  subst m
  have bound : i.val < history.addressed.leaves.length := by rw [history.addressed.length_eq]; exact i.isLt
  have address : history.edgeAddress i = other.edgeAddress (finCongr size i) :=
    getElem_congr_coll leaves (i := i.val) (w := bound)
  exact (congrArg Prod.fst (history.edgeAddress_endpoints i)).symm.trans
    ((congrArg (fun a : Address => (a.endpoints n).1) address).trans
      (congrArg Prod.fst (other.edgeAddress_endpoints (finCongr size i))))

/-- Each original edge persists as either a leaf or a previously split address. -/
theorem History.addressed_root_present {n : ℕ} {c : Cycle n} (history : History n c) (i : Fin n) :
    (⟨i.val, []⟩ : Address) ∈ history.addressed.leaves ∨
      (⟨i.val, []⟩ : Address) ∈ history.addressed.splits.map Prod.fst := by
  induction history with
  | initial hn => exact .inl (List.mem_map.mpr ⟨i.val, List.mem_range.mpr i.isLt, rfl⟩)
  | insert earlier lower edge ih => exact earlier.addressed_insert_preserves lower edge ih

/-- The two children of a split remain available as leaves or as later split addresses. -/
theorem History.addressed_children_present {n : ℕ} {c : Cycle n} (history : History n c) {a : Address}
    (split : a ∈ history.addressed.splits.map Prod.fst) :
    (a.left ∈ history.addressed.leaves ∨ a.left ∈ history.addressed.splits.map Prod.fst) ∧
    (a.right ∈ history.addressed.leaves ∨ a.right ∈ history.addressed.splits.map Prod.fst) := by
  induction history with
  | initial hn => simp [History.addressed] at split
  | @insert old earlier lower edge ih =>
    let p := finCongr earlier.addressed.length_eq.symm edge
    let selected := earlier.addressed.leaves[p]
    let updated := earlier.addressed.leaves.set p.val selected.left
    change a ∈ (earlier.addressed.splits ++ [(selected, old.vertices.length)]).map Prod.fst at split
    rw [List.map_append, List.map_singleton, List.mem_append, List.mem_singleton] at split
    rcases split with previous | rfl
    · exact ⟨earlier.addressed_insert_preserves lower edge (ih previous).1,
        earlier.addressed_insert_preserves lower edge (ih previous).2⟩
    · have room : p.val + 1 ≤ updated.length := by
        simpa only [updated, List.length_set] using Nat.succ_le_of_lt p.isLt
      refine ⟨.inl (List.subset_insertIdx _ _ _ (List.mem_set p.isLt _)), .inl ?_⟩
      exact (List.mem_insertIdx room).mpr (.inl rfl)

/-- A current leaf is an original edge, or has a parent already split in this history. -/
theorem History.addressed_leaf_origin {n : ℕ} {c : Cycle n} (history : History n c) {a : Address}
    (leaf : a ∈ history.addressed.leaves) :
    (∃ i : Fin n, a = ⟨i.val, []⟩) ∨
      ∃ parent ∈ history.addressed.splits.map Prod.fst, a = parent.left ∨ a = parent.right := by
  induction history with
  | initial hn =>
    obtain ⟨i, hi, eq⟩ := List.mem_map.mp leaf
    exact .inl ⟨⟨i, List.mem_range.mp hi⟩, eq.symm⟩
  | @insert old earlier lower edge ih =>
    let p := finCongr earlier.addressed.length_eq.symm edge
    let selected := earlier.addressed.leaves[p]
    let updated := earlier.addressed.leaves.set p.val selected.left
    have current : a ∈ updated.insertIdx (p.val + 1) selected.right := leaf
    have split := earlier.addressed_insert_splits lower edge
    rw [split]
    have fromSelected (same : a = selected.left ∨ a = selected.right) :
        ∃ b ∈ earlier.addressed.splits.map Prod.fst ++ [selected], a = b.left ∨ a = b.right :=
      ⟨selected, List.mem_append_right _ (List.mem_singleton.mpr rfl), same⟩
    rcases List.eq_or_mem_of_mem_insertIdx current with right | still
    · exact .inr (fromSelected (.inr right))
    · rcases List.mem_or_eq_of_mem_set still with oldLeaf | left
      · exact (ih oldLeaf).imp_right (fun ⟨parent, mem, child⟩ =>
          ⟨parent, List.mem_append_left _ mem, child⟩)
      · exact .inr (fromSelected (.inl left))

/-- An unsplit root, or an unsplit child of a split edge, is found by the finite leaf lookup. -/
theorem History.addressed_findLeaf {n : ℕ} {c : Cycle n} (history : History n c) {a : Address}
    (unsplit : a ∉ history.addressed.splits.map Prod.fst)
    (available : (∃ i : Fin n, a = ⟨i.val, []⟩) ∨
      ∃ parent ∈ history.addressed.splits.map Prod.fst, a = parent.left ∨ a = parent.right) :
    history.addressed.leaves.finIdxOf? a ≠ none := by
  have present : a ∈ history.addressed.leaves ∨ a ∈ history.addressed.splits.map Prod.fst := by
    rcases available with ⟨i, rfl⟩ | ⟨parent, split, rfl | rfl⟩
    · exact history.addressed_root_present i
    · exact (history.addressed_children_present split).1
    · exact (history.addressed_children_present split).2
  exact fun absent => (List.finIdxOf?_eq_none_iff.mp absent) (present.resolve_right unsplit)

/-- Two disjoint addresses are ordered by root, or by their first differing bit. -/
private def Address.Before (a b : Address) : Prop :=
  a.root < b.root ∨
    a.root = b.root ∧ ∃ common left right : List Bool,
      a.path = common ++ false :: left ∧ b.path = common ++ true :: right

private theorem Address.Before.extend {a b : Address} (ordered : a.Before b)
    (left right : List Bool) :
    ({ a with path := a.path ++ left } : Address).Before { b with path := b.path ++ right } := by
  rcases ordered with roots | ⟨roots, common, p, q, hp, hq⟩
  · exact .inl roots
  · exact .inr ⟨roots, common, p ++ left, q ++ right, by simp [hp], by simp [hq]⟩

private theorem Address.Before.asymm {a b : Address} (ordered : a.Before b) : ¬ b.Before a := by
  have pathOrder {s t : List Bool}
      (h : ∃ common p q : List Bool, s = common ++ false :: p ∧ t = common ++ true :: q) :
      List.Lex (· < ·) s t := by
    obtain ⟨common, p, q, rfl, rfl⟩ := h
    exact (List.Lex.rel (by decide : false < true)).append_left _ common
  intro reversed
  rcases ordered with root | ⟨root, path⟩ <;> rcases reversed with back | ⟨back, reversed⟩
  · omega
  · omega
  · omega
  · exact List.lex_asymm (fun h => not_lt_of_gt h) (pathOrder path) (pathOrder reversed)

private theorem Address.Before.not_prefix {a b : Address} (ordered : a.Before b)
    (sameRoot : a.root = b.root) : ¬ a.path <+: b.path := by
  rcases ordered with unequal | ⟨_, common, p, q, hp, hq⟩
  · omega
  · rw [hp, hq, List.prefix_append_right_inj]
    simp

private theorem Address.Before.not_prefix_rev {a b : Address} (ordered : a.Before b)
    (sameRoot : b.root = a.root) : ¬ b.path <+: a.path := by
  rcases ordered with unequal | ⟨_, common, p, q, hp, hq⟩
  · omega
  · rw [hp, hq, List.prefix_append_right_inj]
    simp

private theorem Address.left_before_right (a : Address) : a.left.Before a.right :=
  .inr ⟨rfl, a.path, [], [], rfl, rfl⟩

private theorem addressed_split_list (leaves : List Address) (index : ℕ)
    (bound : index < leaves.length) :
    (leaves.set index leaves[index].left).insertIdx (index + 1) leaves[index].right =
      leaves.take index ++ leaves[index].left :: leaves[index].right :: leaves.drop (index + 1) := by
  induction index generalizing leaves with
  | zero =>
    cases leaves with
    | nil => simp at bound
    | cons a tail => rfl
  | succ index ih =>
    cases leaves with
    | nil => simp at bound
    | cons a tail =>
      simpa only [List.getElem_cons_succ, List.set_cons_succ, List.insertIdx_succ_cons,
        List.take_succ_cons, List.cons_append, List.drop_succ_cons] using
        congrArg (a :: ·) (ih tail (by simpa using bound))

private theorem History.addressed_order {n : ℕ} {c : Cycle n} (history : History n c) :
    history.addressed.leaves.Pairwise Address.Before := by
  induction history with
  | initial positive =>
    change ((List.range n).map (fun i => (⟨i, []⟩ : Address))).Pairwise Address.Before
    rw [List.pairwise_map]
    exact List.pairwise_lt_range.imp (fun h => Or.inl h)
  | @insert old prior lower edge ih =>
    let leaves := prior.addressed.leaves
    let i := finCongr prior.addressed.length_eq.symm edge
    let a := leaves[i]
    let before := leaves.take i.val
    let after := leaves.drop (i.val + 1)
    have original : before ++ a :: after = leaves := by
      have suffix : a :: after = leaves.drop i.val := List.getElem_cons_drop (as := leaves) i.isLt
      exact (congrArg (before ++ ·) suffix).trans (List.take_append_drop _ _)
    rw [prior.addressed_insert_leaves]
    change ((leaves.set i.val a.left).insertIdx (i.val + 1) a.right).Pairwise Address.Before
    have divided : (leaves.set i.val a.left).insertIdx (i.val + 1) a.right =
        before ++ a.left :: a.right :: after := addressed_split_list leaves i.val i.isLt
    rw [divided]
    have previous : leaves.Pairwise Address.Before := ih
    have ordered := List.pairwise_append.mp (original.symm ▸ previous)
    have rest := List.pairwise_cons.mp ordered.2.1
    apply List.pairwise_append.mpr
    refine ⟨ordered.1, List.pairwise_cons.mpr ⟨?_, ?_⟩, ?_⟩
    · intro b mem
      rcases List.mem_cons.mp mem with rfl | mem
      · exact a.left_before_right
      · simpa only [List.append_nil, Address.left] using (rest.1 b mem).extend [false] []
    · refine List.pairwise_cons.mpr ⟨?_, rest.2⟩
      intro b mem
      simpa only [List.append_nil, Address.right] using (rest.1 b mem).extend [true] []
    · intro b mem d later
      rcases List.mem_cons.mp later with rfl | later
      · simpa only [List.append_nil, Address.left] using
          (ordered.2.2 b mem _ List.mem_cons_self).extend [] [false]
      · rcases List.mem_cons.mp later with rfl | later
        · simpa only [List.append_nil, Address.right] using
            (ordered.2.2 b mem _ List.mem_cons_self).extend [] [true]
        · exact ordered.2.2 b mem d (List.mem_cons_of_mem a later)

private theorem History.addressed_leaf_not_ancestor_of_split {n : ℕ} {c : Cycle n}
    (history : History n c) {a b : Address} (leaf : a ∈ history.addressed.leaves)
    (split : b ∈ history.addressed.splits.map Prod.fst) (root : a.root = b.root) :
    ¬ a.path <+: b.path := by
  induction history generalizing a b with
  | initial positive => simp at split
  | @insert old prior lower edge ih =>
    let leaves := prior.addressed.leaves
    let i := finCongr prior.addressed.length_eq.symm edge
    let chosen := leaves[i]
    let before := leaves.take i.val
    let after := leaves.drop (i.val + 1)
    have original : before ++ chosen :: after = leaves := by
      have suffix : chosen :: after = leaves.drop i.val := List.getElem_cons_drop (as := leaves) i.isLt
      exact (congrArg (before ++ ·) suffix).trans (List.take_append_drop _ _)
    have previous : leaves.Pairwise Address.Before := prior.addressed_order
    have ordered := List.pairwise_append.mp (original.symm ▸ previous)
    rw [prior.addressed_insert_leaves] at leaf
    change a ∈ (leaves.set i.val chosen.left).insertIdx (i.val + 1) chosen.right at leaf
    have divided : (leaves.set i.val chosen.left).insertIdx (i.val + 1) chosen.right =
        before ++ chosen.left :: chosen.right :: after := addressed_split_list leaves i.val i.isLt
    rw [divided] at leaf
    rw [prior.addressed_insert_splits, List.mem_append, List.mem_singleton] at split
    change b ∈ prior.addressed.splits.map Prod.fst ∨ b = chosen at split
    have picked : chosen ∈ leaves := List.getElem_mem i.isLt
    have child (bit : Bool) (r : chosen.root = b.root) :
        ¬ (chosen.path ++ [bit]) <+: b.path := by
      intro pref
      rcases split with oldSplit | same
      · exact ih picked oldSplit r ((List.prefix_append _ _).trans pref)
      · have length := pref.length_le
        rw [same, List.length_append, List.length_singleton] at length
        omega
    rcases List.mem_append.mp leaf with earlier | later
    · rcases split with oldSplit | same
      · exact ih (List.mem_of_mem_take earlier) oldSplit root
      · rw [same] at root ⊢
        exact (ordered.2.2 _ earlier _ List.mem_cons_self).not_prefix root
    · rcases List.mem_cons.mp later with first | later
      · rw [first] at root ⊢
        exact child false root
      · rcases List.mem_cons.mp later with second | later
        · rw [second] at root ⊢
          exact child true root
        · rcases split with oldSplit | same
          · exact ih (List.mem_of_mem_drop later) oldSplit root
          · rw [same] at root ⊢
            exact ((List.pairwise_cons.mp ordered.2.1).1 _ later).not_prefix_rev root

/-- A subdivision address occurs at most once in the split history. -/
theorem History.addressed_splitAddresses_nodup {n : ℕ} {c : Cycle n} (history : History n c) :
    (history.addressed.splits.map Prod.fst).Nodup := by
  induction history with
  | initial positive => simp
  | insert previous lower edge ih =>
    rw [previous.addressed_insert_splits, List.nodup_append]
    refine ⟨ih, by simp, ?_⟩
    intro a split b entry same
    rcases List.mem_singleton.mp entry with rfl
    exact previous.addressed_leaf_not_ancestor_of_split
      (List.getElem_mem (finCongr previous.addressed.length_eq.symm edge).isLt) (same ▸ split) rfl
      (List.prefix_refl _)

/-- Distinct chronological vertex IDs have distinct persistent addresses. -/
theorem History.vertexAddress_injective {n : ℕ} {c : Cycle n} (history : History n c) :
    Function.Injective history.vertexAddress := by
  have unique : history.vertexAddresses.Nodup := by
    unfold History.vertexAddresses
    apply List.nodup_append.mpr
    refine ⟨List.nodup_range.map (fun _ _ h => Sum.inl.inj h),
      history.addressed_splitAddresses_nodup.map (fun _ _ h => Sum.inr.inj h), ?_⟩
    intro a left b right
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp left
    obtain ⟨e, _, rfl⟩ := List.mem_map.mp right
    exact Sum.inl_ne_inr
  intro i j same
  apply (finCongr history.vertexAddresses_length.symm).injective
  exact List.Nodup.injective_get unique same

private theorem History.reverseInsertion_addresses {n : ℕ} {c : Cycle n} (history : History n c)
    {r : Insertion} (mem : r ∈ history.reverseInsertions) :
    ∃ a, (a, r.insertedId) ∈ history.addressed.splits ∧
      history.vertexAddress ⟨r.insertedId, history.reverseInsertions_id_lt mem⟩ = .inr a ∧
      (history.vertexAddress ⟨r.tailId, (history.reverseInsertions_endpoints_lt mem).1.trans
        (history.reverseInsertions_id_lt mem)⟩,
       history.vertexAddress ⟨r.headId, (history.reverseInsertions_endpoints_lt mem).2.trans
        (history.reverseInsertions_id_lt mem)⟩) = a.endpoints n := by
  induction history with
  | initial positive => simp at mem
  | @insert old previous lower edge ih =>
    have listed := mem
    rw [previous.reverseInsertions_insert] at listed
    let a := previous.edgeAddress edge
    have log : (previous.insert lower edge).addressed.splits =
        previous.addressed.splits ++ [(a, old.vertices.length)] := by
      simp only [History.addressed]
      rfl
    have keep (id : ℕ) (bound : id < old.vertices.length) :
        (previous.insert lower edge).vertexAddress ⟨id, by rw [Cycle.length_subdivide]; omega⟩ =
          previous.vertexAddress ⟨id, bound⟩ :=
      previous.vertexAddress_insert_old lower edge ⟨id, bound⟩
    rcases List.mem_cons.mp listed with new | older
    · subst r
      refine ⟨a, by rw [log]; exact List.mem_append_right _ List.mem_cons_self, ?_, ?_⟩
      · exact previous.vertexAddress_insert_new lower edge
      · have tail := old.ids_lt _ (List.getElem_mem edge.isLt)
        have head := old.ids_lt _ (List.getElem_mem (finRotate _ edge).isLt)
        refine Eq.trans ?_ (previous.edgeAddress_endpoints edge).symm
        apply Prod.ext
        · exact keep _ tail
        · exact keep _ head
    · obtain ⟨b, entry, inserted, ends⟩ := ih older
      have stays := previous.reverseInsertions_id_lt older
      have bound := previous.reverseInsertions_endpoints_lt older
      exact ⟨b, by rw [log]; exact List.mem_append_left _ entry, (keep _ stays).trans inserted,
        (Prod.ext (keep _ (bound.1.trans stays)) (keep _ (bound.2.trans stays))).trans ends⟩

/-- The boundary intersection computed from canonical endpoint names, including both
incidences when the endpoints coincide. -/
def Address.boundaryPairing (a : Address) (n : ℕ) (vertex : Sum ℕ Address) : ℤ :=
  if vertex = .inr a then -1
  else (if vertex = (a.endpoints n).1 then 1 else 0) + (if vertex = (a.endpoints n).2 then 1 else 0)

/-- The intersection formula for a subdivision record depends on the address of the
split and the address of the boundary vertex. -/
theorem History.insertion_boundaryPairing {n : ℕ} {c : Cycle n} (history : History n c)
    {r : Insertion} (mem : r ∈ history.reverseInsertions) {a : Address}
    (split : (a, r.insertedId) ∈ history.addressed.splits) (i : Fin c.vertices.length) :
    (if c.vertices[i].id = r.insertedId then -1 else r.expectedIntersection c.vertices[i].id) =
      a.boundaryPairing n (history.vertexAddressAt i) := by
  obtain ⟨b, entry, new, ends⟩ := history.reverseInsertion_addresses mem
  have ids : (history.addressed.splits.map Prod.snd).Nodup := by
    rw [history.addressed_splitIds]
    exact List.nodup_range'
  have same : b = a := congrArg Prod.fst (List.inj_on_of_nodup_map ids entry split rfl)
  subst b
  have compare (j : Fin c.vertices.length) :
      c.vertices[i].id = j.val ↔ history.vertexAddressAt i = history.vertexAddress j := by
    unfold History.vertexAddressAt
    exact ⟨fun h => congrArg history.vertexAddress (Fin.ext h),
      fun h => congrArg Fin.val (history.vertexAddress_injective h)⟩
  unfold Address.boundaryPairing Insertion.expectedIntersection
  rw [← new, ← congrArg Prod.fst ends, ← congrArg Prod.snd ends]
  simp only [← compare]

/-- Match chronological split positions by address, using finite lookup in each history. -/
def History.splitIndexEquiv {n m : ℕ} {c : Cycle n} {d : Cycle m}
    (history : History n c) (other : History m d)
    (sameSplits : ∀ a, a ∈ history.addressed.splits.map Prod.fst ↔ a ∈ other.addressed.splits.map Prod.fst) :
    { e : Fin history.addressed.splits.length ≃ Fin other.addressed.splits.length //
      ∀ i, other.addressed.splits[e i].1 = history.addressed.splits[i].1 } := by
  let left := history.addressed.splits
  let right := other.addressed.splits
  let locate (xs : List (Address × ℕ)) (a : Address) (mem : a ∈ xs.map Prod.fst) :
      { j : Fin xs.length // xs[j].1 = a } :=
    let keys := xs.map Prod.fst
    match found : keys.finIdxOf? a with
    | some j => ⟨finCongr (List.length_map Prod.fst) j, by
        have value := (List.finIdxOf?_eq_some_iff.mp found).1
        change (xs.map Prod.fst)[j.val]'j.isLt = a at value
        simpa only [Fin.getElem_fin, List.getElem_map, finCongr_apply, Fin.val_cast] using value⟩
    | none => False.elim ((List.finIdxOf?_eq_none_iff.mp found) mem)
  let forward (i : Fin left.length) := locate right left[i].1 ((sameSplits _).mp
    (List.mem_map.mpr ⟨left[i], List.getElem_mem i.isLt, rfl⟩))
  let backward (i : Fin right.length) := locate left right[i].1 ((sameSplits _).mpr
    (List.mem_map.mpr ⟨right[i], List.getElem_mem i.isLt, rfl⟩))
  have unique (xs : List (Address × ℕ)) (noRepeat : (xs.map Prod.fst).Nodup)
      (i j : Fin xs.length) (same : xs[i].1 = xs[j].1) : i = j := by
    apply (finCongr (List.length_map (as := xs) Prod.fst).symm).injective
    apply List.Nodup.injective_get noRepeat
    simpa only [List.get_eq_getElem, Fin.getElem_fin, List.getElem_map, finCongr_apply, Fin.val_cast] using same
  refine ⟨⟨fun i => (forward i).val, fun i => (backward i).val, ?_, ?_⟩, fun i => (forward i).property⟩
  · intro i
    exact unique left history.addressed_splitAddresses_nodup _ _
      ((backward (forward i).val).property.trans (forward i).property)
  · intro i
    exact unique right other.addressed_splitAddresses_nodup _ _
      ((forward (backward i).val).property.trans (backward i).property)

/-- The ordered leaves depend only on the set of split addresses. -/
theorem History.addressed_leaves_eq_of_splits {n m : ℕ} {c : Cycle n} {d : Cycle m}
    (history : History n c) (other : History m d) (size : n = m)
    (splits : ∀ a, a ∈ history.addressed.splits.map Prod.fst ↔ a ∈ other.addressed.splits.map Prod.fst) :
    history.addressed.leaves = other.addressed.leaves := by
  subst m
  have outside {e : Cycle n} (h : History n e) {a : Address} (leaf : a ∈ h.addressed.leaves) :
      a ∉ h.addressed.splits.map Prod.fst :=
    fun split => h.addressed_leaf_not_ancestor_of_split leaf split rfl (List.prefix_refl _)
  have forward {c d : Cycle n} (h : History n c) (k : History n d)
      (equal : ∀ a, a ∈ h.addressed.splits.map Prod.fst ↔ a ∈ k.addressed.splits.map Prod.fst) :
      h.addressed.leaves ⊆ k.addressed.leaves := by
    intro a leaf
    have available : a ∈ k.addressed.leaves ∨ a ∈ k.addressed.splits.map Prod.fst := by
      rcases h.addressed_leaf_origin leaf with ⟨i, rfl⟩ | ⟨parent, split, rfl | rfl⟩
      · exact k.addressed_root_present i
      · exact (k.addressed_children_present ((equal parent).mp split)).1
      · exact (k.addressed_children_present ((equal parent).mp split)).2
    exact available.resolve_right (fun split => outside h leaf ((equal a).mpr split))
  have unique {l : List Address} (ordered : l.Pairwise Address.Before) : l.Nodup :=
    ordered.imp (fun h eq => by subst eq; exact h.asymm h)
  have ordered := history.addressed_order
  have orderedOther := other.addressed_order
  have perm := (List.perm_ext_iff_of_nodup (unique ordered) (unique orderedOther)).mpr
    (fun a => ⟨fun ha => forward history other splits ha,
      fun ha => forward other history (fun b => (splits b).symm) ha⟩)
  exact List.Perm.eq_of_pairwise (fun _ _ _ _ h rev => (h.asymm rev).elim) ordered orderedOther perm

end ClusterFactorization.Boundary
