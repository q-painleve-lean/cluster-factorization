/-
Copyright (c) 2026 The ClusterFactorization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ClusterFactorization contributors
-/

module

public import ClusterFactorization.Combinatorics.Graph.Cycle.History

import Mathlib.Data.List.Basic
import Mathlib.Data.List.Forall2
import Mathlib.Data.List.InsertIdx

/-! # Reconstructing directed boundary insertions from erasures -/

public section

namespace ClusterFactorization.Boundary.History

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

end ClusterFactorization.Boundary.History
