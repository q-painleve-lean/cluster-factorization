/-
Copyright (c) 2026 The ClusterFactorization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ClusterFactorization contributors
-/

module

public import ClusterFactorization.Combinatorics.Graph.Cycle.History.Rotation
public import ClusterFactorization.Geometry.Toric.Algebraic.Fan.Marked.Contraction

/-! # Rotation of a marked fan -/

public section

namespace ClusterFactorization.PresentationShape

/-- Change the origin using a rotated history, retaining the same auxiliary basis. -/
@[expose] def rotatedPresentation (p : PresentationShape) {shift : Fin p.n}
    (r : Boundary.History.Rotation p.history shift) : PresentationShape :=
  ⟨p.fan, p.labels, p.n, r.cycle, r.history, r.length_eq.trans p.cycle_length, p.rayOfVertex r.origin⟩

theorem rotatedPresentation_reverseInsertions (p : PresentationShape) {shift : Fin p.n}
    (r : Boundary.History.Rotation p.history shift) :
    (p.rotatedPresentation r).history.reverseInsertions = r.history.reverseInsertions := by
  rfl

/-- Each ray of a rotated history is the ray at its original position. -/
theorem rotatedPresentation_rayOfVertex (p : PresentationShape) {shift : Fin p.n}
    (r : Boundary.History.Rotation p.history shift) (i : Fin r.cycle.vertices.length) :
    (p.rotatedPresentation r).rayOfVertex i = p.rayOfVertex (r.indices i) := by
  have := r.origin.neZero
  apply Fin.ext
  calc
    _ = (i.val + (p.rayOfVertex r.origin).val) % p.fan.rays.size :=
      (p.rotatedPresentation r).rayOfVertex_val i
    _ = ((r.indices i).val + p.offset.val) % p.fan.rays.size := by
      rw [p.rayOfVertex_val, Nat.add_mod_mod, Boundary.History.Rotation.indices, Fin.cycleIndices_apply]
      simp only [Fin.val_add, finCongr_apply, Fin.val_cast]
      have modulo := congrArg (fun n : ℕ => (i.val + r.origin.val) % n) p.cycle_length
      rw [modulo, Nat.mod_add_mod, Nat.add_assoc]
    _ = _ := (p.rayOfVertex_val _).symm

/-- Changing the boundary origin retains the ordered contraction rays. -/
@[simp] theorem rotatedPresentation_contractionRays (p : PresentationShape) {shift : Fin p.n}
    (r : Boundary.History.Rotation p.history shift) :
    (p.rotatedPresentation r).contractionRays = p.contractionRays := by
  calc
    _ = p.contractionRays.map id := by
      apply contractionRays_map_of_reindex r.indices id
      · rw [p.rotatedPresentation_reverseInsertions, r.reverseInsertions_eq, List.map_map]
        exact List.map_congr_left (fun _ _ => rfl)
      · intro i inserted
        exact (congrArg Boundary.Vertex.id (r.vertices_at i)).trans
          (Boundary.History.rotateId_ge shift inserted)
      · intro i
        exact congrArg (fun j : Fin p.fan.rays.size => p.fan.rays[j]) (p.rotatedPresentation_rayOfVertex r i)
    _ = _ := List.map_id _

/-- Rotating back restores the presentation when both history and origin return. -/
theorem rotatedPresentation_inverse (p : PresentationShape) {shift backShift : Fin p.n}
    (r : Boundary.History.Rotation p.history shift) (back : Boundary.History.Rotation r.history backShift)
    (restored : (⟨back.cycle, back.history⟩ : Σ c : Boundary.Cycle p.n, Boundary.History p.n c) =
      ⟨p.cycle, p.history⟩)
    (closed : (r.origin.val + back.origin.val) % p.cycle.vertices.length = 0) :
    (p.rotatedPresentation r).rotatedPresentation back = p := by
  let q := p.rotatedPresentation r
  have offset : q.rayOfVertex back.origin = p.offset := by
    apply Fin.ext
    have wrapped : (r.origin.val + back.origin.val) % p.fan.rays.size = 0 :=
      (congrArg (fun n : ℕ => (r.origin.val + back.origin.val) % n) p.cycle_length.symm).trans closed
    calc
      _ = (back.origin.val + (p.rayOfVertex r.origin).val) % p.fan.rays.size :=
        q.rayOfVertex_val back.origin
      _ = p.offset.val := by
        rw [p.rayOfVertex_val, Nat.add_mod_mod, ← Nat.add_assoc, Nat.add_comm back.origin.val r.origin.val,
          ← Nat.mod_add_mod, wrapped, Nat.zero_add, Nat.mod_eq_of_lt p.offset.isLt]
  -- The rotated origin has been computed, so only the restored history remains.
  change (⟨p.fan, p.labels, p.n, back.cycle, back.history, _, q.rayOfVertex back.origin⟩ : PresentationShape) = p
  rw [offset]
  exact eq_of_restored_history p back.history _ restored

end ClusterFactorization.PresentationShape
