/-
Copyright (c) 2026 The ClusterFactorization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ClusterFactorization contributors
-/

module

public import ClusterFactorization.Geometry.Toric.Algebraic.Lattice.Boundary.Basic
public import ClusterFactorization.LinearAlgebra.IntegralLattice.Orthogonal.Contraction
public import ClusterFactorization.Geometry.Toric.Algebraic.Lattice.Intersection
public import Mathlib.Algebra.Group.Submonoid.Operations
import Mathlib.Algebra.Order.Monoid.Submonoid

/-!
# Integer coordinates along a boundary history

Each step removes the newest remaining boundary insertion from the integer
Gram coordinates. The embedding records the pullback to the auxiliary lattice.
-/

public section

open Matrix

namespace ClusterFactorization

/-- The marked boundary in cyclic order with its classes in the auxiliary lattice. -/
@[expose] def PresentationShape.markedBoundaryClasses (p : PresentationShape) :
    List (ℕ × p.LatticeCoordinates) :=
  (List.finRange p.cycle.vertices.length).map
    (fun i => (p.cycle.vertices[i].id, p.boundaryClass (p.rayOfVertex i)))

namespace Boundary

/-- A failed check in the contraction of the supplied shape. -/
inductive CoordinateError
  | exhaustedBasis (id : ℕ)
  | missingVertex (id : ℕ)
  | wrongSquare (id : ℕ) (square : ℤ)
  | wrongIntersection (id other : ℕ) (actual expected : ℤ)
  deriving DecidableEq, Repr

/-- Data in one of the successive orthogonal complements, with maps to and from the auxiliary
lattice. The boundary list is in cyclic order. Exceptional classes are in insertion order. -/
structure Coordinates (p : PresentationShape) (d : ℕ) where
  gram : Matrix (Fin d) (Fin d) ℤ
  boundary : List (ℕ × (Fin d → ℤ))
  embedding : (Fin d → ℤ) →ₗ[ℤ] p.LatticeCoordinates
  projection : p.LatticeCoordinates →ₗ[ℤ] (Fin d → ℤ)
  exceptional : List (ℕ × p.LatticeCoordinates)
  distinct_boundary_ids : (boundary.map Prod.fst).Nodup
  projected_boundary : ∀ j : Fin p.cycle.vertices.length,
    let x := projection (p.boundaryClass (p.rayOfVertex j))
    x = 0 ∨ (p.cycle.vertices[j].id, x) ∈ boundary
  boundary_from_projection : ∀ entry ∈ boundary, ∃ j : Fin p.cycle.vertices.length,
    p.cycle.vertices[j].id = entry.1 ∧ projection (p.boundaryClass (p.rayOfVertex j)) = entry.2
  project_embed : ∀ x, projection (embedding x) = x
  pairing : ∀ x y, (p.fan.gram p.labels.size).toBilin' (embedding x) (embedding y) =
    gram.toBilin' x y
  projection_pairing : ∀ y x, (p.fan.gram p.labels.size).toBilin' y (embedding x) =
    gram.toBilin' (projection y) x
  orthogonal : ∀ entry ∈ exceptional, ∀ x,
    (p.fan.gram p.labels.size).toBilin' (embedding x) entry.2 = 0
  projection_exceptional : ∀ entry ∈ exceptional, projection entry.2 = 0
  transforms_mem : ∀ S : AddSubmonoid p.LatticeCoordinates,
    (∀ u, p.boundaryClass u ∈ S) →
      (∀ entry ∈ boundary, embedding entry.2 ∈ S) ∧
      (∀ entry ∈ exceptional, entry.2 ∈ S)
  exceptional_squares : ∀ entry ∈ exceptional,
    (p.fan.gram p.labels.size).toBilin' entry.2 entry.2 = -1
  exceptional_pairs : exceptional.Pairwise fun a b =>
    (p.fan.gram p.labels.size).toBilin' a.2 b.2 = 0
  decomposition : ∀ y, embedding (projection y) = y +
    (exceptional.map fun entry =>
      (p.fan.gram p.labels.size).toBilin' y entry.2 • entry.2).sum

/-- A linear functional nonnegative on the strict boundary is nonnegative on every total transform. -/
theorem Coordinates.nonnegative_transforms {p : PresentationShape} {d : ℕ} (s : Coordinates p d)
    (L : p.LatticeCoordinates →ₗ[ℤ] ℤ) (nonnegative : ∀ u, 0 ≤ L (p.boundaryClass u)) :
    (∀ entry ∈ s.boundary, 0 ≤ L (s.embedding entry.2)) ∧
      (∀ entry ∈ s.exceptional, 0 ≤ L entry.2) :=
  s.transforms_mem ((AddSubmonoid.nonneg ℤ).comap L.toAddMonoidHom) nonnegative

/-- The contracted intersection form inherits symmetry from the auxiliary lattice. -/
theorem Coordinates.pairing_isSymm {p : PresentationShape} {d : ℕ} (s : Coordinates p d) :
    s.gram.toBilin'.IsSymm := by
  have symm := Matrix.isSymm_toBilin'_iff_isSymm.mpr (p.fan.gram_isSymm p.labels.size)
  exact ⟨fun x y => (s.pairing x y).symm.trans ((symm.eq _ _).trans (s.pairing y x))⟩

/-- Projection followed by embedding fixes classes orthogonal to the exceptions. -/
theorem Coordinates.embedding_project_of_orthogonal {p : PresentationShape} {d : ℕ}
    (s : Coordinates p d) (x : p.LatticeCoordinates)
    (h : ∀ a ∈ s.exceptional, (p.fan.gram p.labels.size).toBilin' x a.2 = 0) :
    s.embedding (s.projection x) = x := by
  rw [s.decomposition]
  have hz : (s.exceptional.map (fun a => (p.fan.gram p.labels.size).toBilin' x a.2 • a.2)).sum = 0 := by
    apply List.sum_eq_zero
    intro y hy
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hy
    rw [h a ha, zero_smul]
  rw [hz, add_zero]

/-- The coordinate embedding commutes with transport along presentation equality. -/
theorem Coordinates.embedding_castShape {p q : PresentationShape} {d : ℕ} (h : p = q)
    (C : Coordinates p d) (x : Fin d → ℤ) :
    (h ▸ C : Coordinates q d).embedding x = h ▸ C.embedding x := by
  cases h
  rfl

/-- Changing a shape index by equality leaves the coordinate Gram matrix unchanged. -/
theorem Coordinates.gram_castShape {p q : PresentationShape} {d : ℕ} (c : Coordinates p d) (h : p = q) :
    (h ▸ c : Coordinates q d).gram = c.gram := by cases h; rfl

private def initialCoordinates (p : PresentationShape) :
    Coordinates p (p.fan.rays.size - 2 + p.labels.size) := by
  let indices := p.fan.coordinateIndex p.labels.size
  let e := LinearEquiv.piCongrLeft' ℤ (fun _ : p.fan.RemainingRay ⊕ Fin p.labels.size => ℤ)
    indices
  let B := (p.fan.gram p.labels.size).toBilin'
  let form := B.comp e.symm.toLinearMap e.symm.toLinearMap
  let gram := (Matrix.cache (Matrix.reindex indices indices (p.fan.gram p.labels.size))).toMatrix
  have unit (i : Fin (p.fan.rays.size - 2 + p.labels.size)) :
      e.symm (Pi.single i 1) = Pi.single (indices.symm i) 1 := by
    apply e.injective
    rw [e.apply_symm_apply]
    change Pi.single i 1 = (LinearEquiv.piCongrLeft' ℤ (fun _ => ℤ) indices) _
    rw [Fan.reindexGenerators_single, indices.apply_symm_apply]
  have gram_eq : gram = form.toMatrix' := by
    apply Matrix.ext
    intro i j
    simp only [gram, Matrix.cache_eq, LinearMap.BilinForm.toMatrix'_apply, form,
      LinearMap.BilinForm.comp_apply, LinearEquiv.coe_coe, unit, B, Matrix.toBilin'_single]
    rfl
  exact {
    gram := gram
    boundary := (List.finRange p.cycle.vertices.length).map
      (fun j =>
        let table := Vector.ofFn (e (p.boundaryClass (p.rayOfVertex j)))
        (p.cycle.vertices[j].id, table.get))
    embedding := e.symm
    projection := e
    exceptional := []
    distinct_boundary_ids := by
      simp only [List.map_map]
      change ((List.finRange p.cycle.vertices.length).map
        (fun j => p.cycle.vertices[j].id)).Nodup
      have h : (List.finRange p.cycle.vertices.length).map
          (fun j => p.cycle.vertices[j].id) = p.cycle.vertices.map Vertex.id := by
        apply List.ext_getElem
        · simp
        · intro i hi hj
          simp
      rw [h]
      exact p.cycle.distinct_ids
    projected_boundary := fun j => Or.inr (by
      apply List.mem_map.mpr
      exact ⟨j, List.mem_finRange j, by simp⟩)
    boundary_from_projection := by
      intro entry mem
      obtain ⟨j, _, rfl⟩ := List.mem_map.mp mem
      exact ⟨j, rfl, (Vector.get_ofFn_eq _).symm⟩
    project_embed := e.apply_symm_apply
    pairing := fun x y => by
      rw [gram_eq, Matrix.toBilin'_toMatrix']
      rfl
    projection_pairing := fun y x => by
      rw [gram_eq, Matrix.toBilin'_toMatrix']
      change B y (e.symm x) = B (e.symm (e y)) (e.symm x)
      rw [e.symm_apply_apply]
    orthogonal := by simp
    projection_exceptional := by simp
    transforms_mem := fun S hn => by
      refine ⟨?_, by simp⟩
      intro entry hm
      obtain ⟨j, _, rfl⟩ := List.mem_map.mp hm
      simp only [Vector.get_ofFn_eq]
      change e.symm (e (p.boundaryClass (p.rayOfVertex j))) ∈ S
      rw [e.symm_apply_apply]
      exact hn (p.rayOfVertex j)
    exceptional_squares := by simp
    exceptional_pairs := .nil
    decomposition := fun y => by
      change e.symm (e y) = y + 0
      rw [e.symm_apply_apply, add_zero] }

private def Coordinates.node {p : PresentationShape} {d : ℕ} (s : Coordinates p d)
    (insertion : Insertion) :=
  s.boundary.find? (fun v => v.1 == insertion.insertedId)

private def Coordinates.survivors {p : PresentationShape} {d : ℕ} (s : Coordinates p d)
    (insertion : Insertion) :=
  s.boundary.filter (fun v => v.1 != insertion.insertedId)

private structure ContractionCenter {p : PresentationShape} {d : ℕ} (s : Coordinates p d)
    (insertion : Insertion) where
  node : ℕ × (Fin d → ℤ)
  found : s.node insertion = some node
  square : s.gram.toBilin' node.2 node.2 = -1
  incidence : ∀ v ∈ s.survivors insertion,
    s.gram.toBilin' v.2 node.2 = insertion.expectedIntersection v.1

private def Coordinates.checkCenter {p : PresentationShape} {d : ℕ} (s : Coordinates p d)
    (insertion : Insertion) : Except CoordinateError (ContractionCenter s insertion) := do
  match hfound : s.node insertion with
  | none => throw (.missingVertex insertion.insertedId)
  | some center =>
    let B := s.gram.toBilin'
    if hs : B center.2 center.2 = -1 then
      let bad (v : ℕ × (Fin d → ℤ)) := B v.2 center.2 != insertion.expectedIntersection v.1
      match hb : (s.survivors insertion).find? bad with
      | some v => throw (.wrongIntersection insertion.insertedId v.1
          (B v.2 center.2) (insertion.expectedIntersection v.1))
      | none => return ⟨center, hfound, hs, fun v hv => by
          simpa [bad] using List.find?_eq_none.mp hb v hv⟩
    else
      throw (.wrongSquare insertion.insertedId (B center.2 center.2))

private def Coordinates.contractAt {p : PresentationShape} {d : ℕ} {s : Coordinates p (d + 1)}
    {insertion : Insertion} (center : ContractionCenter s insertion) : Coordinates p d := by
  let id := center.node.1
  let q := center.node.2
  have hfound : s.boundary.find? (fun v => v.1 == insertion.insertedId) = some (id, q) :=
    center.found
  have hchosen : (id, q) ∈ s.boundary := List.mem_of_find?_eq_some hfound
  let B := s.gram.toBilin'
  have hq : B q q = -1 := center.square
  let e := Lattice.contractionCoordinates s.gram q hq
  let embed := e.toLinearMap.comp (LinearMap.inl ℤ (Fin d → ℤ) ℤ)
  let project := (LinearMap.fst ℤ (Fin d → ℤ) ℤ).comp e.symm.toLinearMap
  have dropQ : project q = 0 := by
    have hproj := Lattice.contractionCoordinates_project s.gram q q hq
    change e ((e.symm q).1, 0) = q + B q q • q at hproj
    rw [hq, neg_one_smul, add_neg_cancel] at hproj
    exact (Prod.mk.inj (e.injective (hproj.trans e.map_zero.symm))).1
  let survivors := s.survivors insertion
  have hnonneg (v : ℕ × (Fin (d + 1) → ℤ)) (hv : v ∈ survivors) : 0 ≤ B v.2 q := by
    rw [center.incidence v hv]
    unfold Insertion.expectedIntersection
    split_ifs <;> decide
  let basis := (LinearMap.cachedMatrix embed).toMatrix
  let gram := (Matrix.cache (basis.transpose * s.gram * basis)).toMatrix
  have hgram : gram.toBilin' = B.comp embed embed := by
    change (Matrix.cache (basis.transpose * s.gram * basis)).toMatrix.toBilin' = _
    rw [Matrix.cache_eq, show basis = embed.toMatrix' from LinearMap.cachedMatrix_eq _,
      ← Matrix.toBilin'_comp, Matrix.toLin'_toMatrix']
  exact {
    gram := gram
    boundary := survivors.map (fun (id, x) =>
      let table := Vector.ofFn (project x)
      (id, table.get))
    embedding := s.embedding.comp embed
    projection := project.comp s.projection
    exceptional := (insertion.insertedId, s.embedding q) :: s.exceptional
    distinct_boundary_ids := by
      change ((survivors.map (fun v => (v.1, (Vector.ofFn (project v.2)).get))).map
        Prod.fst).Nodup
      rw [List.map_map]
      exact s.distinct_boundary_ids.sublist (List.filter_sublist.map Prod.fst)
    projected_boundary := by
      intro j
      let old := s.projection (p.boundaryClass (p.rayOfVertex j))
      change project old = 0 ∨ _
      rcases s.projected_boundary j with hz | hm
      · exact Or.inl (by rw [show old = 0 from hz, map_zero])
      · by_cases hi : p.cycle.vertices[j].id = insertion.insertedId
        · left
          have hid : id = insertion.insertedId := by
            simpa using List.find?_some hfound
          have heq := List.inj_on_of_nodup_map s.distinct_boundary_ids hm hchosen (hi.trans hid.symm)
          have hold : old = q := congrArg Prod.snd heq
          rw [hold]
          exact dropQ
        · right
          exact List.mem_map.mpr ⟨(p.cycle.vertices[j].id, old),
            List.mem_filter.mpr ⟨hm, by simpa using hi⟩, by simp [old]⟩
    boundary_from_projection := by
      intro entry mem
      obtain ⟨v, hv, rfl⟩ := List.mem_map.mp mem
      obtain ⟨j, hj, hproj⟩ := s.boundary_from_projection v (List.mem_filter.mp hv).1
      exact ⟨j, hj, by simpa only [LinearMap.comp_apply, Vector.get_ofFn_eq] using congrArg project hproj⟩
    project_embed := fun x => by
      change project (s.projection (s.embedding (embed x))) = x
      rw [s.project_embed]
      change (e.symm (e (x, 0))).1 = x
      rw [e.symm_apply_apply]
    pairing := fun x y => by
      change (p.fan.gram p.labels.size).toBilin' (s.embedding (embed x))
        (s.embedding (embed y)) = _
      rw [s.pairing, hgram]
      rfl
    projection_pairing := fun y x => by
      change (p.fan.gram p.labels.size).toBilin' y (s.embedding (embed x)) =
        gram.toBilin' (project (s.projection y)) x
      rw [s.projection_pairing, hgram]
      have hsymm : s.gram.IsSymm := by
        apply Matrix.isSymm_toBilin'_iff_isSymm.mp
        refine ⟨fun a b => ?_⟩
        rw [← s.pairing, ← s.pairing]
        exact (Matrix.isSymm_toBilin'_iff_isSymm.mpr (p.fan.gram_isSymm _)).eq _ _
      have h := Lattice.contractionCoordinates_pairing s.gram hsymm q hq
        (e.symm (s.projection y)) (x, 0)
      change B (e (e.symm (s.projection y))) (e (x, 0)) =
        B (e ((e.symm (s.projection y)).1, 0)) (e (x, 0)) - (e.symm (s.projection y)).2 * 0 at h
      change B (s.projection y) (e (x, 0)) = B (e ((e.symm (s.projection y)).1, 0)) (e (x, 0))
      simpa only [LinearEquiv.apply_symm_apply, mul_zero, sub_zero] using h
    orthogonal := fun entry hm x => by
      rcases List.mem_cons.mp hm with rfl | hm
      · change (p.fan.gram p.labels.size).toBilin' (s.embedding (embed x)) (s.embedding q) = 0
        rw [s.pairing]
        exact Lattice.contractionCoordinates_orthogonal s.gram q hq x
      · exact s.orthogonal entry hm (embed x)
    projection_exceptional := fun entry hm => by
      rcases List.mem_cons.mp hm with rfl | hm
      · change project (s.projection (s.embedding q)) = 0
        rw [s.project_embed]
        exact dropQ
      · change project (s.projection entry.2) = 0
        rw [s.projection_exceptional entry hm, map_zero]
    transforms_mem := fun S hS => by
      obtain ⟨hs, hE⟩ := s.transforms_mem S hS
      have hQ := hs (id, q) hchosen
      refine ⟨?_, ?_⟩
      · intro entry hm
        obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hm
        have hprev := hs v (List.mem_filter.mp hv).1
        simp only [Vector.get_ofFn_eq]
        change s.embedding (e ((e.symm v.2).1, 0)) ∈ S
        rw [Lattice.contractionCoordinates_project, map_add, map_smul]
        apply S.add_mem hprev
        change (B v.2 q) • s.embedding q ∈ S
        rw [← Int.toNat_of_nonneg (hnonneg v hv), natCast_zsmul]
        exact S.nsmul_mem hQ _
      · intro entry hm
        rcases List.mem_cons.mp hm with rfl | hm
        · exact hQ
        · exact hE entry hm
    exceptional_squares := fun entry hm => by
      rcases List.mem_cons.mp hm with rfl | hm
      · exact (s.pairing q q).trans hq
      · exact s.exceptional_squares entry hm
    exceptional_pairs :=
      List.pairwise_cons.mpr ⟨fun entry hm => s.orthogonal entry hm q, s.exceptional_pairs⟩
    decomposition := fun y => by
      let G := (p.fan.gram p.labels.size).toBilin'
      let z := s.projection y
      let qOld := s.embedding q
      let sum := (s.exceptional.map fun entry => G y entry.2 • entry.2).sum
      change s.embedding (e ((e.symm z).1, 0)) = y + (G y qOld • qOld + sum)
      rw [Lattice.contractionCoordinates_project, map_add, map_smul, s.decomposition]
      have h := s.projection_pairing y q
      change G y qOld = B z q at h
      rw [← h]
      change y + sum + G y qOld • qOld = y + (G y qOld • qOld + sum)
      rw [add_assoc, add_comm sum] }

private def Coordinates.contract {p : PresentationShape} {d : ℕ} (s : Coordinates p (d + 1))
    (insertion : Insertion) : Except CoordinateError (Coordinates p d) :=
  (s.checkCenter insertion).map Coordinates.contractAt

/-- The current ordered boundary classes, expressed in the original auxiliary lattice. -/
@[expose] def Coordinates.boundaryClasses {p : PresentationShape} {d : ℕ} (s : Coordinates p d) :
    List (ℕ × p.LatticeCoordinates) :=
  s.boundary.map (Prod.map id s.embedding)

/-- The integer span of the total-transform classes contracted so far. -/
@[expose] def Coordinates.exceptionalSpan {p : PresentationShape} {d : ℕ} (s : Coordinates p d) :
    Submodule ℤ p.LatticeCoordinates :=
  Submodule.span ℤ {x | x ∈ s.exceptional.map Prod.snd}

/-- An exceptional entry represents an element of the contracted span. -/
theorem Coordinates.mem_exceptionalSpan {p : PresentationShape} {d : ℕ}
    (s : Coordinates p d) {a : ℕ × p.LatticeCoordinates} (ha : a ∈ s.exceptional) :
    a.2 ∈ s.exceptionalSpan :=
  Submodule.subset_span (List.mem_map.mpr ⟨a, ha, rfl⟩)

/-- The embedding after projection differs from the original vector by a contracted class. -/
theorem Coordinates.embed_project_sub_mem_exceptionalSpan {p : PresentationShape} {d : ℕ}
    (s : Coordinates p d) (x : p.LatticeCoordinates) :
    s.embedding (s.projection x) - x ∈ s.exceptionalSpan := by
  rw [s.decomposition, add_sub_cancel_left]
  apply list_sum_mem
  intro y hy
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hy
  exact s.exceptionalSpan.smul_mem _ (s.mem_exceptionalSpan ha)

/-- The contraction kills exactly the span of the total-transform exceptional classes. -/
theorem Coordinates.ker_projection {p : PresentationShape} {d : ℕ} (s : Coordinates p d) :
    s.projection.ker = s.exceptionalSpan := by
  apply le_antisymm
  · intro x hx
    simpa [LinearMap.mem_ker.mp hx] using s.exceptionalSpan.neg_mem
      (s.embed_project_sub_mem_exceptionalSpan x)
  · apply Submodule.span_le.mpr
    intro x hx
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
    exact LinearMap.mem_ker.mpr (s.projection_exceptional a ha)

/-- The integer span of the inserted strict boundary classes in the final fan. -/
@[expose] def _root_.ClusterFactorization.PresentationShape.insertedBoundarySpan (p : PresentationShape) :
    Submodule ℤ p.LatticeCoordinates :=
  Submodule.span ℤ {x | x ∈ (p.markedBoundaryClasses.filter (fun v => p.n ≤ v.1)).map Prod.snd}

/-- Every strict inserted boundary class belongs to the full strict boundary span. -/
theorem _root_.ClusterFactorization.PresentationShape.insertedBoundarySpan_le (p : PresentationShape) :
    p.insertedBoundarySpan ≤ p.boundarySpan := by
  apply Submodule.span_le.mpr
  intro x hx
  obtain ⟨entry, hentry, rfl⟩ := List.mem_map.mp hx
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp (List.mem_filter.mp hentry).1
  exact p.boundaryClass_mem_boundarySpan (p.rayOfVertex i)

private def Coordinates.insertedSpan {p : PresentationShape} {d : ℕ} (s : Coordinates p d) :
    Submodule ℤ p.LatticeCoordinates :=
  Submodule.span ℤ {x | x ∈
    (s.boundaryClasses.filter (fun v => p.n ≤ v.1) ++ s.exceptional).map Prod.snd}

private structure Coordinates.Corresponds {p q : PresentationShape} {d : ℕ}
    (rename : Equiv.Perm ℕ) (L : p.LatticeCoordinates →ₗ[ℤ] q.LatticeCoordinates)
    (s : Coordinates p d) (t : Coordinates q d) (extra : List (ℕ × q.LatticeCoordinates)) : Prop where
  boundary : (s.boundaryClasses.map (Prod.map rename L)).Perm t.boundaryClasses
  exceptional : s.exceptional.map (Prod.map rename L) ++ extra = t.exceptional

private theorem Coordinates.checkCenter_complete {p : PresentationShape} {d : ℕ}
    {s : Coordinates p d} {insertion : Insertion} (c : ContractionCenter s insertion) :
    s.checkCenter insertion = .ok c := by
  have hb : (s.survivors insertion).find? (fun v => s.gram.toBilin' v.2 c.node.2 !=
      insertion.expectedIntersection v.1) = none := by
    apply List.find?_eq_none.mpr
    intro v hv
    simp [c.incidence v hv]
  unfold Coordinates.checkCenter
  split
  · rename_i hf
    have h := c.found
    rw [hf] at h
    contradiction
  · rename_i node hf
    have he := Option.some.inj (hf.symm.trans c.found)
    subst node
    rw [dite_eq_left c.square]
    dsimp only
    split
    · rename_i v hv
      rw [hb] at hv
      contradiction
    · rfl

private theorem Coordinates.boundaryClasses_find {p : PresentationShape} {d : ℕ}
    (s : Coordinates p d) (ins : Insertion) :
    s.boundaryClasses.find? (fun v => v.1 == ins.insertedId) =
      (s.node ins).map (Prod.map id s.embedding) := by
  rw [Coordinates.boundaryClasses, List.find?_map]
  rfl

private theorem eq_of_key_eq {α β : Type*} {key : α → β} {entries : List α}
    (distinct : (entries.map key).Nodup) {a b : α}
    (ha : a ∈ entries) (hb : b ∈ entries) (agree : key a = key b) : a = b := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hb
  have same : i = j := distinct.eq_of_getElem_eq (by simp [hi]) (by simp [hj]) (by simpa using agree)
  subst j
  rfl

private theorem Coordinates.Corresponds.center {p q : PresentationShape} {d : ℕ}
    {rename : Equiv.Perm ℕ} {L : p.LatticeCoordinates →ₗ[ℤ] q.LatticeCoordinates}
    {s : Coordinates p d} {t : Coordinates q d}
    {extra : List (ℕ × q.LatticeCoordinates)} (rel : s.Corresponds rename L t extra)
    (isometry : ∀ x y, (q.fan.gram q.labels.size).toBilin' (L x) (L y) =
      (p.fan.gram p.labels.size).toBilin' x y)
    {ins next : Insertion} (hid : rename ins.insertedId = next.insertedId)
    (expected : ∀ i, ins.expectedIntersection i = next.expectedIntersection (rename i))
    (c : ContractionCenter s ins) :
    ∃ b : ContractionCenter t next, L (s.embedding c.node.2) = t.embedding b.node.2 := by
  have sourceMem : c.node ∈ s.boundary := List.mem_of_find?_eq_some c.found
  have sourceFound : s.boundary.find? (fun v => v.1 == ins.insertedId) = some c.node := c.found
  have sourceId : c.node.1 = ins.insertedId := beq_iff_eq.mp
    (List.find?_some (p := fun v : ℕ × (Fin d → ℤ) => v.1 == ins.insertedId) (a := c.node) sourceFound)
  have image : (next.insertedId, L (s.embedding c.node.2)) ∈ t.boundaryClasses :=
    rel.boundary.subset (List.mem_map.mpr ⟨_, List.mem_map.mpr ⟨c.node, sourceMem, rfl⟩,
      Prod.ext (show rename c.node.1 = next.insertedId by rw [sourceId, hid]) rfl⟩)
  obtain ⟨entry, entryMem, entryEq⟩ := List.mem_map.mp image
  have entryId : entry.1 = next.insertedId := congrArg Prod.fst entryEq
  have existsNode : (t.node next).isSome :=
    List.find?_isSome.mpr ⟨entry, entryMem, by simp [entryId]⟩
  obtain ⟨b, hnode⟩ := Option.isSome_iff_exists.mp existsNode
  have targetFound : t.boundary.find? (fun v => v.1 == next.insertedId) = some b := hnode
  have bId : b.1 = next.insertedId := beq_iff_eq.mp
    (List.find?_some (p := fun v : ℕ × (Fin d → ℤ) => v.1 == next.insertedId) (a := b) targetFound)
  have he : L (s.embedding c.node.2) = t.embedding b.2 := by
    rw [← eq_of_key_eq t.distinct_boundary_ids entryMem (List.mem_of_find?_eq_some hnode) (entryId.trans bId.symm)]
    exact (congrArg Prod.snd entryEq).symm
  have hbSquare : t.gram.toBilin' b.2 b.2 = -1 := by
    rw [← t.pairing, ← he, isometry, s.pairing, c.square]
  refine ⟨⟨b, hnode, hbSquare, ?_⟩, he⟩
  intro v hv
  have hv' : (v.1, t.embedding v.2) ∈ s.boundaryClasses.map (Prod.map rename L) :=
    rel.boundary.symm.subset (List.mem_map.mpr ⟨v, (List.mem_filter.mp hv).1, rfl⟩)
  obtain ⟨entry, hentry, heq⟩ := List.mem_map.mp hv'
  obtain ⟨w, hw, hwe⟩ := List.mem_map.mp hentry
  have hwv : (rename w.1, L (s.embedding w.2)) = (v.1, t.embedding v.2) :=
    (congrArg (Prod.map rename L) hwe).trans heq
  have wid : rename w.1 = v.1 := congrArg Prod.fst hwv
  have hclass : L (s.embedding w.2) = t.embedding v.2 := congrArg Prod.snd hwv
  have hsurv : w ∈ s.survivors ins := by
    refine List.mem_filter.mpr ⟨hw, bne_iff_ne.mpr ?_⟩
    intro idEq
    have bad : v.1 = next.insertedId := wid.symm.trans ((congrArg rename idEq).trans hid)
    exact (bne_iff_ne.mp (List.mem_filter.mp hv).2) bad
  rw [← t.pairing, ← he, ← hclass, isometry, s.pairing, c.incidence w hsurv, expected, wid]

private def projectBoundaryEntry (p : PresentationShape) (node : p.LatticeCoordinates)
    (v : ℕ × p.LatticeCoordinates) : ℕ × p.LatticeCoordinates :=
  (v.1, v.2 + (p.fan.gram p.labels.size).toBilin' v.2 node • node)

private theorem Coordinates.contractAt_boundaryClasses {p : PresentationShape} {d : ℕ}
    {s : Coordinates p (d + 1)} {ins : Insertion} (c : ContractionCenter s ins) :
    (Coordinates.contractAt c).boundaryClasses =
      (s.boundaryClasses.filter (fun v => v.1 != ins.insertedId)).map
        (projectBoundaryEntry p (s.embedding c.node.2)) := by
  let e := Lattice.contractionCoordinates s.gram c.node.2 c.square
  let project := (LinearMap.fst ℤ (Fin d → ℤ) ℤ).comp e.symm.toLinearMap
  change ((s.survivors ins).map (fun v => (v.1, (Vector.ofFn (project v.2)).get))).map
    (fun v => (v.1, s.embedding (e (v.2, 0)))) = _
  rw [Coordinates.boundaryClasses, List.filter_map]
  change _ = ((s.survivors ins).map (Prod.map id s.embedding)).map
    (projectBoundaryEntry p (s.embedding c.node.2))
  simp only [List.map_map]
  apply List.map_congr_left
  intro v _
  apply Prod.ext
  · rfl
  · simp only [Function.comp_apply, Vector.get_ofFn_eq]
    change s.embedding (e ((e.symm v.2).1, 0)) = s.embedding v.2 +
      (p.fan.gram p.labels.size).toBilin' (s.embedding v.2) (s.embedding c.node.2) • s.embedding c.node.2
    rw [Lattice.contractionCoordinates_project, map_add, map_smul, s.pairing]

private theorem Coordinates.mem_insertedSpan {p : PresentationShape} {d : ℕ} {s : Coordinates p d}
    {v : ℕ × p.LatticeCoordinates}
    (hv : v ∈ s.boundaryClasses.filter (fun v => p.n ≤ v.1) ++ s.exceptional) :
    v.2 ∈ s.insertedSpan :=
  Submodule.subset_span (List.mem_map.mpr ⟨v, hv, rfl⟩)

private theorem Coordinates.contractAt_insertedSpan {p : PresentationShape} {d : ℕ}
    {s : Coordinates p (d + 1)} {ins : Insertion} (c : ContractionCenter s ins)
    (inserted : p.n ≤ ins.insertedId) : (Coordinates.contractAt c).insertedSpan = s.insertedSpan := by
  let Q := s.embedding c.node.2
  let t := Coordinates.contractAt c
  let B := (p.fan.gram p.labels.size).toBilin'
  have chosen : c.node ∈ s.boundary := List.mem_of_find?_eq_some c.found
  have id : c.node.1 = ins.insertedId := by simpa using List.find?_some c.found
  have oldQ : Q ∈ s.insertedSpan := by
    apply Coordinates.mem_insertedSpan (v := (c.node.1, Q))
    apply List.mem_append_left
    exact List.mem_filter.mpr ⟨List.mem_map.mpr ⟨c.node, chosen, rfl⟩, by simpa only [id, decide_eq_true_eq] using inserted⟩
  have newQ : Q ∈ t.insertedSpan :=
    Coordinates.mem_insertedSpan (v := (ins.insertedId, Q)) (List.mem_append_right _ (List.mem_cons_self ..))
  apply le_antisymm
  · apply Submodule.span_le.mpr
    intro y hy
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hy
    rcases List.mem_append.mp hv with live | exceptional
    · obtain ⟨here, insertedHere⟩ := List.mem_filter.mp live
      change v ∈ (Coordinates.contractAt c).boundaryClasses at here
      rw [Coordinates.contractAt_boundaryClasses] at here
      obtain ⟨old, hold, rfl⟩ := List.mem_map.mp here
      have oldMem : old ∈ s.boundaryClasses.filter (fun w => p.n ≤ w.1) :=
        List.mem_filter.mpr ⟨(List.mem_filter.mp hold).1, insertedHere⟩
      exact s.insertedSpan.add_mem (Coordinates.mem_insertedSpan (List.mem_append_left _ oldMem))
        (s.insertedSpan.smul_mem (B old.2 Q) oldQ)
    · change v ∈ (ins.insertedId, Q) :: s.exceptional at exceptional
      rcases List.mem_cons.mp exceptional with rfl | old
      · exact oldQ
      · exact Coordinates.mem_insertedSpan (List.mem_append_right _ old)
  · apply Submodule.span_le.mpr
    intro y hy
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hy
    rcases List.mem_append.mp hv with live | exceptional
    · obtain ⟨hold, hnew⟩ := List.mem_filter.mp live
      by_cases removed : v.1 = ins.insertedId
      · obtain ⟨w, hw, eq⟩ := List.mem_map.mp hold
        have sameId : w.1 = c.node.1 := (congrArg Prod.fst eq).trans (removed.trans id.symm)
        have same := List.inj_on_of_nodup_map s.distinct_boundary_ids hw chosen sameId
        rw [← eq, same]
        exact newQ
      · let projected := projectBoundaryEntry p Q v
        have projLive : projected ∈ t.boundaryClasses.filter (fun w => p.n ≤ w.1) := by
          apply List.mem_filter.mpr
          refine ⟨?_, hnew⟩
          change projected ∈ (Coordinates.contractAt c).boundaryClasses
          rw [Coordinates.contractAt_boundaryClasses]
          exact List.mem_map.mpr ⟨v, List.mem_filter.mpr ⟨hold, by simpa using removed⟩, rfl⟩
        have projection : v.2 + B v.2 Q • Q ∈ t.insertedSpan :=
          Coordinates.mem_insertedSpan (v := projected) (List.mem_append_left _ projLive)
        change v.2 ∈ t.insertedSpan
        simpa only [add_sub_cancel_right] using t.insertedSpan.sub_mem projection (t.insertedSpan.smul_mem (B v.2 Q) newQ)
    · apply Coordinates.mem_insertedSpan (v := v)
      exact List.mem_append_right _ (List.mem_cons_of_mem _ exceptional)

private theorem Coordinates.Corresponds.contractAt {p q : PresentationShape} {d : ℕ}
    {rename : Equiv.Perm ℕ} {L : p.LatticeCoordinates →ₗ[ℤ] q.LatticeCoordinates}
    {s : Coordinates p (d + 1)} {t : Coordinates q (d + 1)} {extra : List (ℕ × q.LatticeCoordinates)}
    (rel : s.Corresponds rename L t extra)
    (isometry : ∀ x y, (q.fan.gram q.labels.size).toBilin' (L x) (L y) =
      (p.fan.gram p.labels.size).toBilin' x y)
    {ins next : Insertion} (hid : rename ins.insertedId = next.insertedId)
    {a : ContractionCenter s ins} {b : ContractionCenter t next}
    (hnode : L (s.embedding a.node.2) = t.embedding b.node.2) :
    (Coordinates.contractAt a).Corresponds rename L (Coordinates.contractAt b) extra := by
  refine ⟨?_, ?_⟩
  · rw [Coordinates.contractAt_boundaryClasses, Coordinates.contractAt_boundaryClasses]
    let survives (v : ℕ × q.LatticeCoordinates) := v.1 != next.insertedId
    have hfilter :
        ((s.boundaryClasses.filter (fun v => v.1 != ins.insertedId)).map (Prod.map rename L)).Perm
          (t.boundaryClasses.filter survives) := by
      have h := rel.boundary.filter survives
      rw [List.filter_map] at h
      have test (v : ℕ × p.LatticeCoordinates) :
          survives (Prod.map rename L v) = (v.1 != ins.insertedId) := by
        change (rename v.1 != next.insertedId) = _
        rw [← hid]
        apply Bool.eq_iff_iff.mpr
        rw [bne_iff_ne, bne_iff_ne, ne_eq, ne_eq, rename.injective.eq_iff]
      rw [show survives ∘ Prod.map rename L = _ from funext test] at h
      exact h
    refine List.Perm.trans (List.Perm.of_eq ?_) (hfilter.map (projectBoundaryEntry q (t.embedding b.node.2)))
    simp only [List.map_map]
    apply List.map_congr_left
    intro v _
    apply Prod.ext
    · rfl
    · change L (v.2 + (p.fan.gram p.labels.size).toBilin' v.2 (s.embedding a.node.2) • s.embedding a.node.2) =
        L v.2 + (q.fan.gram q.labels.size).toBilin' (L v.2) (t.embedding b.node.2) • t.embedding b.node.2
      rw [map_add, map_smul, ← hnode, isometry]
  · change ((rename ins.insertedId, L (s.embedding a.node.2)) :: s.exceptional.map (Prod.map rename L)) ++ extra =
      (next.insertedId, t.embedding b.node.2) :: t.exceptional
    rw [List.cons_append, hid, hnode, rel.exceptional]

private def Coordinates.tabulateMaps {p : PresentationShape} {d : ℕ} (s : Coordinates p d) :
    Coordinates p d := by
  let indices := p.fan.coordinateIndex p.labels.size
  let e := LinearEquiv.piCongrLeft' ℤ (fun _ => ℤ) indices
  let promote := LinearMap.cache (e.toLinearMap.comp s.embedding)
  let reduce := LinearMap.cache (s.projection.comp e.symm.toLinearMap)
  let embedding := e.symm.toLinearMap.comp promote
  let projection := reduce.comp e.toLinearMap
  have hembed : embedding = s.embedding := by
    apply LinearMap.ext
    intro x
    change e.symm (promote x) = s.embedding x
    simp [promote]
  have hproject : projection = s.projection := by
    apply LinearMap.ext
    intro x
    change reduce (e x) = s.projection x
    simp [reduce]
  exact { s with
    embedding := embedding
    projection := projection
    projected_boundary := by simpa only [hproject] using s.projected_boundary
    boundary_from_projection := by simpa only [hproject] using s.boundary_from_projection
    project_embed := by simpa only [hembed, hproject] using s.project_embed
    pairing := by simpa only [hembed] using s.pairing
    projection_pairing := by simpa only [hembed, hproject] using s.projection_pairing
    orthogonal := by simpa only [hembed] using s.orthogonal
    projection_exceptional := by simpa only [hproject] using s.projection_exceptional
    transforms_mem := by simpa only [hembed] using s.transforms_mem
    decomposition := by simpa only [hembed, hproject] using s.decomposition }

private def contractHistory {p : PresentationShape} :
    List Insertion → (d : ℕ) → Coordinates p d → Except CoordinateError (Σ d, Coordinates p d)
  | [], d, state => .ok ⟨d, state⟩
  | insertion :: _, 0, _ => .error (.exhaustedBasis insertion.insertedId)
  | insertion :: remaining, d + 1, state => do
      let contracted ← state.contract insertion
      contractHistory remaining d contracted.tabulateMaps

private theorem contractHistory_rank_and_ids {p : PresentationShape} (records : List Insertion)
    {d e : ℕ} {s : Coordinates p d} {t : Coordinates p e}
    (checked : contractHistory records d s = .ok ⟨e, t⟩) :
    e + records.length = d ∧
      t.exceptional.map Prod.fst = records.reverse.map Insertion.insertedId ++ s.exceptional.map Prod.fst ∧
      t.boundary.map Prod.fst = records.foldl (fun ids i => ids.erase i.insertedId) (s.boundary.map Prod.fst) := by
  induction records generalizing d with
  | nil =>
    have same := Except.ok.inj checked
    cases same
    simp
  | cons first rest ih =>
    cases d with
    | zero => cases checked
    | succ d =>
      rw [contractHistory, Coordinates.contract] at checked
      cases center : s.checkCenter first with
      | error err => rw [center] at checked; cases checked
      | ok c =>
        rw [center] at checked
        have tail : contractHistory rest d (Coordinates.contractAt c).tabulateMaps = .ok ⟨e, t⟩ := checked
        obtain ⟨rank, ids, boundary⟩ := ih tail
        refine ⟨by rw [List.length_cons, ← Nat.add_assoc, rank], ?_, ?_⟩
        · rw [ids, List.reverse_cons, List.map_append, List.map_singleton, List.append_assoc]
          rfl
        · rw [boundary, List.foldl_cons]
          congr 1
          change ((s.survivors first).map _).map Prod.fst = _
          rw [List.map_map, s.distinct_boundary_ids.erase_eq_filter, List.filter_map]
          rfl

/-- Project a boundary class whose ID occurs in the current contracted boundary list. -/
theorem Coordinates.projected_class_of_entry {p : PresentationShape} {d : ℕ} (s : Coordinates p d)
    (i : Fin p.cycle.vertices.length) {entry : ℕ × (Fin d → ℤ)} (mem : entry ∈ s.boundary)
    (id : entry.1 = p.cycle.vertices[i].id) :
    s.projection (p.boundaryClass (p.rayOfVertex i)) = entry.2 := by
  obtain ⟨j, jid, projected⟩ := s.boundary_from_projection entry mem
  have ids : (p.cycle.vertices.map Vertex.id)[i.val]'(by simp) =
      (p.cycle.vertices.map Vertex.id)[j.val]'(by simp) :=
    (List.getElem_map ..).trans (id.symm.trans (jid.symm.trans (List.getElem_map ..).symm))
  have same : i = j := Fin.ext (p.cycle.distinct_ids.getElem_inj_iff.mp ids)
  rw [same]
  exact projected

private theorem Coordinates.contractAt_class_pairing {p : PresentationShape} {d : ℕ}
    {s : Coordinates p (d + 1)} {r : Insertion} (center : ContractionCenter s r)
    (endpoints : r.tailId < r.insertedId ∧ r.headId < r.insertedId)
    (retained : ∀ i : Fin p.cycle.vertices.length, p.cycle.vertices[i].id ≤ r.insertedId →
      ∃ entry ∈ s.boundary, entry.1 = p.cycle.vertices[i].id)
    (i : Fin p.cycle.vertices.length) :
    (p.fan.gram p.labels.size).toBilin' (p.boundaryClass (p.rayOfVertex i)) (s.embedding center.node.2) =
      if p.cycle.vertices[i].id = r.insertedId then -1 else r.expectedIntersection p.cycle.vertices[i].id := by
  let id := p.cycle.vertices[i].id
  let x := p.boundaryClass (p.rayOfVertex i)
  rw [s.projection_pairing]
  have chosen : center.node ∈ s.boundary := List.mem_of_find?_eq_some center.found
  have inserted : center.node.1 = r.insertedId := by
    simpa only [beq_iff_eq] using List.find?_some center.found
  change s.gram.toBilin' (s.projection x) center.node.2 =
    if id = r.insertedId then -1 else r.expectedIntersection id
  by_cases same : id = r.insertedId
  · rw [ite_eq_left same, s.projected_class_of_entry i chosen (inserted.trans same.symm)]
    exact center.square
  · rw [ite_eq_right same]
    have useEntry (v : ℕ × (Fin (d + 1) → ℤ)) (mem : v ∈ s.boundary) (vid : v.1 = id) :
        s.gram.toBilin' (s.projection x) center.node.2 = r.expectedIntersection id := by
      rw [s.projected_class_of_entry i mem vid, ← vid]
      exact center.incidence v (List.mem_filter.mpr ⟨mem, by simp [vid, same]⟩)
    by_cases before : id ≤ r.insertedId
    · obtain ⟨v, mem, vid⟩ := retained i before
      exact useEntry v mem vid
    · rcases s.projected_boundary i with zero | entry
      · change s.projection x = 0 at zero
        have notTail : id ≠ r.tailId := fun eq => before (eq ▸ endpoints.1.le)
        have notHead : id ≠ r.headId := fun eq => before (eq ▸ endpoints.2.le)
        rw [zero, map_zero, LinearMap.zero_apply, Insertion.expectedIntersection,
          ite_eq_right notTail, ite_eq_right notHead, add_zero]
      · exact useEntry (id, s.projection x) entry rfl

private theorem contractHistory_class_pairing {p : PresentationShape} (records : List Insertion)
    (ordered : records.Pairwise (fun a b => b.insertedId < a.insertedId))
    (endpoints : ∀ r ∈ records, r.tailId < r.insertedId ∧ r.headId < r.insertedId)
    {d e : ℕ} {s : Coordinates p d} {t : Coordinates p e}
    (retained : ∀ r ∈ records, ∀ i : Fin p.cycle.vertices.length, p.cycle.vertices[i].id ≤ r.insertedId →
      ∃ entry ∈ s.boundary, entry.1 = p.cycle.vertices[i].id)
    (checked : contractHistory records d s = .ok ⟨e, t⟩) :
    ∀ v ∈ t.exceptional, v ∈ s.exceptional ∨
      ∃ r ∈ records, v.1 = r.insertedId ∧ ∀ i : Fin p.cycle.vertices.length,
        (p.fan.gram p.labels.size).toBilin' (p.boundaryClass (p.rayOfVertex i)) v.2 =
          if p.cycle.vertices[i].id = r.insertedId then -1 else r.expectedIntersection p.cycle.vertices[i].id := by
  induction records generalizing d with
  | nil =>
    have same := Except.ok.inj checked
    cases same
    exact fun v mem => .inl mem
  | cons first rest ih =>
    cases d with
    | zero => cases checked
    | succ d =>
      rw [contractHistory, Coordinates.contract] at checked
      cases center : s.checkCenter first with
      | error err => rw [center] at checked; cases checked
      | ok c =>
        rw [center] at checked
        let next := (Coordinates.contractAt c).tabulateMaps
        have tail : contractHistory rest d next = .ok ⟨e, t⟩ := checked
        obtain ⟨earlier, restOrdered⟩ := List.pairwise_cons.mp ordered
        have keeps (r : Insertion) (mem : r ∈ rest) (i : Fin p.cycle.vertices.length)
            (bound : p.cycle.vertices[i].id ≤ r.insertedId) : ∃ v ∈ next.boundary, v.1 = p.cycle.vertices[i].id := by
          have earlierId := earlier r mem
          obtain ⟨v, vm, vi⟩ := retained r (List.mem_cons_of_mem _ mem) i bound
          have different : v.1 ≠ first.insertedId := by omega
          change ∃ w ∈ (Coordinates.contractAt c).boundary, w.1 = p.cycle.vertices[i].id
          change ∃ w : ℕ × (Fin d → ℤ), w ∈ (s.survivors first).map _ ∧
            w.1 = p.cycle.vertices[i].id
          exact ⟨_, List.mem_map.mpr ⟨v, List.mem_filter.mpr ⟨vm, by simp [different]⟩, rfl⟩, vi⟩
        intro v mem
        rcases ih restOrdered (fun r hr => endpoints r (List.mem_cons_of_mem _ hr)) keeps tail v mem with old | new
        · change v ∈ (first.insertedId, s.embedding c.node.2) :: s.exceptional at old
          rcases List.mem_cons.mp old with rfl | old
          · exact .inr ⟨first, List.mem_cons_self, rfl,
              Coordinates.contractAt_class_pairing c (endpoints first List.mem_cons_self)
                (retained first List.mem_cons_self)⟩
          · exact .inl old
        · obtain ⟨r, hr, id, formula⟩ := new
          exact .inr ⟨r, List.mem_cons_of_mem _ hr, id, formula⟩

private theorem Coordinates.tabulateMaps_boundaryClasses {p : PresentationShape} {d : ℕ} (s : Coordinates p d) :
    s.tabulateMaps.boundaryClasses = s.boundaryClasses := by
  let e := LinearEquiv.piCongrLeft' ℤ (fun _ => ℤ) (p.fan.coordinateIndex p.labels.size)
  let f := LinearMap.cache (e.toLinearMap.comp s.embedding)
  change s.boundary.map (Prod.map id (e.symm.toLinearMap.comp f)) = _
  apply List.map_congr_left
  intro v _
  apply Prod.ext
  · rfl
  · change e.symm (f v.2) = s.embedding v.2
    simp [f]

private theorem contractHistory_insertedSpan {p : PresentationShape} (records : List Insertion)
    (inserted : ∀ r ∈ records, p.n ≤ r.insertedId) {d e : ℕ} {s : Coordinates p d} {t : Coordinates p e}
    (checked : contractHistory records d s = .ok ⟨e, t⟩) :
    t.insertedSpan = s.insertedSpan := by
  induction records generalizing d with
  | nil =>
    have h := Except.ok.inj checked
    cases h
    rfl
  | cons first rest ih =>
    cases d with
    | zero => cases checked
    | succ d =>
      rw [contractHistory, Coordinates.contract] at checked
      cases center : s.checkCenter first with
      | error err =>
        rw [center] at checked
        cases checked
      | ok c =>
        rw [center] at checked
        have tail : contractHistory rest d (Coordinates.contractAt c).tabulateMaps = .ok ⟨e, t⟩ := checked
        rw [ih (fun r hr => inserted r (List.mem_cons_of_mem _ hr)) tail,
          Coordinates.insertedSpan, Coordinates.tabulateMaps_boundaryClasses]
        exact Coordinates.contractAt_insertedSpan c (inserted first (List.mem_cons_self ..))

private theorem Coordinates.Corresponds.tabulateMaps {p q : PresentationShape} {d : ℕ}
    {rename : Equiv.Perm ℕ} {L : p.LatticeCoordinates →ₗ[ℤ] q.LatticeCoordinates}
    {s : Coordinates p d} {t : Coordinates q d} {extra : List (ℕ × q.LatticeCoordinates)}
    (rel : s.Corresponds rename L t extra) : s.tabulateMaps.Corresponds rename L t.tabulateMaps extra := by
  refine ⟨?_, rel.exceptional⟩
  rw [Coordinates.tabulateMaps_boundaryClasses, Coordinates.tabulateMaps_boundaryClasses]
  exact rel.boundary

private theorem Coordinates.Corresponds.contract {p q : PresentationShape} {d : ℕ}
    {rename : Equiv.Perm ℕ} {L : p.LatticeCoordinates →ₗ[ℤ] q.LatticeCoordinates}
    {s : Coordinates p (d + 1)} {t : Coordinates q (d + 1)} {extra : List (ℕ × q.LatticeCoordinates)}
    (rel : s.Corresponds rename L t extra)
    (isometry : ∀ x y, (q.fan.gram q.labels.size).toBilin' (L x) (L y) =
      (p.fan.gram p.labels.size).toBilin' x y)
    {ins next : Insertion} (hid : rename ins.insertedId = next.insertedId)
    (expected : ∀ i, ins.expectedIntersection i = next.expectedIntersection (rename i))
    {s' : Coordinates p d} (hs : s.contract ins = .ok s') :
    ∃ t', t.contract next = .ok t' ∧ s'.Corresponds rename L t' extra := by
  cases hcenter : s.checkCenter ins with
  | error err =>
    rw [Coordinates.contract, hcenter] at hs
    change Except.error err = .ok s' at hs
    cases hs
  | ok a =>
    rw [Coordinates.contract, hcenter] at hs
    have ha : Coordinates.contractAt a = s' := Except.ok.inj hs
    subst s'
    obtain ⟨b, he⟩ := rel.center isometry hid expected a
    exact ⟨Coordinates.contractAt b, by rw [Coordinates.contract, t.checkCenter_complete b]; rfl,
      rel.contractAt isometry hid he⟩

private theorem contractHistory_transport {p q : PresentationShape}
    (L : p.LatticeCoordinates →ₗ[ℤ] q.LatticeCoordinates)
    (isometry : ∀ x y, (q.fan.gram q.labels.size).toBilin' (L x) (L y) =
      (p.fan.gram p.labels.size).toBilin' x y)
    (rename : Equiv.Perm ℕ) {sourceHistory targetHistory : List Insertion}
    (history : List.Forall₂ (fun a b => rename a.insertedId = b.insertedId ∧
      ∀ i, a.expectedIntersection i = b.expectedIntersection (rename i)) sourceHistory targetHistory)
    {d : ℕ} {s : Coordinates p d} {t : Coordinates q d} {extra : List (ℕ × q.LatticeCoordinates)}
    (rel : s.Corresponds rename L t extra) {e : ℕ} {s' : Coordinates p e}
    (hs : contractHistory sourceHistory d s = .ok ⟨e, s'⟩) :
    ∃ t' : Coordinates q e, contractHistory targetHistory d t = .ok ⟨e, t'⟩ ∧
      s'.Corresponds rename L t' extra := by
  induction history generalizing d with
  | nil =>
    change Except.ok (⟨d, s⟩ : Σ n, Coordinates p n) = .ok ⟨e, s'⟩ at hs
    cases hs
    exact ⟨t, rfl, rel⟩
  | @cons ins next rest _ related _ ih =>
    cases d with
    | zero => cases hs
    | succ d =>
      cases he : s.contract ins with
      | error err =>
        rw [contractHistory, he] at hs
        change (Except.error err : Except CoordinateError (Σ n, Coordinates p n)) = .ok ⟨e, s'⟩ at hs
        cases hs
      | ok mid =>
        rw [contractHistory, he] at hs
        have htail : contractHistory rest d mid.tabulateMaps = .ok ⟨e, s'⟩ := hs
        obtain ⟨other, ht, hr⟩ := rel.contract isometry related.1 related.2 he
        obtain ⟨t', ht', hr'⟩ := ih hr.tabulateMaps htail
        exact ⟨t', by rw [contractHistory, ht]; exact ht', hr'⟩

private theorem initialCoordinates_boundaryClasses (p : PresentationShape) :
    (initialCoordinates p).boundaryClasses = p.markedBoundaryClasses := by
  let e := LinearEquiv.piCongrLeft' ℤ (fun _ => ℤ) (p.fan.coordinateIndex p.labels.size)
  change ((List.finRange p.cycle.vertices.length).map (fun i =>
    (p.cycle.vertices[i].id, (Vector.ofFn (e (p.boundaryClass (p.rayOfVertex i)))).get))).map
      (Prod.map id e.symm) = _
  rw [List.map_map, PresentationShape.markedBoundaryClasses]
  apply List.map_congr_left
  intro i _
  apply Prod.ext
  · rfl
  · change e.symm (Vector.ofFn (e (p.boundaryClass (p.rayOfVertex i)))).get = _
    rw [Vector.get_ofFn_eq, e.symm_apply_apply]

private theorem finRange_cast {a b : ℕ} (h : a = b) :
    (List.finRange a).map (finCongr h) = List.finRange b := by
  cases h
  exact List.map_id _

private theorem Coordinates.boundaryClasses_cast {p : PresentationShape} {a b : ℕ} (h : a = b)
    (c : Coordinates p a) : (h ▸ c : Coordinates p b).boundaryClasses = c.boundaryClasses := by cases h; rfl

private theorem Coordinates.exceptional_cast {p : PresentationShape} {a b : ℕ} (h : a = b)
    (c : Coordinates p a) : (h ▸ c : Coordinates p b).exceptional = c.exceptional := by cases h; rfl

private theorem contractHistory_cast {p : PresentationShape} {a b : ℕ} (h : a = b)
    (c : Coordinates p a) (history : List Insertion) :
    contractHistory history b (h ▸ c) = contractHistory history a c := by cases h; rfl

/-- Contract a shape's supplied boundary history. This computes the standard integer basis
and both coordinate maps, and checks every removed class and its boundary incidences. -/
def coordinates (p : PresentationShape) : Except CoordinateError (Σ d, Coordinates p d) :=
  contractHistory p.history.reverseInsertions _ (initialCoordinates p)

/-- A contraction certified in auxiliary coordinates. The contracted entries
appear in the order of contraction, and the surviving entries keep their cyclic order. -/
inductive ContractionTrace (p : PresentationShape) :
    List Insertion → List (ℕ × p.LatticeCoordinates) →
      List (ℕ × p.LatticeCoordinates) → List (ℕ × p.LatticeCoordinates) → Prop
  | nil (live) : ContractionTrace p [] live live []
  | cons {ins rest live final contracted} (q : p.LatticeCoordinates)
      (mem : (ins.insertedId, q) ∈ live)
      (square : (p.fan.gram p.labels.size).toBilin' q q = -1)
      (incidence : ∀ v ∈ live, v.1 ≠ ins.insertedId →
        (p.fan.gram p.labels.size).toBilin' v.2 q = ins.expectedIntersection v.1)
      (tail : ContractionTrace p rest
        ((live.filter (fun v => v.1 != ins.insertedId)).map (fun v =>
          (v.1, v.2 + (p.fan.gram p.labels.size).toBilin' v.2 q • q)))
        final contracted) :
      ContractionTrace p (ins :: rest) live final ((ins.insertedId, q) :: contracted)

private theorem Coordinates.center_of_auxiliary {p : PresentationShape} {d : ℕ}
    (s : Coordinates p d) {ins : Insertion} {q : p.LatticeCoordinates}
    (mem : (ins.insertedId, q) ∈ s.boundaryClasses)
    (square : (p.fan.gram p.labels.size).toBilin' q q = -1)
    (incidence : ∀ v ∈ s.boundaryClasses, v.1 ≠ ins.insertedId →
      (p.fan.gram p.labels.size).toBilin' v.2 q = ins.expectedIntersection v.1) :
    ∃ c : ContractionCenter s ins, s.embedding c.node.2 = q := by
  obtain ⟨v, hv, hclass⟩ := List.mem_map.mp mem
  have hid : v.1 = ins.insertedId := congrArg Prod.fst hclass
  have hq : s.embedding v.2 = q := congrArg Prod.snd hclass
  have found : s.node ins = some v := by
    cases hfind : s.node ins with
    | none =>
      have absent := List.find?_eq_none.mp hfind v hv
      simp only [hid, beq_self_eq_true] at absent
      contradiction
    | some w =>
      have hw := List.mem_of_find?_eq_some hfind
      have wid : w.1 = ins.insertedId := by simpa only [beq_iff_eq] using List.find?_some hfind
      exact congrArg some (eq_of_key_eq s.distinct_boundary_ids hw hv (wid.trans hid.symm))
  refine ⟨⟨v, found, ?_, ?_⟩, hq⟩
  · rw [← s.pairing, hq]
    exact square
  · intro w hw
    rw [← s.pairing, hq]
    exact incidence (w.1, s.embedding w.2)
      (List.mem_map.mpr ⟨w, (List.mem_filter.mp hw).1, rfl⟩)
      (bne_iff_ne.mp (List.mem_filter.mp hw).2)

private theorem ContractionTrace.run {p : PresentationShape} {records live final contracted}
    (trace : ContractionTrace p records live final contracted) {d : ℕ} (s : Coordinates p d)
    (start : s.boundaryClasses = live) :
    ∃ (e : ℕ) (t : Coordinates p e), contractHistory records d s = .ok ⟨e, t⟩ ∧
      t.boundaryClasses = final ∧ t.exceptional = contracted.reverse ++ s.exceptional := by
  induction trace generalizing d with
  | nil => exact ⟨d, s, rfl, start, by rw [List.reverse_nil, List.nil_append]⟩
  | @cons ins rest live final contracted q mem square incidence tail ih =>
    subst live
    obtain ⟨center, hq⟩ := s.center_of_auxiliary mem square incidence
    cases d with
    | zero =>
      have empty : center.node.2 = 0 := funext (fun i => i.elim0)
      have bad := center.square
      rw [empty, map_zero] at bad
      norm_num at bad
    | succ d =>
      let next := (Coordinates.contractAt center).tabulateMaps
      have boundary : next.boundaryClasses =
          ((s.boundaryClasses.filter (fun v => v.1 != ins.insertedId)).map (fun v =>
            (v.1, v.2 + (p.fan.gram p.labels.size).toBilin' v.2 q • q))) := by
        rw [Coordinates.tabulateMaps_boundaryClasses, Coordinates.contractAt_boundaryClasses, hq]
        rfl
      obtain ⟨e, t, ht, hf, he⟩ := ih next boundary
      refine ⟨e, t, ?_, hf, ?_⟩
      · rw [contractHistory, Coordinates.contract, s.checkCenter_complete center]
        exact ht
      · have hex : next.exceptional = (ins.insertedId, q) :: s.exceptional := by
          change (ins.insertedId, s.embedding center.node.2) :: s.exceptional = _
          rw [hq]
        rw [he, hex, List.reverse_cons, List.append_assoc, List.singleton_append]

/-- An auxiliary contraction trace certifies success of the ordinary coordinate validator
and identifies both of its lists in the auxiliary lattice. -/
theorem coordinates_of_trace {p : PresentationShape} {final contracted}
    (trace : ContractionTrace p p.history.reverseInsertions p.markedBoundaryClasses final contracted) :
    ∃ (d : ℕ) (s : Coordinates p d), coordinates p = .ok ⟨d, s⟩ ∧
      s.boundaryClasses = final ∧ s.exceptional = contracted.reverse := by
  obtain ⟨d, s, checked, boundary, exceptional⟩ :=
    trace.run (initialCoordinates p) (initialCoordinates_boundaryClasses p)
  exact ⟨d, s, checked, boundary, exceptional.trans (List.append_nil _)⟩

private theorem contractHistory_trace {p : PresentationShape} (records : List Insertion)
    {d e : ℕ} {s : Coordinates p d} {t : Coordinates p e}
    (checked : contractHistory records d s = .ok ⟨e, t⟩) :
    ∃ removed, ContractionTrace p records s.boundaryClasses t.boundaryClasses removed ∧
      t.exceptional = removed.reverse ++ s.exceptional := by
  induction records generalizing d with
  | nil =>
    cases Except.ok.inj checked
    exact ⟨[], .nil _, (List.nil_append _).symm⟩
  | cons first rest ih =>
    cases d with
    | zero => cases checked
    | succ d =>
      rw [contractHistory, Coordinates.contract] at checked
      cases found : s.checkCenter first with
      | error err => rw [found] at checked; cases checked
      | ok center =>
        rw [found] at checked
        let next := (Coordinates.contractAt center).tabulateMaps
        let q := s.embedding center.node.2
        obtain ⟨removed, trace, exceptions⟩ := ih (s := next) checked
        have vertex := List.mem_of_find?_eq_some center.found
        have test : (center.node.1 == first.insertedId) = true :=
          List.find?_some (p := fun v : ℕ × (Fin (d + 1) → ℤ) => v.1 == first.insertedId) center.found
        have id : center.node.1 = first.insertedId := beq_iff_eq.mp test
        have mem : (first.insertedId, q) ∈ s.boundaryClasses :=
          List.mem_map.mpr ⟨center.node, vertex, Prod.ext id rfl⟩
        have square : (p.fan.gram p.labels.size).toBilin' q q = -1 :=
          (s.pairing _ _).trans center.square
        have incidence (v) (mem : v ∈ s.boundaryClasses) (different : v.1 ≠ first.insertedId) :
            (p.fan.gram p.labels.size).toBilin' v.2 q = first.expectedIntersection v.1 := by
          obtain ⟨w, hw, rfl⟩ := List.mem_map.mp mem
          exact (s.pairing _ _).trans (center.incidence w (List.mem_filter.mpr ⟨hw, bne_iff_ne.mpr different⟩))
        have nextBoundary :
            next.boundaryClasses = (s.boundaryClasses.filter (fun v => v.1 != first.insertedId)).map
              (fun v => (v.1, v.2 + (p.fan.gram p.labels.size).toBilin' v.2 q • q)) := by
          rw [Coordinates.tabulateMaps_boundaryClasses, Coordinates.contractAt_boundaryClasses]
          rfl
        rw [nextBoundary] at trace
        refine ⟨(first.insertedId, q) :: removed, .cons q mem square incidence trace, ?_⟩
        have nextExceptional : next.exceptional = (first.insertedId, q) :: s.exceptional := rfl
        rw [exceptions, nextExceptional, List.reverse_cons, List.append_assoc, List.singleton_append]

/-- Successful coordinate computation certifies the contraction sequence in the auxiliary lattice. -/
theorem coordinates_trace {p : PresentationShape} {d : ℕ} {s : Coordinates p d}
    (checked : coordinates p = .ok ⟨d, s⟩) :
    ∃ removed, ContractionTrace p p.history.reverseInsertions p.markedBoundaryClasses s.boundaryClasses removed ∧
      s.exceptional = removed.reverse := by
  obtain ⟨removed, trace, exceptions⟩ := contractHistory_trace p.history.reverseInsertions checked
  rw [initialCoordinates_boundaryClasses] at trace
  exact ⟨removed, trace, exceptions.trans (List.append_nil _)⟩

/-- The embedding after projection is the composite of the elementary integer projections,
read in contraction order. -/
theorem Coordinates.embedding_projection_eq_foldl {p : PresentationShape} {d : ℕ}
    (s : Coordinates p d) (x : p.LatticeCoordinates) :
    s.embedding (s.projection x) =
      s.exceptional.reverse.foldl (fun y a => y + (p.fan.gram p.labels.size).toBilin' y a.2 • a.2) x := by
  have symm := Matrix.isSymm_toBilin'_iff_isSymm.mpr (p.fan.gram_isSymm p.labels.size)
  have reversed : s.exceptional.reverse.Pairwise
      (fun a b => (p.fan.gram p.labels.size).toBilin' a.2 b.2 = 0) := by
    apply List.pairwise_reverse.mpr
    exact s.exceptional_pairs.imp (fun {a b} orth => (symm.eq b.2 a.2).trans orth)
  have folded := Lattice.foldl_add_pairing_smul (p.fan.gram p.labels.size).toBilin'
    (s.exceptional.reverse.map Prod.snd) (List.pairwise_map.mpr reversed) x
  simp only [List.foldl_map, List.map_map] at folded
  rw [folded, List.map_reverse, List.sum_reverse]
  exact s.decomposition x

/-- Successful contraction lowers the auxiliary rank by the number of insertion records. -/
theorem coordinates_rank {p : PresentationShape} {d : ℕ} {s : Coordinates p d}
    (checked : coordinates p = .ok ⟨d, s⟩) :
    d + p.history.reverseInsertions.length = p.fan.rays.size - 2 + p.labels.size :=
  (contractHistory_rank_and_ids p.history.reverseInsertions checked).1

/-- The exceptional list uses the inserted vertex IDs in chronological order. -/
theorem coordinates_exceptionalIds {p : PresentationShape} {d : ℕ} {s : Coordinates p d}
    (checked : coordinates p = .ok ⟨d, s⟩) :
    s.exceptional.map Prod.fst = p.history.reverseInsertions.reverse.map Insertion.insertedId := by
  simpa only [show (initialCoordinates p).exceptional = [] from rfl, List.map_nil, List.append_nil] using
    (contractHistory_rank_and_ids p.history.reverseInsertions checked).2.1

/-- Successful contraction leaves exactly the minimal IDs in their original order. -/
theorem coordinates_boundaryIds {p : PresentationShape} {d : ℕ} {s : Coordinates p d}
    (checked : coordinates p = .ok ⟨d, s⟩) : s.boundary.map Prod.fst = List.range p.n := by
  have h := (contractHistory_rank_and_ids p.history.reverseInsertions checked).2.2
  have ids : (initialCoordinates p).boundary.map Prod.fst = p.cycle.vertices.map Vertex.id := by
    change ((List.finRange p.cycle.vertices.length).map _).map Prod.fst = _
    rw [List.map_map]
    conv_rhs => rw [← List.map_get_finRange p.cycle.vertices]
    simp only [List.map_map]
    rfl
  rw [h, ids]
  exact p.history.erase_reverseInsertions

/-- The intersection of a strict boundary class with a total-transform exceptional class is
given by the inserted ID and the two endpoints recorded at that subdivision. -/
theorem coordinates_exceptionalIncidence {p : PresentationShape} {d : ℕ} {s : Coordinates p d}
    (checked : coordinates p = .ok ⟨d, s⟩)
    (v : ℕ × p.LatticeCoordinates) (mem : v ∈ s.exceptional) :
    ∃ r ∈ p.history.reverseInsertions, v.1 = r.insertedId ∧ ∀ i : Fin p.cycle.vertices.length,
      (p.fan.gram p.labels.size).toBilin' (p.boundaryClass (p.rayOfVertex i)) v.2 =
        if p.cycle.vertices[i].id = r.insertedId then -1 else r.expectedIntersection p.cycle.vertices[i].id := by
  have alive (i : Fin p.cycle.vertices.length) :
      ∃ w ∈ (initialCoordinates p).boundary, w.1 = p.cycle.vertices[i].id := by
    change ∃ w : ℕ × (Fin (p.fan.rays.size - 2 + p.labels.size) → ℤ),
      w ∈ (List.finRange p.cycle.vertices.length).map _ ∧ w.1 = p.cycle.vertices[i].id
    exact ⟨_, List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩, rfl⟩
  have found := contractHistory_class_pairing p.history.reverseInsertions p.history.reverseInsertions_decreasing
    (fun _ hr => p.history.reverseInsertions_endpoints_lt hr) (fun _ _ i _ => alive i) checked v mem
  exact found.resolve_left (by simp [initialCoordinates])

/-- After all insertions have been contracted, their total transforms span the same
integer submodule as the original strict inserted boundary classes. -/
theorem coordinates_exceptionalSpan {p : PresentationShape} {d : ℕ} {s : Coordinates p d}
    (checked : coordinates p = .ok ⟨d, s⟩) (minimal : ∀ v ∈ s.boundary, v.1 < p.n) :
    s.exceptionalSpan = p.insertedBoundarySpan := by
  have spanEq := contractHistory_insertedSpan p.history.reverseInsertions
    (fun r hr => p.history.reverseInsertions_id_ge hr) checked
  have empty : s.boundaryClasses.filter (fun v => p.n ≤ v.1) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro v hv
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hv
    simpa only [decide_eq_true_eq, Prod.map_fst, id_eq, not_le] using minimal w hw
  unfold Coordinates.insertedSpan at spanEq
  rw [empty, List.nil_append, initialCoordinates_boundaryClasses,
    show (initialCoordinates p).exceptional = [] from rfl, List.append_nil] at spanEq
  exact spanEq

private theorem Coordinates.orderedBoundary_eq {p q : PresentationShape} {d : ℕ}
    {L : p.LatticeCoordinates →ₗ[ℤ] q.LatticeCoordinates} {s : Coordinates p d} {t : Coordinates q d}
    (source : s.boundary.map Prod.fst = List.range p.n) (target : t.boundary.map Prod.fst = List.range q.n)
    (rel : (s.boundaryClasses.map (Prod.map id L)).Perm t.boundaryClasses) :
    s.boundaryClasses.map (Prod.map id L) = t.boundaryClasses := by
  have sourceIds : (s.boundaryClasses.map (Prod.map id L)).map Prod.fst = List.range p.n := by
    simpa only [Coordinates.boundaryClasses, List.map_map, Function.comp_def, Prod.map_fst, id_eq] using source
  have targetIds : t.boundaryClasses.map Prod.fst = List.range q.n := by
    simpa only [Coordinates.boundaryClasses, List.map_map, Function.comp_def, Prod.map_fst, id_eq] using target
  refine List.Perm.eq_of_pairwise (le := fun a b => a.1 ≤ b.1) ?_ ?_ ?_ rel
  · intro a b ha hb ab ba
    exact eq_of_key_eq (entries := t.boundaryClasses) (key := Prod.fst)
      (targetIds.symm ▸ List.nodup_range) (rel.subset ha) hb (Nat.le_antisymm ab ba)
  · exact List.pairwise_map.mp (sourceIds.symm ▸ List.pairwise_le_range)
  · exact List.pairwise_map.mp (targetIds.symm ▸ List.pairwise_le_range)

/-- Contract two marked boundaries related by an auxiliary isometry and a renaming of the
vertex IDs. The contracted classes still match after forgetting their list order. -/
theorem coordinates_transport_reindexed {p q : PresentationShape}
    (J : p.LatticeCoordinates →ₗ[ℤ] q.LatticeCoordinates)
    (isometry : ∀ x y, (q.fan.gram q.labels.size).toBilin' (J x) (J y) =
      (p.fan.gram p.labels.size).toBilin' x y)
    (rank : q.fan.rays.size - 2 + q.labels.size = p.fan.rays.size - 2 + p.labels.size)
    (rename : Equiv.Perm ℕ)
    (history : List.Forall₂ (fun a b => rename a.insertedId = b.insertedId ∧
      ∀ i, a.expectedIntersection i = b.expectedIntersection (rename i))
      p.history.reverseInsertions q.history.reverseInsertions)
    (marked : (p.markedBoundaryClasses.map (Prod.map rename J)).Perm q.markedBoundaryClasses)
    {d : ℕ} {s : Coordinates p d} (hs : coordinates p = .ok ⟨d, s⟩) :
    ∃ t : Coordinates q d, coordinates q = .ok ⟨d, t⟩ ∧
      (s.boundaryClasses.map (Prod.map rename J)).Perm t.boundaryClasses ∧
      s.exceptional.map (Prod.map rename J) = t.exceptional := by
  let start : Coordinates q (p.fan.rays.size - 2 + p.labels.size) := rank ▸ initialCoordinates q
  have rel : (initialCoordinates p).Corresponds rename J start [] := by
    refine ⟨?_, ?_⟩
    · change ((initialCoordinates p).boundaryClasses.map (Prod.map rename J)).Perm
        ((rank ▸ initialCoordinates q : Coordinates q _).boundaryClasses)
      rw [Coordinates.boundaryClasses_cast, initialCoordinates_boundaryClasses, initialCoordinates_boundaryClasses]
      exact marked
    · change [] = (rank ▸ initialCoordinates q : Coordinates q _).exceptional
      rw [Coordinates.exceptional_cast]
      rfl
  obtain ⟨t, ht, result⟩ := contractHistory_transport J isometry rename history rel hs
  refine ⟨t, ?_, result.boundary, ?_⟩
  · rw [coordinates, ← contractHistory_cast rank]
    exact ht
  · simpa only [List.append_nil] using result.exceptional

/-- An auxiliary isometry matching the marked boundary and its contraction history
transports any successful standard contraction, in the independently computed bases. -/
theorem coordinates_transport {p q : PresentationShape}
    (L : q.LatticeCoordinates ≃ₗ[ℤ] p.LatticeCoordinates)
    (isometry : ∀ x y, (p.fan.gram p.labels.size).toBilin' (L x) (L y) =
      (q.fan.gram q.labels.size).toBilin' x y)
    (hd : q.fan.rays.size - 2 + q.labels.size = p.fan.rays.size - 2 + p.labels.size)
    (history : q.history.reverseInsertions = p.history.reverseInsertions)
    (vertices : q.cycle.vertices = p.cycle.vertices)
    (marked : ∀ i : Fin p.cycle.vertices.length,
      L (q.boundaryClass (q.rayOfVertex (finCongr (congrArg List.length vertices).symm i))) =
      p.boundaryClass (p.rayOfVertex i))
    {d : ℕ} {s : Coordinates p d} (hs : coordinates p = .ok ⟨d, s⟩) :
    ∃ t : Coordinates q d, coordinates q = .ok ⟨d, t⟩ ∧
      t.boundaryClasses.map (Prod.map id L) = s.boundaryClasses ∧
      t.exceptional.map (Prod.map id L) = s.exceptional := by
  let J := L.symm.toLinearMap
  have hJ x y : (q.fan.gram q.labels.size).toBilin' (J x) (J y) =
      (p.fan.gram p.labels.size).toBilin' x y := by
    change (q.fan.gram q.labels.size).toBilin' (L.symm x) (L.symm y) = _
    rw [← isometry, L.apply_symm_apply, L.apply_symm_apply]
  have boundaries : p.markedBoundaryClasses.map (Prod.map id J) = q.markedBoundaryClasses := by
    rw [PresentationShape.markedBoundaryClasses, PresentationShape.markedBoundaryClasses,
      ← finRange_cast (congrArg List.length vertices).symm, List.map_map, List.map_map]
    apply List.map_congr_left
    intro i _
    have hi : q.cycle.vertices[finCongr (congrArg List.length vertices).symm i] = p.cycle.vertices[i] :=
      getElem_congr vertices rfl (finCongr (congrArg List.length vertices).symm i).isLt
    refine Prod.ext (congrArg Vertex.id hi.symm) ?_
    change L.symm (p.boundaryClass (p.rayOfVertex i)) =
      q.boundaryClass (q.rayOfVertex (finCongr (congrArg List.length vertices).symm i))
    rw [← marked i, L.symm_apply_apply]
  have sameRecords : List.Forall₂ (fun a b : Insertion => a.insertedId = b.insertedId ∧
      ∀ i, a.expectedIntersection i = b.expectedIntersection i)
      p.history.reverseInsertions q.history.reverseInsertions := by
    rw [history]
    exact List.forall₂_same.mpr fun _ _ => ⟨rfl, fun _ => rfl⟩
  obtain ⟨t, hq, boundary, exceptional⟩ :=
    coordinates_transport_reindexed J hJ hd (.refl ℕ) sameRecords (List.Perm.of_eq boundaries) hs
  have ordered := Coordinates.orderedBoundary_eq (coordinates_boundaryIds hs) (coordinates_boundaryIds hq) boundary
  have cancel (xs : List (ℕ × p.LatticeCoordinates)) :
      (xs.map (Prod.map id J)).map (Prod.map id L) = xs := by
    calc
      _ = xs.map id := by
        rw [List.map_map]
        apply List.map_congr_left
        rintro ⟨id, x⟩ _
        exact Prod.ext rfl (L.apply_symm_apply x)
      _ = xs := List.map_id _
  refine ⟨t, hq, ?_, ?_⟩
  · rw [← ordered, cancel]
  · rw [← show s.exceptional.map (Prod.map id J) = t.exceptional from exceptional, cancel]

/-- A newly inserted boundary component is contracted first. The remaining
standard contractions commute with the isometric embedding into the refined lattice. -/
theorem coordinates_insert {p q : PresentationShape}
    (J : p.LatticeCoordinates →ₗ[ℤ] q.LatticeCoordinates)
    (isometry : ∀ x y, (q.fan.gram q.labels.size).toBilin' (J x) (J y) =
      (p.fan.gram p.labels.size).toBilin' x y)
    (rank : q.fan.rays.size - 2 + q.labels.size = (p.fan.rays.size - 2 + p.labels.size) + 1)
    (ins : Insertion) (history : q.history.reverseInsertions = ins :: p.history.reverseInsertions)
    (node : q.LatticeCoordinates) (square : (q.fan.gram q.labels.size).toBilin' node node = -1)
    (orthogonal : ∀ x, (q.fan.gram q.labels.size).toBilin' (J x) node = 0)
    (found : q.markedBoundaryClasses.find? (fun v => v.1 == ins.insertedId) = some (ins.insertedId, node))
    (surviving : q.markedBoundaryClasses.filter (fun v => v.1 != ins.insertedId) =
      p.markedBoundaryClasses.map (fun v => (v.1, J v.2 - ins.expectedIntersection v.1 • node)))
    {d : ℕ} {s : Coordinates p d} (hs : coordinates p = .ok ⟨d, s⟩) :
    ∃ t : Coordinates q d, coordinates q = .ok ⟨d, t⟩ ∧
      s.boundaryClasses.map (Prod.map id J) = t.boundaryClasses ∧
      s.exceptional.map (Prod.map id J) ++ [(ins.insertedId, node)] = t.exceptional := by
  let n := p.fan.rays.size - 2 + p.labels.size
  let start : Coordinates q (n + 1) := rank ▸ initialCoordinates q
  have hstart : start.boundaryClasses = q.markedBoundaryClasses :=
    (Coordinates.boundaryClasses_cast rank _).trans (initialCoordinates_boundaryClasses q)
  have hstartEx : start.exceptional = [] := Coordinates.exceptional_cast rank _
  have hfind : (start.node ins).map (Prod.map id start.embedding) = some (ins.insertedId, node) := by
    rw [← start.boundaryClasses_find, hstart]
    exact found
  obtain ⟨b, hb, hbclass⟩ : ∃ b, start.node ins = some b ∧ start.embedding b.2 = node := by
    cases he : start.node ins with
    | none => rw [he] at hfind; cases hfind
    | some b =>
      rw [he] at hfind
      exact ⟨b, rfl, congrArg Prod.snd (Option.some.inj hfind)⟩
  let transformed (v : ℕ × p.LatticeCoordinates) : ℕ × q.LatticeCoordinates :=
    (v.1, J v.2 - ins.expectedIntersection v.1 • node)
  have incidence (v : ℕ × (Fin (n + 1) → ℤ)) (hv : v ∈ start.survivors ins) :
      start.gram.toBilin' v.2 b.2 = ins.expectedIntersection v.1 := by
    have hm : (v.1, start.embedding v.2) ∈ p.markedBoundaryClasses.map transformed := by
      rw [← surviving, ← hstart, Coordinates.boundaryClasses, List.filter_map]
      exact List.mem_map.mpr ⟨v, hv, rfl⟩
    obtain ⟨w, _, hw⟩ := List.mem_map.mp hm
    have hid : w.1 = v.1 := congrArg Prod.fst hw
    have hvClass : J w.2 - ins.expectedIntersection w.1 • node = start.embedding v.2 :=
      congrArg Prod.snd hw
    rw [← start.pairing, hbclass, ← hvClass, ← hid, map_sub, map_smul, LinearMap.sub_apply,
      LinearMap.smul_apply, orthogonal, square, smul_eq_mul]
    ring
  let center : ContractionCenter start ins := ⟨b, hb, by rw [← start.pairing, hbclass, square], incidence⟩
  let mid := Coordinates.contractAt center
  have rel : (initialCoordinates p).Corresponds (.refl ℕ) J mid.tabulateMaps [(ins.insertedId, node)] := by
    refine ⟨?_, ?_⟩
    · apply List.Perm.of_eq
      rw [Coordinates.tabulateMaps_boundaryClasses, initialCoordinates_boundaryClasses]
      change p.markedBoundaryClasses.map (Prod.map id J) = (Coordinates.contractAt center).boundaryClasses
      rw [Coordinates.contractAt_boundaryClasses, hstart, surviving, List.map_map]
      apply List.map_congr_left
      intro w _
      apply Prod.ext
      · rfl
      · change J w.2 = (J w.2 - ins.expectedIntersection w.1 • node) +
          (q.fan.gram q.labels.size).toBilin' (J w.2 - ins.expectedIntersection w.1 • node)
            (start.embedding b.2) • start.embedding b.2
        rw [hbclass, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply,
          orthogonal, square, smul_eq_mul, mul_neg_one, zero_sub, neg_neg, sub_add_cancel]
    · change [] ++ [(ins.insertedId, node)] = (ins.insertedId, start.embedding b.2) :: start.exceptional
      rw [hbclass, hstartEx]
      rfl
  have sameRecords : List.Forall₂ (fun a b : Insertion => a.insertedId = b.insertedId ∧
      ∀ i, a.expectedIntersection i = b.expectedIntersection i)
      p.history.reverseInsertions p.history.reverseInsertions :=
    List.forall₂_same.mpr fun _ _ => ⟨rfl, fun _ => rfl⟩
  obtain ⟨t, ht, result⟩ := contractHistory_transport J isometry (.refl ℕ) sameRecords rel hs
  have computed : coordinates q = .ok ⟨d, t⟩ := by
    rw [coordinates, history, ← contractHistory_cast rank]
    change contractHistory (ins :: p.history.reverseInsertions) (n + 1) start = _
    rw [contractHistory, Coordinates.contract, start.checkCenter_complete center]
    exact ht
  exact ⟨t, computed, Coordinates.orderedBoundary_eq (coordinates_boundaryIds hs) (coordinates_boundaryIds computed)
    result.boundary, result.exceptional⟩

end Boundary
end ClusterFactorization
