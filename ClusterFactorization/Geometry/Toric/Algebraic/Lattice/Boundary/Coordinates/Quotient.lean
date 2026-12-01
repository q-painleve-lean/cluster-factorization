/-
Copyright (c) 2026 The ClusterFactorization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ClusterFactorization contributors
-/

module

public import ClusterFactorization.Geometry.Toric.Algebraic.Lattice.Boundary.Coordinates.Contraction

/-! # Ordered boundary and its quotient after a specified contraction -/

public section

namespace ClusterFactorization.Boundary

/-- Read the retained class at a position of the ordered minimal boundary. -/
@[expose] def Coordinates.boundaryAt {p : PresentationShape} {d : ℕ}
    (s : Boundary.Coordinates p d) (i : Fin p.n) : Fin d → ℤ :=
  (s.boundary[i.val]?.getD (i.val, 0)).2

/-- Successful contraction lists the minimal classes in order of their persistent IDs. -/
theorem coordinates_boundary_eq {p : PresentationShape} {d : ℕ}
    {t : Boundary.Coordinates p d} (computed : Boundary.coordinates p = .ok ⟨d, t⟩) :
    t.boundary = (List.finRange p.n).map (fun i => (i.val, t.boundaryAt i)) := by
  have ids := coordinates_boundaryIds computed
  have len := congrArg List.length ids
  simp only [List.length_map, List.length_range] at len
  apply List.ext_getElem
  · simpa only [List.length_map, List.length_finRange] using len
  · intro k hk hk'
    have id := getElem_congr ids (i := k) rfl (by simpa only [List.length_map] using hk)
    simp only [List.getElem_map, List.getElem_range] at id
    simp only [List.getElem_map, List.getElem_finRange]
    unfold Coordinates.boundaryAt
    change t.boundary[k] = (k, (t.boundary[k]?.getD (k, 0)).2)
    rw [List.getElem?_eq_getElem hk, Option.getD_some]
    exact Prod.ext id rfl

/-- The embedded boundary has the same order as the standard minimal coordinates. -/
theorem coordinates_boundaryClasses_eq_ofFn {p : PresentationShape} {d : ℕ}
    {s : Boundary.Coordinates p d}
    (checked : Boundary.coordinates p = .ok ⟨d, s⟩) :
    s.boundaryClasses.map Prod.snd = List.ofFn (s.embedding ∘ s.boundaryAt) := by
  rw [Coordinates.boundaryClasses_def, coordinates_boundary_eq checked, List.ofFn_eq_map]
  simp only [List.map_map]
  rfl

/-- An equality of ordered embedded boundaries identifies the corresponding retained classes. -/
theorem coordinates_boundaryClasses_matching {p q : PresentationShape} {d e : ℕ} {A : Type*}
    {s : Coordinates p d} {t : Coordinates q e}
    (hs : coordinates p = .ok ⟨d, s⟩) (ht : coordinates q = .ok ⟨e, t⟩)
    (F : q.LatticeCoordinates → A) (G : p.LatticeCoordinates → A) (size : q.n = p.n)
    (related : t.boundaryClasses.map (Prod.map id F) = s.boundaryClasses.map (Prod.map id G))
    (i : Fin q.n) : F (t.embedding (t.boundaryAt i)) = G (s.embedding (s.boundaryAt (finCongr size i))) := by
  have values := congrArg (List.map (Prod.snd : ℕ × A → A)) related
  simp only [List.map_map] at values
  change t.boundaryClasses.map (F ∘ Prod.snd) = s.boundaryClasses.map (G ∘ Prod.snd) at values
  simp only [← List.map_map, coordinates_boundaryClasses_eq_ofFn ht,
    coordinates_boundaryClasses_eq_ofFn hs, List.map_ofFn] at values
  obtain ⟨actual, eq⟩ := Fin.sigma_eq_iff_eq_comp_cast.mp (List.ofFn_inj'.mp values)
  have := congrFun eq i
  exact this

/-- Recover the action on retained boundary classes from a permutation of the marked list. -/
theorem coordinates_boundaryClasses_reindexed {p q : PresentationShape} {d e : ℕ}
    {s : Coordinates p d} {t : Coordinates q e}
    (hs : coordinates p = .ok ⟨d, s⟩) (ht : coordinates q = .ok ⟨e, t⟩)
    (J : p.LatticeCoordinates →ₗ[ℤ] q.LatticeCoordinates)
    (rename : Equiv.Perm ℕ) (index : Fin q.n ≃ Fin p.n)
    (minimum : ∀ j : Fin p.n, rename j.val = (index.symm j).val)
    (matched : (s.boundaryClasses.map (Prod.map rename J)).Perm t.boundaryClasses) (i : Fin q.n) :
    t.embedding (t.boundaryAt i) = J (s.embedding (s.boundaryAt (index i))) := by
  let j := index i
  have mem : (j.val, s.boundaryAt j) ∈ s.boundary := by
    rw [coordinates_boundary_eq hs]
    exact List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩
  have id : rename j.val = i.val := by rw [minimum, index.symm_apply_apply]
  have sourceClass : (j.val, s.embedding (s.boundaryAt j)) ∈ s.boundaryClasses :=
    s.mem_boundaryClasses_iff.mpr ⟨_, mem, rfl⟩
  have image : (i.val, J (s.embedding (s.boundaryAt j))) ∈ t.boundaryClasses :=
    matched.subset (List.mem_map.mpr ⟨_, sourceClass, Prod.ext id rfl⟩)
  obtain ⟨entry, present, entryEq⟩ := t.mem_boundaryClasses_iff.mp image
  rw [coordinates_boundary_eq ht] at present
  obtain ⟨k, _, rfl⟩ := List.mem_map.mp present
  have same : k = i := Fin.ext (congrArg Prod.fst entryEq)
  subst k
  exact congrArg Prod.snd entryEq

/-- Every listed boundary class of a successful contraction has a retained ID. -/
theorem coordinates_boundary_id_lt {p : PresentationShape} {d : ℕ} {s : Coordinates p d}
    (checked : coordinates p = .ok ⟨d, s⟩) {entry : ℕ × (Fin d → ℤ)} (mem : entry ∈ s.boundary) :
    entry.1 < p.n := by
  have id := List.mem_map_of_mem (f := Prod.fst) mem
  rw [coordinates_boundaryIds checked] at id
  exact List.mem_range.mp id

/-- The auxiliary exceptional span is spanned by the inserted strict boundary classes. -/
theorem Coordinates.exceptionalSpan_eq {p : PresentationShape} {d : ℕ} {s : Coordinates p d}
    (checked : coordinates p = .ok ⟨d, s⟩) :
    s.exceptionalSpan = p.insertedBoundarySpan :=
  coordinates_exceptionalSpan checked (fun _ mem => coordinates_boundary_id_lt checked mem)

/-- The contracted lattice and the strict boundary together determine an auxiliary linear map. -/
theorem Coordinates.auxiliaryMap_ext {p : PresentationShape} {d : ℕ} {s : Coordinates p d}
    (checked : coordinates p = .ok ⟨d, s⟩)
    {M : Type*} [AddCommGroup M] [Module ℤ M] {A B : p.LatticeCoordinates →ₗ[ℤ] M}
    (embedded : ∀ x, A (s.embedding x) = B (s.embedding x))
    (boundary : ∀ i, A (p.boundaryClass i) = B (p.boundaryClass i)) : A = B := by
  have onBoundary : p.boundarySpan ≤ (A - B).ker := by
    rw [p.boundarySpan_eq]
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact LinearMap.mem_ker.mpr (sub_eq_zero.mpr (boundary i))
  apply LinearMap.ext
  intro x
  have difference := s.embed_project_sub_mem_exceptionalSpan x
  rw [s.exceptionalSpan_eq checked] at difference
  have zero := LinearMap.mem_ker.mp (onBoundary (p.insertedBoundarySpan_le difference))
  change A (s.embedding (s.projection x) - x) - B (s.embedding (s.projection x) - x) = 0 at zero
  rw [map_sub, map_sub, embedded, sub_eq_zero] at zero
  exact (sub_right_inj.mp zero)

/-- The retained class is the projection of its strict transform. -/
theorem Coordinates.boundary_projection {p : PresentationShape} {d : ℕ} {s : Coordinates p d}
    (checked : coordinates p = .ok ⟨d, s⟩) (j : Fin p.cycle.vertices.length)
    (i : Fin p.n) (id : p.cycle.vertices[j].id = i.val) :
    s.projection (p.boundaryClass (p.rayOfVertex j)) = s.boundaryAt i := by
  refine s.projected_class_of_entry j (entry := (i.val, s.boundaryAt i)) ?_ id.symm
  rw [coordinates_boundary_eq checked]
  exact List.mem_map_of_mem (List.mem_finRange i)

/-- An inserted strict boundary class vanishes after the specified contraction. -/
theorem Coordinates.boundary_projection_inserted {p : PresentationShape} {d : ℕ} {s : Coordinates p d}
    (checked : coordinates p = .ok ⟨d, s⟩) (j : Fin p.cycle.vertices.length)
    (inserted : p.n ≤ p.cycle.vertices[j].id) :
    s.projection (p.boundaryClass (p.rayOfVertex j)) = 0 := by
  obtain zero | entry := s.projected_boundary j
  · exact zero
  · exact (Nat.not_lt_of_ge inserted (coordinates_boundary_id_lt checked entry)).elim

/-- The integer span of the ordered boundary on the contracted lattice. -/
def Coordinates.boundarySpan {p : PresentationShape} {d : ℕ} (s : Coordinates p d) :
    Submodule ℤ (Fin d → ℤ) :=
  Submodule.span ℤ (Set.range s.boundaryAt)

theorem Coordinates.boundarySpan_def {p : PresentationShape} {d : ℕ} (s : Coordinates p d) :
    s.boundarySpan = Submodule.span ℤ (Set.range s.boundaryAt) := by
  unfold Coordinates.boundarySpan
  rfl

theorem Coordinates.boundarySpan_le_iff {p : PresentationShape} {d : ℕ} (s : Coordinates p d)
    (S : Submodule ℤ (Fin d → ℤ)) : s.boundarySpan ≤ S ↔ ∀ i, s.boundaryAt i ∈ S := by
  rw [s.boundarySpan_def, Submodule.span_le, Set.range_subset_iff]
  rfl

theorem Coordinates.boundaryAt_mem_boundarySpan {p : PresentationShape} {d : ℕ} (s : Coordinates p d)
    (i : Fin p.n) : s.boundaryAt i ∈ s.boundarySpan :=
  (s.boundarySpan_le_iff s.boundarySpan).mp le_rfl i

/-- Projection maps the full strict boundary span onto the retained boundary span. -/
theorem Coordinates.boundarySpan_map_projection {p : PresentationShape} {d : ℕ} {s : Coordinates p d}
    (checked : coordinates p = .ok ⟨d, s⟩) :
    p.boundarySpan.map s.projection = s.boundarySpan := by
  rw [p.boundarySpan_eq, Submodule.map_span, ← Set.range_comp]
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨u, rfl⟩
    let j := p.rayOfVertex.symm u
    have ray : p.rayOfVertex j = u := p.rayOfVertex.apply_symm_apply u
    change s.projection (p.boundaryClass u) ∈ _
    rw [← ray]
    by_cases minimal : p.cycle.vertices[j].id < p.n
    · rw [Coordinates.boundary_projection checked j ⟨_, minimal⟩ rfl]
      exact s.boundaryAt_mem_boundarySpan _
    · rw [Coordinates.boundary_projection_inserted checked j (Nat.le_of_not_gt minimal)]
      exact Submodule.zero_mem _
  · apply (s.boundarySpan_le_iff _).mpr
    intro i
    have mem : (i.val, s.boundaryAt i) ∈ s.boundary := by
      rw [coordinates_boundary_eq checked]
      exact List.mem_map_of_mem (List.mem_finRange i)
    obtain ⟨j, _, value⟩ := s.boundary_from_projection _ mem
    exact Submodule.subset_span ⟨p.rayOfVertex j, value⟩

/-- Contracting the inserted boundary leaves the quotient by the boundary span unchanged. -/
noncomputable def Coordinates.boundaryQuotientEquiv {p : PresentationShape} {d : ℕ} {s : Coordinates p d}
    (checked : coordinates p = .ok ⟨d, s⟩) :
    (p.LatticeCoordinates ⧸ p.boundarySpan) ≃ₗ[ℤ] ((Fin d → ℤ) ⧸ s.boundarySpan) := by
  let S := p.boundarySpan
  let T := s.boundarySpan
  let P := s.projection
  have kernel : P.ker ≤ S := by
    rw [s.ker_projection, Coordinates.exceptionalSpan_eq checked]
    exact p.insertedBoundarySpan_le
  have projected : S.map P = T := Coordinates.boundarySpan_map_projection checked
  let descended := S.mapQ T P (Submodule.map_le_iff_le_comap.mp projected.le)
  apply LinearEquiv.ofBijective descended
  constructor
  · apply LinearMap.ker_eq_bot.mp
    dsimp only [descended]
    rw [Submodule.ker_mapQ, ← projected, Submodule.comap_map_eq_self kernel, Submodule.mkQ_map_self]
  · intro q
    obtain ⟨x, rfl⟩ := T.mkQ_surjective q
    exact ⟨S.mkQ (s.embedding x), congrArg T.mkQ (s.project_embed x)⟩

@[simp] theorem Coordinates.boundaryQuotientEquiv_mkQ {p : PresentationShape} {d : ℕ} {s : Coordinates p d}
    (checked : coordinates p = .ok ⟨d, s⟩) (x : p.LatticeCoordinates) :
    Coordinates.boundaryQuotientEquiv checked (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk (s.projection x) := by
  unfold boundaryQuotientEquiv
  rfl

/-- The rank is the number of retained boundary components plus the number of labels, minus two. -/
theorem coordinates_rank_eq {p : PresentationShape} {d : ℕ} {s : Coordinates p d}
    (checked : coordinates p = .ok ⟨d, s⟩) : d = p.n + p.labels.size - 2 := by
  have rank := coordinates_rank checked
  rw [p.history.reverseInsertions_length, p.cycle_length] at rank
  have lower : p.n ≤ p.fan.rays.size := p.cycle_length ▸ p.history.minimal_le
  have rays := p.fan.smoothCycle.three_le
  omega

end ClusterFactorization.Boundary
