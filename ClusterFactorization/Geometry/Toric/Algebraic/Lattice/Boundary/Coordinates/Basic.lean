/-
Copyright (c) 2026 The ClusterFactorization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ClusterFactorization contributors
-/

module

public import ClusterFactorization.Combinatorics.Graph.Cycle.Pairing
public import ClusterFactorization.Geometry.Toric.Algebraic.Lattice.Boundary.Coordinates.Contraction
public import Mathlib.Algebra.GCDMonoid.Finset

import ClusterFactorization.Geometry.Toric.Algebraic.Lattice.Boundary.Pairing

/-! # Standard rank-ten boundary coordinates and their transport -/

public section

open Matrix

namespace ClusterFactorization

/-- Identities relating the contracted boundary to the auxiliary boundary and canonical class. -/
@[expose] def CoordinateIdentities (p : PresentationShape) {d : ℕ} (state : Boundary.Coordinates p d)
    (delta : Fin d → ℤ) : Prop :=
  state.embedding delta = p.weightedBoundary ∧
  p.canonicalClass = -state.embedding delta + (state.exceptional.map Prod.snd).sum

instance (p : PresentationShape) {d : ℕ} (state : Boundary.Coordinates p d) (delta : Fin d → ℤ) :
    Decidable (CoordinateIdentities p state delta) := by
  unfold CoordinateIdentities
  infer_instance

/-- Checked integer coordinates and boundary marking for the rank-ten lattice. -/
structure CoordinateData where
  shape : PresentationShape
  contracted : Boundary.Coordinates shape 10
  boundary : Fin shape.n → Fin 10 → ℤ
  boundary_eq : contracted.boundary = (List.finRange shape.n).map fun i => (i.val, boundary i)
  delta : Fin 10 → ℤ
  delta_eq : delta = ∑ j, boundary j
  delta_primitive : Finset.univ.gcd (fun i => (delta i).natAbs) = 1
  cycle_pairing : ∀ i j, contracted.gram.toBilin' (boundary i) (boundary j) =
    Boundary.cyclePairing shape.n i j
  identities : CoordinateIdentities shape contracted delta
  contraction_eq : Boundary.coordinates shape = .ok ⟨10, contracted⟩

/-- The auxiliary exceptional span is determined by the strict inserted boundary classes. -/
theorem CoordinateData.exceptionalSpan_eq (data : CoordinateData) :
    data.contracted.exceptionalSpan = data.shape.insertedBoundarySpan := by
  apply Boundary.coordinates_exceptionalSpan data.contraction_eq
  intro v hv
  rw [data.boundary_eq] at hv
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hv
  exact i.isLt

/-- The coordinate of a minimal boundary class is computed by projecting its strict transform. -/
theorem CoordinateData.boundary_projection (data : CoordinateData) (j : Fin data.shape.cycle.vertices.length)
    (i : Fin data.shape.n) (id : data.shape.cycle.vertices[j].id = i.val) :
    data.contracted.projection (data.shape.boundaryClass (data.shape.rayOfVertex j)) = data.boundary i := by
  have mem : (i.val, data.boundary i) ∈ data.contracted.boundary := by
    rw [data.boundary_eq]
    exact List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩
  exact data.contracted.projected_class_of_entry j mem id.symm

/-- An inserted strict boundary class vanishes in the contracted coordinates. -/
theorem CoordinateData.boundary_projection_inserted (data : CoordinateData)
    (j : Fin data.shape.cycle.vertices.length) (inserted : data.shape.n ≤ data.shape.cycle.vertices[j].id) :
    data.contracted.projection (data.shape.boundaryClass (data.shape.rayOfVertex j)) = 0 := by
  obtain zero | entry := data.contracted.projected_boundary j
  · exact zero
  · rw [data.boundary_eq] at entry
    obtain ⟨i, _, same⟩ := List.mem_map.mp entry
    have id := congrArg Prod.fst same
    change i.val = data.shape.cycle.vertices[j].id at id
    rw [← id] at inserted
    exact (Nat.not_le_of_lt i.isLt inserted).elim

/-- The span of the boundary classes on the contracted lattice. -/
def CoordinateData.boundarySpan (data : CoordinateData) : Submodule ℤ (Fin 10 → ℤ) :=
  Submodule.span ℤ (Set.range data.boundary)

theorem CoordinateData.boundarySpan_eq (data : CoordinateData) :
    data.boundarySpan = Submodule.span ℤ (Set.range data.boundary) :=
  (rfl)

/-- Projection maps the full strict boundary span onto the minimal boundary span. -/
theorem CoordinateData.boundarySpan_map_projection (data : CoordinateData) :
    data.shape.boundarySpan.map data.contracted.projection = data.boundarySpan := by
  rw [data.shape.boundarySpan_eq, Submodule.map_span, ← Set.range_comp, CoordinateData.boundarySpan]
  apply le_antisymm <;> apply Submodule.span_le.mpr
  · rintro _ ⟨u, rfl⟩
    let j := data.shape.rayOfVertex.symm u
    have ray : data.shape.rayOfVertex j = u := data.shape.rayOfVertex.apply_symm_apply u
    change data.contracted.projection (data.shape.boundaryClass u) ∈ _
    rw [← ray]
    by_cases minimal : data.shape.cycle.vertices[j].id < data.shape.n
    · rw [data.boundary_projection j ⟨_, minimal⟩ rfl]
      exact Submodule.subset_span (Set.mem_range_self _)
    · rw [data.boundary_projection_inserted j (Nat.le_of_not_gt minimal)]
      exact Submodule.zero_mem _
  · rintro _ ⟨i, rfl⟩
    have mem : (i.val, data.boundary i) ∈ data.contracted.boundary := by
      rw [data.boundary_eq]
      exact List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩
    obtain ⟨j, _, value⟩ := data.contracted.boundary_from_projection _ mem
    exact Submodule.subset_span ⟨data.shape.rayOfVertex j, value⟩

/-- The auxiliary quotient by the strict boundary equals the contracted quotient by the
minimal boundary. The exceptional summand is already contained in the strict boundary span. -/
noncomputable def CoordinateData.boundaryQuotientEquiv (data : CoordinateData) :
    (data.shape.LatticeCoordinates ⧸ data.shape.boundarySpan) ≃ₗ[ℤ]
      ((Fin 10 → ℤ) ⧸ data.boundarySpan) := by
  let S := data.shape.boundarySpan
  let T := data.boundarySpan
  let P := data.contracted.projection
  have kernel : P.ker ≤ S := by
    rw [data.contracted.ker_projection, data.exceptionalSpan_eq]
    exact data.shape.insertedBoundarySpan_le
  have projected : S.map P = T := data.boundarySpan_map_projection
  let descended := S.mapQ T P (Submodule.map_le_iff_le_comap.mp projected.le)
  apply LinearEquiv.ofBijective descended
  constructor
  · apply LinearMap.ker_eq_bot.mp
    dsimp only [descended]
    rw [Submodule.ker_mapQ, ← projected, Submodule.comap_map_eq_self kernel,
      Submodule.mkQ_map_self]
  · intro q
    obtain ⟨x, rfl⟩ := T.mkQ_surjective q
    exact ⟨S.mkQ (data.contracted.embedding x), congrArg T.mkQ (data.contracted.project_embed x)⟩

@[simp] theorem CoordinateData.boundaryQuotientEquiv_mkQ (data : CoordinateData)
    (x : data.shape.LatticeCoordinates) :
    data.boundaryQuotientEquiv (data.shape.boundarySpan.mkQ x) =
      data.boundarySpan.mkQ (data.contracted.projection x) := by
  unfold boundaryQuotientEquiv
  rfl

/-- Errors encountered when computing and checking the standard minimal coordinates. -/
inductive CoordinateError
  | shape (error : RawPresentation.ShapeError)
  | contraction (error : Boundary.CoordinateError)
  | wrongRank (rank : ℕ)
  | nonprimitiveDelta
  | wrongBoundaryPairing
  | inconsistentIdentities
  deriving DecidableEq, Repr

/-- Read the retained class at a position of the ordered minimal boundary. -/
def Boundary.Coordinates.boundaryAt {p : PresentationShape} {d : ℕ}
    (s : Boundary.Coordinates p d) (i : Fin p.n) : Fin d → ℤ :=
  (s.boundary[i.val]?.getD (i.val, 0)).2

/-- Successful contraction lists the minimal classes in order of their persistent IDs. -/
theorem Boundary.coordinates_boundary_eq {p : PresentationShape} {d : ℕ}
    {t : Boundary.Coordinates p d} (computed : Boundary.coordinates p = .ok ⟨d, t⟩) :
    t.boundary = (List.finRange p.n).map (fun i => (i.val, t.boundaryAt i)) := by
  have ids := Boundary.coordinates_boundaryIds computed
  have len := congrArg List.length ids
  simp only [List.length_map, List.length_range] at len
  apply List.ext_getElem
  · simpa only [List.length_map, List.length_finRange] using len
  · intro k hk hk'
    have id := getElem_congr ids (i := k) rfl (by simpa only [List.length_map] using hk)
    simp only [List.getElem_map, List.getElem_range] at id
    simp only [List.getElem_map, List.getElem_finRange]
    unfold Boundary.Coordinates.boundaryAt
    change t.boundary[k] = (k, (t.boundary[k]?.getD (k, 0)).2)
    rw [List.getElem?_eq_getElem hk, Option.getD_some]
    exact Prod.ext id rfl

/-- The embedded boundary has the same order as the standard minimal coordinates. -/
theorem Boundary.coordinates_boundaryClasses_eq_ofFn {p : PresentationShape} {d : ℕ}
    {s : Boundary.Coordinates p d}
    (checked : Boundary.coordinates p = .ok ⟨d, s⟩) :
    s.boundaryClasses.map Prod.snd = List.ofFn (s.embedding ∘ s.boundaryAt) := by
  rw [Boundary.Coordinates.boundaryClasses, Boundary.coordinates_boundary_eq checked, List.ofFn_eq_map]
  simp only [List.map_map]
  rfl

private def checkContracted (p : PresentationShape) (rank : ℕ)
    (steps : Boundary.Coordinates p rank) (computed : Boundary.coordinates p = .ok ⟨rank, steps⟩) :
    Except CoordinateError { c : CoordinateData // c.shape = p } :=
  if hrank : rank = 10 then
    let state : Boundary.Coordinates p 10 := hrank ▸ steps
    have hstandard : Boundary.coordinates p = .ok ⟨10, state⟩ := by
      subst rank
      exact computed
    let boundary := state.boundaryAt
    have hboundary := Boundary.coordinates_boundary_eq hstandard
    let delta := ∑ j, boundary j
    if hdelta : Finset.univ.gcd (fun i => (delta i).natAbs) = 1 then
      if hpair : ∀ i j, state.gram.toBilin' (boundary i) (boundary j) =
          Boundary.cyclePairing p.n i j then
        if h : CoordinateIdentities p state delta then
          .ok ⟨⟨p, state, boundary, hboundary, delta, rfl, hdelta, hpair, h, hstandard⟩, rfl⟩
        else
          .error .inconsistentIdentities
      else .error .wrongBoundaryPairing
    else .error .nonprimitiveDelta
  else .error (.wrongRank rank)

/-- Compute checked coordinates together with the equality to the supplied shape. -/
def PresentationShape.coordinatesWithShape (p : PresentationShape) :
    Except CoordinateError { c : CoordinateData // c.shape = p } :=
  match h : Boundary.coordinates p with
  | .error error => .error (.contraction error)
  | .ok ⟨rank, state⟩ => checkContracted p rank state h

private theorem coordinatesWithShape_of_contraction (p : PresentationShape) {d : ℕ}
    {s : Boundary.Coordinates p d} (he : Boundary.coordinates p = .ok ⟨d, s⟩) :
    p.coordinatesWithShape = checkContracted p d s he := by
  unfold PresentationShape.coordinatesWithShape
  split
  · rename_i err h
    rw [h] at he
    cases he
  · rename_i d' s' h
    have eq := Except.ok.inj (h.symm.trans he)
    cases eq
    rfl

private theorem contractedBoundary_matching {c : CoordinateData} {q : PresentationShape} {A : Type*}
    (t : Boundary.Coordinates q 10) (F : q.LatticeCoordinates → A) (G : c.shape.LatticeCoordinates → A)
    (hn : q.n = c.shape.n)
    (related : t.boundaryClasses.map (Prod.map id F) = c.contracted.boundaryClasses.map (Prod.map id G)) :
    t.boundary = (List.finRange q.n).map (fun i => (i.val, t.boundaryAt i)) ∧
      ∀ i : Fin q.n, F (t.embedding (t.boundaryAt i)) =
        G (c.contracted.embedding (c.boundary (finCongr hn i))) := by
  have hlen : t.boundary.length = q.n := by
    have h := congrArg List.length related
    simp only [Boundary.Coordinates.boundaryClasses, List.length_map, c.boundary_eq, List.length_finRange] at h
    exact h.trans hn.symm
  have entry (i : Fin q.n) :
      t.boundary[i.val]'(hlen.symm ▸ i.isLt) = (i.val, t.boundaryAt i) ∧
        F (t.embedding (t.boundaryAt i)) = G (c.contracted.embedding (c.boundary (finCongr hn i))) := by
    let j := finCongr hn i
    have he := getElem_congr related (i := i.val) rfl (by
      simp only [Boundary.Coordinates.boundaryClasses, List.length_map, hlen, i.isLt])
    simp only [Boundary.Coordinates.boundaryClasses, List.getElem_map] at he
    have hc : c.contracted.boundary[i.val]'(by rw [c.boundary_eq, List.length_map, List.length_finRange]; exact j.isLt) =
        (i.val, c.boundary j) := by
      have hi := getElem_congr c.boundary_eq (i := i.val) rfl (by
        rw [c.boundary_eq, List.length_map, List.length_finRange]; exact j.isLt)
      simp only [List.getElem_map, List.getElem_finRange] at hi
      exact hi
    rw [hc] at he
    have hat : t.boundaryAt i = (t.boundary[i.val]'(hlen.symm ▸ i.isLt)).2 := by
      unfold Boundary.Coordinates.boundaryAt
      rw [List.getElem?_eq_getElem (hlen.symm ▸ i.isLt)]
      rfl
    refine ⟨Prod.ext (congrArg (Prod.fst : ℕ × A → ℕ) he) hat.symm, ?_⟩
    rw [hat]
    exact congrArg (Prod.snd : ℕ × A → A) he
  refine ⟨?_, fun i => (entry i).2⟩
  apply List.ext_getElem
  · simp [hlen]
  · intro k hk hmap
    let i : Fin q.n := ⟨k, hlen ▸ hk⟩
    simp only [List.getElem_map, List.getElem_finRange]
    exact (entry i).1

private theorem contractedBoundary_transport {c : CoordinateData} {q : PresentationShape}
    (t : Boundary.Coordinates q 10) (L : q.LatticeCoordinates ≃ₗ[ℤ] c.shape.LatticeCoordinates)
    (hn : q.n = c.shape.n)
    (related : t.boundaryClasses.map (Prod.map id L) = c.contracted.boundaryClasses) :
    t.boundary = (List.finRange q.n).map (fun i => (i.val, t.boundaryAt i)) ∧
      ∀ i : Fin q.n, L (t.embedding (t.boundaryAt i)) =
        c.contracted.embedding (c.boundary (finCongr hn i)) := by
  apply contractedBoundary_matching t L id hn
  simpa only [Prod.map_id, List.map_id] using related

private theorem primitive_of_linear_image (A : (Fin 10 → ℤ) →ₗ[ℤ] (Fin 10 → ℤ))
    (x : Fin 10 → ℤ) (h : Finset.univ.gcd (fun i => (A x i).natAbs) = 1) :
    Finset.univ.gcd (fun i => (x i).natAbs) = 1 := by
  let d := Finset.univ.gcd (fun i => (x i).natAbs)
  have hd (i : Fin 10) : (d : ℤ) ∣ x i :=
    Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr (Finset.gcd_dvd (Finset.mem_univ i)))
  choose y hy using hd
  have hx : x = (d : ℤ) • y := funext hy
  change d = 1
  apply Nat.dvd_one.mp
  rw [← h]
  apply Finset.dvd_gcd
  intro i _
  apply Int.natCast_dvd_natCast.mp
  apply Int.dvd_natAbs.mpr
  refine ⟨A y i, ?_⟩
  rw [hx, map_smul]
  rfl

private theorem checkContracted_complete {q : PresentationShape} (t : Boundary.Coordinates q 10)
    (computed : Boundary.coordinates q = .ok ⟨10, t⟩)
    (hprimitive : Finset.univ.gcd (fun i => ((∑ j, t.boundaryAt j) i).natAbs) = 1)
    (hcycles : ∀ i j, t.gram.toBilin' (t.boundaryAt i) (t.boundaryAt j) = Boundary.cyclePairing q.n i j)
    (hidentities : CoordinateIdentities q t (∑ j, t.boundaryAt j)) :
    ∃ out : { c : CoordinateData // c.shape = q }, checkContracted q 10 t computed = .ok out ∧
      (out.property ▸ out.val.contracted : Boundary.Coordinates q 10) = t := by
  let bt := t.boundaryAt
  let dt := ∑ j, bt j
  let data : CoordinateData := ⟨q, t, bt, Boundary.coordinates_boundary_eq computed, dt, rfl, hprimitive, hcycles, hidentities, computed⟩
  refine ⟨⟨data, rfl⟩, ?_, rfl⟩
  unfold checkContracted
  rw [dite_eq_left (rfl : 10 = 10)]
  change (if _ : Finset.univ.gcd (fun i => (dt i).natAbs) = 1 then _ else _) = _
  rw [dite_eq_left hprimitive, dite_eq_left hcycles, dite_eq_left hidentities]

private theorem checkContracted_isometry {c : CoordinateData} {q : PresentationShape}
    (t : Boundary.Coordinates q 10) (computed : Boundary.coordinates q = .ok ⟨10, t⟩)
    (L : q.LatticeCoordinates ≃ₗ[ℤ] c.shape.LatticeCoordinates)
    (isometry : ∀ x y, (c.shape.fan.gram c.shape.labels.size).toBilin' (L x) (L y) =
      (q.fan.gram q.labels.size).toBilin' x y)
    (index : Fin q.n ≃ Fin c.shape.n)
    (cycle : ∀ i j, Boundary.cyclePairing c.shape.n (index i) (index j) = Boundary.cyclePairing q.n i j)
    (weighted : L q.weightedBoundary = c.shape.weightedBoundary)
    (canonical : L q.canonicalClass = c.shape.canonicalClass)
    (hclasses : ∀ i : Fin q.n, L (t.embedding (t.boundaryAt i)) = c.contracted.embedding (c.boundary (index i)))
    (hexceptionals : L (t.exceptional.map Prod.snd).sum = (c.contracted.exceptional.map Prod.snd).sum) :
    ∃ out : { c : CoordinateData // c.shape = q }, checkContracted q 10 t computed = .ok out ∧
      (out.property ▸ out.val.contracted : Boundary.Coordinates q 10) = t := by
  let bt := t.boundaryAt
  let dt := ∑ j, bt j
  have hdelta : L (t.embedding dt) = c.contracted.embedding c.delta := by
    rw [c.delta_eq]
    simp only [dt, map_sum]
    rw [← index.sum_comp (fun j => c.contracted.embedding (c.boundary j))]
    exact Finset.sum_congr rfl (fun j _ => hclasses j)
  have hprimitive : Finset.univ.gcd (fun i => (dt i).natAbs) = 1 := by
    let A := c.contracted.projection.comp (L.toLinearMap.comp t.embedding)
    apply primitive_of_linear_image A
    have ht : A dt = c.delta := by
      change c.contracted.projection (L (t.embedding dt)) = c.delta
      rw [hdelta, c.contracted.project_embed]
    rw [ht]
    exact c.delta_primitive
  have hcycles (i j : Fin q.n) : t.gram.toBilin' (bt i) (bt j) = Boundary.cyclePairing q.n i j := by
    change t.gram.toBilin' (t.boundaryAt i) (t.boundaryAt j) = _
    rw [← t.pairing, ← isometry, hclasses i, hclasses j, c.contracted.pairing, c.cycle_pairing,
      cycle]
  have hidentities : CoordinateIdentities q t dt := by
    refine ⟨L.injective (hdelta.trans (c.identities.1.trans weighted.symm)), L.injective ?_⟩
    rw [canonical, map_add, map_neg, hdelta, hexceptionals]
    exact c.identities.2
  exact checkContracted_complete t computed hprimitive hcycles hidentities

private theorem checkContracted_transport {c : CoordinateData} {q : PresentationShape}
    (t : Boundary.Coordinates q 10) (computed : Boundary.coordinates q = .ok ⟨10, t⟩)
    (L : q.LatticeCoordinates ≃ₗ[ℤ] c.shape.LatticeCoordinates)
    (isometry : ∀ x y, (c.shape.fan.gram c.shape.labels.size).toBilin' (L x) (L y) =
      (q.fan.gram q.labels.size).toBilin' x y)
    (hn : q.n = c.shape.n) (weighted : L q.weightedBoundary = c.shape.weightedBoundary)
    (canonical : L q.canonicalClass = c.shape.canonicalClass)
    (boundary : t.boundaryClasses.map (Prod.map id L) = c.contracted.boundaryClasses)
    (exceptional : t.exceptional.map (Prod.map id L) = c.contracted.exceptional) :
    ∃ out : { c : CoordinateData // c.shape = q }, checkContracted q 10 t computed = .ok out ∧
      (out.property ▸ out.val.contracted : Boundary.Coordinates q 10) = t := by
  have hclasses := (contractedBoundary_transport t L hn boundary).2
  have hexceptionals : L (t.exceptional.map Prod.snd).sum = (c.contracted.exceptional.map Prod.snd).sum := by
    rw [map_list_sum, ← exceptional]
    simp only [List.map_map]
    rfl
  exact checkContracted_isometry t computed L isometry (finCongr hn) (Boundary.cyclePairing_cast hn)
    weighted canonical hclasses hexceptionals

/-- Transport a successful rank-ten coordinate computation across a marked auxiliary
isometry, retaining the standard basis independently computed on each side. -/
theorem PresentationShape.coordinatesWithShape_transport {p q : PresentationShape}
    (L : q.LatticeCoordinates ≃ₗ[ℤ] p.LatticeCoordinates)
    (isometry : ∀ x y, (p.fan.gram p.labels.size).toBilin' (L x) (L y) =
      (q.fan.gram q.labels.size).toBilin' x y)
    (hd : q.fan.rays.size - 2 + q.labels.size = p.fan.rays.size - 2 + p.labels.size)
    (hn : q.n = p.n) (history : q.history.reverseInsertions = p.history.reverseInsertions)
    (vertices : q.cycle.vertices = p.cycle.vertices)
    (marked : ∀ i : Fin p.cycle.vertices.length,
      L (q.boundaryClass (q.rayOfVertex (finCongr (congrArg List.length vertices).symm i))) =
      p.boundaryClass (p.rayOfVertex i))
    (weighted : L q.weightedBoundary = p.weightedBoundary) (canonical : L q.canonicalClass = p.canonicalClass)
    (source : { c : CoordinateData // c.shape = p }) :
    ∃ target : { c : CoordinateData // c.shape = q }, q.coordinatesWithShape = .ok target ∧
      let s : Boundary.Coordinates p 10 := source.property ▸ source.val.contracted
      let t : Boundary.Coordinates q 10 := target.property ▸ target.val.contracted
      t.boundaryClasses.map (Prod.map id L) = s.boundaryClasses ∧
        t.exceptional.map (Prod.map id L) = s.exceptional := by
  rcases source with ⟨c, hc⟩
  subst p
  have hsource := c.contraction_eq
  obtain ⟨t, ht, hb, he⟩ := Boundary.coordinates_transport L isometry hd history vertices marked hsource
  obtain ⟨out, hout, ht'⟩ := checkContracted_transport t ht L isometry hn weighted canonical hb he
  refine ⟨out, ?_, ?_⟩
  · exact (coordinatesWithShape_of_contraction q ht).trans hout
  · dsimp only
    rw [ht']
    exact ⟨hb, he⟩

/-- A renaming of both the auxiliary marking and the contraction records transports a
rank-ten coordinate certificate, with the specified correspondence of the minimal classes. -/
theorem PresentationShape.coordinatesWithShape_transport_reindexed {q : PresentationShape}
    (c : CoordinateData) (L : q.LatticeCoordinates ≃ₗ[ℤ] c.shape.LatticeCoordinates)
    (isometry : ∀ x y, (c.shape.fan.gram c.shape.labels.size).toBilin' (L x) (L y) =
      (q.fan.gram q.labels.size).toBilin' x y)
    (rank : q.fan.rays.size - 2 + q.labels.size = c.shape.fan.rays.size - 2 + c.shape.labels.size)
    (rename : Equiv.Perm ℕ) (index : Fin q.n ≃ Fin c.shape.n)
    (minimal : ∀ j : Fin c.shape.n, rename j.val = (index.symm j).val)
    (cycle : ∀ i j, Boundary.cyclePairing c.shape.n (index i) (index j) = Boundary.cyclePairing q.n i j)
    (history : List.Forall₂ (fun a b => rename a.insertedId = b.insertedId ∧
      ∀ i, a.expectedIntersection i = b.expectedIntersection (rename i))
      c.shape.history.reverseInsertions q.history.reverseInsertions)
    (marked : (c.shape.markedBoundaryClasses.map (Prod.map rename L.symm)).Perm q.markedBoundaryClasses)
    (weighted : L q.weightedBoundary = c.shape.weightedBoundary)
    (canonical : L q.canonicalClass = c.shape.canonicalClass) :
    ∃ out : { c : CoordinateData // c.shape = q }, q.coordinatesWithShape = .ok out ∧
      let t : Boundary.Coordinates q 10 := out.property ▸ out.val.contracted
      c.contracted.exceptional.map (Prod.map rename L.symm) = t.exceptional ∧
      ∀ i : Fin q.n, L (t.embedding (out.val.boundary (finCongr (congrArg PresentationShape.n out.property).symm i))) =
        c.contracted.embedding (c.boundary (index i)) := by
  let J := L.symm.toLinearMap
  have pairing x y : (q.fan.gram q.labels.size).toBilin' (J x) (J y) =
      (c.shape.fan.gram c.shape.labels.size).toBilin' x y := by
    change (q.fan.gram q.labels.size).toBilin' (L.symm x) (L.symm y) = _
    rw [← isometry, L.apply_symm_apply, L.apply_symm_apply]
  obtain ⟨t, ht, boundary, exceptional⟩ :=
    Boundary.coordinates_transport_reindexed J pairing rank rename history marked c.contraction_eq
  have hclasses (i : Fin q.n) : L (t.embedding (t.boundaryAt i)) =
      c.contracted.embedding (c.boundary (index i)) := by
    let j := index i
    have mem : (j.val, c.boundary j) ∈ c.contracted.boundary := by
      rw [c.boundary_eq]
      exact List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩
    have id : rename j.val = i.val := by rw [minimal, index.symm_apply_apply]
    have image : (i.val, J (c.contracted.embedding (c.boundary j))) ∈ t.boundaryClasses :=
      boundary.subset (List.mem_map.mpr ⟨_, List.mem_map.mpr ⟨_, mem, rfl⟩, Prod.ext id rfl⟩)
    obtain ⟨entry, present, entryEq⟩ := List.mem_map.mp image
    rw [Boundary.coordinates_boundary_eq ht] at present
    obtain ⟨k, _, rfl⟩ := List.mem_map.mp present
    have same : k = i := Fin.ext (congrArg Prod.fst entryEq)
    subst k
    have value : t.embedding (t.boundaryAt i) = J (c.contracted.embedding (c.boundary j)) :=
      congrArg Prod.snd entryEq
    rw [value, show ∀ x, L (J x) = x from L.apply_symm_apply]
  have hexceptionals : L (t.exceptional.map Prod.snd).sum = (c.contracted.exceptional.map Prod.snd).sum := by
    rw [map_list_sum, ← exceptional]
    simp only [List.map_map, Function.comp_def, Prod.map_snd, show ∀ x, L (J x) = x from L.apply_symm_apply]
  obtain ⟨⟨out, shape⟩, success, contracted⟩ :=
    checkContracted_isometry t ht L isometry index cycle weighted canonical hclasses hexceptionals
  refine ⟨⟨out, shape⟩, (coordinatesWithShape_of_contraction q ht).trans success, ?_⟩
  dsimp only
  rw [contracted]
  refine ⟨exceptional, fun i => ?_⟩
  have equal : out.boundary (finCongr (congrArg PresentationShape.n shape).symm i) = t.boundaryAt i := by
    subst q
    subst t
    symm
    unfold Boundary.Coordinates.boundaryAt
    rw [out.boundary_eq]
    simp [i.isLt]
  rw [equal]
  exact hclasses i

private theorem checkContracted_insert {c : CoordinateData} {q : PresentationShape}
    (t : Boundary.Coordinates q 10) (computed : Boundary.coordinates q = .ok ⟨10, t⟩)
    (J : c.shape.LatticeCoordinates →ₗ[ℤ] q.LatticeCoordinates)
    (P : q.LatticeCoordinates →ₗ[ℤ] c.shape.LatticeCoordinates) (left : Function.LeftInverse P J)
    (isometry : ∀ x y, (q.fan.gram q.labels.size).toBilin' (J x) (J y) =
      (c.shape.fan.gram c.shape.labels.size).toBilin' x y)
    (hn : q.n = c.shape.n) (node : ℕ × q.LatticeCoordinates)
    (weighted : J c.shape.weightedBoundary = q.weightedBoundary)
    (canonical : q.canonicalClass = J c.shape.canonicalClass + node.2)
    (boundary : c.contracted.boundaryClasses.map (Prod.map id J) = t.boundaryClasses)
    (exceptional : c.contracted.exceptional.map (Prod.map id J) ++ [node] = t.exceptional) :
    ∃ out : { c : CoordinateData // c.shape = q }, checkContracted q 10 t computed = .ok out ∧
      (out.property ▸ out.val.contracted : Boundary.Coordinates q 10) = t := by
  obtain ⟨_, hclasses⟩ := contractedBoundary_matching t id J hn (by
    simpa only [Prod.map_id, List.map_id] using boundary.symm)
  let dt := ∑ j, t.boundaryAt j
  have hdelta : t.embedding dt = J (c.contracted.embedding c.delta) := by
    rw [c.delta_eq]
    simp only [dt, map_sum]
    rw [← (finCongr hn).sum_comp (fun j => J (c.contracted.embedding (c.boundary j)))]
    exact Finset.sum_congr rfl (fun j _ => hclasses j)
  have hprimitive : Finset.univ.gcd (fun i => (dt i).natAbs) = 1 := by
    let A := c.contracted.projection.comp (P.comp t.embedding)
    apply primitive_of_linear_image A
    have he : A dt = c.delta := by
      change c.contracted.projection (P (t.embedding dt)) = c.delta
      rw [hdelta, left, c.contracted.project_embed]
    rw [he]
    exact c.delta_primitive
  have hcycles (i j : Fin q.n) : t.gram.toBilin' (t.boundaryAt i) (t.boundaryAt j) =
      Boundary.cyclePairing q.n i j := by
    have hi : t.embedding (t.boundaryAt i) = J (c.contracted.embedding (c.boundary (finCongr hn i))) := hclasses i
    have hj : t.embedding (t.boundaryAt j) = J (c.contracted.embedding (c.boundary (finCongr hn j))) := hclasses j
    rw [← t.pairing, hi, hj, isometry, c.contracted.pairing, c.cycle_pairing, Boundary.cyclePairing_cast hn]
  have hexceptionals : (t.exceptional.map Prod.snd).sum = J (c.contracted.exceptional.map Prod.snd).sum + node.2 := by
    rw [← exceptional, List.map_append, List.sum_append, map_list_sum]
    simp only [List.map_map, List.map_singleton, List.sum_singleton]
    rfl
  have hidentities : CoordinateIdentities q t dt := by
    refine ⟨hdelta.trans ((congrArg J c.identities.1).trans weighted), ?_⟩
    rw [canonical, c.identities.2, map_add, map_neg, hdelta, hexceptionals]
    abel
  exact checkContracted_complete t computed hprimitive hcycles hidentities

/-- Transport successful standard coordinates over a single new orthogonal boundary component. -/
theorem PresentationShape.coordinatesWithShape_insert {p q : PresentationShape}
    (J : p.LatticeCoordinates →ₗ[ℤ] q.LatticeCoordinates)
    (P : q.LatticeCoordinates →ₗ[ℤ] p.LatticeCoordinates) (left : Function.LeftInverse P J)
    (isometry : ∀ x y, (q.fan.gram q.labels.size).toBilin' (J x) (J y) =
      (p.fan.gram p.labels.size).toBilin' x y)
    (rank : q.fan.rays.size - 2 + q.labels.size = (p.fan.rays.size - 2 + p.labels.size) + 1)
    (hn : q.n = p.n) (ins : Boundary.Insertion) (history : q.history.reverseInsertions = ins :: p.history.reverseInsertions)
    (node : q.LatticeCoordinates) (square : (q.fan.gram q.labels.size).toBilin' node node = -1)
    (orthogonal : ∀ x, (q.fan.gram q.labels.size).toBilin' (J x) node = 0)
    (found : q.markedBoundaryClasses.find? (fun v => v.1 == ins.insertedId) = some (ins.insertedId, node))
    (surviving : q.markedBoundaryClasses.filter (fun v => v.1 != ins.insertedId) =
      p.markedBoundaryClasses.map (fun v => (v.1, J v.2 - ins.expectedIntersection v.1 • node)))
    (weighted : J p.weightedBoundary = q.weightedBoundary)
    (canonical : q.canonicalClass = J p.canonicalClass + node)
    (source : { c : CoordinateData // c.shape = p }) :
    ∃ target : { c : CoordinateData // c.shape = q }, q.coordinatesWithShape = .ok target ∧
      let s : Boundary.Coordinates p 10 := source.property ▸ source.val.contracted
      let t : Boundary.Coordinates q 10 := target.property ▸ target.val.contracted
      s.boundaryClasses.map (Prod.map id J) = t.boundaryClasses ∧
        s.exceptional.map (Prod.map id J) ++ [(ins.insertedId, node)] = t.exceptional := by
  rcases source with ⟨c, hc⟩
  subst p
  have hsource := c.contraction_eq
  obtain ⟨t, ht, hb, he⟩ := Boundary.coordinates_insert J isometry rank ins history node square orthogonal
    found surviving hsource
  obtain ⟨out, hout, ht'⟩ := checkContracted_insert t ht J P left isometry hn
    (ins.insertedId, node) weighted canonical hb he
  refine ⟨out, ?_, ?_⟩
  · exact (coordinatesWithShape_of_contraction q ht).trans hout
  · dsimp only
    rw [ht']
    exact ⟨hb, he⟩

private theorem CoordinateData.boundaryAt_eq (c : CoordinateData) (i : Fin c.shape.n) :
    c.contracted.boundaryAt i = c.boundary i := by
  unfold Boundary.Coordinates.boundaryAt
  rw [c.boundary_eq]
  simp only [List.getElem?_map, List.getElem?_eq_getElem (by simp : i.val < (List.finRange c.shape.n).length),
    Option.map_some, Option.getD_some, List.getElem_finRange]
  congr 1

/-- Computing standard coordinates on the recorded shape recovers its certificate. -/
theorem CoordinateData.coordinatesWithShape_eq (c : CoordinateData) :
    c.shape.coordinatesWithShape = .ok ⟨c, rfl⟩ := by
  have hb : c.contracted.boundaryAt = c.boundary := funext c.boundaryAt_eq
  have hd : (∑ i, c.contracted.boundaryAt i) = c.delta := by rw [hb, c.delta_eq]
  obtain ⟨⟨t, hshape⟩, hcheck, hcontracted⟩ := checkContracted_complete c.contracted c.contraction_eq
    (by rw [hd]; exact c.delta_primitive)
    (by rw [hb]; exact c.cycle_pairing)
    (by rw [hd]; exact c.identities)
  have eq : t = c := by
    have ht : t.contracted.boundaryAt = t.boundary := funext t.boundaryAt_eq
    rcases c with ⟨p, cs, cb, _, cd, hcd, _, _, _, _⟩
    rcases t with ⟨q, ts, tb, _, td, htd, _, _, _, _⟩
    dsimp only at hshape hcontracted hb ht
    subst q
    dsimp only at hcontracted
    subst ts
    have hvec := ht.symm.trans hb
    cases hvec
    have hdelta := htd.trans hcd.symm
    cases hdelta
    rfl
  rw [coordinatesWithShape_of_contraction c.shape c.contraction_eq, hcheck]
  cases eq
  rfl

/-- An equality of the ordered embedded boundaries identifies every minimal
boundary class in the two coordinate certificates. -/
theorem CoordinateData.boundaryEmbedding_transport {p q : PresentationShape} (source target : CoordinateData)
    (hs : source.shape = p) (ht : target.shape = q) (hn : target.shape.n = source.shape.n)
    (L : q.LatticeCoordinates ≃ₗ[ℤ] p.LatticeCoordinates)
    (related : let s : Boundary.Coordinates p 10 := hs ▸ source.contracted
      let t : Boundary.Coordinates q 10 := ht ▸ target.contracted
      t.boundaryClasses.map (Prod.map id L) = s.boundaryClasses)
    (i : Fin target.shape.n) :
    let s : Boundary.Coordinates p 10 := hs ▸ source.contracted
    let t : Boundary.Coordinates q 10 := ht ▸ target.contracted
    L (t.embedding (target.boundary i)) = s.embedding (source.boundary (finCongr hn i)) := by
  cases hs
  cases ht
  have h := (contractedBoundary_transport target.contracted L hn related).2 i
  rw [target.boundaryAt_eq] at h
  exact h

/-- Identify the minimal boundary classes under an inclusion matching the ordered embedded boundaries. -/
theorem CoordinateData.boundaryEmbedding_of_inclusion {p q : PresentationShape} (source target : CoordinateData)
    (hs : source.shape = p) (ht : target.shape = q) (hn : target.shape.n = source.shape.n)
    (J : p.LatticeCoordinates →ₗ[ℤ] q.LatticeCoordinates)
    (related : let s : Boundary.Coordinates p 10 := hs ▸ source.contracted
      let t : Boundary.Coordinates q 10 := ht ▸ target.contracted
      s.boundaryClasses.map (Prod.map id J) = t.boundaryClasses)
    (i : Fin target.shape.n) :
    let s : Boundary.Coordinates p 10 := hs ▸ source.contracted
    let t : Boundary.Coordinates q 10 := ht ▸ target.contracted
    t.embedding (target.boundary i) = J (s.embedding (source.boundary (finCongr hn i))) := by
  cases hs
  cases ht
  have h := (contractedBoundary_matching target.contracted id J hn (by
    simpa only [Prod.map_id, List.map_id] using related.symm)).2 i
  rw [target.boundaryAt_eq] at h
  exact h

/-- Compute the rank-ten coordinate data in the deterministic basis. -/
def PresentationShape.coordinates (p : PresentationShape) :
    Except CoordinateError CoordinateData :=
  p.coordinatesWithShape.map Subtype.val

/-- Transporting the contracted coordinates depends only on the shape equality. -/
theorem CoordinateData.contracted_cast_of_eq {a b : CoordinateData} (h : a = b)
    {p : PresentationShape} (hp : b.shape = p) :
    ((congrArg CoordinateData.shape h).trans hp ▸ a.contracted : Boundary.Coordinates p 10) =
      hp ▸ b.contracted := by
  cases h
  rfl

/-- Revalidating the coordinates of a certified presentation recovers its certificate. -/
theorem CoordinateData.coordinates_eq (c : CoordinateData) : c.shape.coordinates = .ok c := by
  rw [PresentationShape.coordinates, c.coordinatesWithShape_eq]
  rfl

/-- The certificate is determined by its presentation. -/
theorem CoordinateData.eq_of_shape_eq {s t : CoordinateData} (h : s.shape = t.shape) : s = t := by
  have hs := s.coordinates_eq
  rw [h, t.coordinates_eq] at hs
  exact (Except.ok.inj hs).symm

/-- Validate the ray, label and boundary data and compute the standard minimal basis,
the Gram matrix, and the coordinate maps between minimal and auxiliary lattices. -/
def coordinates (raw : RawPresentation) : Except CoordinateError CoordinateData := do
  let p ← raw.validateShape.mapError .shape
  p.coordinates

/-- Computing coordinates from raw data preserves its exact serialized presentation. -/
theorem coordinates_serializes {raw : RawPresentation} {c : CoordinateData}
    (checked : coordinates raw = .ok c) : c.shape.toRaw = raw := by
  unfold coordinates at checked
  cases found : raw.validateShape with
  | error err =>
    simp only [found, Except.mapError, bind, Except.bind] at checked
    cases checked
  | ok shape =>
    simp only [found, Except.mapError, bind, Except.bind, PresentationShape.coordinates] at checked
    cases computed : shape.coordinatesWithShape with
    | error err =>
      rw [computed] at checked
      cases checked
    | ok marked =>
      rw [computed] at checked
      have same : marked.val = c := Except.ok.inj checked
      exact (congrArg PresentationShape.toRaw
        ((congrArg CoordinateData.shape same).symm.trans marked.property)).trans
        (RawPresentation.validateShape_serializes found)

/-- A certified presentation is accepted with its original coordinate certificate. -/
theorem CoordinateData.coordinates_toRaw (c : CoordinateData) : coordinates c.shape.toRaw = .ok c := by
  unfold coordinates
  rw [c.shape.validateShape_toRaw]
  exact c.coordinates_eq

namespace CoordinateData

theorem delta_ne_zero (c : CoordinateData) : c.delta ≠ 0 := by
  intro h
  have hp := c.delta_primitive
  rw [h] at hp
  have hz : (Finset.univ : Finset (Fin 10)).gcd (fun i => ((0 : Fin 10 → ℤ) i).natAbs) = 0 := by
    decide
  exact Nat.zero_ne_one (hz.symm.trans hp)

theorem delta_primitive_divisor (c : CoordinateData) {d : ℕ}
    (h : ∀ i, d ∣ (c.delta i).natAbs) : d = 1 := by
  have hd : d ∣ Finset.univ.gcd (fun i => (c.delta i).natAbs) :=
    Finset.dvd_gcd (fun i _ => h i)
  exact Nat.dvd_one.mp (c.delta_primitive ▸ hd)

theorem delta_pair_boundary (c : CoordinateData) (j : Fin c.shape.n) :
    c.contracted.gram.toBilin' c.delta (c.boundary j) = 0 := by
  rw [c.delta_eq]
  simp only [map_sum, LinearMap.sum_apply, c.cycle_pairing, Boundary.cyclePairing_sum_left]

theorem delta_square (c : CoordinateData) :
    c.contracted.gram.toBilin' c.delta c.delta = 0 := by
  conv_lhs => arg 2; rw [c.delta_eq]
  simp only [map_sum, c.delta_pair_boundary, Finset.sum_const_zero]

/-- The retained and contracted boundary rays are all perpendicular to the total boundary. -/
theorem weightedBoundary_pair_boundary (c : CoordinateData) (u : Fin c.shape.fan.rays.size) :
    (c.shape.fan.gram c.shape.labels.size).toBilin'
      (c.shape.weightedBoundary) (c.shape.boundaryClass u) = 0 := by
  let s := c.contracted
  have symm := Matrix.isSymm_toBilin'_iff_isSymm.mpr (c.shape.fan.gram_isSymm c.shape.labels.size)
  rw [symm.eq, ← c.identities.1, s.projection_pairing]
  let j := c.shape.rayOfVertex.symm u
  rw [← c.shape.rayOfVertex.apply_symm_apply u]
  rcases s.projected_boundary j with hz | hm
  · change (s.gram.toBilin' (s.projection (c.shape.boundaryClass (c.shape.rayOfVertex j)))) c.delta = 0
    rw [hz, map_zero, LinearMap.zero_apply]
  · rw [show s.boundary = _ from c.boundary_eq] at hm
    obtain ⟨i, _, hi⟩ := List.mem_map.mp hm
    change (s.gram.toBilin' (s.projection (c.shape.boundaryClass (c.shape.rayOfVertex j)))) c.delta = 0
    have hp : c.boundary i = s.projection (c.shape.boundaryClass (c.shape.rayOfVertex j)) :=
      congrArg Prod.snd hi
    rw [← hp]
    change s.gram.toBilin' (c.boundary i) c.delta = 0
    rw [← s.pairing, symm.eq, s.pairing]
    exact c.delta_pair_boundary i

/-- The total boundary is perpendicular to the canonical class. -/
theorem weightedBoundary_pair_canonical (c : CoordinateData) :
    (c.shape.fan.gram c.shape.labels.size).toBilin'
      c.shape.weightedBoundary c.shape.canonicalClass = 0 := by
  simp only [PresentationShape.canonicalClass, map_neg, map_sum, weightedBoundary_pair_boundary,
    Finset.sum_const_zero, neg_zero]

end CoordinateData
end ClusterFactorization
