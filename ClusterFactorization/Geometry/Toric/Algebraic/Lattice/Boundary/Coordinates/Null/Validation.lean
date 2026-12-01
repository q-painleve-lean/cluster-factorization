/-
Copyright (c) 2026 The ClusterFactorization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ClusterFactorization contributors
-/

module

public import ClusterFactorization.Combinatorics.Graph.Cycle.Pairing
public import ClusterFactorization.Geometry.Toric.Algebraic.Lattice.Boundary.Coordinates.Identities
public import Mathlib.Algebra.GCDMonoid.Finset

import ClusterFactorization.Geometry.Toric.Algebraic.Lattice.Boundary.Pairing

/-! # Standard rank-ten boundary coordinates and their transport -/

public section

open Matrix

namespace ClusterFactorization

/-- Checked integer coordinates and boundary marking for the rank-ten lattice. -/
structure RankTenBoundaryCoordinates where
  shape : PresentationShape
  contracted : Boundary.Coordinates shape 10
  delta : Fin 10 → ℤ
  delta_eq : delta = ∑ j, contracted.boundaryAt j
  delta_primitive : Finset.univ.gcd (fun i => (delta i).natAbs) = 1
  cycle_pairing : ∀ i j, contracted.gram.toBilin' (contracted.boundaryAt i) (contracted.boundaryAt j) =
    Boundary.cyclePairing shape.n i j
  identities : CoordinateIdentities shape contracted delta
  contraction_eq : Boundary.coordinates shape = .ok ⟨10, contracted⟩

/-- The ordered retained classes in the contraction certificate. -/
abbrev RankTenBoundaryCoordinates.boundary (c : RankTenBoundaryCoordinates) := c.contracted.boundaryAt

theorem RankTenBoundaryCoordinates.boundary_eq (c : RankTenBoundaryCoordinates) :
    c.contracted.boundary = (List.finRange c.shape.n).map (fun i => (i.val, c.boundary i)) :=
  Boundary.coordinates_boundary_eq c.contraction_eq

theorem RankTenBoundaryCoordinates.boundaryAt_eq (c : RankTenBoundaryCoordinates) (i : Fin c.shape.n) :
    c.contracted.boundaryAt i = c.boundary i := rfl

theorem RankTenBoundaryCoordinates.boundarySpan_eq (c : RankTenBoundaryCoordinates) :
    c.contracted.boundarySpan = Submodule.span ℤ (Set.range c.boundary) := rfl

/-- Errors encountered when computing and checking the standard minimal coordinates. -/
inductive RankTenCoordinateError
  | shape (error : RawPresentation.ShapeError)
  | contraction (error : Boundary.CoordinateError)
  | wrongRank (rank : ℕ)
  | nonprimitiveDelta
  | wrongBoundaryPairing
  deriving DecidableEq, Repr

private def checkContracted (p : PresentationShape) (rank : ℕ)
    (steps : Boundary.Coordinates p rank) (computed : Boundary.coordinates p = .ok ⟨rank, steps⟩) :
    Except RankTenCoordinateError { c : RankTenBoundaryCoordinates // c.shape = p } :=
  if hrank : rank = 10 then
    let state : Boundary.Coordinates p 10 := hrank ▸ steps
    have hstandard : Boundary.coordinates p = .ok ⟨10, state⟩ := by
      subst rank
      exact computed
    let boundary := state.boundaryAt
    let delta := ∑ j, boundary j
    if hdelta : Finset.univ.gcd (fun i => (delta i).natAbs) = 1 then
      if hpair : ∀ i j, state.gram.toBilin' (boundary i) (boundary j) =
          Boundary.cyclePairing p.n i j then
        .ok ⟨⟨p, state, delta, rfl, hdelta, hpair,
          Boundary.coordinates_identities hstandard, hstandard⟩, rfl⟩
      else .error .wrongBoundaryPairing
    else .error .nonprimitiveDelta
  else .error (.wrongRank rank)

/-- Compute checked coordinates together with the equality to the supplied shape. -/
def PresentationShape.rankTenCoordinatesWithShape (p : PresentationShape) :
    Except RankTenCoordinateError { c : RankTenBoundaryCoordinates // c.shape = p } :=
  match h : Boundary.coordinates p with
  | .error error => .error (.contraction error)
  | .ok ⟨rank, state⟩ => checkContracted p rank state h

private theorem rankTenCoordinatesWithShape_of_contraction (p : PresentationShape) {d : ℕ}
    {s : Boundary.Coordinates p d} (he : Boundary.coordinates p = .ok ⟨d, s⟩) :
    p.rankTenCoordinatesWithShape = checkContracted p d s he := by
  unfold PresentationShape.rankTenCoordinatesWithShape
  split
  · rename_i err h
    rw [h] at he
    cases he
  · rename_i d' s' h
    have eq := Except.ok.inj (h.symm.trans he)
    cases eq
    rfl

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
    (hcycles : ∀ i j, t.gram.toBilin' (t.boundaryAt i) (t.boundaryAt j) = Boundary.cyclePairing q.n i j) :
    ∃ out : { c : RankTenBoundaryCoordinates // c.shape = q }, checkContracted q 10 t computed = .ok out ∧
      (out.property ▸ out.val.contracted : Boundary.Coordinates q 10) = t := by
  let bt := t.boundaryAt
  let dt := ∑ j, bt j
  let data : RankTenBoundaryCoordinates := ⟨q, t, dt, rfl, hprimitive, hcycles,
    Boundary.coordinates_identities computed, computed⟩
  refine ⟨⟨data, rfl⟩, ?_, rfl⟩
  unfold checkContracted
  rw [dite_eq_left (rfl : 10 = 10)]
  change (if _ : Finset.univ.gcd (fun i => (dt i).natAbs) = 1 then _ else _) = _
  rw [dite_eq_left hprimitive, dite_eq_left hcycles]

private theorem checkContracted_isometry {c : RankTenBoundaryCoordinates} {q : PresentationShape}
    (t : Boundary.Coordinates q 10) (computed : Boundary.coordinates q = .ok ⟨10, t⟩)
    (L : q.LatticeCoordinates ≃ₗ[ℤ] c.shape.LatticeCoordinates)
    (isometry : ∀ x y, (c.shape.fan.gram c.shape.labels.size).toBilin' (L x) (L y) =
      (q.fan.gram q.labels.size).toBilin' x y)
    (index : Fin q.n ≃ Fin c.shape.n)
    (cycle : ∀ i j, Boundary.cyclePairing c.shape.n (index i) (index j) = Boundary.cyclePairing q.n i j)
    (hclasses : ∀ i : Fin q.n, L (t.embedding (t.boundaryAt i)) = c.contracted.embedding (c.boundary (index i))) :
    ∃ out : { c : RankTenBoundaryCoordinates // c.shape = q }, checkContracted q 10 t computed = .ok out ∧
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
  exact checkContracted_complete t computed hprimitive hcycles

private theorem checkContracted_transport {c : RankTenBoundaryCoordinates} {q : PresentationShape}
    (t : Boundary.Coordinates q 10) (computed : Boundary.coordinates q = .ok ⟨10, t⟩)
    (L : q.LatticeCoordinates ≃ₗ[ℤ] c.shape.LatticeCoordinates)
    (isometry : ∀ x y, (c.shape.fan.gram c.shape.labels.size).toBilin' (L x) (L y) =
      (q.fan.gram q.labels.size).toBilin' x y)
    (hn : q.n = c.shape.n)
    (boundary : t.boundaryClasses.map (Prod.map id L) = c.contracted.boundaryClasses) :
    ∃ out : { c : RankTenBoundaryCoordinates // c.shape = q }, checkContracted q 10 t computed = .ok out ∧
      (out.property ▸ out.val.contracted : Boundary.Coordinates q 10) = t := by
  have hclasses := Boundary.coordinates_boundaryClasses_matching c.contraction_eq computed L id hn (by
    simpa only [Prod.map_id, List.map_id] using boundary)
  exact checkContracted_isometry t computed L isometry (finCongr hn) (Boundary.cyclePairing_cast hn) hclasses

/-- Transport a successful rank-ten coordinate computation across a marked auxiliary
isometry, retaining the standard basis independently computed on each side. -/
theorem PresentationShape.rankTenCoordinatesWithShape_transport {p q : PresentationShape}
    (L : q.LatticeCoordinates ≃ₗ[ℤ] p.LatticeCoordinates)
    (isometry : ∀ x y, (p.fan.gram p.labels.size).toBilin' (L x) (L y) =
      (q.fan.gram q.labels.size).toBilin' x y)
    (hd : q.fan.rays.size - 2 + q.labels.size = p.fan.rays.size - 2 + p.labels.size)
    (hn : q.n = p.n) (history : q.history.reverseInsertions = p.history.reverseInsertions)
    (vertices : q.cycle.vertices = p.cycle.vertices)
    (marked : ∀ i : Fin p.cycle.vertices.length,
      L (q.boundaryClass (q.rayOfVertex (finCongr (congrArg List.length vertices).symm i))) =
      p.boundaryClass (p.rayOfVertex i))
    (source : { c : RankTenBoundaryCoordinates // c.shape = p }) :
    ∃ target : { c : RankTenBoundaryCoordinates // c.shape = q }, q.rankTenCoordinatesWithShape = .ok target ∧
      let s : Boundary.Coordinates p 10 := source.property ▸ source.val.contracted
      let t : Boundary.Coordinates q 10 := target.property ▸ target.val.contracted
      t.boundaryClasses.map (Prod.map id L) = s.boundaryClasses ∧
        t.exceptional.map (Prod.map id L) = s.exceptional := by
  rcases source with ⟨c, hc⟩
  subst p
  have hsource := c.contraction_eq
  obtain ⟨t, ht, hb, he⟩ := Boundary.coordinates_transport L isometry hd history vertices marked hsource
  obtain ⟨out, hout, ht'⟩ := checkContracted_transport t ht L isometry hn hb
  refine ⟨out, ?_, ?_⟩
  · exact (rankTenCoordinatesWithShape_of_contraction q ht).trans hout
  · dsimp only
    rw [ht']
    exact ⟨hb, he⟩

/-- A renaming of both the auxiliary marking and the contraction records transports a
rank-ten coordinate certificate, with the specified correspondence of the minimal classes. -/
theorem PresentationShape.rankTenCoordinatesWithShape_transport_reindexed {q : PresentationShape}
    (c : RankTenBoundaryCoordinates) (L : q.LatticeCoordinates ≃ₗ[ℤ] c.shape.LatticeCoordinates)
    (isometry : ∀ x y, (c.shape.fan.gram c.shape.labels.size).toBilin' (L x) (L y) =
      (q.fan.gram q.labels.size).toBilin' x y)
    (rank : q.fan.rays.size - 2 + q.labels.size = c.shape.fan.rays.size - 2 + c.shape.labels.size)
    (rename : Equiv.Perm ℕ) (index : Fin q.n ≃ Fin c.shape.n)
    (minimal : ∀ j : Fin c.shape.n, rename j.val = (index.symm j).val)
    (cycle : ∀ i j, Boundary.cyclePairing c.shape.n (index i) (index j) = Boundary.cyclePairing q.n i j)
    (history : List.Forall₂ (fun a b => rename a.insertedId = b.insertedId ∧
      ∀ i, a.expectedIntersection i = b.expectedIntersection (rename i))
      c.shape.history.reverseInsertions q.history.reverseInsertions)
    (marked : (c.shape.markedBoundaryClasses.map (Prod.map rename L.symm)).Perm q.markedBoundaryClasses) :
    ∃ out : { c : RankTenBoundaryCoordinates // c.shape = q }, q.rankTenCoordinatesWithShape = .ok out ∧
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
    rw [Boundary.coordinates_boundaryClasses_reindexed c.contraction_eq ht J rename index minimal boundary i,
      show ∀ x, L (J x) = x from L.apply_symm_apply, c.boundaryAt_eq]
  obtain ⟨⟨out, shape⟩, success, contracted⟩ :=
    checkContracted_isometry t ht L isometry index cycle hclasses
  refine ⟨⟨out, shape⟩, (rankTenCoordinatesWithShape_of_contraction q ht).trans success, ?_⟩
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

private theorem checkContracted_insert {c : RankTenBoundaryCoordinates} {q : PresentationShape}
    (t : Boundary.Coordinates q 10) (computed : Boundary.coordinates q = .ok ⟨10, t⟩)
    (J : c.shape.LatticeCoordinates →ₗ[ℤ] q.LatticeCoordinates)
    (P : q.LatticeCoordinates →ₗ[ℤ] c.shape.LatticeCoordinates) (left : Function.LeftInverse P J)
    (isometry : ∀ x y, (q.fan.gram q.labels.size).toBilin' (J x) (J y) =
      (c.shape.fan.gram c.shape.labels.size).toBilin' x y)
    (hn : q.n = c.shape.n)
    (boundary : c.contracted.boundaryClasses.map (Prod.map id J) = t.boundaryClasses) :
    ∃ out : { c : RankTenBoundaryCoordinates // c.shape = q }, checkContracted q 10 t computed = .ok out ∧
      (out.property ▸ out.val.contracted : Boundary.Coordinates q 10) = t := by
  have hclasses := Boundary.coordinates_boundaryClasses_matching c.contraction_eq computed id J hn (by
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
  exact checkContracted_complete t computed hprimitive hcycles

/-- The primitive null condition is transported by an orthogonal inclusion of marked coordinates. -/
theorem RankTenBoundaryCoordinates.rankTenCoordinatesWithShape_of_insert {c : RankTenBoundaryCoordinates} {q : PresentationShape}
    (t : Boundary.Coordinates q 10) (checked : Boundary.coordinates q = .ok ⟨10, t⟩)
    (J : c.shape.LatticeCoordinates →ₗ[ℤ] q.LatticeCoordinates)
    (P : q.LatticeCoordinates →ₗ[ℤ] c.shape.LatticeCoordinates) (left : Function.LeftInverse P J)
    (isometry : ∀ x y, (q.fan.gram q.labels.size).toBilin' (J x) (J y) =
      (c.shape.fan.gram c.shape.labels.size).toBilin' x y)
    (size : q.n = c.shape.n)
    (boundary : c.contracted.boundaryClasses.map (Prod.map id J) = t.boundaryClasses) :
    ∃ out : { c : RankTenBoundaryCoordinates // c.shape = q }, q.rankTenCoordinatesWithShape = .ok out ∧
      (out.property ▸ out.val.contracted : Boundary.Coordinates q 10) = t := by
  obtain ⟨out, computed, same⟩ := checkContracted_insert t checked J P left isometry size boundary
  exact ⟨out, (rankTenCoordinatesWithShape_of_contraction q checked).trans computed, same⟩

theorem RankTenBoundaryCoordinates.rankTenCoordinatesWithShape_eq (c : RankTenBoundaryCoordinates) :
    c.shape.rankTenCoordinatesWithShape = .ok ⟨c, rfl⟩ := by
  rw [rankTenCoordinatesWithShape_of_contraction c.shape c.contraction_eq]
  cases c with
  | mk p state delta eq _ hpair _ computed =>
    cases eq
    unfold checkContracted
    rw [dite_eq_left (rfl : 10 = 10)]
    rw [dite_eq_left ‹Finset.univ.gcd _ = 1›, dite_eq_left hpair]

/-- Identify the minimal boundary classes under an inclusion matching the ordered embedded boundaries. -/
theorem RankTenBoundaryCoordinates.boundaryEmbedding_of_inclusion {p q : PresentationShape} (source target : RankTenBoundaryCoordinates)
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
  exact Boundary.coordinates_boundaryClasses_matching source.contraction_eq target.contraction_eq id J hn
    (by simpa only [Prod.map_id, List.map_id] using related.symm) i

/-- Compute the rank-ten coordinate data in the deterministic basis. -/
def PresentationShape.rankTenCoordinates (p : PresentationShape) :
    Except RankTenCoordinateError RankTenBoundaryCoordinates :=
  p.rankTenCoordinatesWithShape.map Subtype.val

/-- Transporting the contracted coordinates depends only on the shape equality. -/
theorem RankTenBoundaryCoordinates.contracted_cast_of_eq {a b : RankTenBoundaryCoordinates} (h : a = b)
    {p : PresentationShape} (hp : b.shape = p) :
    ((congrArg RankTenBoundaryCoordinates.shape h).trans hp ▸ a.contracted : Boundary.Coordinates p 10) =
      hp ▸ b.contracted := by
  cases h
  rfl

/-- Revalidating the coordinates of a certified presentation recovers its certificate. -/
theorem RankTenBoundaryCoordinates.rankTenCoordinates_eq (c : RankTenBoundaryCoordinates) : c.shape.rankTenCoordinates = .ok c := by
  rw [PresentationShape.rankTenCoordinates, c.rankTenCoordinatesWithShape_eq]
  rfl

/-- The certificate is determined by its presentation. -/
theorem RankTenBoundaryCoordinates.eq_of_shape_eq {s t : RankTenBoundaryCoordinates} (h : s.shape = t.shape) : s = t := by
  have hs := s.rankTenCoordinates_eq
  rw [h, t.rankTenCoordinates_eq] at hs
  exact (Except.ok.inj hs).symm

/-- Validate the ray, label and boundary data and compute the standard minimal basis,
the Gram matrix, and the coordinate maps between minimal and auxiliary lattices. -/
def rankTenCoordinates (raw : RawPresentation) : Except RankTenCoordinateError RankTenBoundaryCoordinates := do
  let p ← raw.validateShape.mapError .shape
  p.rankTenCoordinates

/-- Computing coordinates from raw data preserves its exact serialized presentation. -/
theorem rankTenCoordinates_serializes {raw : RawPresentation} {c : RankTenBoundaryCoordinates}
    (checked : rankTenCoordinates raw = .ok c) : c.shape.toRaw = raw := by
  unfold rankTenCoordinates at checked
  cases found : raw.validateShape with
  | error err =>
    simp only [found, Except.mapError, bind, Except.bind] at checked
    cases checked
  | ok shape =>
    simp only [found, Except.mapError, bind, Except.bind, PresentationShape.rankTenCoordinates] at checked
    cases computed : shape.rankTenCoordinatesWithShape with
    | error err =>
      rw [computed] at checked
      cases checked
    | ok marked =>
      rw [computed] at checked
      have same : marked.val = c := Except.ok.inj checked
      exact (congrArg PresentationShape.toRaw
        ((congrArg RankTenBoundaryCoordinates.shape same).symm.trans marked.property)).trans
        (RawPresentation.validateShape_serializes found)

/-- A certified presentation is accepted with its original coordinate certificate. -/
theorem RankTenBoundaryCoordinates.rankTenCoordinates_toRaw (c : RankTenBoundaryCoordinates) : rankTenCoordinates c.shape.toRaw = .ok c := by
  unfold rankTenCoordinates
  rw [c.shape.validateShape_toRaw]
  exact c.rankTenCoordinates_eq

namespace RankTenBoundaryCoordinates

theorem delta_ne_zero (c : RankTenBoundaryCoordinates) : c.delta ≠ 0 := by
  intro h
  have hp := c.delta_primitive
  rw [h] at hp
  have hz : (Finset.univ : Finset (Fin 10)).gcd (fun i => ((0 : Fin 10 → ℤ) i).natAbs) = 0 := by
    decide
  exact Nat.zero_ne_one (hz.symm.trans hp)

theorem delta_primitive_divisor (c : RankTenBoundaryCoordinates) {d : ℕ}
    (h : ∀ i, d ∣ (c.delta i).natAbs) : d = 1 := by
  have hd : d ∣ Finset.univ.gcd (fun i => (c.delta i).natAbs) :=
    Finset.dvd_gcd (fun i _ => h i)
  exact Nat.dvd_one.mp (c.delta_primitive ▸ hd)

theorem delta_pair_boundary (c : RankTenBoundaryCoordinates) (j : Fin c.shape.n) :
    c.contracted.gram.toBilin' c.delta (c.boundary j) = 0 := by
  rw [c.delta_eq]
  simp only [map_sum, LinearMap.sum_apply, c.cycle_pairing, Boundary.cyclePairing_sum_left]

theorem delta_square (c : RankTenBoundaryCoordinates) :
    c.contracted.gram.toBilin' c.delta c.delta = 0 := by
  conv_lhs => arg 2; rw [c.delta_eq]
  simp only [map_sum, c.delta_pair_boundary, Finset.sum_const_zero]

/-- The retained and contracted boundary rays are all perpendicular to the total boundary. -/
theorem weightedBoundary_pair_boundary (c : RankTenBoundaryCoordinates) (u : Fin c.shape.fan.rays.size) :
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
theorem weightedBoundary_pair_canonical (c : RankTenBoundaryCoordinates) :
    (c.shape.fan.gram c.shape.labels.size).toBilin'
      c.shape.weightedBoundary c.shape.canonicalClass = 0 := by
  simp only [PresentationShape.canonicalClass, map_neg, map_sum, weightedBoundary_pair_boundary,
    Finset.sum_const_zero, neg_zero]

end RankTenBoundaryCoordinates
end ClusterFactorization
