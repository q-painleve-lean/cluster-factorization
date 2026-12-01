/-
Copyright (c) 2026 The ClusterFactorization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ClusterFactorization contributors
-/
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Data.List.Rotate

/-!
# Challenge: surjectivity of the signed boundary evaluation

A presentation consists of a smooth complete fan in an oriented rank-two lattice, a finite
list of interior labels supported on its rays, an ordered list of boundary contractions,
and the first remaining boundary ray. The lattice is represented by eliminating the first
two toric generators and projecting orthogonally along the specified contractions.

Every admissible signed boundary isometry is realized by a finite legal word. The lattice
evaluation of this word recovers the exact target presentation, the full specified lattice
map, and the orientation and cyclic shift of the surviving boundary.
-/

open Matrix
open scoped BigOperators

namespace BoundaryFactorizationChallenge

abbrev Ray := ℤ × ℤ

def det (u v : Ray) : ℤ := u.1 * v.2 - u.2 * v.1

/-- The ordered rays, labelled interior centres, contraction order, and surviving origin. -/
structure Presentation where
  rays : List Ray
  labels : List Ray
  contractions : List Ray
  origin : Ray
  deriving DecidableEq

namespace Presentation

/-- The free generators are toric boundary components and interior exceptional classes. -/
abbrev Index (p : Presentation) := Fin p.rays.length ⊕ Fin p.labels.length

/-- Integer coefficients on the free generators, before the character quotient. -/
abbrev Free (p : Presentation) := p.Index → ℤ

/-- The primitive generator at a position in the supplied ray cycle. -/
def ray (p : Presentation) (i : Fin p.rays.length) : Ray := p.rays[i.val]

/-- The successor permutation of the supplied ray cycle. -/
def next (p : Presentation) := finRotate p.rays.length


/-- The retained rays in their original cycle order. -/
def remaining (p : Presentation) : List Ray :=
  p.rays.filter (fun u => !p.contractions.contains u)


/-- The retained rays starting at the specified origin. -/
def boundaryRays (p : Presentation) : List Ray :=
  p.remaining.rotate (p.remaining.idxOf p.origin)

/-- The integer bilinear form on the free toric and internal generators. -/
def gram (p : Presentation) : Matrix p.Index p.Index ℤ
  | .inl i, .inl j =>
    (if j = p.next i then 1 else 0) +
    (if j = p.next.symm i then 1 else 0) -
    (if i = j then det (p.ray (p.next.symm i)) (p.ray (p.next i)) else 0)
  | .inr i, .inr j => if i = j then -1 else 0
  | _, _ => 0

/-- The intersection pairing in the free generators. -/
def pairing (p : Presentation) : LinearMap.BilinForm ℤ p.Free :=
  p.gram.toBilin'

/-- The toric boundary generator of a ray. -/
def toric (p : Presentation) (u : Ray) : p.Free
  | .inl j => if p.ray j = u then 1 else 0
  | .inr _ => 0

/-- The interior exceptional generator with the specified label. -/
def exceptional (p : Presentation) (k : ℕ) : p.Free
  | .inl _ => 0
  | .inr i => if i.val = k then 1 else 0

/-- The strict boundary class after subtracting the labels supported on its ray. -/
def strict (p : Presentation) (u : Ray) : p.Free := fun
  | .inl j => p.toric u (.inl j)
  | .inr i => if p.labels[i.val] = u then -1 else 0

/-- Eliminate the first two toric coefficients by subtracting a character relation. -/
def reduce (p : Presentation) (x : p.Free) : p.Free :=
  let u := p.rays[0]?.getD (0, 0)
  let v := p.rays[1]?.getD (0, 0)
  let a := ∑ i : Fin p.rays.length, if i.val = 0 then x (.inl i) else 0
  let b := ∑ i : Fin p.rays.length, if i.val = 1 then x (.inl i) else 0
  fun
  | .inl i => x (.inl i) - (a * det (p.ray i) v + b * det u (p.ray i))
  | .inr i => x (.inr i)

/-- At each contraction, project along the current transform of its boundary class.
The second component records the squares of the successive centres, in reverse order. -/
def contraction (p : Presentation) : (p.Free → p.Free) × List ℤ :=
  p.contractions.foldl (fun (project, squares) u =>
    let C := project (p.strict u)
    (fun x => project x + p.pairing (project x) C • C, p.pairing C C :: squares)) (id, [])

/-- The canonical representative after taking the character quotient and contracting. -/
def project (p : Presentation) (x : p.Free) : p.Free :=
  p.reduce (p.contraction.1 x)

/-- The retained boundary class in cyclic order from the specified origin. -/
def boundary (p : Presentation) (i : Fin p.boundaryRays.length) : p.Free :=
  p.project (p.strict p.boundaryRays[i])

/-- The canonical class on the contracted lattice. -/
def canonical (p : Presentation) : p.Free :=
  -∑ i : Fin p.boundaryRays.length, p.boundary i

/-- A smooth complete fan with rank-two interior charges and a legal contraction sequence.
The winding condition counts the transitions from the lower half-plane, giving one full turn.
Adjacent determinant-one pairs already imply primitivity of every ray. -/
def Valid (p : Presentation) : Prop :=
  3 ≤ p.rays.length ∧ p.rays.Nodup ∧
  (∀ i, det (p.ray i) (p.ray (p.next i)) = 1) ∧
  ((Finset.univ : Finset (Fin p.rays.length)).filter fun i =>
    (p.ray i).2 < 0 ∧ 0 ≤ (p.ray (p.next i)).2).card = 1 ∧
  (∀ i : Fin p.labels.length, p.labels[i] ∈ p.rays) ∧
  (∃ i j : Fin p.labels.length, det p.labels[i] p.labels[j] ≠ 0) ∧
  p.contractions.Nodup ∧ (∀ i : Fin p.contractions.length, p.contractions[i] ∈ p.rays) ∧
  p.origin ∈ p.remaining ∧ p.contraction.2 = List.replicate p.contractions.length (-1)

instance (p : Presentation) : Decidable p.Valid := by
  unfold Valid
  letI : Decidable p.rays.Nodup := inferInstance
  letI : Decidable p.contractions.Nodup := inferInstance
  letI : Decidable (∀ i, det (p.ray i) (p.ray (p.next i)) = 1) := inferInstance
  letI : Decidable (∀ i : Fin p.labels.length, p.labels[i] ∈ p.rays) := inferInstance
  letI : Decidable (∃ i j : Fin p.labels.length, det p.labels[i] p.labels[j] ≠ 0) :=
    inferInstance
  letI : Decidable (∀ i : Fin p.contractions.length, p.contractions[i] ∈ p.rays) := inferInstance
  letI : Decidable (p.origin ∈ p.remaining) := inferInstance
  infer_instance

/-- The indices of retained boundary and projected interior classes. -/
abbrev Mark (p : Presentation) := Fin p.boundaryRays.length ⊕ Fin p.labels.length

/-- The lattice marks that generate the numerical monoid together with their dual cone. -/
def mark (p : Presentation) : p.Mark → p.Free
  | .inl i => p.boundary i
  | .inr i => p.project (p.exceptional i.val)

/-- The lattice monoid generated by the finite marks and their integral dual cone. -/
def numericalMonoid (p : Presentation) (x : p.Free) : Prop :=
  p.project x = x ∧ ∃ (y : p.Free) (n : p.Mark → ℕ),
    p.project y = y ∧ (∀ j, 0 ≤ p.pairing y (p.mark j)) ∧
      x = y + ∑ j, n j • p.mark j

/-- The positive-square classes oriented by the numerical monoid. -/
def positiveCone (p : Presentation) (x : p.Free) : Prop :=
  p.project x = x ∧ 0 < p.pairing x x ∧
    ∃ y, p.numericalMonoid y ∧ 0 < p.pairing y y ∧ 0 < p.pairing y x

/-- The numerical exceptional classes lying in the numerical monoid. -/
def positiveExceptional (p : Presentation) (x : p.Free) : Prop :=
  p.numericalMonoid x ∧ p.pairing x x = -1 ∧ p.pairing p.canonical x = -1

end Presentation

/-- Orientation is retained even when a reversal fixes every boundary vertex. -/
inductive Orientation
  | preserving
  | reversing
  deriving DecidableEq

/-- A signed cyclic correspondence with the shift stored in the source boundary. -/
structure Marking where
  orientation : Orientation
  shift : ℤ
  deriving DecidableEq

namespace Marking

/-- The marking on the identity word. -/
def identity : Marking := ⟨.preserving, 0⟩

/-- The integer sign of a directed correspondence. -/
def sign (m : Marking) : ℤ := if m.orientation = .preserving then 1 else -1

/-- Apply the marking to a target vertex, using the supplied boundary-size equality. -/
def index (m : Marking) {n k : ℕ} (size : k = n) (i : Fin k) : Fin n :=
  ⟨((m.sign * (i : ℤ) + m.shift) % (n : ℤ)).toNat, by
    subst n
    have positive : (0 : ℤ) < (k : ℤ) := by exact_mod_cast i.pos
    have nonneg := Int.emod_nonneg (m.sign * (i : ℤ) + m.shift) positive.ne'
    have bound := Int.emod_lt_of_pos (m.sign * (i : ℤ) + m.shift) positive
    exact_mod_cast (Int.toNat_of_nonneg nonneg).symm ▸ bound⟩

/-- A word from S to T followed by a word from T to U, in pullback order. -/
def comp (a b : Marking) (n : ℕ) : Marking :=
  ⟨if a.orientation = b.orientation then .preserving else .reversing,
    (a.shift + a.sign * b.shift) % (n : ℤ)⟩

end Marking

/-- The matrix acts on the canonical representatives in the ambient integer coordinates.
An inverse on these representatives is part of the mathematical input contract. -/
structure SignedIsometry (source target : Presentation) where
  pullback : Matrix source.Index target.Index ℤ
  marking : Marking
  boundarySize : target.boundaryRays.length = source.boundaryRays.length
  shiftRange : 0 ≤ marking.shift ∧ marking.shift < (source.boundaryRays.length : ℤ)
  normalized : ∀ x, pullback *ᵥ x = source.project (pullback *ᵥ target.project x)
  inverse : ∃ A : Matrix target.Index source.Index ℤ,
    (∀ x, pullback *ᵥ (A *ᵥ x) = source.project x) ∧
    (∀ y, A *ᵥ (pullback *ᵥ y) = target.project y)
  isometry : ∀ x y, source.pairing (pullback *ᵥ x) (pullback *ᵥ y) =
    target.pairing (target.project x) (target.project y)
  boundary : ∀ i : Fin target.boundaryRays.length,
    pullback *ᵥ target.boundary i =
      source.boundary (marking.index boundarySize i)

/-- Preservation of the integral positive cone and the positive numerical exceptional classes. -/
def SignedIsometry.Admissible {source target : Presentation} (g : SignedIsometry source target) : Prop :=
  ∀ x, target.project x = x →
    (target.positiveCone x ↔ source.positiveCone (g.pullback *ᵥ x)) ∧
    (target.positiveExceptional x ↔ source.positiveExceptional (g.pullback *ᵥ x))

/-- The elementary operations on marked fans, written in the current fan coordinates. -/
inductive Move
  | star (tail head : Ray)
  | unstar (ray : Ray)
  | mutate (label : ℕ)
  | reframe (firstColumn secondColumn : Ray)
  | relabel (newToOld : List ℕ)
  | reverseOrientation
  | rotateBoundary (shift : ℕ)
  | rotateRays (shift : ℕ)
  | reorderContractions (order : List Ray)

/-- A move or a word returns the endpoint and its entire signed integer pullback. -/
structure Transition (source : Presentation) where
  target : Presentation
  pullback : target.Free → source.Free
  marking : Marking

private def transition (source target : Presentation) (marking : Marking)
    (rayColumn : Ray → source.Free) (labelColumn : ℕ → source.Free) : Transition source :=
  ⟨target, fun x =>
    let A : Matrix source.Index target.Index ℤ := fun row col =>
      match col with
      | .inl j => rayColumn (target.ray j) row
      | .inr i => labelColumn i.val row
    source.project (A *ᵥ target.project x), marking⟩

private def reindex (p q : Presentation) (marking : Marking) : Transition p :=
  transition p q marking p.toric p.exceptional

private def Presentation.mapRays (p : Presentation) (f : Ray → Ray) : Presentation :=
  ⟨p.rays.map f, p.labels.map f, p.contractions.map f, f p.origin⟩

private def positiveDet (u v : Ray) : ℤ := max (det u v) 0

private def shear (v u : Ray) : Ray := u + positiveDet u v • v

private def unshear (v u : Ray) : Ray := u - positiveDet u v • v

private def fiber (p : Presentation) (v : Ray) : p.Free := fun
  | .inl i => positiveDet (p.ray i) v
  | .inr _ => 0

private def exchange (p : Presentation) (k : ℕ) : Option (Transition p) := do
  let v ← p.labels[k]?
  if !p.rays.contains (-v) then
    none
  else
    let moved := p.mapRays (shear v)
    let q := { moved with labels := moved.labels.set k (-v) }
    let E := p.exceptional k
    let F := fiber p v
    return transition p q .identity (fun u =>
      let old := unshear v u
      p.toric old + if old = v then -E else if old = -v then F - E else 0)
      (fun i => if i = k then F - E else p.exceptional i)

private def step (p : Presentation) : Move → Option (Transition p)
  | .star u v => do
    let j ← p.rays.idxOf? u
    let w ← p.rays[(j + 1) % p.rays.length]?
    let q := u + v
    if w != v || p.rays.contains q then
      none
    else
      return reindex p
        { p with
          rays := p.rays.take (j + 1) ++ q :: p.rays.drop (j + 1)
          contractions := q :: p.contractions } .identity
  | .unstar q => do
    let j ← p.rays.idxOf? q
    let u ← p.rays[(j + p.rays.length - 1) % p.rays.length]?
    let v ← p.rays[(j + 1) % p.rays.length]?
    if q ∉ p.contractions ∨ u + v ≠ q ∨ q ∈ p.labels then
      none
    else
      let target := { p with rays := p.rays.erase q, contractions := p.contractions.erase q }
      return transition p target .identity
        (fun w => p.toric w + if w = u ∨ w = v then p.toric q else 0) p.exceptional
  | .mutate k => exchange p k
  | .reframe a b =>
    if det a b = 1 then
      let q := p.mapRays (fun u => u.1 • a + u.2 • b)
      some (transition p q .identity (fun u => p.toric (det u b, det a u)) p.exceptional)
    else none
  | .relabel order => do
    if !(decide (order.Perm (List.range p.labels.length))) then
      none
    else
      let labels ← order.mapM (fun i => p.labels[i]?)
      return transition p { p with labels := labels } .identity p.toric
        (fun i => p.exceptional (order[i]?.getD p.labels.length))
  | .reverseOrientation =>
    let reflect : Ray → Ray := fun u => (u.1, -u.2)
    let moved := p.mapRays reflect
    let rays := match moved.rays with
      | [] => []
      | first :: rest => first :: rest.reverse
    let q := { moved with rays := rays }
    some (transition p q ⟨.reversing, 0⟩ (fun u => p.toric (reflect u)) p.exceptional)
  | .rotateBoundary shift => do
    let origin ← p.boundaryRays[shift]?
    return reindex p { p with origin := origin } ⟨.preserving, shift⟩
  | .rotateRays shift =>
    if shift < p.rays.length then
      some (reindex p { p with rays := p.rays.rotate shift } .identity)
    else none
  | .reorderContractions order =>
    if decide (order.Perm p.contractions) then
      some (reindex p { p with contractions := order } .identity)
    else none

/-- Replay is fixed by the challenge. It verifies each intermediate presentation and evaluates
the pullback by composing the displayed integer formulas. -/
def replay (source : Presentation) : List Move → Option (Transition source)
  | [] => if source.Valid then some ⟨source, source.project, .identity⟩ else none
  | move :: rest => do
    if ¬ source.Valid then
      none
    else
      let first ← step source move
      let tail ← replay first.target rest
      return ⟨tail.target, first.pullback ∘ tail.pullback,
        first.marking.comp tail.marking source.boundaryRays.length⟩

/-- Evaluation reaches the exact target and agrees on every lattice coordinate and on the
directed boundary marking. -/
def Realizes {source target : Presentation} (g : SignedIsometry source target) (word : List Move) :
    Prop :=
  ∃ result, replay source word = some result ∧ result.marking = g.marking ∧
    ∃ same : result.target = target,
      ∀ x : target.Free, result.pullback (same.symm ▸ x) = g.pullback *ᵥ x

/-- The lattice evaluation of finite legal words realizes every admissible signed boundary
isometry between the two specified presentations. -/
theorem exists_word_realizing {source target : Presentation} (hs : source.Valid) (ht : target.Valid)
    (g : SignedIsometry source target) (admissible : g.Admissible) :
    ∃ word : List Move, Realizes g word := by
  sorry

end BoundaryFactorizationChallenge
