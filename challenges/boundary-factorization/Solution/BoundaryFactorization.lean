/-
Copyright (c) 2026 The ClusterFactorization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ClusterFactorization contributors
-/
import Solution.Suppliers
import Mathlib.Algebra.Group.Submonoid.Finsupp
import ClusterFactorization
import ClusterFactorization.Combinatorics.Graph.Cycle.Erasure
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

end BoundaryFactorizationChallenge

/-! Coordinate comparison for the standalone boundary factorization statement. -/

namespace BoundaryFactorizationChallenge

open ClusterFactorization Matrix BoundaryFactorizationSolution

private theorem det_eq_rayDet (u v : Ray) : det u v = rayDet u v := by
  simp only [det, rayDet, Matrix.det_fin_two_of]
  ring

private theorem Presentation.smoothCycle_of_valid (p : Presentation) (valid : p.Valid) :
    IsSmoothCycle p.rays.toArray := by
  obtain ⟨size, _, adjacent, winding, _⟩ := valid
  refine Fan.isSmoothCycle_of_det_winding p.rays.toArray size ?_ winding
  intro i
  exact (det_eq_rayDet _ _).symm ▸ adjacent i

private abbrev Presentation.fan (p : Presentation) (valid : p.Valid) : Fan :=
  ⟨p.rays.toArray, p.smoothCycle_of_valid valid⟩


private theorem Presentation.pairing_eq_fullGram (p : Presentation) (valid : p.Valid) :
    p.pairing = ((p.fan valid).fullGram p.labels.length).toBilin' := by
  unfold Presentation.pairing
  apply congrArg Matrix.toBilin'
  funext i j
  rcases i with i | i <;> rcases j with j | j
  · let f := p.fan valid
    change (if j = p.next i then (1 : ℤ) else 0) +
      (if j = p.next.symm i then 1 else 0) -
      (if i = j then det (p.ray (p.next.symm i)) (p.ray (p.next i)) else 0) =
      (if j = p.next.symm i then 1 else 0) + (if j = p.next i then 1 else 0) -
      (if j = i then f.wallCoefficient i else 0)
    have wall : f.wallCoefficient i = rayDet (p.ray (p.next.symm i)) (p.ray (p.next i)) := rfl
    rw [wall, det_eq_rayDet]
    by_cases same : i = j
    · subst j
      simp only [ite_true, add_comm]
    · rw [ite_eq_right same, ite_eq_right (Ne.symm same), add_comm]
  · rfl
  · rfl
  · rfl

private theorem Presentation.expand_reduce (p : Presentation) (valid : p.Valid) (x : p.Free) :
    let f := p.fan valid
    f.expand p.labels.length (f.reduce p.labels.length x) = p.reduce x := by
  let f := p.fan valid
  have first : p.rays[0]?.getD (0, 0) = f.rays[f.first] := by
    have h : 0 < p.rays.length := by have := f.smoothCycle.three_le; change 3 ≤ p.rays.length at this; omega
    rw [List.getElem?_eq_getElem h]
    rfl
  have second : p.rays[1]?.getD (0, 0) = f.rays[f.second] := by
    have h : 1 < p.rays.length := by have := f.smoothCycle.three_le; change 3 ≤ p.rays.length at this; omega
    rw [List.getElem?_eq_getElem h]
    rfl
  have coefficient (j : Fin p.rays.length) :
      (∑ i : Fin p.rays.length, if i.val = j.val then x (.inl i) else 0) = x (.inl j) := by
    simp only [← Fin.ext_iff, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have a : (∑ i : Fin p.rays.length, if i.val = 0 then x (.inl i) else 0) = x (.inl f.first) :=
    coefficient f.first
  have b : (∑ i : Fin p.rays.length, if i.val = 1 then x (.inl i) else 0) = x (.inl f.second) :=
    coefficient f.second
  change f.expand p.labels.length (f.reduce p.labels.length x) = _
  funext i
  cases i with
  | inr i => rfl
  | inl i =>
    change f.expand _ (f.reduce _ x) (.inl i) =
      x (.inl i) - ((∑ j : Fin p.rays.length, if j.val = 0 then x (.inl j) else 0) *
        det f.rays[i] (p.rays[1]?.getD (0, 0)) +
      (∑ j : Fin p.rays.length, if j.val = 1 then x (.inl j) else 0) *
        det (p.rays[0]?.getD (0, 0)) f.rays[i])
    rw [first, second, a, b, det_eq_rayDet, det_eq_rayDet]
    dsimp only [Fan.expand, LinearMap.coe_mk, AddHom.coe_mk, Sum.elim_inl]
    split_ifs with large
    · simp only [Fan.reduce, LinearMap.coe_mk, AddHom.coe_mk, Sum.elim_inl]
      exact sub_sub _ _ _
    · have hdet := f.det_first_second
      have index : i = f.first ∨ i = f.second := by
        have h : i.val = 0 ∨ i.val = 1 := by omega
        exact h.imp Fin.ext Fin.ext
      rcases index with rfl | rfl <;> simp only [hdet, rayDet_self, mul_one, mul_zero, add_zero, zero_add, sub_self]


private theorem Presentation.pairing_reduce (p : Presentation) (valid : p.Valid) (x y : p.Free) :
    let f := p.fan valid
    p.pairing x y = (f.gram p.labels.length).toBilin'
      (f.reduce p.labels.length x) (f.reduce p.labels.length y) := by
  rw [p.pairing_eq_fullGram valid]
  exact (p.fan valid).fullGram_toBilin'_reduce _ x y


private structure Presentation.ValidData (p : Presentation) : Prop where
  labels : p.labels ⊆ p.rays
  rankTwo : ∃ u ∈ p.labels, ∃ v ∈ p.labels, det u v ≠ 0
  distinct : p.contractions.Nodup
  removed : p.contractions ⊆ p.rays
  origin : p.origin ∈ p.remaining
  squares : p.contraction.2 = List.replicate p.contractions.length (-1)

private theorem Presentation.validData (p : Presentation) (valid : p.Valid) : p.ValidData := by
  obtain ⟨_, _, _, _, labels, ⟨i, j, independent⟩, distinct, removed, origin, squares⟩ := valid
  have membership (list : List Ray) (included : ∀ i : Fin list.length, list[i] ∈ p.rays) :
      list ⊆ p.rays := by
    intro x h
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp h
    exact included ⟨k, hk⟩
  exact ⟨membership _ labels, ⟨p.labels[i], List.getElem_mem i.isLt,
    p.labels[j], List.getElem_mem j.isLt, independent⟩, distinct, membership _ removed, origin, squares⟩

private def Presentation.anchoredRays (p : Presentation) : List Ray :=
  p.rays.rotate (p.rays.idxOf p.origin)

private theorem Presentation.mem_remaining (p : Presentation) (u : Ray) :
    u ∈ p.remaining ↔ u ∈ p.rays ∧ u ∉ p.contractions := by
  simp [Presentation.remaining]

private theorem Presentation.origin_mem (p : Presentation) (valid : p.Valid) :
    p.origin ∈ p.rays ∧ p.origin ∉ p.contractions :=
  (p.mem_remaining p.origin).mp (p.validData valid).origin

private theorem Presentation.anchoredRays_cons (p : Presentation) (valid : p.Valid) :
    p.origin :: p.anchoredRays.tail = p.anchoredRays := by
  have shift := List.idxOf_lt_length_iff.mpr (p.origin_mem valid).1
  apply List.cons_head?_tail
  rw [Presentation.anchoredRays, List.head?_rotate shift, List.getElem?_eq_getElem shift, List.getElem_idxOf]
  rfl

private theorem Presentation.removed_subset_tail (p : Presentation) (valid : p.Valid) :
    p.contractions ⊆ p.anchoredRays.tail := by
  intro ray removed
  have mem : ray ∈ p.anchoredRays := List.mem_rotate.mpr ((p.validData valid).removed removed)
  rw [← p.anchoredRays_cons valid, List.mem_cons] at mem
  exact mem.resolve_left (fun eq => (p.origin_mem valid).2 (eq ▸ removed))

private theorem Presentation.remaining_count (p : Presentation) (valid : p.Valid) :
    p.rays.length = p.remaining.length + p.contractions.length := by
  have data := p.validData valid
  have distinct := (p.smoothCycle_of_valid valid).distinct
  change p.rays.Nodup at distinct
  have disjoint : List.Disjoint p.remaining p.contractions :=
    List.disjoint_left.mpr fun _ hr hc => ((p.mem_remaining _).mp hr).2 hc
  have remainingNodup : p.remaining.Nodup := List.filter_sublist.nodup distinct
  have perm : p.rays.Perm (p.remaining ++ p.contractions) := by
    apply (List.perm_ext_iff_of_nodup distinct (remainingNodup.append data.distinct disjoint)).mpr
    intro u
    rw [List.mem_append, p.mem_remaining]
    exact ⟨fun h => em (u ∈ p.contractions) |>.elim Or.inr (fun hc => Or.inl ⟨h, hc⟩),
      fun h => h.elim And.left (fun hc => data.removed hc)⟩
  simpa only [List.length_append] using perm.length_eq

private def Presentation.history (p : Presentation) (valid : p.Valid) :
    { h : Sigma (Boundary.History p.remaining.length) //
      h.1.vertices.length = p.rays.length } := by
  have tail : p.anchoredRays.tail.length + 1 = p.rays.length := by
    simpa only [List.length_cons, Presentation.anchoredRays, List.length_rotate] using
      congrArg List.length (p.anchoredRays_cons valid)
  have positive : 0 < p.remaining.length := List.length_pos_of_mem (p.validData valid).origin
  let h := Boundary.History.ofTailErasures positive p.contractions p.anchoredRays.tail
    (p.validData valid).distinct (p.removed_subset_tail valid) (tail.trans (p.remaining_count valid))
  exact ⟨h.val, h.property.trans tail⟩

private def Presentation.labelIndex (p : Presentation) (valid : p.Valid)
    (i : Fin p.labels.length) : Fin (p.fan valid).rays.size :=
  ⟨p.rays.idxOf p.labels[i], List.idxOf_lt_length_iff.mpr ((p.validData valid).labels (List.getElem_mem i.isLt))⟩

private abbrev Presentation.shape (p : Presentation) (valid : p.Valid) : PresentationShape :=
  let f := p.fan valid
  let h := p.history valid
  { fan := f
    labels := Array.ofFn (p.labelIndex valid)
    n := p.remaining.length
    cycle := h.val.1
    history := h.val.2
    cycle_length := h.property
    offset := ⟨p.rays.idxOf p.origin, List.idxOf_lt_length_iff.mpr (p.origin_mem valid).1⟩ }

private theorem Presentation.shape_labels_size (p : Presentation) (valid : p.Valid) :
    (p.shape valid).labels.size = p.labels.length := Array.size_ofFn

private theorem Presentation.shape_charge (p : Presentation) (valid : p.Valid) (i : Fin p.labels.length) :
    (p.shape valid).charge (finCongr (p.shape_labels_size valid).symm i) = p.labels[i] := by
  have bound : i.val < (Array.ofFn (p.labelIndex valid)).size := by
    simpa only [Array.size_ofFn] using i.isLt
  change (p.fan valid).rays[(Array.ofFn (p.labelIndex valid))[i.val]'bound] = _
  have index : (Array.ofFn (p.labelIndex valid))[i.val]'bound = p.labelIndex valid i := Array.getElem_ofFn _
  exact (congrArg (fun j : Fin (p.fan valid).rays.size => (p.fan valid).rays[j.val]'j.isLt) index).trans
    (List.getElem_idxOf _)

private theorem Presentation.shape_rankTwo (p : Presentation) (valid : p.Valid) :
    (p.shape valid).HasRankTwoCharges := by
  obtain ⟨u, hu, v, hv, independent⟩ := (p.validData valid).rankTwo
  obtain ⟨i, hi⟩ := List.mem_iff_get.mp hu
  obtain ⟨j, hj⟩ := List.mem_iff_get.mp hv
  refine ⟨finCongr (p.shape_labels_size valid).symm i, finCongr (p.shape_labels_size valid).symm j, ?_⟩
  rw [p.shape_charge valid, p.shape_charge valid, show p.labels[i] = u from hi,
    show p.labels[j] = v from hj, ← det_eq_rayDet]
  exact independent

private def Presentation.vertexRay (p : Presentation) (valid : p.Valid) :
    Fin (p.shape valid).cycle.vertices.length ↪ Ray where
  toFun i := (p.fan valid).rays[(p.shape valid).rayOfVertex i]
  inj' _ _ eq := (p.shape valid).rayOfVertex.injective ((p.fan valid).ray_index_injective eq)

private theorem Presentation.anchoredRays_vertexRay (p : Presentation) (valid : p.Valid)
    (i : Fin (p.shape valid).cycle.vertices.length) :
    p.anchoredRays[i.val]? = some (p.vertexRay valid i) := by
  have bound : i.val < p.rays.length := lt_of_lt_of_eq i.isLt (p.shape valid).cycle_length
  have position := (p.shape valid).rayOfVertex_val i
  change ((p.shape valid).rayOfVertex i).val = (i.val + p.rays.idxOf p.origin) % p.rays.length at position
  rw [Presentation.anchoredRays, List.getElem?_rotate bound, ← position, List.getElem?_eq_getElem]
  rfl

private theorem Presentation.shape_contractions (p : Presentation) (valid : p.Valid) :
    let s := p.shape valid
    List.Forall₂ (fun record ray => ∃ i : Fin s.cycle.vertices.length,
      (s.cycle.vertices.get i).id = record.insertedId ∧ p.vertexRay valid i = ray)
      s.history.reverseInsertions p.contractions := by
  have tail : p.anchoredRays.tail.length + 1 = p.rays.length := by
    simpa only [List.length_cons, Presentation.anchoredRays, List.length_rotate] using
      congrArg List.length (p.anchoredRays_cons valid)
  have positive : 0 < p.remaining.length := List.length_pos_of_mem (p.validData valid).origin
  have sequence := Boundary.History.ofTailErasures_labels positive p.origin p.contractions p.anchoredRays.tail
    (p.validData valid).distinct (p.removed_subset_tail valid) (tail.trans (p.remaining_count valid))
  apply List.Forall₂.imp _ sequence
  rintro record ray ⟨i, id, name⟩
  refine ⟨i, id, Option.some.inj ?_⟩
  rw [p.anchoredRays_cons valid] at name
  exact (p.anchoredRays_vertexRay valid i).symm.trans name

private def reindexCoefficients (f : Fan) {r s : ℕ} (same : r = s) :
    f.Generators r ≃ₗ[ℤ] f.Generators s := by
  subst s
  exact LinearEquiv.refl ℤ _

private def reindexReduced (f : Fan) {r s : ℕ} (same : r = s) :
    f.Coordinates r ≃ₗ[ℤ] f.Coordinates s := by
  subst s
  exact LinearEquiv.refl ℤ _

private theorem reindexCoefficients_inl (f : Fan) {r s : ℕ} (same : r = s)
    (x : f.Generators r) (j : Fin f.rays.size) :
    reindexCoefficients f same x (.inl j) = x (.inl j) := by
  subst s
  rfl

private theorem reindexCoefficients_inr (f : Fan) {r s : ℕ} (same : r = s)
    (x : f.Generators r) (j : Fin s) :
    reindexCoefficients f same x (.inr j) = x (.inr (finCongr same.symm j)) := by
  subst s
  rfl

private theorem reindexCoefficients_reduce (f : Fan) {r s : ℕ} (same : r = s)
    (x : f.Generators r) : f.reduce s (reindexCoefficients f same x) =
      reindexReduced f same (f.reduce r x) := by
  subst s
  rfl

private theorem reindexCoefficients_expand (f : Fan) {r s : ℕ} (same : r = s)
    (x : f.Coordinates r) : f.expand s (reindexReduced f same x) =
      reindexCoefficients f same (f.expand r x) := by
  subst s
  rfl

private theorem reindexReduced_pairing (f : Fan) {r s : ℕ} (same : r = s)
    (x y : f.Coordinates r) :
    (f.gram s).toBilin' (reindexReduced f same x) (reindexReduced f same y) =
      (f.gram r).toBilin' x y := by
  subst s
  rfl

private abbrev Presentation.labelCount (p : Presentation) (valid : p.Valid) :
    p.labels.length = (p.shape valid).labels.size := (p.shape_labels_size valid).symm

private def Presentation.auxiliaryCoordinates (p : Presentation) (valid : p.Valid) :
    p.Free →ₗ[ℤ] (p.shape valid).LatticeCoordinates :=
  (reindexReduced (p.fan valid) (p.labelCount valid)).toLinearMap.comp ((p.fan valid).reduce p.labels.length)

private def Presentation.auxiliaryRepresentative (p : Presentation) (valid : p.Valid) :
    (p.shape valid).LatticeCoordinates →ₗ[ℤ] p.Free :=
  ((p.fan valid).expand p.labels.length).comp
    (reindexReduced (p.fan valid) (p.labelCount valid)).symm.toLinearMap

private theorem Presentation.auxiliaryCoordinates_representative (p : Presentation) (valid : p.Valid)
    (x : (p.shape valid).LatticeCoordinates) :
    p.auxiliaryCoordinates valid (p.auxiliaryRepresentative valid x) = x := by
  let f := p.fan valid
  let e := reindexReduced f (p.labelCount valid)
  change e (f.reduce _ (f.expand _ (e.symm x))) = x
  rw [Fan.reduce_expand, LinearEquiv.apply_symm_apply]

private theorem Presentation.auxiliaryRepresentative_coordinates (p : Presentation) (valid : p.Valid)
    (x : p.Free) : p.auxiliaryRepresentative valid (p.auxiliaryCoordinates valid x) = p.reduce x := by
  let f := p.fan valid
  let e := reindexReduced f (p.labelCount valid)
  change f.expand _ (e.symm (e (f.reduce _ x))) = _
  rw [LinearEquiv.symm_apply_apply]
  exact p.expand_reduce valid x

private theorem Presentation.auxiliary_pairing (p : Presentation) (valid : p.Valid) (x y : p.Free) :
    let s := p.shape valid
    (s.fan.gram s.labels.size).toBilin' (p.auxiliaryCoordinates valid x) (p.auxiliaryCoordinates valid y) =
      p.pairing x y := by
  exact (reindexReduced_pairing (p.fan valid) (p.labelCount valid) _ _).trans (p.pairing_reduce valid x y).symm

private theorem Presentation.auxiliary_strict (p : Presentation) (valid : p.Valid)
    (i : Fin (p.fan valid).rays.size) :
    p.auxiliaryCoordinates valid (p.strict (p.ray i)) = (p.shape valid).boundaryClass i := by
  let s := p.shape valid
  change p.auxiliaryCoordinates valid (p.strict (p.ray i)) = s.boundaryClass i
  rw [s.boundaryClass_eq_reduce]
  change reindexReduced (p.fan valid) (p.labelCount valid) ((p.fan valid).reduce _ _) = _
  rw [← reindexCoefficients_reduce]
  apply congrArg ((p.fan valid).reduce s.labels.size)
  funext k
  rcases k with j | j
  · rw [reindexCoefficients_inl]
    change (if p.ray j = p.ray i then (1 : ℤ) else 0) = (Pi.single i 1 : Fin (p.fan valid).rays.size → ℤ) j
    have condition : p.ray j = p.ray i ↔ j = i := (p.fan valid).ray_index_injective.eq_iff
    simp only [Pi.single_apply, condition]
  · rw [reindexCoefficients_inr]
    let k := finCongr (p.shape_labels_size valid) j
    have old := p.shape_charge valid k
    rw [show finCongr (p.shape_labels_size valid).symm k = j from
      (finCongr (p.shape_labels_size valid)).symm_apply_apply j] at old
    have index : p.labels[k] = p.ray i ↔ s.labels[j] = i := by
      rw [← old]
      exact (p.fan valid).ray_index_injective.eq_iff
    change (if p.labels[k] = p.ray i then (-1 : ℤ) else 0) =
      (if s.labels[j] = i then -1 else 0)
    simp only [index]

/-- The state transformation already used in the submitted contraction check. -/
private def Presentation.removeBoundary (p : Presentation) (P : p.Free → p.Free) (ray : Ray) :
    p.Free → p.Free :=
  fun x => P x + p.pairing (P x) (P (p.strict ray)) • P (p.strict ray)

private def Presentation.checkRemoval (p : Presentation) (state : (p.Free → p.Free) × List ℤ) (ray : Ray) :
    (p.Free → p.Free) × List ℤ :=
  (p.removeBoundary state.1 ray, p.pairing (state.1 (p.strict ray)) (state.1 (p.strict ray)) :: state.2)

private theorem Presentation.checkRemoval_accumulate (p : Presentation) (rays : List Ray)
    (P : p.Free → p.Free) (acc : List ℤ) :
    rays.foldl p.checkRemoval (P, acc) =
      let out := rays.foldl p.checkRemoval (P, [])
      (out.1, out.2 ++ acc) := by
  induction rays generalizing P acc with
  | nil => rfl
  | cons ray rest ih =>
    let Q := p.removeBoundary P ray
    let q := p.pairing (P (p.strict ray)) (P (p.strict ray))
    change rest.foldl p.checkRemoval (Q, q :: acc) =
      ((rest.foldl p.checkRemoval (Q, [q])).1, (rest.foldl p.checkRemoval (Q, [q])).2 ++ acc)
    rw [ih Q (q :: acc), ih Q [q]]
    simp only [List.append_assoc, List.singleton_append]

private inductive ProjectionTrace (p : Presentation) :
    List Ray → (p.Free → p.Free) → (p.Free → p.Free) → List p.Free → Prop
  | nil (P : p.Free → p.Free) : ProjectionTrace p [] P P []
  | cons {rays P Q centers} (ray : Ray)
      (square : p.pairing (P (p.strict ray)) (P (p.strict ray)) = -1)
      (tail : ProjectionTrace p rays (p.removeBoundary P ray) Q centers) :
      ProjectionTrace p (ray :: rays) P Q (P (p.strict ray) :: centers)

private theorem ProjectionTrace.of_check (p : Presentation) (rays : List Ray)
    (P : p.Free → p.Free) (checked : (rays.foldl p.checkRemoval (P, [])).2 = List.replicate rays.length (-1)) :
    ∃ centers, ProjectionTrace p rays P (rays.foldl p.checkRemoval (P, [])).1 centers := by
  induction rays generalizing P with
  | nil => exact ⟨[], .nil P⟩
  | cons ray rays ih =>
    let C := P (p.strict ray)
    let q := p.pairing C C
    let Q := p.removeBoundary P ray
    change (rays.foldl p.checkRemoval (Q, [q])).2 = List.replicate (rays.length + 1) (-1) at checked
    rw [p.checkRemoval_accumulate, List.replicate_succ'] at checked
    obtain ⟨rest, last⟩ := List.append_inj' checked (by rfl : [q].length = [-1].length)
    obtain ⟨centers, tail⟩ := ih Q rest
    rw [List.foldl_cons, show p.checkRemoval (P, []) ray = (Q, [q]) from rfl, p.checkRemoval_accumulate]
    exact ⟨_, .cons ray (List.cons.inj last).1 tail⟩

private theorem ProjectionTrace.projected {p : Presentation} {rays P Q centers}
    (trace : ProjectionTrace p rays P Q centers) {M : Type*} [AddCommGroup M] [Module ℤ M]
    (A : p.Free →ₗ[ℤ] M) (B : LinearMap.BilinForm ℤ M)
    (pairing : ∀ x y, B (A x) (A y) = p.pairing x y) (x : p.Free) :
    A (Q x) = (centers.map A).foldl (fun x c => x + B x c • c) (A (P x)) := by
  induction trace with
  | nil => rfl
  | cons ray _ _ ih =>
    rw [List.map_cons, List.foldl_cons, ih]
    congr 1
    simp only [Presentation.removeBoundary, map_add, map_zsmul, pairing]

private theorem Presentation.projectionTrace (p : Presentation) (valid : p.Valid) :
    ∃ centers, ProjectionTrace p p.contractions id p.contraction.1 centers :=
  ProjectionTrace.of_check p p.contractions id (p.validData valid).squares

section

open ClusterFactorization.Boundary

variable {m : ℕ}

private def namedVertices (cycle : Cycle m) (name : Fin cycle.vertices.length ↪ Ray) :
    List (ℕ × Ray) :=
  (List.finRange cycle.vertices.length).map (fun i => ((cycle.vertices.get i).id, name i))

private def nameBeforeInsert (cycle : Cycle m) (lower : m ≤ cycle.vertices.length)
    (edge : Fin cycle.vertices.length) (name : Fin (cycle.subdivide lower edge).vertices.length ↪ Ray) :
    Fin cycle.vertices.length ↪ Ray :=
  ⟨fun i => name (cycle.subdivideLift lower edge i),
    fun _ _ eq => Fin.succAbove_right_inj.mp ((finCongr (cycle.length_subdivide lower edge).symm).injective
      (name.injective eq))⟩

private theorem subdivideLift_ne (cycle : Cycle m) (lower : m ≤ cycle.vertices.length)
    (edge i : Fin cycle.vertices.length) :
    cycle.subdivideLift lower edge i ≠ cycle.subdivideInserted lower edge :=
  fun eq => Fin.succAbove_ne _ _ ((finCongr (cycle.length_subdivide lower edge).symm).injective eq)

private theorem subdivide_cases (cycle : Cycle m) (lower : m ≤ cycle.vertices.length)
    (edge : Fin cycle.vertices.length) (i : Fin (cycle.subdivide lower edge).vertices.length) :
    i = cycle.subdivideInserted lower edge ∨ ∃ j, cycle.subdivideLift lower edge j = i := by
  let resize := finCongr (cycle.length_subdivide lower edge)
  by_cases inserted : resize i = edge.succ
  · exact Or.inl (resize.eq_symm_apply.mpr inserted)
  · obtain ⟨j, lifted⟩ := Fin.exists_succAbove_eq inserted
    exact Or.inr ⟨j, (resize.eq_symm_apply.mpr lifted.symm).symm⟩

private theorem inserted_vertex_id (cycle : Cycle m) (lower : m ≤ cycle.vertices.length)
    (edge : Fin cycle.vertices.length) :
    ((cycle.subdivide lower edge).vertices.get (cycle.subdivideInserted lower edge)).id =
      cycle.vertices.length := by
  have value : (cycle.insertedVertex edge).id = cycle.vertices.length := by rw [Cycle.insertedVertex_eq]
  exact (congrArg Vertex.id (cycle.subdivide_get_inserted lower edge)).trans value

private theorem namedVertices_insert (cycle : Cycle m) (lower : m ≤ cycle.vertices.length)
    (edge : Fin cycle.vertices.length) (name : Fin (cycle.subdivide lower edge).vertices.length ↪ Ray) :
    namedVertices (cycle.subdivide lower edge) name =
      (namedVertices cycle (nameBeforeInsert cycle lower edge name)).insertIdx
        (edge.val + 1) (cycle.vertices.length, name (cycle.subdivideInserted lower edge)) := by
  unfold namedVertices
  rw [cycle.map_subdivide lower edge]
  have old :
      ((List.finRange cycle.vertices.length).map
        (fun i => (((cycle.subdivide lower edge).vertices.get (cycle.subdivideLift lower edge i)).id,
          name (cycle.subdivideLift lower edge i)))) =
      (List.finRange cycle.vertices.length).map (fun i => ((cycle.vertices.get i).id,
        nameBeforeInsert cycle lower edge name i)) := by
    apply List.map_congr_left
    intro i _
    exact congrArg (fun v => (v.id, name (cycle.subdivideLift lower edge i)))
      (cycle.subdivide_get_lift lower edge i)
  rw [old, inserted_vertex_id]

private theorem filter_insertIdx_of_false {A : Type*} (test : A → Bool) (x : A)
    (no : test x = false) (values : List A) (i : ℕ) :
    (values.insertIdx i x).filter test = values.filter test := by
  induction i generalizing values with
  | zero => simp [no]
  | succ i ih =>
    cases values with
    | nil => simp
    | cons y values =>
      rw [List.insertIdx_succ_cons, List.filter_cons, ih, List.filter_cons]

private theorem namedVertices_insert_filter (cycle : Cycle m) (lower : m ≤ cycle.vertices.length)
    (edge : Fin cycle.vertices.length) (name : Fin (cycle.subdivide lower edge).vertices.length ↪ Ray)
    (keep : ℕ × Ray → Bool)
    (inserted : keep (cycle.vertices.length, name (cycle.subdivideInserted lower edge)) = false)
    (survives : ∀ i, keep ((cycle.vertices.get i).id, name (cycle.subdivideLift lower edge i)) = true) :
    (namedVertices (cycle.subdivide lower edge) name).filter keep =
      namedVertices cycle (nameBeforeInsert cycle lower edge name) := by
  rw [namedVertices_insert, filter_insertIdx_of_false _ _ inserted]
  apply List.filter_eq_self.mpr
  intro v mem
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp mem
  exact survives i

private theorem vertex_id_lt (cycle : Cycle m) (i : Fin cycle.vertices.length) :
    (cycle.vertices.get i).id < cycle.vertices.length :=
  cycle.ids_lt _ (List.getElem_mem i.isLt)

private theorem lift_cyclic_intersection (cycle : Cycle m) (lower : m ≤ cycle.vertices.length)
    (edge i : Fin cycle.vertices.length) :
    cyclePairing (cycle.subdivide lower edge).vertices.length
      (cycle.subdivideLift lower edge i) (cycle.subdivideInserted lower edge) =
      (if i = edge then 1 else 0) + (if i = finRotate _ edge then 1 else 0) :=
  (cyclePairing_cast (cycle.length_subdivide lower edge).symm _ _).trans
    (cyclePairing_subdivide_inserted edge i)


private theorem orthogonalStep_pairing {M : Type*} [AddCommGroup M] [Module ℤ M]
    (B : LinearMap.BilinForm ℤ M) (symmetry : B.IsSymm) (c x y : M) (square : B c c = -1) :
    B (x + B x c • c) (y + B y c • c) = B x y + B x c * B y c := by
  simp only [map_add, map_zsmul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
    symmetry.eq c y, square]
  ring

private theorem contractStep_named_pairing (p : Presentation) (symmetry : p.pairing.IsSymm)
    (cycle : Cycle m) (lower : m ≤ cycle.vertices.length) (edge : Fin cycle.vertices.length)
    (name : Fin (cycle.subdivide lower edge).vertices.length ↪ Ray)
    (P : p.Free → p.Free)
    (square : p.pairing (P (p.strict (name (cycle.subdivideInserted lower edge))))
      (P (p.strict (name (cycle.subdivideInserted lower edge)))) = -1)
    (incidence : ∀ i j, i ≠ j →
      p.pairing (P (p.strict (name i))) (P (p.strict (name j))) = cyclePairing _ i j)
    (i j : Fin cycle.vertices.length) (different : i ≠ j) :
    let next := p.removeBoundary P (name (cycle.subdivideInserted lower edge))
    let before := nameBeforeInsert cycle lower edge name
    p.pairing (next (p.strict (before i))) (next (p.strict (before j))) = cyclePairing _ i j := by
  let resize := finCongr (cycle.length_subdivide lower edge).symm
  have nextIncidence (i j : Fin (cycle.vertices.length + 1)) (different : i ≠ j) :
      p.pairing (P (p.strict (name (resize i)))) (P (p.strict (name (resize j)))) =
        cyclePairing _ i j :=
    (incidence _ _ (fun eq => different (resize.injective eq))).trans
      (cyclePairing_cast (cycle.length_subdivide lower edge).symm i j)
  dsimp only [Presentation.removeBoundary, nameBeforeInsert, Function.Embedding.coeFn_mk]
  rw [orthogonalStep_pairing _ symmetry _ _ _ square]
  change p.pairing (P (p.strict (name (resize (edge.succ.succAbove i)))))
      (P (p.strict (name (resize (edge.succ.succAbove j))))) +
      p.pairing (P (p.strict (name (resize (edge.succ.succAbove i))))) (P (p.strict (name (resize edge.succ)))) *
      p.pairing (P (p.strict (name (resize (edge.succ.succAbove j))))) (P (p.strict (name (resize edge.succ)))) = _
  rw [nextIncidence _ _ (fun same => different (Fin.succAbove_right_inj.mp same)),
    nextIncidence _ _ (Fin.succAbove_ne _ _), nextIncidence _ _ (Fin.succAbove_ne _ _)]
  exact cyclePairing_subdivide_lift_ne edge different

private def classesByName (p : Presentation) (shape : PresentationShape)
    (A : p.Free →ₗ[ℤ] shape.LatticeCoordinates) (P : p.Free → p.Free) (names : List (ℕ × Ray)) :
    List (ℕ × shape.LatticeCoordinates) :=
  names.map (fun v => (v.1, A (P (p.strict v.2))))

private def namesMatch {cycle : Cycle m} (name : Fin cycle.vertices.length ↪ Ray)
    (records : List Insertion) (labels : List Ray) : Prop :=
  List.Forall₂ (fun step label => ∃ i : Fin cycle.vertices.length,
    (cycle.vertices.get i).id = step.insertedId ∧ name i = label) records labels

private theorem trace_of_named_history (p : Presentation) (shape : PresentationShape)
    (A : p.Free →ₗ[ℤ] shape.LatticeCoordinates)
    (pairing : ∀ x y, (shape.fan.gram shape.labels.size).toBilin' (A x) (A y) = p.pairing x y)
    (symmetry : p.pairing.IsSymm) {cycle : Cycle m} (history : History m cycle)
    (name : Fin cycle.vertices.length ↪ Ray) (labels : List Ray) (P Q : p.Free → p.Free) (centers : List p.Free)
    (ordered : namesMatch name history.reverseInsertions labels)
    (projected : ProjectionTrace p labels P Q centers)
    (incidence : ∀ i j, i ≠ j → p.pairing (P (p.strict (name i))) (P (p.strict (name j))) = cyclePairing _ i j) :
    ∃ removed,
      ContractionTrace shape history.reverseInsertions (classesByName p shape A P (namedVertices cycle name))
        (classesByName p shape A Q ((namedVertices cycle name).filter (fun v => v.2 ∉ labels))) removed ∧
      removed.map Prod.snd = centers.map A := by
  induction history generalizing P Q centers labels with
  | initial positive =>
    have empty : labels = [] := List.forall₂_nil_left_iff.mp (by simpa only [namesMatch,
      History.reverseInsertions_initial] using ordered)
    subst labels
    cases projected
    simpa only [History.reverseInsertions_initial, List.not_mem_nil, not_false_eq_true,
      decide_true, List.filter_true, List.map_nil] using
      (show ∃ removed, ContractionTrace shape [] (classesByName p shape A P (namedVertices _ name))
          (classesByName p shape A P (namedVertices _ name)) removed ∧ removed.map Prod.snd = [] from
        ⟨[], .nil _, rfl⟩)
  | @insert cycle history lower edge ih =>
    let ins := Insertion.mk cycle.vertices[edge].id cycle.vertices[finRotate _ edge].id cycle.vertices.length
    let new := cycle.subdivide lower edge
    let inserted := cycle.subdivideInserted lower edge
    let before := nameBeforeInsert cycle lower edge name
    let lift := cycle.subdivideLift lower edge
    unfold namesMatch at ordered
    rw [History.reverseInsertions_insert] at ordered
    obtain ⟨first, rest, ⟨position, positionId, positionName⟩, restNames, rfl⟩ :=
      List.forall₂_cons_left_iff.mp ordered
    have firstName : name inserted = first := by
      rcases subdivide_cases cycle lower edge position with hit | ⟨j, atOld⟩
      · exact (congrArg name hit.symm).trans positionName
      · have smaller := vertex_id_lt cycle j
        have same : (new.vertices.get (lift j)).id = (cycle.vertices.get j).id :=
          congrArg Vertex.id (cycle.subdivide_get_lift lower edge j)
        have bad : (cycle.vertices.get j).id = cycle.vertices.length :=
          same.symm.trans ((congrArg (fun k => (new.vertices.get k).id) atOld).trans positionId)
        exact (smaller.ne bad).elim
    have laterIds : List.Forall₂ (fun step label => step.insertedId < cycle.vertices.length ∧
        ∃ i : Fin new.vertices.length, (new.vertices.get i).id = step.insertedId ∧ name i = label)
        history.reverseInsertions rest :=
      (List.forall₂_and_left ..).mpr
        ⟨fun _ mem => history.reverseInsertions_id_lt mem, restNames⟩
    have later : namesMatch before history.reverseInsertions rest := by
      apply List.Forall₂.imp _ laterIds
      rintro step label ⟨old, j, id, same⟩
      rcases subdivide_cases cycle lower edge j with hit | ⟨i, pos⟩
      · have value := inserted_vertex_id cycle lower edge
        have bad : step.insertedId = cycle.vertices.length := id.symm.trans (by simpa only [hit] using value)
        exact (old.ne bad).elim
      · refine ⟨i, ?_, ?_⟩
        · have hLift : (new.vertices.get (lift i)).id = (cycle.vertices.get i).id :=
            congrArg Vertex.id (cycle.subdivide_get_lift lower edge i)
          exact hLift.symm.trans ((congrArg (fun k => (new.vertices.get k).id) pos).trans id)
        · exact (congrArg name pos).trans same
    have erasedIds :
        (namedVertices new name).filter (fun v => v.1 != ins.insertedId) = namedVertices cycle before := by
      apply namedVertices_insert_filter
      · simp [ins]
      · intro i
        exact bne_iff_ne.mpr (vertex_id_lt cycle i).ne

    have erasedNames :
        (namedVertices new name).filter (fun v => v.2 != first) = namedVertices cycle before := by
      apply namedVertices_insert_filter
      · simp [← firstName, inserted]
      · intro i
        exact bne_iff_ne.mpr (fun eq => subdivideLift_ne cycle lower edge i (name.injective (eq.trans firstName.symm)))
    have survivors :
        (namedVertices cycle before).filter (fun v => v.2 ∉ rest) =
          (namedVertices new name).filter (fun v => v.2 ∉ first :: rest) := by
      rw [← erasedNames, List.filter_filter]
      congr 1
      funext v
      apply Bool.eq_iff_iff.mpr
      simp [List.mem_cons, and_comm]

    cases projected with
    | cons ray square tail =>
      let next := p.removeBoundary P first
      have next_pairing (i j : Fin cycle.vertices.length) (different : i ≠ j) :
          p.pairing (next (p.strict (before i))) (next (p.strict (before j))) = cyclePairing _ i j := by
        have squared := square
        rw [← firstName] at squared
        have result := contractStep_named_pairing p symmetry cycle lower edge name P squared incidence i j different
        change p.pairing (p.removeBoundary P (name inserted) (p.strict (before i)))
          (p.removeBoundary P (name inserted) (p.strict (before j))) = _ at result
        rw [firstName] at result
        exact result
      obtain ⟨removed, trace, comparison⟩ := ih before rest next Q _ later tail next_pairing
      have updated :
          (((classesByName p shape A P (namedVertices new name)).filter (fun v => v.1 != ins.insertedId)).map
            (fun v => (v.1, v.2 + (shape.fan.gram shape.labels.size).toBilin' v.2 (A (P (p.strict first))) • A (P (p.strict first))))) =
          classesByName p shape A next (namedVertices cycle before) := by
        unfold classesByName
        rw [List.filter_map]
        change (((namedVertices new name).filter (fun v => v.1 != ins.insertedId)).map _).map _ = _
        rw [erasedIds, List.map_map]
        apply List.map_congr_left
        intro v _
        change (v.1, A (P (p.strict v.2)) + (shape.fan.gram shape.labels.size).toBilin' (A (P (p.strict v.2))) (A (P (p.strict first))) • A (P (p.strict first))) =
          (v.1, A (p.removeBoundary P first (p.strict v.2)))
        rw [pairing, Presentation.removeBoundary, map_add, map_smul]
      have head_mem : (ins.insertedId, A (P (p.strict first))) ∈ classesByName p shape A P (namedVertices new name) := by
        apply List.mem_map.mpr
        refine ⟨(ins.insertedId, first), ?_, rfl⟩
        apply List.mem_map.mpr
        refine ⟨inserted, List.mem_finRange _, ?_⟩
        exact Prod.ext (inserted_vertex_id cycle lower edge) firstName
      have step_incidence (v) (mem : v ∈ classesByName p shape A P (namedVertices new name))
          (distinct : v.1 ≠ ins.insertedId) :
          (shape.fan.gram shape.labels.size).toBilin' v.2 (A (P (p.strict first))) = ins.expectedIntersection v.1 := by
        obtain ⟨entry, he, rfl⟩ := List.mem_map.mp mem
        obtain ⟨i, _, rfl⟩ := List.mem_map.mp he
        rcases subdivide_cases cycle lower edge i with hit | ⟨j, pos⟩
        · exact (distinct (by simpa only [hit] using inserted_vertex_id cycle lower edge)).elim
        · change (shape.fan.gram shape.labels.size).toBilin' (A (P (p.strict (name i)))) (A (P (p.strict first))) =
            ins.expectedIntersection ((new.vertices.get i).id)
          have separates : i ≠ inserted := fun eq => subdivideLift_ne cycle lower edge j (pos.trans eq)
          rw [pairing, ← firstName, incidence i inserted separates, ← pos]
          change cyclePairing _ (lift j) inserted = _
          rw [lift_cyclic_intersection, show (new.vertices.get (lift j)).id = (cycle.vertices.get j).id from
            congrArg Vertex.id (cycle.subdivide_get_lift lower edge j)]
          have test (k : Fin cycle.vertices.length) :
              (cycle.vertices.get j).id = (cycle.vertices.get k).id ↔ j = k := by
            constructor
            · intro eq
              apply Fin.ext
              exact cycle.distinct_ids.eq_of_getElem_eq (by simp) (by simp) (by simpa using eq)
            · rintro rfl; rfl
          change (if j = edge then (1 : ℤ) else 0) + (if j = finRotate _ edge then 1 else 0) =
            (if (cycle.vertices.get j).id = (cycle.vertices.get edge).id then 1 else 0) +
              (if (cycle.vertices.get j).id = (cycle.vertices.get (finRotate _ edge)).id then 1 else 0)
          simp only [test]

      rw [← updated, survivors] at trace
      refine ⟨(ins.insertedId, A (P (p.strict first))) :: removed, ?_, ?_⟩
      · rw [history.reverseInsertions_insert]
        exact .cons _ head_mem ((pairing _ _).trans square) step_incidence trace
      · simp only [List.map_cons, comparison]

private theorem Presentation.pairing_symm (p : Presentation) (valid : p.Valid) :
    p.pairing.IsSymm := by
  rw [p.pairing_eq_fullGram valid]
  exact Matrix.isSymm_toBilin'_iff_isSymm.mpr ((p.fan valid).fullGram_isSymm _)

private theorem Presentation.initialPairing (p : Presentation) (valid : p.Valid)
    (i j : Fin (p.shape valid).cycle.vertices.length) (different : i ≠ j) :
    p.pairing (p.strict (p.vertexRay valid i)) (p.strict (p.vertexRay valid j)) =
      cyclePairing _ i j := by
  let s := p.shape valid
  let e := s.rayOfVertex
  change p.pairing (p.strict (p.ray (e i))) (p.strict (p.ray (e j))) = _
  rw [← p.auxiliary_pairing valid, p.auxiliary_strict, p.auxiliary_strict]
  rw [s.boundaryClass_pairing_ne (fun eq => different (e.injective eq)), cyclePairing_ne different]
  have preceding : e j = (finRotate s.fan.rays.size).symm (e i) ↔ i = finRotate _ j := by
    rw [Equiv.eq_symm_apply, ← s.rayOfVertex_succ, e.injective.eq_iff, eq_comm]
  have following : e j = finRotate s.fan.rays.size (e i) ↔ j = finRotate _ i := by
    rw [← s.rayOfVertex_succ, e.injective.eq_iff]
  simp only [preceding, following]

private theorem Presentation.initialClasses (p : Presentation) (valid : p.Valid) :
    let s := p.shape valid
    classesByName p s (p.auxiliaryCoordinates valid) id (namedVertices s.cycle (p.vertexRay valid)) =
      s.markedBoundaryClasses := by
  dsimp only [classesByName, namedVertices, PresentationShape.markedBoundaryClasses]
  rw [List.map_map]
  apply List.map_congr_left
  intro i _
  exact Prod.ext rfl (p.auxiliary_strict valid _)

private theorem orthogonalFold_eq_sum {M : Type*} [AddCommGroup M] [Module ℤ M]
    (B : LinearMap.BilinForm ℤ M) (list : List M)
    (orthogonal : list.Pairwise fun x y => B x y = 0) (x : M) :
    list.foldl (fun x c => x + B x c • c) x = x + (list.map (fun c => B x c • c)).sum := by
  induction list generalizing x with
  | nil => simp
  | cons c tail ih =>
    obtain ⟨head, pairs⟩ := List.pairwise_cons.mp orthogonal
    rw [List.foldl_cons, ih pairs, List.map_cons, List.sum_cons, add_assoc]
    simp only [add_right_inj]
    congr 1
    apply List.map_congr_left
    intro q hq
    simp only [map_add, LinearMap.add_apply, map_zsmul, LinearMap.smul_apply,
      head q hq, smul_zero, add_zero]

private theorem Presentation.coordinateWitness (p : Presentation) (valid : p.Valid) :
    let s := p.shape valid
    ∃ (d : ℕ) (C : Coordinates s d), coordinates s = .ok ⟨d, C⟩ ∧
      (∀ x, p.auxiliaryCoordinates valid (p.contraction.1 x) =
        C.embedding (C.projection (p.auxiliaryCoordinates valid x))) ∧
      C.boundaryClasses = classesByName p s (p.auxiliaryCoordinates valid) p.contraction.1
        ((namedVertices s.cycle (p.vertexRay valid)).filter (fun v => v.2 ∉ p.contractions)) := by
  let s := p.shape valid
  let A := p.auxiliaryCoordinates valid
  let B := (s.fan.gram s.labels.size).toBilin'
  obtain ⟨centers, execution⟩ := p.projectionTrace valid
  obtain ⟨removed, trace, images⟩ := trace_of_named_history p s A
    (p.auxiliary_pairing valid) (p.pairing_symm valid) s.history (p.vertexRay valid)
    p.contractions id p.contraction.1 centers (p.shape_contractions valid)
    execution (p.initialPairing valid)
  rw [p.initialClasses valid] at trace
  obtain ⟨d, C, ok, boundary, exceptions⟩ := coordinates_of_trace trace
  refine ⟨d, C, ok, fun x => ?_, boundary⟩
  have Bsymm := Matrix.isSymm_toBilin'_iff_isSymm.mpr (s.fan.gram_isSymm s.labels.size)
  have orthogonal := C.exceptional_pairs
  rw [exceptions, List.pairwise_reverse] at orthogonal
  have pairs : (removed.map Prod.snd).Pairwise fun y z => B y z = 0 := by
    rw [List.pairwise_map]
    exact orthogonal.imp (fun h => (Bsymm.eq _ _).trans h)
  have fold := execution.projected A B (p.auxiliary_pairing valid) x
  change A (p.contraction.1 x) =
    (centers.map A).foldl (fun x c => x + B x c • c) (A x) at fold
  rw [← images, orthogonalFold_eq_sum B _ pairs] at fold
  rw [fold, C.decomposition, exceptions, List.map_reverse, List.sum_reverse, List.map_map]
  rfl

private def Presentation.coordinateResult (p : Presentation) (valid : p.Valid) :
    { C : Σ d, Coordinates (p.shape valid) d // coordinates (p.shape valid) = .ok C } :=
  match checked : coordinates (p.shape valid) with
  | .ok C => ⟨C, rfl⟩
  | .error err => False.elim (by
    obtain ⟨d, C, existsResult, _⟩ := p.coordinateWitness valid
    rw [checked] at existsResult
    cases existsResult)

private abbrev Presentation.validated (p : Presentation) (valid : p.Valid) : ValidatedPresentation :=
  let C := p.coordinateResult valid
  ⟨p.shape valid, C.val.1, C.val.2, C.property, p.shape_rankTwo valid⟩

private theorem Presentation.projectedCoordinates (p : Presentation) (valid : p.Valid) (x : p.Free) :
    let C := (p.validated valid).contracted
    p.auxiliaryCoordinates valid (p.contraction.1 x) =
      C.embedding (C.projection (p.auxiliaryCoordinates valid x)) := by
  obtain ⟨d, C, checked, aligned, _⟩ := p.coordinateWitness valid
  have same := Except.ok.inj ((p.coordinateResult valid).property.symm.trans checked)
  change p.auxiliaryCoordinates valid (p.contraction.1 x) =
    (p.coordinateResult valid).val.2.embedding ((p.coordinateResult valid).val.2.projection
      (p.auxiliaryCoordinates valid x))
  rw [same]
  exact aligned x

private def Presentation.toLattice (p : Presentation) (valid : p.Valid) :
    p.Free →ₗ[ℤ] (Fin (p.validated valid).rank → ℤ) :=
  (p.validated valid).contracted.projection.comp (p.auxiliaryCoordinates valid)

private def Presentation.fromLattice (p : Presentation) (valid : p.Valid) :
    (Fin (p.validated valid).rank → ℤ) →ₗ[ℤ] p.Free :=
  (p.auxiliaryRepresentative valid).comp (p.validated valid).contracted.embedding

private theorem Presentation.toLattice_fromLattice (p : Presentation) (valid : p.Valid)
    (x : Fin (p.validated valid).rank → ℤ) : p.toLattice valid (p.fromLattice valid x) = x := by
  let C := (p.validated valid).contracted
  change C.projection (p.auxiliaryCoordinates valid (p.auxiliaryRepresentative valid (C.embedding x))) = x
  rw [p.auxiliaryCoordinates_representative, C.project_embed]

private theorem Presentation.fromLattice_toLattice (p : Presentation) (valid : p.Valid)
    (x : p.Free) : p.fromLattice valid (p.toLattice valid x) = p.project x := by
  let C := (p.validated valid).contracted
  change p.auxiliaryRepresentative valid (C.embedding (C.projection (p.auxiliaryCoordinates valid x))) =
    p.reduce (p.contraction.1 x)
  rw [← p.projectedCoordinates valid x, p.auxiliaryRepresentative_coordinates]

private theorem Presentation.fromLattice_pairing (p : Presentation) (valid : p.Valid)
    (x y : Fin (p.validated valid).rank → ℤ) :
    p.pairing (p.fromLattice valid x) (p.fromLattice valid y) = (p.validated valid).contracted.gram.toBilin' x y := by
  let C := (p.validated valid).contracted
  rw [← p.auxiliary_pairing valid]
  change ((p.validated valid).shape.fan.gram (p.validated valid).shape.labels.size).toBilin'
    (p.auxiliaryCoordinates valid (p.auxiliaryRepresentative valid (C.embedding x)))
    (p.auxiliaryCoordinates valid (p.auxiliaryRepresentative valid (C.embedding y))) = _
  rw [p.auxiliaryCoordinates_representative, p.auxiliaryCoordinates_representative]
  exact C.pairing x y

private theorem Presentation.toLattice_project (p : Presentation) (valid : p.Valid)
    (x : p.Free) : p.toLattice valid (p.project x) = p.toLattice valid x := by
  rw [← p.fromLattice_toLattice valid x, p.toLattice_fromLattice]

private theorem Presentation.project_fromLattice (p : Presentation) (valid : p.Valid)
    (x : Fin (p.validated valid).rank → ℤ) : p.project (p.fromLattice valid x) = p.fromLattice valid x := by
  rw [← p.fromLattice_toLattice valid, p.toLattice_fromLattice]

private theorem Presentation.fromLattice_injective (p : Presentation) (valid : p.Valid) :
    Function.Injective (p.fromLattice valid) :=
  (show Function.LeftInverse (p.toLattice valid) (p.fromLattice valid) from
    p.toLattice_fromLattice valid).injective

/-- Moving a retained vertex to the front commutes with erasing the other vertices. -/
private theorem filter_rotate_anchor {A : Type*} [BEq A] [LawfulBEq A]
    (l : List A) (a : A) (keep : A → Bool) (mem : a ∈ l) (kept : keep a = true) :
    (l.rotate (l.idxOf a)).filter keep = (l.filter keep).rotate ((l.filter keep).idxOf a) := by
  let k := l.idxOf a
  let lead := l.take k
  let suffix := l.drop (k + 1)
  have bound : k < l.length := List.idxOf_lt_length_iff.mpr mem
  have dropped : l.drop k = a :: suffix := by
    rw [List.drop_eq_getElem_cons bound, List.getElem_idxOf bound]
  have no : a ∉ lead := fun h => (Nat.lt_irrefl k) ((List.mem_take_iff_idxOf_lt mem).mp h)
  have rotated : l.rotate k = (a :: suffix) ++ lead := by
    rw [List.rotate_eq_drop_append_take bound.le, dropped]
  have filtered : l.filter keep = lead.filter keep ++ a :: suffix.filter keep := by
    have split : lead ++ l.drop k = l := List.take_append_drop k l
    rw [← split, List.filter_append, dropped, List.filter_cons, kept]
    rfl
  have index : (l.filter keep).idxOf a = (lead.filter keep).length := by
    have absent : a ∉ lead.filter keep := fun h => no (List.mem_filter.mp h).1
    rw [filtered, List.idxOf_append_of_notMem absent, List.idxOf_cons_self, add_zero]
  rw [rotated, List.filter_append, List.filter_cons, kept, index, filtered, List.rotate_append_length_eq]
  rfl

private theorem Presentation.names_eq_anchoredRays (p : Presentation) (valid : p.Valid) :
    (namedVertices (p.shape valid).cycle (p.vertexRay valid)).map Prod.snd = p.anchoredRays := by
  let cycle := (p.shape valid).cycle
  let name := p.vertexRay valid
  change (namedVertices cycle name).map Prod.snd = _
  unfold namedVertices
  rw [List.map_map]
  apply List.ext_getElem
  · simp only [List.length_map, List.length_finRange, Presentation.anchoredRays, List.length_rotate]
    exact (p.shape valid).cycle_length
  · intro j hj hj'
    have h : j < cycle.vertices.length := by simpa only [List.length_map, List.length_finRange] using hj
    rw [List.getElem_map, List.getElem_finRange]
    have atRay := p.anchoredRays_vertexRay valid ⟨j, h⟩
    rw [List.getElem?_eq_getElem hj'] at atRay
    exact (Option.some.inj atRay).symm

private theorem Presentation.retainedNames (p : Presentation) (valid : p.Valid) :
    (((namedVertices (p.shape valid).cycle (p.vertexRay valid)).filter
      (fun v => v.2 ∉ p.contractions)).map Prod.snd) = p.boundaryRays := by
  have eq := p.names_eq_anchoredRays valid
  let keep := fun ray => !p.contractions.contains ray
  have filtered :
      ((namedVertices (p.shape valid).cycle (p.vertexRay valid)).filter
        (fun v => v.2 ∉ p.contractions)).map Prod.snd =
      p.anchoredRays.filter keep := by
    rw [← eq, List.filter_map]
    congr 2
  rw [filtered]
  exact filter_rotate_anchor p.rays p.origin keep (p.origin_mem valid).1
    (by simpa [keep] using (p.origin_mem valid).2)

private theorem Presentation.retainedCoordinates (p : Presentation) (valid : p.Valid) :
    let C := (p.validated valid).contracted
    List.ofFn (C.embedding ∘ C.boundaryAt) =
      p.boundaryRays.map (fun ray => p.auxiliaryCoordinates valid (p.contraction.1 (p.strict ray))) := by
  let result := p.coordinateResult valid
  let A := p.auxiliaryCoordinates valid
  let f := fun ray => A (p.contraction.1 (p.strict ray))
  obtain ⟨d, C, checked, _, boundary⟩ := p.coordinateWitness valid
  have same := Except.ok.inj (result.property.symm.trans checked)
  change List.ofFn (result.val.2.embedding ∘ result.val.2.boundaryAt) = _
  rw [same, ← coordinates_boundaryClasses_eq_ofFn checked, boundary]
  unfold classesByName
  rw [List.map_map, ← p.retainedNames valid, List.map_map]
  rfl

private theorem Presentation.fromLattice_boundary (p : Presentation) (valid : p.Valid)
    (i : Fin (p.validated valid).shape.n) :
    p.fromLattice valid ((p.validated valid).contracted.boundaryAt i) =
      p.boundary ⟨i.val, by rw [Presentation.boundaryRays, List.length_rotate]; exact i.isLt⟩ := by
  let C := (p.validated valid).contracted
  let A := p.auxiliaryCoordinates valid
  have bound : i.val < p.boundaryRays.length := by
    rw [Presentation.boundaryRays, List.length_rotate]
    exact i.isLt
  have component := congrArg (fun l : List (p.shape valid).LatticeCoordinates => l[i.val]?)
    (p.retainedCoordinates valid)
  change (List.ofFn (C.embedding ∘ C.boundaryAt))[i.val]? =
    (p.boundaryRays.map (fun ray => A (p.contraction.1 (p.strict ray))))[i.val]? at component
  have left : (List.ofFn (C.embedding ∘ C.boundaryAt))[i.val]? = some (C.embedding (C.boundaryAt i)) := by
    rw [List.getElem?_eq_getElem (by simpa only [List.length_ofFn] using i.isLt), List.getElem_ofFn]
    rfl
  rw [left, List.getElem?_map, List.getElem?_eq_getElem bound, Option.map_some] at component
  change p.auxiliaryRepresentative valid (C.embedding (C.boundaryAt i)) =
    p.project (p.strict (p.boundaryRays[i.val]'bound))
  rw [Option.some.inj component, p.auxiliaryRepresentative_coordinates]
  rfl

private theorem Presentation.boundaryCount (p : Presentation) (valid : p.Valid) :
    p.boundaryRays.length = (p.validated valid).shape.n := by
  exact List.length_rotate _ _

private theorem Presentation.auxiliary_exceptional (p : Presentation) (valid : p.Valid)
    (i : Fin p.labels.length) :
    p.auxiliaryCoordinates valid (p.exceptional i.val) = (p.shape valid).exceptional (finCongr (p.labelCount valid) i) := by
  let f := p.fan valid
  have asUnit : p.exceptional i.val = Pi.single (.inr i) (1 : ℤ) := by
    funext j
    rcases j with j | j
    · simp [Presentation.exceptional]
    · simp [Presentation.exceptional, Pi.single_apply, Fin.ext_iff]
  have rename {r t : ℕ} (same : r = t) (k : Fin r) :
      reindexReduced f same (Pi.single (.inr k) (1 : ℤ)) = Pi.single (.inr (finCongr same k)) 1 := by
    subst t
    rfl
  change reindexReduced f (p.labelCount valid) (f.reduce _ (p.exceptional i.val)) = _
  rw [asUnit, Fan.reduce_exceptional_unit]
  exact rename _ i

private theorem Presentation.fromLattice_exceptional (p : Presentation) (valid : p.Valid)
    (i : Fin p.labels.length) :
    p.fromLattice valid ((p.validated valid).contracted.projection
      ((p.shape valid).exceptional (finCongr (p.labelCount valid) i))) = p.project (p.exceptional i.val) := by
  rw [← p.auxiliary_exceptional valid i]
  exact p.fromLattice_toLattice valid _

private theorem Presentation.markBoundaryCount (p : Presentation) (valid : p.Valid) :
    p.boundaryRays.length = (p.validated valid).contracted.boundary.length := by
  have length := congrArg List.length (coordinates_boundary_eq (p.validated valid).contraction_eq)
  simp only [List.length_map, List.length_finRange] at length
  exact (p.boundaryCount valid).trans length.symm

private def Presentation.markIndex (p : Presentation) (valid : p.Valid) :
    p.Mark ≃ Fin (p.validated valid).contracted.boundary.length ⊕ Fin (p.shape valid).labels.size :=
  (finCongr (p.markBoundaryCount valid)).sumCongr (finCongr (p.labelCount valid))

private theorem Presentation.fromLattice_mark (p : Presentation) (valid : p.Valid)
    (j : p.Mark) :
    p.fromLattice valid ((p.validated valid).contracted.latticeMark (p.markIndex valid j)) = p.mark j := by
  let C := (p.validated valid).contracted
  rcases j with i | i
  · let atList := finCongr (p.markBoundaryCount valid) i
    have entry : C.boundaryAt (finCongr (p.boundaryCount valid) i) =
        (C.boundary[atList.val]'atList.isLt).2 := by
      change (C.boundary[i.val]?.getD (i.val, 0)).2 = _
      have bound : i.val < C.boundary.length := atList.isLt
      rw [List.getElem?_eq_getElem bound, Option.getD_some]
      rfl
    change p.fromLattice valid (C.boundary[atList.val]'atList.isLt).2 = p.boundary i
    rw [← entry]
    exact p.fromLattice_boundary valid _
  · exact p.fromLattice_exceptional valid i

private theorem Presentation.fromLattice_canonical (p : Presentation) (valid : p.Valid) :
    p.fromLattice valid (-(p.validated valid).boundarySum) = p.canonical := by
  rw [map_neg, ValidatedPresentation.boundarySum, map_sum, Presentation.canonical]
  congr 1
  let e := finCongr (p.boundaryCount valid)
  rw [← e.sum_comp (fun j => p.fromLattice valid ((p.validated valid).contracted.boundaryAt j))]
  simp only [p.fromLattice_boundary, e, finCongr_apply, Fin.val_cast]

private theorem Presentation.numericalMonoid_fromLattice (p : Presentation) (valid : p.Valid)
    (x : Fin (p.validated valid).rank → ℤ) :
    p.numericalMonoid (p.fromLattice valid x) ↔ x ∈ (p.validated valid).contracted.numericalMonoid := by
  let C := (p.validated valid).contracted
  let F := p.fromLattice valid
  let B := C.gram.toBilin'
  let mark := C.latticeMark ∘ p.markIndex valid
  have marks : Set.range mark = Set.range C.latticeMark :=
    (p.markIndex valid).surjective.range_comp _
  have named (j : p.Mark) : F (mark j) = p.mark j := p.fromLattice_mark valid j
  have dual (y : Fin (p.validated valid).rank → ℤ) :
      y ∈ (PointedCone.dual B.flip (Set.range mark)).toAddSubmonoid ↔
        ∀ j, 0 ≤ p.pairing (F y) (p.mark j) := by
    change (∀ z ∈ Set.range mark, 0 ≤ B y z) ↔ _
    rw [Set.forall_mem_range]
    have pair (j : p.Mark) : p.pairing (F y) (p.mark j) = B y (mark j) := by
      rw [← named]
      exact p.fromLattice_pairing valid y (mark j)
    simp only [pair]
  change p.numericalMonoid (F x) ↔ x ∈ C.numericalMonoid
  rw [Coordinates.numericalMonoid, Lattice.numericalMonoid, ← marks, AddSubmonoid.mem_sup]
  constructor
  · rintro ⟨_, y, n, fixed, nonnegative, formula⟩
    let coordinate := p.toLattice valid y
    have rep : F coordinate = y := (p.fromLattice_toLattice valid y).trans fixed
    refine ⟨∑ j, n j • mark j, AddSubmonoid.mem_closure_range_iff_of_fintype.mpr ⟨n, rfl⟩,
      coordinate, (dual coordinate).mpr (rep.symm ▸ nonnegative), ?_⟩
    apply p.fromLattice_injective valid
    change F (_ + coordinate) = _
    rw [map_add, map_sum, rep, formula, add_comm]
    simp only [map_nsmul, named]
  · rintro ⟨combination, generated, y, positive, rfl⟩
    obtain ⟨n, rfl⟩ := AddSubmonoid.mem_closure_range_iff_of_fintype.mp generated
    refine ⟨p.project_fromLattice valid _, F y, n, p.project_fromLattice valid _, (dual y).mp positive, ?_⟩
    rw [map_add, map_sum, add_comm]
    simp only [map_nsmul, named]

private theorem Presentation.positiveCone_fromLattice (p : Presentation) (valid : p.Valid)
    (x : Fin (p.validated valid).rank → ℤ) :
    p.positiveCone (p.fromLattice valid x) ↔ x ∈ (p.validated valid).positiveCone := by
  let C := (p.validated valid).contracted
  let B := C.gram.toBilin'
  let F := p.fromLattice valid
  have square (y) : p.pairing (F y) (F y) = B y y := p.fromLattice_pairing valid y y
  have cross (y) : p.pairing (F y) (F x) = B y x := p.fromLattice_pairing valid y x
  change p.positiveCone (F x) ↔ 0 < B x x ∧ ∃ y ∈ C.numericalMonoid, 0 < B y y ∧ 0 < B y x
  constructor
  · rintro ⟨_, positive, y, member, squared, orientation⟩
    let u := p.toLattice valid y
    have fixed : p.project y = y := member.1
    have rep : F u = y := (p.fromLattice_toLattice valid y).trans fixed
    refine ⟨(square x) ▸ positive, u, (p.numericalMonoid_fromLattice valid u).mp (rep.symm ▸ member), ?_, ?_⟩
    · exact (square u) ▸ (rep.symm ▸ squared)
    · exact (cross u) ▸ (rep.symm ▸ orientation)
  · rintro ⟨positive, y, member, squared, orientation⟩
    exact ⟨p.project_fromLattice valid x, (square x).symm ▸ positive, F y,
      (p.numericalMonoid_fromLattice valid y).mpr member, (square y).symm ▸ squared,
      (cross y).symm ▸ orientation⟩

private theorem Presentation.positiveExceptional_fromLattice (p : Presentation) (valid : p.Valid)
    (x : Fin (p.validated valid).rank → ℤ) :
    p.positiveExceptional (p.fromLattice valid x) ↔ x ∈ (p.validated valid).positiveNumericalExceptionals := by
  let s := p.validated valid
  let C := s.contracted
  let F := p.fromLattice valid
  have square : p.pairing (F x) (F x) = C.gram.toBilin' x x := p.fromLattice_pairing valid x x
  have canonical : p.pairing p.canonical (F x) = C.gram.toBilin' (-s.boundarySum) x := by
    rw [← p.fromLattice_canonical valid]
    exact p.fromLattice_pairing valid _ x
  change p.numericalMonoid (F x) ∧ p.pairing (F x) (F x) = -1 ∧ p.pairing p.canonical (F x) = -1 ↔
    C.gram.toBilin' x x = -1 ∧ C.gram.toBilin' (-s.boundarySum) x = -1 ∧ x ∈ C.numericalMonoid
  rw [square, canonical, p.numericalMonoid_fromLattice valid]
  exact ⟨fun h => ⟨h.2.1, h.2.2, h.1⟩, fun h => ⟨h.2.2, h.1, h.2.1⟩⟩

open scoped Fin.IntCast Fin.NatCast in
private def Marking.toBoundary (m : Marking) {n : ℕ} (positive : 0 < n) :
    BoundaryMarking n :=
  letI : NeZero n := ⟨positive.ne'⟩
  ⟨match m.orientation with | .preserving => .preserving | .reversing => .reversing, (m.shift : Fin n)⟩

open scoped Fin.CommRing Fin.IntCast Fin.NatCast in
private theorem Marking.toBoundary_vertices (m : Marking) {n : ℕ} (positive : 0 < n) (i : Fin n) :
    ((m.toBoundary positive).vertices i).val = (m.index rfl i).val := by
  let : NeZero n := ⟨positive.ne'⟩
  let t : Fin n := (m.shift : Fin n)
  have iCast : ((i.val : ℤ) : Fin n) = i := by
    apply Fin.ext
    rw [Fin.val_intCast, Int.emod_eq_of_lt (by omega) (by exact_mod_cast i.isLt)]
    rfl
  change ((m.toBoundary positive).vertices i).val =
    (((m.sign * (i.val : ℤ) + m.shift) % (n : ℤ)).toNat)
  rw [← Fin.val_intCast]
  apply congrArg Fin.val
  cases orientation : m.orientation
  · have marked : m.toBoundary positive = ⟨.preserving, t⟩ := by simp [Marking.toBoundary, orientation, t]
    rw [marked, BoundaryMarking.vertices_preserving]
    simp only [Marking.sign, orientation, ite_true, one_mul, Int.cast_add, iCast, t]
  · have marked : m.toBoundary positive = ⟨.reversing, t⟩ := by simp [Marking.toBoundary, orientation, t]
    rw [marked, BoundaryMarking.vertices_reversing]
    simp only [Marking.sign, orientation, reduceCtorEq, ite_false, neg_one_mul, Int.cast_add, Int.cast_neg, iCast, t]

variable {source target : Presentation} (g : SignedIsometry source target)
  (hs : source.Valid) (ht : target.Valid)

private def SignedIsometry.toLatticeMap :
    (Fin (target.validated ht).rank → ℤ) →ₗ[ℤ] (Fin (source.validated hs).rank → ℤ) :=
  (source.toLattice hs).comp (g.pullback.toLin'.comp (target.fromLattice ht))

include hs in
private theorem SignedIsometry.project_pullback (x : target.Free) :
    source.project (g.pullback *ᵥ x) = g.pullback *ᵥ x := by
  have idempotent : ∀ y, source.project (source.project y) = source.project y := by
    intro y
    rw [← source.fromLattice_toLattice hs y, source.project_fromLattice]
  conv_lhs => rw [g.normalized x, idempotent]
  exact (g.normalized x).symm

include hs in
private theorem SignedIsometry.pullback_project (x : target.Free) :
    g.pullback *ᵥ target.project x = g.pullback *ᵥ x := by
  rw [g.normalized x, g.project_pullback hs]

private theorem SignedIsometry.fromLattice_map (x : Fin (target.validated ht).rank → ℤ) :
    source.fromLattice hs (g.toLatticeMap hs ht x) = g.pullback *ᵥ target.fromLattice ht x := by
  change source.fromLattice hs (source.toLattice hs (g.pullback.toLin' (target.fromLattice ht x))) = _
  rw [source.fromLattice_toLattice, Matrix.toLin'_apply, g.project_pullback hs]

private theorem SignedIsometry.latticeIsometry_exists :
    ∃ L : (Fin (target.validated ht).rank → ℤ) ≃ₗ[ℤ] (Fin (source.validated hs).rank → ℤ),
      L.toLinearMap = g.toLatticeMap hs ht := by
  obtain ⟨A, right, left⟩ := g.inverse
  let R := (target.toLattice ht).comp (A.toLin'.comp (source.fromLattice hs))
  let L := g.toLatticeMap hs ht
  have rightInv : LinearMap.comp L R = LinearMap.id := by
    apply LinearMap.ext
    intro x
    apply source.fromLattice_injective hs
    change source.fromLattice hs (g.toLatticeMap hs ht (R x)) = source.fromLattice hs x
    rw [g.fromLattice_map]
    change g.pullback *ᵥ (target.fromLattice ht (target.toLattice ht (A.toLin' (source.fromLattice hs x)))) = _
    rw [target.fromLattice_toLattice, Matrix.toLin'_apply, g.pullback_project hs,
      right, source.project_fromLattice]
  have leftInv : LinearMap.comp R L = LinearMap.id := by
    apply LinearMap.ext
    intro x
    change target.toLattice ht (A.toLin' (source.fromLattice hs (g.toLatticeMap hs ht x))) = x
    rw [Matrix.toLin'_apply, g.fromLattice_map, left, target.toLattice_project, target.toLattice_fromLattice]
  exact ⟨LinearEquiv.ofLinearMap L R rightInv leftInv, rfl⟩

include g in
private theorem SignedIsometry.latticeRank :
    (target.validated ht).rank = (source.validated hs).rank := by
  obtain ⟨L, _⟩ := g.latticeIsometry_exists hs ht
  simpa using L.finrank_eq

include g in
private theorem SignedIsometry.latticeBoundarySize :
    (target.validated ht).shape.n = (source.validated hs).shape.n := by
  have size := g.boundarySize
  exact (target.boundaryCount ht).symm.trans (size.trans (source.boundaryCount hs))

private def SignedIsometry.latticeMarking : BoundaryMarking (source.validated hs).shape.n :=
  g.marking.toBoundary (source.validated hs).shape.history.base_pos

private theorem SignedIsometry.latticeMap_pairing (x y : Fin (target.validated ht).rank → ℤ) :
    (source.validated hs).contracted.gram.toBilin' (g.toLatticeMap hs ht x) (g.toLatticeMap hs ht y) =
      (target.validated ht).contracted.gram.toBilin' x y := by
  rw [← source.fromLattice_pairing, g.fromLattice_map, g.fromLattice_map, g.isometry,
    target.project_fromLattice, target.project_fromLattice, target.fromLattice_pairing]

private theorem SignedIsometry.latticeMap_boundary (j : Fin (target.validated ht).shape.n) :
    g.toLatticeMap hs ht ((target.validated ht).contracted.boundaryAt j) =
      (source.validated hs).contracted.boundaryAt ((g.latticeMarking hs).vertices (finCongr (g.latticeBoundarySize hs ht) j)) := by
  apply source.fromLattice_injective hs
  rw [g.fromLattice_map, target.fromLattice_boundary, source.fromLattice_boundary]
  let i := finCongr (target.boundaryCount ht).symm j
  change g.pullback *ᵥ target.boundary i = _
  rw [g.boundary]
  apply congrArg source.boundary
  apply Fin.ext
  have index := g.marking.toBoundary_vertices (source.validated hs).shape.history.base_pos
    (finCongr (g.latticeBoundarySize hs ht) j)
  change ((g.latticeMarking hs).vertices (finCongr (g.latticeBoundarySize hs ht) j)).val = _ at index
  rw [index]
  simp only [Marking.index, finCongr_apply, Fin.val_cast, Presentation.boundaryRays, List.length_rotate, i]
  rfl

private def SignedIsometry.latticeRaw : RawInput :=
  let S := source.validated hs
  let T := target.validated ht
  let reindex := LinearEquiv.piCongrLeft' ℤ (fun _ => ℤ) (finCongr (g.latticeRank hs ht))
  let square := (g.toLatticeMap hs ht).comp reindex.symm.toLinearMap
  let mark := g.latticeMarking hs
  ⟨S.shape.toRaw, T.shape.toRaw, matrixRows (LinearMap.cachedMatrix square).toMatrix,
    mark.orientation.sign, mark.shift.val⟩

private structure Translation (input : StructuralInput) : Prop where
  source_eq : input.source = source.validated hs
  target_eq : input.target = target.validated ht
  marking_eq : HEq input.marking (g.latticeMarking hs)
  action_eq : HEq input.pullbackEquiv.toLinearMap (g.toLatticeMap hs ht)

private theorem SignedIsometry.translation_exists :
    ∃ input : StructuralInput, Translation g hs ht input ∧ input.toRaw = g.latticeRaw hs ht := by
  obtain ⟨L, hL⟩ := g.latticeIsometry_exists hs ht
  let S := source.validated hs
  let T := target.validated ht
  let rank := g.latticeRank hs ht
  let size := g.latticeBoundarySize hs ht
  let mark := g.latticeMarking hs
  have pairing : ∀ x y, S.contracted.gram.toBilin' (L x) (L y) = T.contracted.gram.toBilin' x y := by
    intro x y
    change S.contracted.gram.toBilin' (L.toLinearMap x) (L.toLinearMap y) = _
    rw [hL]
    exact g.latticeMap_pairing hs ht x y
  have boundary : ∀ j, L (T.contracted.boundaryAt j) =
      S.contracted.boundaryAt (mark.vertices (finCongr size j)) := by
    intro j
    change L.toLinearMap (T.contracted.boundaryAt j) = _
    rw [hL]
    exact g.latticeMap_boundary hs ht j
  let input := StructuralInput.ofLinearEquiv S T rank size mark L pairing boundary
  have action : input.pullbackEquiv = L :=
    StructuralInput.ofLinearEquiv_pullbackEquiv
  have mapAction : HEq input.pullbackEquiv.toLinearMap (g.toLatticeMap hs ht) :=
    heq_of_eq ((congrArg LinearEquiv.toLinearMap action).trans hL)
  refine ⟨input, ⟨rfl, rfl, HEq.rfl, mapAction⟩, ?_⟩
  let reindex := LinearEquiv.piCongrLeft' ℤ (fun _ => ℤ) (finCongr rank)
  have matrix : (reindex.symm.trans L).toLinearMap = (g.toLatticeMap hs ht).comp reindex.symm.toLinearMap := by
    apply LinearMap.ext
    intro x
    change L.toLinearMap (reindex.symm x) = _
    rw [hL]
    rfl
  change RawInput.mk S.shape.toRaw T.shape.toRaw
    (matrixRows (LinearMap.cachedMatrix (reindex.symm.trans L).toLinearMap).toMatrix)
    mark.orientation.sign mark.shift.val = g.latticeRaw hs ht
  rw [matrix]
  rfl

private def SignedIsometry.translate :
    { input : StructuralInput // Translation g hs ht input } := by
  let raw := g.latticeRaw hs ht
  have existsInput : ∃ input : StructuralInput, raw.validateStructure = .ok input ∧ Translation g hs ht input := by
    obtain ⟨input, proof, serialization⟩ := g.translation_exists hs ht
    refine ⟨input, ?_, proof⟩
    change (g.latticeRaw hs ht).validateStructure = .ok input
    rw [← serialization]
    exact input.validate_toRaw
  match checked : raw.validateStructure with
  | .error e => exact False.elim (by
      obtain ⟨input, ok, _⟩ := existsInput
      rw [checked] at ok
      cases ok)
  | .ok input =>
    refine ⟨input, ?_⟩
    obtain ⟨other, ok, property⟩ := existsInput
    rw [checked] at ok
    exact Except.ok.inj ok ▸ property

private theorem SignedIsometry.translated_admissibility (admissible : g.Admissible)
    {input : StructuralInput} (translated : Translation g hs ht input) : input.Admissible := by
  have acceptable (x : Fin (target.validated ht).rank → ℤ) :=
    admissible (target.fromLattice ht x) (target.project_fromLattice ht x)
  have cone (x : Fin (target.validated ht).rank → ℤ) :
      x ∈ (target.validated ht).positiveCone ↔ g.toLatticeMap hs ht x ∈ (source.validated hs).positiveCone := by
    rw [← target.positiveCone_fromLattice ht, ← source.positiveCone_fromLattice hs, g.fromLattice_map]
    exact (acceptable x).1
  have exceptional (x : Fin (target.validated ht).rank → ℤ) :
      x ∈ (target.validated ht).positiveNumericalExceptionals ↔
        g.toLatticeMap hs ht x ∈ (source.validated hs).positiveNumericalExceptionals := by
    rw [← target.positiveExceptional_fromLattice ht, ← source.positiveExceptional_fromLattice hs, g.fromLattice_map]
    exact (acceptable x).2
  apply StructuralInput.admissible_of_mem
  · have forward : ∀ (T S : ValidatedPresentation)
        (e : (Fin T.rank → ℤ) ≃ₗ[ℤ] Fin S.rank → ℤ),
        T = target.validated ht → S = source.validated hs →
         HEq e.toLinearMap (g.toLatticeMap hs ht) →
          ∀ x, x ∈ T.positiveCone ↔ e x ∈ S.positiveCone := by
      intro T S e ht hs aligned x
      subst T
      subst S
      change _ ↔ e.toLinearMap x ∈ _
      rw [eq_of_heq aligned]
      exact cone x
    exact forward input.target input.source input.pullbackEquiv translated.target_eq translated.source_eq translated.action_eq
  · have forward : ∀ (T S : ValidatedPresentation)
        (e : (Fin T.rank → ℤ) ≃ₗ[ℤ] Fin S.rank → ℤ),
        T = target.validated ht → S = source.validated hs →
         HEq e.toLinearMap (g.toLatticeMap hs ht) →
          ∀ x, x ∈ T.positiveNumericalExceptionals ↔ e x ∈ S.positiveNumericalExceptionals := by
      intro T S e ht hs aligned x
      subst T
      subst S
      change _ ↔ e.toLinearMap x ∈ _
      rw [eq_of_heq aligned]
      exact exceptional x
    exact forward input.target input.source input.pullbackEquiv translated.target_eq translated.source_eq translated.action_eq

private def rayForId (s : PresentationShape) (id : ℕ) : Ray :=
  let entry := (List.finRange s.cycle.vertices.length).find? fun i => s.cycle.vertices[i].id == id
  entry.elim s.fan.rays[s.offset] (fun i => s.fan.rays[s.rayOfVertex i])

private theorem findVertexId_at {n : ℕ}
    (c : Boundary.Cycle n) (i : Fin c.vertices.length) (id : ℕ)
    (identified : c.vertices[i].id = id) :
    (List.finRange c.vertices.length).find? (fun j => c.vertices[j].id == id) = some i := by
  let test (j : Fin c.vertices.length) := c.vertices[j].id == id
  have existsId : ((List.finRange c.vertices.length).find? test).isSome :=
    List.find?_isSome.mpr ⟨i, List.mem_finRange i, beq_iff_eq.mpr identified⟩
  obtain ⟨found, hf⟩ := Option.isSome_iff_exists.mp existsId
  have atFound : test found = true := List.find?_some hf
  exact hf.trans (congrArg some (c.vertexId_injective ((eq_of_beq atFound).trans identified.symm)))

private theorem rayForId_at (s : PresentationShape) (i : Fin s.cycle.vertices.length) (id : ℕ)
    (identified : s.cycle.vertices[i].id = id) :
    rayForId s id = s.fan.rays[s.rayOfVertex i] := by
  unfold rayForId
  dsimp only
  rw [findVertexId_at s.cycle i id identified]
  rfl

private abbrev encodeShape (s : PresentationShape) : Presentation where
  rays := s.fan.rays.toList
  labels := List.ofFn s.charge
  contractions := s.history.reverseInsertions.map (fun i => rayForId s i.insertedId)
  origin := s.fan.rays[s.offset]

private theorem Presentation.equal_of_fields {p q : Presentation}
    (rays : p.rays = q.rays) (labels : p.labels = q.labels)
    (contractions : p.contractions = q.contractions) (origin : p.origin = q.origin) : p = q := by
  cases p
  cases q
  simp_all

private theorem Presentation.encode_shape (p : Presentation) (valid : p.Valid) :
    encodeShape (p.shape valid) = p := by
  apply Presentation.equal_of_fields
  · rfl
  · apply List.ext_getElem
    · simpa only [encodeShape, List.length_ofFn] using p.shape_labels_size valid
    · intro i hi hk
      change (List.ofFn (p.shape valid).charge)[i] = _
      rw [List.getElem_ofFn]
      exact p.shape_charge valid ⟨i, hk⟩
  · let s := p.shape valid
    change s.history.reverseInsertions.map (fun i => rayForId s i.insertedId) = p.contractions
    have order := p.shape_contractions valid
    have mapExact {steps : List Insertion} {rays : List Ray}
        (linked : List.Forall₂ (fun i ray => rayForId s i.insertedId = ray) steps rays) :
        steps.map (fun info => rayForId s info.insertedId) = rays := by
      induction linked with
      | nil => rfl
      | cons head _ ih => exact congrArg₂ List.cons head ih
    apply mapExact
    apply List.Forall₂.imp _ order
    rintro record ray ⟨i, id, name⟩
    exact (rayForId_at s i record.insertedId id).trans name
  · exact List.getElem_idxOf _

/-- The two contraction calculations use the same centers in the same order. -/
private theorem checkedProjection_of_trace (p : Presentation) (s : PresentationShape)
    (A : p.Free →ₗ[ℤ] s.LatticeCoordinates) (name : ℕ → Ray)
    (pairing : ∀ x y, (s.fan.gram s.labels.size).toBilin' (A x) (A y) = p.pairing x y)
    {ins live final removed} (trace : ContractionTrace s ins live final removed)
    (P : p.Free → p.Free) (keys : List ℕ)
    (linked : live = keys.map (fun id => (id, A (P (p.strict (name id)))))) :
    let result := (ins.map (fun step => name step.insertedId)).foldl p.checkRemoval (P, [])
    let B := (s.fan.gram s.labels.size).toBilin'
    result.2 = List.replicate ins.length (-1) ∧ ∀ x, A (result.1 x) =
      (removed.map Prod.snd).foldl (fun x c => x + B x c • c) (A (P x)) := by
  induction trace generalizing P keys with
  | nil => exact ⟨rfl, fun _ => rfl⟩
  | @cons step rest live final removed q mem square incidence tail ih =>
    let ray := name step.insertedId
    have same : A (P (p.strict ray)) = q := by
      rw [linked] at mem
      obtain ⟨key, _, pair⟩ := List.mem_map.mp mem
      have id : key = step.insertedId := congrArg Prod.fst pair
      subst key
      exact congrArg Prod.snd pair
    have legal : p.pairing (P (p.strict ray)) (P (p.strict ray)) = -1 := by
      rw [← pairing, same]
      exact square
    have stepChecked : p.checkRemoval (P, []) ray = (p.removeBoundary P ray, [-1]) := by
      simp only [Presentation.checkRemoval, legal]
    have next :
        ((live.filter (fun v => v.1 != step.insertedId)).map (fun v =>
          (v.1, v.2 + (s.fan.gram s.labels.size).toBilin' v.2 q • q))) =
        (keys.filter (fun id => id != step.insertedId)).map
          (fun id => (id, A (p.removeBoundary P ray (p.strict (name id))))) := by
      rw [linked, List.filter_map, List.map_map]
      apply List.map_congr_left
      intro id _
      change (id, A (P (p.strict (name id))) +
        (s.fan.gram s.labels.size).toBilin' (A (P (p.strict (name id)))) q • q) =
        (id, A (p.removeBoundary P ray (p.strict (name id))))
      rw [← same, pairing, Presentation.removeBoundary, map_add, map_zsmul]
    obtain ⟨ok, fold⟩ := ih (p.removeBoundary P ray) (keys.filter (fun id => id != step.insertedId)) next
    dsimp only
    rw [List.map_cons, List.foldl_cons, stepChecked, p.checkRemoval_accumulate]
    refine ⟨?_, fun x => ?_⟩
    · exact congrArg (· ++ [-1]) ok |>.trans (List.replicate_succ').symm
    rw [fold, List.map_cons, List.foldl_cons]
    congr 1
    rw [← same, pairing, Presentation.removeBoundary, map_add, map_zsmul]

private def encodedRayIndex (s : PresentationShape) : Fin (encodeShape s).rays.length ≃ Fin s.fan.rays.size :=
  finCongr Array.length_toList

private def encodedLabelIndex (s : PresentationShape) : Fin (encodeShape s).labels.length ≃ Fin s.labels.size :=
  finCongr List.length_ofFn

private def encodedGenerators (s : PresentationShape) :
    (encodeShape s).Free ≃ₗ[ℤ] s.fan.Generators s.labels.size :=
  LinearEquiv.piCongrLeft' ℤ (fun _ => ℤ) ((encodedRayIndex s).sumCongr (encodedLabelIndex s))

private def encodedAuxiliary (s : PresentationShape) : (encodeShape s).Free →ₗ[ℤ] s.LatticeCoordinates :=
  (s.fan.reduce s.labels.size).comp (encodedGenerators s).toLinearMap

private theorem encodedRayIndex_point (s : PresentationShape) (i : Fin (encodeShape s).rays.length) :
    (encodeShape s).ray i = s.fan.rays[encodedRayIndex s i] := by
  change s.fan.rays.toList[i.val] = s.fan.rays[i.val]
  rw [Array.getElem_toList]

private theorem encodedLabelIndex_point (s : PresentationShape) (i : Fin (encodeShape s).labels.length) :
    (encodeShape s).labels[i] = s.charge (encodedLabelIndex s i) := by
  change (List.ofFn s.charge)[i.val] = _
  rw [List.getElem_ofFn]
  rfl

private theorem encodedGram (s : PresentationShape) (i j : (encodeShape s).Index) :
    (encodeShape s).gram i j =
      s.fan.fullGram s.labels.size (((encodedRayIndex s).sumCongr (encodedLabelIndex s)) i)
        (((encodedRayIndex s).sumCongr (encodedLabelIndex s)) j) := by
  let p := encodeShape s
  let e := encodedRayIndex s
  let l := encodedLabelIndex s
  change p.gram i j = s.fan.fullGram s.labels.size ((e.sumCongr l) i) ((e.sumCongr l) j)
  rcases i with i | i <;> rcases j with j | j
  · have forward (i : Fin p.rays.length) : e (p.next i) = finRotate _ (e i) :=
      Fin.finCongr_rotate Array.length_toList i
    have backward (i : Fin p.rays.length) : e (p.next.symm i) = (finRotate _).symm (e i) := by
      apply (finRotate _).injective
      rw [← forward, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    have wall : det (p.ray (p.next.symm i)) (p.ray (p.next i)) = s.fan.wallCoefficient (e i) := by
      have hForward := (encodedRayIndex_point s (p.next i)).trans
        (congrArg (fun k : Fin s.fan.rays.size => s.fan.rays[k.val]'k.isLt) (forward i))
      have hBackward := (encodedRayIndex_point s (p.next.symm i)).trans
        (congrArg (fun k : Fin s.fan.rays.size => s.fan.rays[k.val]'k.isLt) (backward i))
      rw [det_eq_rayDet, hForward, hBackward]
      rfl
    change (if j = p.next i then (1 : ℤ) else 0) +
      (if j = p.next.symm i then 1 else 0) -
      (if i = j then det (p.ray (p.next.symm i)) (p.ray (p.next i)) else 0) =
      (if e j = (finRotate _).symm (e i) then 1 else 0) + (if e j = finRotate _ (e i) then 1 else 0) -
      (if e j = e i then s.fan.wallCoefficient (e i) else 0)
    rw [wall, ← forward, ← backward]
    simp only [e.injective.eq_iff]
    rw [add_comm (if j = p.next i then (1 : ℤ) else 0)]
    by_cases same : i = j
    · subst j
      rfl
    · rw [ite_eq_right same, ite_eq_right (Ne.symm same)]
  · rfl
  · rfl
  · change (if i = j then (-1 : ℤ) else 0) = if l i = l j then -1 else 0
    simp only [l.injective.eq_iff]

private theorem encodedAuxiliary_pairing (s : PresentationShape) (x y : (encodeShape s).Free) :
    (s.fan.gram s.labels.size).toBilin' (encodedAuxiliary s x) (encodedAuxiliary s y) =
      (encodeShape s).pairing x y := by
  change (s.fan.gram s.labels.size).toBilin' (s.fan.reduce s.labels.size (encodedGenerators s x))
    (s.fan.reduce s.labels.size (encodedGenerators s y)) = _
  rw [← s.fan.fullGram_toBilin'_reduce]
  have forms : ((s.fan.fullGram s.labels.size).toBilin').comp
      (encodedGenerators s).toLinearMap (encodedGenerators s).toLinearMap =
      (encodeShape s).pairing := by
    apply LinearMap.BilinForm.ext_basis (Pi.basisFun ℤ _)
    intro i j
    simp only [Presentation.pairing, LinearMap.BilinForm.comp_apply, Pi.basisFun_apply,
      LinearEquiv.coe_coe, encodedGenerators, Fan.reindexGenerators_single, Matrix.toBilin'_single, encodedGram]
  exact congrArg (fun B : LinearMap.BilinForm ℤ (encodeShape s).Free => B x y) forms

private theorem encodedAuxiliary_strict (s : PresentationShape) (i : Fin s.fan.rays.size) :
    encodedAuxiliary s ((encodeShape s).strict s.fan.rays[i]) = s.boundaryClass i := by
  rw [s.boundaryClass_eq_reduce]
  change s.fan.reduce s.labels.size (encodedGenerators s ((encodeShape s).strict s.fan.rays[i])) = _
  apply congrArg (s.fan.reduce s.labels.size)
  funext k
  rcases k with j | j
  · let old := (encodedRayIndex s).symm j
    have point : (encodeShape s).ray old = s.fan.rays[j] := by
      exact (encodedRayIndex_point s old).trans
        (congrArg (fun k : Fin s.fan.rays.size => s.fan.rays[k.val]'k.isLt) ((encodedRayIndex s).apply_symm_apply j))
    change (if (encodeShape s).ray old = s.fan.rays[i] then (1 : ℤ) else 0) =
      (Pi.single i 1 : Fin s.fan.rays.size → ℤ) j
    rw [Pi.single_apply, point]
    simp only [s.fan.ray_index_injective.eq_iff]
  · let old := (encodedLabelIndex s).symm j
    have point : (encodeShape s).labels[old] = s.charge j := by
      rw [encodedLabelIndex_point, Equiv.apply_symm_apply]
    change (if (encodeShape s).labels[old] = s.fan.rays[i] then (-1 : ℤ) else 0) =
      if s.labels[j] = i then -1 else 0
    rw [point]
    have key : s.charge j = s.fan.rays[i] ↔ s.labels[j] = i := s.fan.ray_index_injective.eq_iff
    simp only [key]

private theorem encodedRayIndex_next (s : PresentationShape) (i : Fin (encodeShape s).rays.length) :
    encodedRayIndex s ((encodeShape s).next i) = finRotate _ (encodedRayIndex s i) :=
  Fin.finCongr_rotate Array.length_toList i

private theorem vertexId_exists (s : PresentationShape) {id : ℕ} (bound : id < s.cycle.vertices.length) :
    ∃ i : Fin s.cycle.vertices.length, s.cycle.vertices[i].id = id := by
  let f (i : Fin s.cycle.vertices.length) : Fin s.cycle.vertices.length :=
    ⟨s.cycle.vertices[i].id, s.cycle.ids_lt _ (List.getElem_mem i.isLt)⟩
  have one : Function.Injective f := fun _ _ e => s.cycle.vertexId_injective (congrArg Fin.val e)
  obtain ⟨i, hits⟩ := Finite.surjective_of_injective one ⟨id, bound⟩
  exact ⟨i, congrArg Fin.val hits⟩

private theorem rayForId_inj (s : PresentationShape) {a b : ℕ}
    (ha : a < s.cycle.vertices.length) (hb : b < s.cycle.vertices.length)
    (same : rayForId s a = rayForId s b) : a = b := by
  obtain ⟨i, hi⟩ := vertexId_exists s ha
  obtain ⟨j, hj⟩ := vertexId_exists s hb
  rw [rayForId_at s i a hi, rayForId_at s j b hj] at same
  have equal := s.rayOfVertex.injective (s.fan.ray_index_injective same)
  exact hi.symm.trans ((congrArg (fun k : Fin s.cycle.vertices.length => s.cycle.vertices[k].id) equal).trans hj)

private theorem encodeShape_origin_eq_rayForId (s : PresentationShape) :
    (encodeShape s).origin = rayForId s 0 := by
  let i : Fin s.cycle.vertices.length := ⟨0, s.cycle.positive_length⟩
  rw [rayForId_at s i 0 s.history.first_vertex_id]
  have atOrigin : s.rayOfVertex i = s.offset := by
    apply Fin.ext
    rw [s.rayOfVertex_val]
    change (0 + s.offset.val) % s.fan.rays.size = s.offset.val
    rw [zero_add, Nat.mod_eq_of_lt s.offset.isLt]
  exact (congrArg (fun k : Fin s.fan.rays.size => s.fan.rays[k.val]'k.isLt) atOrigin).symm

private theorem encodeShape_projection (v : ValidatedPresentation) :
    let p := encodeShape v.shape
    let A := encodedAuxiliary v.shape
    p.contraction.2 = List.replicate p.contractions.length (-1) ∧ ∀ x, A (p.contraction.1 x) =
      v.contracted.embedding (v.contracted.projection (A x)) := by
  let s := v.shape
  let p := encodeShape s
  let A := encodedAuxiliary s
  let B := (s.fan.gram s.labels.size).toBilin'
  obtain ⟨removed, trace, exceptions⟩ := coordinates_trace v.contraction_eq
  let keys := (List.finRange s.cycle.vertices.length).map (fun i => s.cycle.vertices[i].id)
  have link : s.markedBoundaryClasses = keys.map (fun id => (id, A (p.strict (rayForId s id)))) := by
    unfold PresentationShape.markedBoundaryClasses keys
    rw [List.map_map]
    apply List.map_congr_left
    intro i _
    change (s.cycle.vertices[i].id, s.boundaryClass (s.rayOfVertex i)) =
      (s.cycle.vertices[i].id, A (p.strict (rayForId s s.cycle.vertices[i].id)))
    rw [rayForId_at s i _ rfl, encodedAuxiliary_strict]
  obtain ⟨checks, fold⟩ := checkedProjection_of_trace p s A (rayForId s)
    (encodedAuxiliary_pairing s) trace id keys link
  refine ⟨?_, fun x => ?_⟩
  · change (p.contractions.foldl p.checkRemoval (id, [])).2 = List.replicate p.contractions.length (-1)
    simpa only [p, s, encodeShape, List.length_map] using checks
  have Bsymm := Matrix.isSymm_toBilin'_iff_isSymm.mpr (s.fan.gram_isSymm s.labels.size)
  have orthogonal := v.contracted.exceptional_pairs
  rw [exceptions, List.pairwise_reverse] at orthogonal
  have pairs : (removed.map Prod.snd).Pairwise fun y z => B y z = 0 := by
    rw [List.pairwise_map]
    exact orthogonal.imp (fun h => (Bsymm.eq _ _).trans h)
  have point := fold x
  change A (p.contraction.1 x) =
    (removed.map Prod.snd).foldl (fun x c => x + B x c • c) (A x) at point
  rw [orthogonalFold_eq_sum B _ pairs] at point
  rw [point, v.contracted.decomposition, exceptions, List.map_reverse, List.sum_reverse, List.map_map]
  rfl

private theorem encodeShape_fanChecks (s : PresentationShape) :
    let p := encodeShape s
    3 ≤ p.rays.length ∧ p.rays.Nodup ∧
    (∀ i, det (p.ray i) (p.ray (p.next i)) = 1) ∧
    ((Finset.univ : Finset (Fin p.rays.length)).filter fun i =>
      (p.ray i).2 < 0 ∧ 0 ≤ (p.ray (p.next i)).2).card = 1 := by
  let p := encodeShape s
  let e := encodedRayIndex s
  have next (i : Fin p.rays.length) : p.ray (p.next i) = s.fan.rays[finRotate _ (e i)] :=
    (encodedRayIndex_point s (p.next i)).trans
      (congrArg (fun k : Fin s.fan.rays.size => s.fan.rays[k.val]'k.isLt) (encodedRayIndex_next s i))
  refine ⟨by simpa only [encodeShape, Array.length_toList] using s.fan.smoothCycle.three_le,
    s.fan.smoothCycle.distinct, fun i => ?_, ?_⟩
  · rw [det_eq_rayDet, encodedRayIndex_point s i, next i]
    exact s.fan.smoothCycle.det_succ (e i)
  · obtain ⟨cut, proper, unique⟩ := Finset.card_eq_one_iff_existsUnique.mp s.fan.smoothCycle.winding
    let j := e.symm cut
    let crossing (i : Fin p.rays.length) := (p.ray i).2 < 0 ∧ 0 ≤ (p.ray (p.next i)).2
    have matching (i : Fin p.rays.length) :
        crossing i ↔ e i ∈ Finset.univ.filter (fun k : Fin s.fan.rays.size =>
          s.fan.rays[k].2 < 0 ∧ 0 ≤ s.fan.rays[finRotate _ k].2) := by
      unfold crossing
      rw [encodedRayIndex_point s i, next i, Finset.mem_filter]
      simp only [Finset.mem_univ, true_and, e]
    apply Finset.card_eq_one_iff_existsUnique.mpr
    refine ⟨j, ?_, ?_⟩
    · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, (matching j).mpr ?_⟩
      simpa only [j, e.apply_symm_apply] using proper
    · intro i hi
      have eq := unique (e i) ((matching i).mp (Finset.mem_filter.mp hi).2)
      exact e.injective (eq.trans (e.apply_symm_apply cut).symm)

private theorem encodedRay_mem (s : PresentationShape) (i : Fin s.fan.rays.size) :
    s.fan.rays[i] ∈ (encodeShape s).rays :=
  List.mem_iff_getElem.mpr ⟨i.val, by simpa only [encodeShape, Array.length_toList] using i.isLt,
    Array.getElem_toList _⟩

private theorem encodeShape_valid (v : ValidatedPresentation) :
    (encodeShape v.shape).Valid := by
  let s := v.shape
  let p := encodeShape s
  obtain ⟨size, distinct, adjacent, winding⟩ := encodeShape_fanChecks s
  have labelAt (i : Fin p.labels.length) : p.labels[i] = s.charge (encodedLabelIndex s i) :=
    encodedLabelIndex_point s i
  have labeled (i : Fin p.labels.length) : p.labels[i] ∈ p.rays := by
    rw [labelAt]
    exact encodedRay_mem s s.labels[encodedLabelIndex s i]
  have independent : ∃ i j : Fin p.labels.length, det p.labels[i] p.labels[j] ≠ 0 := by
    obtain ⟨i, j, independent⟩ := v.chargesRankTwo
    let e := encodedLabelIndex s
    refine ⟨e.symm i, e.symm j, ?_⟩
    rw [labelAt, labelAt, det_eq_rayDet]
    change rayDet (s.charge (e (e.symm i))) (s.charge (e (e.symm j))) ≠ 0
    simpa only [e.apply_symm_apply] using independent
  have deletions : p.contractions.Nodup := by
    change (s.history.reverseInsertions.map (fun info => rayForId s info.insertedId)).Pairwise (· ≠ ·)
    rw [List.pairwise_map]
    apply s.history.reverseInsertions_decreasing.imp_of_mem
    intro i j hi hj order collision
    have same := rayForId_inj s (s.history.reverseInsertions_id_lt hi) (s.history.reverseInsertions_id_lt hj) collision
    exact order.ne same.symm
  have listed (i : Fin p.contractions.length) : p.contractions[i] ∈ p.rays := by
    have includes := List.getElem_mem i.isLt
    obtain ⟨entry, he, listedEq⟩ := List.mem_map.mp includes
    change rayForId s entry.insertedId = p.contractions[i] at listedEq
    rw [← listedEq]
    obtain ⟨ix, hi⟩ := vertexId_exists s (s.history.reverseInsertions_id_lt he)
    rw [rayForId_at s ix _ hi]
    exact encodedRay_mem s (s.rayOfVertex ix)
  have start : p.origin ∈ p.remaining := by
    apply (p.mem_remaining p.origin).mpr
    refine ⟨encodedRay_mem s s.offset, ?_⟩
    intro deleted
    obtain ⟨entry, he, named⟩ := List.mem_map.mp deleted
    rw [encodeShape_origin_eq_rayForId] at named
    have eq := rayForId_inj s (s.history.reverseInsertions_id_lt he) s.cycle.positive_length named
    have ge := s.history.reverseInsertions_id_ge he
    have positive := s.history.base_pos
    omega
  have squares := (encodeShape_projection v).1
  exact ⟨size, distinct, adjacent, winding, labeled, independent, deletions, listed, start, squares⟩

private def freeReindex (p : Presentation) (f : Fan) {r : ℕ}
    (rayCount : p.rays.length = f.rays.size) (labelCount : p.labels.length = r) :
    p.Free ≃ₗ[ℤ] f.Generators r :=
  LinearEquiv.piCongrLeft' ℤ (fun _ => ℤ) ((finCongr rayCount).sumCongr (finCongr labelCount))

private theorem freeReindex_expand_reduce (p : Presentation) (valid : p.Valid)
    (f : Fan) (same : f.rays = p.rays.toArray) {r : ℕ} (labelCount : p.labels.length = r) (x : p.Free) :
    let G := freeReindex p f (congrArg Array.size same).symm labelCount
    G.symm (f.expand r (f.reduce r (G x))) = p.reduce x := by
  have identified : f = p.fan valid := Fan.ext same
  subst f
  subst r
  let G := freeReindex p (p.fan valid) (congrArg Array.size same).symm rfl
  change G.symm ((p.fan valid).expand p.labels.length ((p.fan valid).reduce p.labels.length (G x))) = _
  have identity : G = LinearEquiv.refl ℤ p.Free := by
    apply LinearEquiv.ext
    intro x
    funext j
    rcases j with j | j <;> rfl
  rw [identity]
  exact p.expand_reduce valid x

private def encodedRepresentative (s : PresentationShape) :
    s.LatticeCoordinates →ₗ[ℤ] (encodeShape s).Free :=
  (encodedGenerators s).symm.toLinearMap.comp (s.fan.expand s.labels.size)

private theorem encodedRep_coordinates (v : ValidatedPresentation) (x : (encodeShape v.shape).Free) :
    encodedRepresentative v.shape (encodedAuxiliary v.shape x) = (encodeShape v.shape).reduce x := by
  have rays : v.shape.fan.rays = (encodeShape v.shape).rays.toArray := by simp
  exact freeReindex_expand_reduce (encodeShape v.shape) (encodeShape_valid v) v.shape.fan rays List.length_ofFn x

private theorem encodedAux_representative (s : PresentationShape)
    (x : s.LatticeCoordinates) :
    encodedAuxiliary s (encodedRepresentative s x) = x := by
  change s.fan.reduce s.labels.size
    (encodedGenerators s ((encodedGenerators s).symm (s.fan.expand s.labels.size x))) = x
  rw [LinearEquiv.apply_symm_apply, Fan.reduce_expand]

private def encodedToLattice (v : ValidatedPresentation) :
    (encodeShape v.shape).Free →ₗ[ℤ] (Fin v.rank → ℤ) :=
  v.contracted.projection.comp (encodedAuxiliary v.shape)

private def encodedFromLattice (v : ValidatedPresentation) :
    (Fin v.rank → ℤ) →ₗ[ℤ] (encodeShape v.shape).Free :=
  (encodedRepresentative v.shape).comp v.contracted.embedding

private theorem encodedToLattice_from (v : ValidatedPresentation) (x : Fin v.rank → ℤ) :
    encodedToLattice v (encodedFromLattice v x) = x := by
  change v.contracted.projection (encodedAuxiliary v.shape
    (encodedRepresentative v.shape (v.contracted.embedding x))) = x
  rw [encodedAux_representative, v.contracted.project_embed]

private theorem encodedFromLattice_to (v : ValidatedPresentation) (x : (encodeShape v.shape).Free) :
    encodedFromLattice v (encodedToLattice v x) = (encodeShape v.shape).project x := by
  change encodedRepresentative v.shape (v.contracted.embedding (v.contracted.projection (encodedAuxiliary v.shape x))) = _
  rw [← (encodeShape_projection v).2 x, encodedRep_coordinates]
  rfl

private def encodeMarking {n : ℕ} (mark : BoundaryMarking n) : Marking :=
  ⟨match mark.orientation with
    | .preserving => .preserving
    | .reversing => .reversing, mark.shift.val⟩

open scoped Fin.IntCast Fin.NatCast in
private theorem encodeMarking_toBoundary {n : ℕ} (mark : BoundaryMarking n) :
    (encodeMarking mark).toBoundary (Nat.zero_lt_of_lt mark.shift.isLt) = mark := by
  let : NeZero n := mark.shift.neZero
  have shift : ((mark.shift.val : ℤ) : Fin n) = mark.shift := by
    apply Fin.ext
    rw [Fin.val_intCast, Int.emod_eq_of_lt (by omega) (by exact_mod_cast mark.shift.isLt)]
    rfl
  rcases mark with ⟨direction, j⟩
  cases direction <;> simp only [encodeMarking, Marking.toBoundary, shift]

private theorem encodeMarking_vertices {n : ℕ} (mark : BoundaryMarking n) (i : Fin n) :
    (mark.vertices i).val = ((encodeMarking mark).index rfl i).val := by
  have h := (encodeMarking mark).toBoundary_vertices (Nat.zero_lt_of_lt mark.shift.isLt) i
  rw [encodeMarking_toBoundary mark] at h
  exact h

private theorem encodeMarking_comp {n : ℕ} (first second : BoundaryMarking n) :
    encodeMarking (first.comp second) = (encodeMarking first).comp (encodeMarking second) n := by
  have orientation : (encodeMarking (first.comp second)).orientation =
      ((encodeMarking first).comp (encodeMarking second) n).orientation := by
    rcases first with ⟨a, j⟩
    rcases second with ⟨b, k⟩
    cases a <;> cases b <;> rfl
  have shift : (encodeMarking (first.comp second)).shift =
      ((encodeMarking first).comp (encodeMarking second) n).shift := by
    change ((first.vertices second.shift).val : ℤ) =
      ((first.shift.val : ℤ) + (encodeMarking first).sign * (second.shift.val : ℤ)) % (n : ℤ)
    rw [encodeMarking_vertices, Marking.index, add_comm (first.shift.val : ℤ)]
    change ((((encodeMarking first).sign * (second.shift.val : ℤ) + (first.shift.val : ℤ)) % (n : ℤ)).toNat : ℤ) = _
    rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by exact_mod_cast first.shift.neZero.out))]
  cases a : encodeMarking (first.comp second)
  cases b : (encodeMarking first).comp (encodeMarking second) n
  simp only [a, b] at orientation shift ⊢
  cases orientation
  cases shift
  rfl

private def encodedAction (S T : ValidatedPresentation) (L : (Fin T.rank → ℤ) →ₗ[ℤ] Fin S.rank → ℤ) :
    (encodeShape T.shape).Free →ₗ[ℤ] (encodeShape S.shape).Free :=
  (encodedFromLattice S).comp (L.comp (encodedToLattice T))

private theorem encodedAction_refl (S : ValidatedPresentation) :
    ⇑(encodedAction S S LinearMap.id) = (encodeShape S.shape).project := by
  funext x
  exact encodedFromLattice_to S x

private theorem encodedAction_comp (S T U : ValidatedPresentation)
    (L : (Fin T.rank → ℤ) →ₗ[ℤ] Fin S.rank → ℤ) (R : (Fin U.rank → ℤ) →ₗ[ℤ] Fin T.rank → ℤ) :
    (encodedAction S T L).comp (encodedAction T U R) = encodedAction S U (L.comp R) := by
  apply LinearMap.ext
  intro x
  change encodedFromLattice S (L (encodedToLattice T (encodedFromLattice T (R (encodedToLattice U x))))) =
    encodedFromLattice S (L (R (encodedToLattice U x)))
  rw [encodedToLattice_from]

private def encodedTransition (input : StructuralInput) : Transition (encodeShape input.source.shape) :=
  ⟨encodeShape input.target.shape, encodedAction input.source input.target input.pullbackEquiv.toLinearMap,
    encodeMarking input.marking⟩

private def encodeMove (m : ClusterFactorization.Move) (input : StructuralInput) : List Move :=
  match m with
  | .star u v => [.star u v]
  | .unstar u => [.unstar u]
  | .mutate k => [.mutate k]
  | .reframe A => [.reframe (A 0 0, A 1 0) (A 0 1, A 1 1)]
  | .relabel order => [.relabel order.toList]
  | .reverseOrientation => [.reverseOrientation]
  | .rotateBoundary shift => [.rotateBoundary shift]
  | .rotateRays shift => [.rotateRays shift]
  | .reorderHistory _ => [.reorderContractions (encodeShape input.target.shape).contractions]

private def encodeWord (S : ValidatedPresentation) : List ClusterFactorization.Move → List Move
  | [] => []
  | m :: remaining =>
    match m.interpretStructural S with
    | .error _ => []
    | .ok step => encodeMove m step.val ++ encodeWord step.val.target remaining

private theorem encodedAuxiliary_project (v : ValidatedPresentation) (x : (encodeShape v.shape).Free) :
    encodedAuxiliary v.shape ((encodeShape v.shape).project x) =
      v.contracted.embedding (encodedToLattice v x) := by
  rw [← encodedFromLattice_to v]
  change encodedAuxiliary v.shape
    (encodedRepresentative v.shape (v.contracted.embedding (encodedToLattice v x))) = _
  rw [encodedAux_representative]

private theorem encodedAux_unit (s : PresentationShape) (j : (encodeShape s).Index) :
    encodedAuxiliary s (Pi.single j 1) =
      s.generator (((encodedRayIndex s).sumCongr (encodedLabelIndex s)) j) := by
  change s.fan.reduce s.labels.size (encodedGenerators s (Pi.single j 1)) = _
  rw [encodedGenerators, Fan.reindexGenerators_single, s.generator_eq_reduce]

private theorem encodedAux_toric (s : PresentationShape) (i : Fin s.fan.rays.size) :
    encodedAuxiliary s ((encodeShape s).toric s.fan.rays[i]) = s.fan.toricBoundary s.labels.size i := by
  let p := encodeShape s
  let j := (encodedRayIndex s).symm i
  have asUnit : p.toric s.fan.rays[i] = Pi.single (.inl j) (1 : ℤ) := by
    funext k
    rcases k with k | k
    · have eq : p.ray k = s.fan.rays[i] ↔ k = j := by
        rw [encodedRayIndex_point, s.fan.ray_index_injective.eq_iff]
        exact ((encodedRayIndex s).eq_symm_apply).symm
      change (if p.ray k = s.fan.rays[i] then (1 : ℤ) else 0) = _
      rw [Pi.single_apply]
      simp only [Sum.inl.injEq]
      exact if_congr eq rfl rfl
    · simp [Presentation.toric]
  change encodedAuxiliary s (p.toric s.fan.rays[i]) = _
  rw [asUnit, encodedAux_unit]
  have target : ((encodedRayIndex s).sumCongr (encodedLabelIndex s)) (.inl j) = .inl i := by
    exact congrArg Sum.inl ((encodedRayIndex s).apply_symm_apply i)
  rw [target]
  rfl

private theorem encodedAux_missingRay (s : PresentationShape) (u : Ray)
    (missing : u ∉ (encodeShape s).rays) : encodedAuxiliary s ((encodeShape s).toric u) = 0 := by
  let p := encodeShape s
  suffices zero : p.toric u = 0 by rw [zero, map_zero]
  funext k
  rcases k with k | k
  · have different : p.ray k ≠ u := fun h =>
      missing (h ▸ List.getElem_mem k.isLt)
    simp [Presentation.toric, different]
  · rfl

private theorem encodedAux_label (s : PresentationShape) (i : Fin s.labels.size) :
    encodedAuxiliary s ((encodeShape s).exceptional i.val) = s.exceptional i := by
  let p := encodeShape s
  let j := (encodedLabelIndex s).symm i
  have asUnit : p.exceptional i.val = Pi.single (.inr j) (1 : ℤ) := by
    funext k
    rcases k with k | k
    · simp [Presentation.exceptional]
    · have condition : k.val = i.val ↔ k = j := by
        change k.val = j.val ↔ k = j
        exact Fin.ext_iff.symm
      change (if k.val = i.val then (1 : ℤ) else 0) = _
      simp [Pi.single_apply, condition]
  change encodedAuxiliary s (p.exceptional i.val) = _
  rw [asUnit, encodedAux_unit]
  have target : ((encodedRayIndex s).sumCongr (encodedLabelIndex s)) (.inr j) = .inr i := by
    exact congrArg Sum.inr ((encodedLabelIndex s).apply_symm_apply i)
  rw [target]
  rfl

/-- Equality on the auxiliary images of the free generators proves equality of the
contracted action computed by the submitted transition. The auxiliary map itself may
change rank, as in a boundary subdivision. A check on the canonical basis suffices. -/
private theorem transition_pullback_basis (S T : ValidatedPresentation) (mark : Marking)
    (toric : Ray → (encodeShape S.shape).Free) (label : ℕ → (encodeShape S.shape).Free)
    (L : T.shape.LatticeCoordinates →ₗ[ℤ] S.shape.LatticeCoordinates)
    (R : (Fin T.rank → ℤ) →ₗ[ℤ] Fin S.rank → ℤ)
    (restriction : ∀ x, S.contracted.projection (L (T.contracted.embedding x)) = R x)
    (rays : ∀ i : Fin T.shape.fan.rays.size, 2 ≤ i.val →
      encodedAuxiliary S.shape (toric T.shape.fan.rays[i]) = L (T.shape.fan.toricBoundary T.shape.labels.size i))
    (labels : ∀ i : Fin T.shape.labels.size,
      encodedAuxiliary S.shape (label i.val) = L (T.shape.exceptional i)) :
    (transition (encodeShape S.shape) (encodeShape T.shape) mark toric label).pullback =
      ⇑(encodedAction S T R) := by
  let P := encodeShape S.shape
  let Q := encodeShape T.shape
  let column : Q.Index → P.Free := Sum.elim (fun i => toric (Q.ray i)) (fun i => label i.val)
  let A : Matrix P.Index Q.Index ℤ := fun row col =>
    match col with
    | .inl j => toric (Q.ray j) row
    | .inr j => label j.val row
  have columns (j : Q.Index) : A.toLin' (Pi.single j 1) = column j := by
    rw [Matrix.toLin'_apply, Matrix.mulVec_single_one]
    funext row
    cases j <;> rfl
  have expanded (k : T.shape.fan.RemainingRay ⊕ Fin T.shape.labels.size) :
      encodedRepresentative T.shape (Pi.single k 1) = Pi.single
        (((encodedRayIndex T.shape).sumCongr (encodedLabelIndex T.shape)).symm
          (T.shape.fan.basisIndex T.shape.labels.size k)) 1 := by
    change (encodedGenerators T.shape).symm (T.shape.fan.expand _ (Pi.single k 1)) = _
    rw [Fan.expand_single]
    apply (encodedGenerators T.shape).injective
    rw [LinearEquiv.apply_symm_apply, encodedGenerators, Fan.reindexGenerators_single,
      Equiv.apply_symm_apply]
  have commuting : ((encodedAuxiliary S.shape).comp A.toLin').comp (encodedRepresentative T.shape) = L := by
    apply (Pi.basisFun ℤ _).ext
    intro k
    rw [Pi.basisFun_apply]
    change encodedAuxiliary S.shape (A.toLin' (encodedRepresentative T.shape (Pi.single k 1))) = _
    rw [expanded k, columns]
    rcases k with k | k
    · let i := (encodedRayIndex T.shape).symm k.val
      have value : Q.ray i = T.shape.fan.rays[k.val] :=
        (encodedRayIndex_point T.shape i).trans (congrArg (fun j : Fin T.shape.fan.rays.size => T.shape.fan.rays[j])
          ((encodedRayIndex T.shape).apply_symm_apply k.val))
      change encodedAuxiliary S.shape (toric (Q.ray i)) = L (Pi.single (.inl k) 1)
      rw [value, ← T.shape.fan.toricBoundary_remaining T.shape.labels.size k]
      exact rays k.val k.property
    · let i := (encodedLabelIndex T.shape).symm k
      have value : i.val = k.val := rfl
      change encodedAuxiliary S.shape (label i.val) = L (T.shape.exceptional k)
      rw [value]
      exact labels k
  change (fun x : Q.Free => P.project (A *ᵥ Q.project x)) =
    (fun x : Q.Free => encodedFromLattice S (R (encodedToLattice T x)))
  funext x
  rw [← Matrix.toLin'_apply, ← encodedFromLattice_to S, ← encodedFromLattice_to T]
  apply congrArg (encodedFromLattice S)
  change S.contracted.projection (encodedAuxiliary S.shape (A.toLin'
    (encodedRepresentative T.shape (T.contracted.embedding (encodedToLattice T x))))) = _
  have aux := LinearMap.congr_fun commuting (T.contracted.embedding (encodedToLattice T x))
  change encodedAuxiliary S.shape (A.toLin'
    (encodedRepresentative T.shape (T.contracted.embedding (encodedToLattice T x)))) =
    L (T.contracted.embedding (encodedToLattice T x)) at aux
  rw [aux, restriction]

private theorem transition_of_restriction_basis (input : StructuralInput)
    {S : ValidatedPresentation} {q : PresentationShape}
    (source : input.source = S) (target : input.target.shape = q)
    (mark : BoundaryMarking S.shape.n) (marking : HEq input.marking mark)
    (L : q.LatticeCoordinates →ₗ[ℤ] S.shape.LatticeCoordinates)
    (restriction : ∀ x : Fin input.target.rank → ℤ,
      S.contracted.projection (L ((target ▸ input.target.contracted : Coordinates q input.target.rank).embedding x)) =
        (source ▸ input.pullbackEquiv x : Fin S.rank → ℤ))
    (toric : Ray → (encodeShape S.shape).Free) (label : ℕ → (encodeShape S.shape).Free)
    (rays : ∀ i : Fin q.fan.rays.size, 2 ≤ i.val →
      encodedAuxiliary S.shape (toric q.fan.rays[i]) = L (q.fan.toricBoundary q.labels.size i))
    (labels : ∀ i : Fin q.labels.size,
      encodedAuxiliary S.shape (label i.val) = L (q.exceptional i)) :
    HEq (transition (encodeShape S.shape) (encodeShape q) (encodeMarking mark) toric label)
      (encodedTransition input) := by
  subst S
  subst q
  have mark' := eq_of_heq marking
  subst mark
  apply heq_of_eq
  have pull := transition_pullback_basis input.source input.target (encodeMarking input.marking) toric label
    L input.pullbackEquiv.toLinearMap restriction rays labels
  exact congrArg (fun f : (encodeShape input.target.shape).Free → (encodeShape input.source.shape).Free =>
    Transition.mk (encodeShape input.target.shape) f (encodeMarking input.marking)) pull


private theorem transition_of_restriction (input : StructuralInput)
    {S : ValidatedPresentation} {q : PresentationShape}
    (source : input.source = S) (target : input.target.shape = q)
    (mark : BoundaryMarking S.shape.n) (marking : HEq input.marking mark)
    (L : q.LatticeCoordinates →ₗ[ℤ] S.shape.LatticeCoordinates)
    (restriction : ∀ x : Fin input.target.rank → ℤ,
      S.contracted.projection (L ((target ▸ input.target.contracted : Coordinates q input.target.rank).embedding x)) =
        (source ▸ input.pullbackEquiv x : Fin S.rank → ℤ))
    (toric : Ray → (encodeShape S.shape).Free) (label : ℕ → (encodeShape S.shape).Free)
    (rays : ∀ i : Fin q.fan.rays.size,
      encodedAuxiliary S.shape (toric q.fan.rays[i]) = L (q.fan.toricBoundary q.labels.size i))
    (labels : ∀ i : Fin q.labels.size,
      encodedAuxiliary S.shape (label i.val) = L (q.exceptional i)) :
    HEq (transition (encodeShape S.shape) (encodeShape q) (encodeMarking mark) toric label)
      (encodedTransition input) :=
  transition_of_restriction_basis input source target mark marking L restriction toric label (fun i _ => rays i) labels

private theorem auxiliaryTransition {S : ValidatedPresentation} {q : PresentationShape}
    {L : q.LatticeCoordinates ≃ₗ[ℤ] S.shape.LatticeCoordinates} {mark : BoundaryMarking S.shape.n}
    (m : StructuralInput.AuxiliaryRestriction S q L mark)
    (toric : Ray → (encodeShape S.shape).Free) (label : ℕ → (encodeShape S.shape).Free)
    (rays : ∀ i : Fin q.fan.rays.size,
      encodedAuxiliary S.shape (toric q.fan.rays[i]) = L (q.fan.toricBoundary q.labels.size i))
    (labels : ∀ i : Fin q.labels.size,
      encodedAuxiliary S.shape (label i.val) = L (q.exceptional i)) :
    HEq (transition (encodeShape S.shape) (encodeShape q) (encodeMarking mark) toric label)
      (encodedTransition m.input) := by
  apply transition_of_restriction m.input m.source_eq m.target_shape mark m.marking_eq L.toLinearMap _ toric label rays labels
  intro x
  change S.contracted.projection (L _) = _
  rw [m.embedding_apply, S.contracted.project_embed]

private theorem encodeFrame (p : PresentationShape) {f : Fan} (frame : Fan.FrameChange f p.fan)
    (forward : Ray → Ray) (rays : ∀ i : Fin f.rays.size, f.rays[i] = forward p.fan.rays[frame.rays i]) :
    encodeShape (p.inFrame frame) = { (encodeShape p).mapRays forward with rays := f.rays.toList } := by
  let q := p.inFrame frame
  apply Presentation.equal_of_fields
  · rfl
  · apply List.ext_getElem
    · simp [Presentation.mapRays, p.inFrame_labelCount frame]
    · intro k hk hk'
      have hi : k < q.labels.size := by simpa only [encodeShape, List.length_ofFn] using hk
      have hj : k < p.labels.size := by rw [← p.inFrame_labelCount frame]; exact hi
      let i : Fin q.labels.size := ⟨k, hi⟩
      let j : Fin p.labels.size := ⟨k, hj⟩
      have left : k < (List.ofFn q.charge).length := by simpa only [List.length_ofFn] using hi
      have right : k < ((List.ofFn p.charge).map forward).length := by
        simpa only [List.length_map, List.length_ofFn] using hj
      change (List.ofFn q.charge)[k]'left = ((List.ofFn p.charge).map forward)[k]'right
      rw [List.getElem_ofFn, List.getElem_map, List.getElem_ofFn]
      change q.charge i = forward (p.charge j)
      exact (rays q.labels[i]).trans
        (congrArg (fun r : Fin p.fan.rays.size => forward (p.fan.rays[r.val]'r.isLt)) (p.inFrame_label frame i))
  · change p.history.reverseInsertions.map (fun info => rayForId q info.insertedId) =
      (p.history.reverseInsertions.map (fun info => rayForId p info.insertedId)).map forward
    rw [List.map_map]
    apply List.map_congr_left
    intro info mem
    obtain ⟨i, id⟩ := vertexId_exists p (p.history.reverseInsertions_id_lt mem)
    change rayForId q info.insertedId = forward (rayForId p info.insertedId)
    calc
      rayForId q info.insertedId = q.fan.rays[q.rayOfVertex i] := rayForId_at q i _ id
      _ = forward p.fan.rays[frame.rays (q.rayOfVertex i)] := rays (q.rayOfVertex i)
      _ = forward p.fan.rays[p.rayOfVertex i] :=
        congrArg (fun r : Fin p.fan.rays.size => forward (p.fan.rays[r.val]'r.isLt)) (p.inFrame_rayOfVertex frame i)
      _ = forward (rayForId p info.insertedId) := congrArg forward (rayForId_at p i _ id).symm
  · change f.rays[frame.rays.symm p.offset] = forward p.fan.rays[p.offset]
    exact (rays (frame.rays.symm p.offset)).trans
      (congrArg (fun r : Fin p.fan.rays.size => forward (p.fan.rays[r.val]'r.isLt)) (frame.rays.apply_symm_apply p.offset))

private theorem frameTransition (S : ValidatedPresentation) {f : Fan} (e : Fan.FrameChange f S.shape.fan)
    (backward : Ray → Ray)
    (rays : ∀ i : Fin f.rays.size, backward f.rays[i] = S.shape.fan.rays[e.rays i]) :
    let p := S.shape
    let q := p.inFrame e
    let P := encodeShape p
    let Mark : BoundaryMarking p.n := ⟨.preserving, ⟨0, p.history.base_pos⟩⟩
    HEq (transition P (encodeShape q) (encodeMarking Mark) (P.toric ∘ backward) P.exceptional)
      (encodedTransition (PresentationShape.frameStructuralStep S e).input) := by
  dsimp only
  apply auxiliaryTransition (PresentationShape.frameStructuralStep S e)
  · intro i
    let j : Fin f.rays.size := i
    exact (congrArg (fun ray => encodedAuxiliary S.shape ((encodeShape S.shape).toric ray)) (rays j)).trans
      ((encodedAux_toric S.shape (e.rays j)).trans (S.shape.inFramePullback_toric e j).symm)
  · intro j
    have give := encodedAux_label S.shape (finCongr (S.shape.inFrame_labelCount e) j)
    rw [PresentationShape.inFramePullback_exceptional]
    exact give

private theorem encodedBoundaryCount (v : ValidatedPresentation) :
    (encodeShape v.shape).boundaryRays.length = v.shape.n := by
  let s := v.shape
  let p := encodeShape s
  have count := p.remaining_count (encodeShape_valid v)
  have length : p.rays.length = s.cycle.vertices.length := by
    change s.fan.rays.toList.length = _
    rw [Array.length_toList, s.cycle_length]
  have removed : p.contractions.length = s.cycle.vertices.length - s.n := by
    change (s.history.reverseInsertions.map _).length = _
    rw [List.length_map, s.history.reverseInsertions_length]
  rw [length, removed] at count
  have nonempty := s.history.minimal_le
  change p.boundaryRays.length = s.n
  rw [Presentation.boundaryRays, List.length_rotate]
  omega

private theorem encodedAction_project (S T : ValidatedPresentation)
    (L : (Fin T.rank → ℤ) →ₗ[ℤ] Fin S.rank → ℤ) (x : (encodeShape T.shape).Free) :
    encodedAction S T L ((encodeShape T.shape).project x) = encodedAction S T L x := by
  change encodedFromLattice S (L (encodedToLattice T ((encodeShape T.shape).project x))) = _
  rw [← encodedFromLattice_to T x, encodedToLattice_from]
  rfl

private theorem encodeMarking_comp_identity {n : ℕ} (a : BoundaryMarking n) :
    (encodeMarking a).comp Marking.identity n = encodeMarking a := by
  have shift : ((a.shift.val : ℤ) % (n : ℤ)) = a.shift.val :=
    Int.emod_eq_of_lt (by omega) (by exact_mod_cast a.shift.isLt)
  unfold Marking.comp Marking.identity encodeMarking
  rcases a with ⟨orientation, k⟩
  cases orientation <;> simp [Marking.sign, shift]

private theorem replay_single_encoded (input : StructuralInput) (move : Move)
    (applied : step (encodeShape input.source.shape) move = some (encodedTransition input)) :
    replay (encodeShape input.source.shape) [move] = some (encodedTransition input) := by
  simp only [replay, encodeShape_valid, not_true_eq_false, ite_false, applied, bind, Option.bind]
  unfold encodedTransition
  simp only [encodeShape_valid, ite_true]
  apply congrArg some
  have action : (encodedAction input.source input.target input.pullbackEquiv.toLinearMap) ∘
      (encodeShape input.target.shape).project =
      ⇑(encodedAction input.source input.target input.pullbackEquiv.toLinearMap) := by
    funext x
    exact encodedAction_project _ _ _ x
  rw [encodedBoundaryCount, encodeMarking_comp_identity, action]

private theorem rotatedRays_list (f : Fan) (shift : Fin f.rays.size) :
    (f.rotateRays shift).rays.toList = f.rays.toList.rotate shift.val := by
  have size : (f.rotateRays shift).rays.size = f.rays.size := Array.size_ofFn
  apply List.ext_getElem
  · rw [Array.length_toList, List.length_rotate, Array.length_toList, size]
  · intro i left right
    let j : Fin (f.rotateRays shift).rays.size := ⟨i, left⟩
    rw [List.getElem_rotate, Array.getElem_toList, Array.getElem_toList]
    refine (f.rotateRaysFrame_ray shift j).trans ?_
    have bound : (i + shift.val) % f.rays.size < f.rays.size :=
      Nat.mod_lt _ (Nat.zero_lt_of_lt shift.isLt)
    change f.rays[((f.rotateRaysFrame shift).rays j).val] = f.rays[(i + shift.val) % f.rays.size]'bound
    rfl

private def encodedStep {S : ValidatedPresentation} (step : {a : StructuralInput // a.source = S}) :
    Transition (encodeShape S.shape) :=
  cast (congrArg (fun v : ValidatedPresentation => Transition (encodeShape v.shape)) step.property)
    (encodedTransition step.val)

private theorem eq_encodedStep_of_heq {S : ValidatedPresentation} {a : StructuralInput} (source : a.source = S)
    (result : Transition (encodeShape S.shape)) (same : HEq result (encodedTransition a)) :
    result = encodedStep ⟨a, source⟩ := by
  subst S
  exact eq_of_heq same

private theorem replay_single_encodedStep {S : ValidatedPresentation} (checked : {a : StructuralInput // a.source = S})
    (move : Move) (applied : step (encodeShape S.shape) move = some (encodedStep checked)) :
    replay (encodeShape S.shape) [move] = some (encodedStep checked) := by
  obtain ⟨checked, rfl⟩ := checked
  exact replay_single_encoded checked move applied

private theorem rotateRays_step (S : ValidatedPresentation) (shift : Fin S.shape.fan.rays.size) :
    step (encodeShape S.shape) (.rotateRays shift.val) =
      some (encodedStep (PresentationShape.rotateRaysStructural S shift)) := by
  let p := S.shape
  let P := encodeShape p
  let e := p.fan.rotateRaysFrame shift
  have ray (i : Fin (p.fan.rotateRays shift).rays.size) :
      (p.fan.rotateRays shift).rays[i] = id p.fan.rays[e.rays i] := p.fan.rotateRaysFrame_ray shift i
  have target : encodeShape (p.inFrame e) =
      { P with rays := P.rays.rotate shift.val } := by
    have equality := encodeFrame p e id ray
    rw [rotatedRays_list] at equality
    simpa [Presentation.mapRays, P] using equality
  have bound : shift.val < P.rays.length := shift.isLt
  change (if shift.val < P.rays.length then
    some (reindex P { P with rays := P.rays.rotate shift.val } .identity) else none) = _
  rw [ite_eq_left bound]
  change some (transition P { P with rays := P.rays.rotate shift.val } Marking.identity P.toric P.exceptional) = _
  rw [← target]
  apply congrArg some
  apply eq_encodedStep_of_heq (PresentationShape.rotateRaysStructural S shift).property
  exact frameTransition S e id ray

private theorem frameRay_columns (A : Matrix (Fin 2) (Fin 2) ℤ) (u : Ray) :
    Fan.frameRay A u = u.1 • (A 0 0, A 1 0) + u.2 • (A 0 1, A 1 1) := by
  apply Prod.ext <;> simp [Fan.frameRay, Matrix.mulVec_apply_eq_sum, Fin.sum_univ_two, mul_comm]

private theorem reframe_step (S : ValidatedPresentation) (A : Matrix (Fin 2) (Fin 2) ℤ)
    (out : {a : StructuralInput // a.source = S}) (checked : PresentationShape.reframeStructural S A = .ok out) :
    step (encodeShape S.shape) (.reframe (A 0 0, A 1 0) (A 0 1, A 1 1)) = some (encodedStep out) := by
  let p := S.shape
  let P := encodeShape p
  let first : Ray := (A 0 0, A 1 0)
  let second : Ray := (A 0 1, A 1 1)
  have unit : A.det = 1 := by
    by_contra notUnit
    simp only [PresentationShape.reframeStructural, dite_eq_right notUnit] at checked
    cases checked
  have determinant : det first second = 1 := by
    change A 0 0 * A 1 1 - A 1 0 * A 0 1 = 1
    simpa only [Matrix.det_fin_two, mul_comm (A 0 1) (A 1 0)] using unit
  cases decoded : Fan.validate (p.fan.rays.map (Fan.frameRay A)) with
  | error err =>
    unfold PresentationShape.reframeStructural at checked
    dsimp only at checked
    rw [dite_eq_left unit] at checked
    split at checked
    · cases checked
    · rename_i fan accepted
      have impossible : Except.error err = Except.ok fan := decoded.symm.trans accepted
      cases impossible
  | ok f =>
    have images : f.rays = p.fan.rays.map (Fan.frameRay A) := Fan.validate_rays decoded
    let e := p.fan.frameChangeOfMap f A unit images
    have equality := PresentationShape.reframeStructural_eq S f A unit images
    have same := Except.ok.inj (checked.symm.trans equality)
    rw [same]
    let forward := fun u : Ray => u.1 • first + u.2 • second
    let backward := fun u : Ray => (det u second, det first u)
    have pair : rayDet first second = 1 := (det_eq_rayDet _ _).symm.trans determinant
    let frame := Fan.rayBasisCoordinates first second pair
    have forward_eq (u : Ray) : frame.symm u = forward u := Fan.rayBasisCoordinates_symm_apply _ _ _ _
    have backward_eq (u : Ray) : frame u = backward u := by
      rw [show frame u = (rayDet u second, rayDet first u) from Fan.rayBasisCoordinates_apply _ _ _ _]
      exact Prod.ext (det_eq_rayDet _ _).symm (det_eq_rayDet _ _).symm
    have ray (j : Fin f.rays.size) : f.rays[j] = forward p.fan.rays[e.rays j] := by
      have bound : j.val < (p.fan.rays.map (Fan.frameRay A)).size := (congrArg Array.size images) ▸ j.isLt
      have oldBound : j.val < p.fan.rays.size := by simpa only [Array.size_map] using bound
      have atRay : f.rays[j.val]'j.isLt = Fan.frameRay A (p.fan.rays[j.val]'oldBound) :=
        (getElem_congr images rfl j.isLt).trans (Array.getElem_map _ bound)
      have index : (e.rays j).val = j.val := by
        simp only [e, Fan.frameChangeOfMap_rays, finCongr_apply, Fin.val_cast]
      refine atRay.trans ((frameRay_columns A _).trans ?_)
      exact congrArg forward (getElem_congr rfl index.symm oldBound)
    have inverse (j : Fin f.rays.size) : backward f.rays[j] = p.fan.rays[e.rays j] := by
      rw [ray j, ← forward_eq, ← backward_eq, LinearEquiv.apply_symm_apply]
    have target : encodeShape (p.inFrame e) = P.mapRays forward := by
      have endpoint := encodeFrame p e forward ray
      have list : f.rays.toList = (P.mapRays forward).rays := by
        rw [images, Array.toList_map]
        simp only [Presentation.mapRays, P]
        exact List.map_congr_left (fun u _ => frameRay_columns A u)
      rw [list] at endpoint
      exact endpoint
    change step P (.reframe first second) = _
    simp only [step, ite_eq_left determinant]
    change some (transition P (P.mapRays forward) Marking.identity (P.toric ∘ backward) P.exceptional) = _
    rw [← target]
    apply congrArg some
    apply eq_encodedStep_of_heq _
    exact frameTransition S e backward inverse

private def Transition.thenDo {p : Presentation} (a : Transition p) (b : Transition a.target) :
    Transition p :=
  ⟨b.target, a.pullback ∘ b.pullback, a.marking.comp b.marking p.boundaryRays.length⟩

private theorem encodeMarking_transport {m n : ℕ} (a : BoundaryMarking m) (same : m = n) :
    encodeMarking (a.transport same) = encodeMarking a := by
  cases same
  rfl

private theorem encodedTransition_comp (a b : StructuralInput) (adjacent : b.source = a.target) :
    encodedTransition (a.comp b adjacent) =
      (encodedTransition a).thenDo (encodedStep ⟨b, adjacent⟩) := by
  obtain ⟨middle, last, rank, size, mark, matrix, certificate⟩ := b
  change middle = a.target at adjacent
  subst middle
  let b : StructuralInput := ⟨a.target, last, rank, size, mark, matrix, certificate⟩
  let p := encodeShape a.source.shape
  let r := encodeShape b.target.shape
  have action :
      (encodedAction a.source b.target (a.comp b rfl).pullbackEquiv.toLinearMap) =
        (encodedAction a.source a.target a.pullbackEquiv.toLinearMap).comp
          (encodedAction a.target b.target b.pullbackEquiv.toLinearMap) := by
    refine Eq.trans ?_ (encodedAction_comp a.source a.target b.target _ _).symm
    apply congrArg (encodedAction a.source b.target)
    apply LinearMap.ext
    intro x
    change (a.comp b rfl).pullbackEquiv x = a.pullbackEquiv (b.pullbackEquiv x)
    rw [a.comp_pullbackEquiv b rfl]
    rfl
  have marking :
      encodeMarking (a.comp b rfl).marking =
        (encodeMarking a.marking).comp (encodeMarking b.marking) p.boundaryRays.length := by
    change encodeMarking (a.marking.comp (b.marking.transport a.sameBoundarySize)) = _
    rw [encodeMarking_comp, encodeMarking_transport, encodedBoundaryCount a.source]
  change Transition.mk r _ _ = Transition.mk r _ _
  exact congrArg₂ (fun map marking => Transition.mk r map marking)
    (congrArg (fun L : r.Free →ₗ[ℤ] p.Free => (L : r.Free → p.Free)) action) marking

private theorem replay_cons_encoded {S : ValidatedPresentation}
    (a : {a : StructuralInput // a.source = S}) (b : {b : StructuralInput // b.source = a.val.target})
    (move : Move) (rest : List Move)
    (applied : step (encodeShape S.shape) move = some (encodedStep a))
    (replayed : replay (encodeShape a.val.target.shape) rest = some (encodedStep b)) :
    replay (encodeShape S.shape) (move :: rest) =
      some (encodedStep ⟨a.val.comp b.val b.property, a.property⟩) := by
  obtain ⟨a, rfl⟩ := a
  change step (encodeShape a.source.shape) move = some (encodedTransition a) at applied
  simp only [replay, encodeShape_valid, not_true_eq_false, ite_false, applied, bind, Option.bind]
  have checked : replay (encodedTransition a).target rest = some (encodedStep b) := replayed
  rw [checked]
  change some ((encodedTransition a).thenDo (encodedStep b)) =
    some (encodedTransition (a.comp b.val b.property))
  rw [encodedTransition_comp a b.val b.property]
  rfl

private theorem replay_nil_encoded (S : ValidatedPresentation) :
    replay (encodeShape S.shape) [] = some (encodedStep ⟨StructuralInput.refl S, rfl⟩) := by
  simp only [replay, encodeShape_valid, ite_true]
  apply congrArg some
  have action : (StructuralInput.refl S).pullbackEquiv = LinearEquiv.refl ℤ (Fin S.rank → ℤ) :=
    StructuralInput.refl_pullbackEquiv S
  change Transition.mk (encodeShape S.shape) (encodeShape S.shape).project Marking.identity =
    Transition.mk (encodeShape S.shape) (encodedAction S S (StructuralInput.refl S).pullbackEquiv.toLinearMap)
      Marking.identity
  rw [action, LinearEquiv.refl_toLinearMap]
  exact congrArg (fun f : (encodeShape S.shape).Free → (encodeShape S.shape).Free =>
    Transition.mk (encodeShape S.shape) f Marking.identity) (encodedAction_refl S).symm

private def ReplaysBefore {S : ValidatedPresentation} (first : {a : StructuralInput // a.source = S})
    (initial : List Move) : Prop :=
  ∀ (next : {a : StructuralInput // a.source = first.val.target}) (suffix : List Move),
    replay (encodeShape first.val.target.shape) suffix = some (encodedStep next) →
      replay (encodeShape S.shape) (initial ++ suffix) =
        some (encodedStep ⟨first.val.comp next.val next.property, first.property⟩)

private theorem replay_before_single {S : ValidatedPresentation} (first : {a : StructuralInput // a.source = S})
    (move : Move) (applied : step (encodeShape S.shape) move = some (encodedStep first)) :
    ReplaysBefore first [move] := by
  intro next suffix continues
  exact replay_cons_encoded first next move suffix applied continues

private theorem encodeWord_replay
    (move_replay : ∀ (S : ValidatedPresentation) (m : ClusterFactorization.Move) (first : {a : StructuralInput // a.source = S}),
      m.interpretStructural S = .ok first → ReplaysBefore first (encodeMove m first.val))
    (S : ValidatedPresentation) (word : List ClusterFactorization.Move)
    (out : {a : StructuralInput // a.source = S})
    (checked : replayStructural S word = .ok out) :
    replay (encodeShape S.shape) (encodeWord S word) = some (encodedStep out) := by
  induction word generalizing S with
  | nil =>
    have same := Except.ok.inj ((replayStructural_nil S).symm.trans checked)
    subst out
    exact replay_nil_encoded S
  | cons m word ih =>
    cases head : m.interpretStructural S with
    | error err =>
      simp only [replayStructural, head, bind, Except.bind] at checked
      cases checked
    | ok first =>
      cases rest : replayStructural first.val.target word with
      | error err =>
        simp only [replayStructural, head, rest, bind, Except.bind] at checked
        cases checked
      | ok next =>
        simp only [replayStructural, head, rest, bind, Except.bind, pure, Except.pure] at checked
        have same := Except.ok.inj checked
        subst out
        simp only [encodeWord, head]
        exact move_replay S m first head next (encodeWord first.val.target word) (ih _ next rest)

private def Presentation.transferCoefficients {p q : Presentation} (same : p = q) :
    p.Free ≃ₗ[ℤ] q.Free := by
  subst q
  exact LinearEquiv.refl ℤ _

private theorem Presentation.transferCoefficients_apply {p q : Presentation} (same : p = q) (x : p.Free)
    (j : q.Index) :
    transferCoefficients same x j =
      x ((((finCongr (congrArg (fun p : Presentation => p.rays.length) same)).symm).sumCongr
        ((finCongr (congrArg (fun p : Presentation => p.labels.length) same)).symm)) j) := by
  subst q
  rcases j with j | j <;> rfl

private theorem Presentation.encodedAuxiliary_input (p : Presentation) (valid : p.Valid) (x : p.Free) :
    encodedAuxiliary (p.shape valid) (transferCoefficients (p.encode_shape valid).symm x) =
      p.auxiliaryCoordinates valid x := by
  let s := p.shape valid
  let f := p.fan valid
  let same := (p.encode_shape valid).symm
  have generators :
      encodedGenerators s (transferCoefficients same x) = reindexCoefficients f (p.labelCount valid) x := by
    funext j
    rcases j with j | j
    · let i := (encodedRayIndex s).symm j
      change transferCoefficients same x (.inl i) = _
      rw [transferCoefficients_apply, reindexCoefficients_inl]
      rfl
    · let i := (encodedLabelIndex s).symm j
      change transferCoefficients same x (.inr i) = _
      rw [transferCoefficients_apply, reindexCoefficients_inr]
      rfl
  change f.reduce s.labels.size (encodedGenerators s (transferCoefficients same x)) =
    reindexReduced f (p.labelCount valid) (f.reduce p.labels.length x)
  rw [generators, reindexCoefficients_reduce]

private theorem Presentation.encodedToLattice_input (p : Presentation) (valid : p.Valid) (x : p.Free) :
    encodedToLattice (p.validated valid) (transferCoefficients (p.encode_shape valid).symm x) = p.toLattice valid x := by
  let C := (p.validated valid).contracted
  change C.projection (encodedAuxiliary (p.shape valid) (transferCoefficients (p.encode_shape valid).symm x)) =
    C.projection (p.auxiliaryCoordinates valid x)
  rw [p.encodedAuxiliary_input]

private theorem Presentation.encodedFromLattice_input (p : Presentation) (valid : p.Valid)
    (x : Fin (p.validated valid).rank → ℤ) :
    transferCoefficients (p.encode_shape valid) (encodedFromLattice (p.validated valid) x) =
      p.fromLattice valid x := by
  let v := p.validated valid
  let same := p.encode_shape valid
  let y := p.fromLattice valid x
  have fixed (q : Presentation) (h : p = q) :
      transferCoefficients h (p.project y) = q.project (transferCoefficients h y) := by
    subst q
    rfl
  have consistent : (transferCoefficients same.symm) y =
      (encodeShape v.shape).project (transferCoefficients same.symm y) :=
    (congrArg (transferCoefficients same.symm) (p.project_fromLattice valid x).symm).trans
      (fixed _ same.symm)
  have coordinates := p.encodedToLattice_input valid y
  rw [p.toLattice_fromLattice] at coordinates
  rw [← encodedFromLattice_to v, coordinates] at consistent
  have reverse {p q : Presentation} (h : p = q) :
      (transferCoefficients h).symm = transferCoefficients h.symm := by
    subst q
    rfl
  change transferCoefficients same (encodedFromLattice v x) = y
  rw [← consistent, ← reverse same, LinearEquiv.apply_symm_apply]

open scoped Fin.IntCast Fin.NatCast in
private theorem encodeMarking_of_input (mark : Marking) {n : ℕ} (positive : 0 < n)
    (bounds : 0 ≤ mark.shift ∧ mark.shift < (n : ℤ)) :
    encodeMarking (mark.toBoundary positive) = mark := by
  let : NeZero n := ⟨positive.ne'⟩
  have shift : ((mark.shift : Fin n).val : ℤ) = mark.shift := by
    rw [Fin.val_intCast, Int.emod_eq_of_lt bounds.1 bounds.2, Int.toNat_of_nonneg bounds.1]
  rcases mark with ⟨reverse, h⟩
  cases reverse <;> simp only [Marking.toBoundary, encodeMarking, shift]

private theorem SignedIsometry.encodedMarking_input (g : SignedIsometry source target) (hs : source.Valid) :
    encodeMarking (g.latticeMarking hs) = g.marking := by
  unfold SignedIsometry.latticeMarking
  apply encodeMarking_of_input
  exact ⟨g.shiftRange.1, g.shiftRange.2.trans_eq (congrArg Int.ofNat (source.boundaryCount hs))⟩

private theorem SignedIsometry.encodedAction_input (g : SignedIsometry source target)
    (hs : source.Valid) (ht : target.Valid) (x : target.Free) :
    Presentation.transferCoefficients (source.encode_shape hs)
      (encodedAction (source.validated hs) (target.validated ht) (g.toLatticeMap hs ht)
        (Presentation.transferCoefficients (target.encode_shape ht).symm x)) = g.pullback *ᵥ x := by
  change Presentation.transferCoefficients (source.encode_shape hs)
    (encodedFromLattice (source.validated hs) (g.toLatticeMap hs ht
      (encodedToLattice (target.validated ht) (Presentation.transferCoefficients (target.encode_shape ht).symm x)))) = _
  rw [source.encodedFromLattice_input, target.encodedToLattice_input, g.fromLattice_map,
    target.fromLattice_toLattice, g.pullback_project hs]

private theorem listOfFn_eq {n m : ℕ} (same : n = m) (f : Fin n → Ray) (g : Fin m → Ray)
    (pointwise : ∀ i, f i = g (finCongr same i)) : List.ofFn f = List.ofFn g := by
  subst m
  exact congrArg List.ofFn (funext pointwise)

private theorem encodeStar (p : PresentationShape) (edge : Fin p.cycle.vertices.length) :
    let j := p.rayOfVertex edge
    let u := p.fan.rays[j] + p.fan.rays[finRotate _ j]
    let P := encodeShape p
    encodeShape (p.starSubdivide edge) =
      { P with rays := P.rays.insertIdx (j.val + 1) u, contractions := u :: P.contractions } := by
  let q := p.starSubdivide edge
  let f := p.fan
  let j := p.rayOfVertex edge
  let h := p.history.minimal_le
  let insert := p.cycle.subdivideInserted h edge
  let lift := p.cycle.subdivideLift h edge
  let new := f.rays[j] + f.rays[finRotate _ j]
  let P := encodeShape p
  apply Presentation.equal_of_fields
  · exact f.starSubdivide_toList j
  · apply listOfFn_eq (p.starSubdivide_labelCount edge)
    intro i
    let index := finCongr (p.starSubdivide_labelCount edge)
    have old := p.starSubdivide_charge edge (index i)
    rw [show finCongr (p.starSubdivide_labelCount edge).symm (index i) = i from index.symm_apply_apply i] at old
    exact old
  · have order : q.history.reverseInsertions =
        ⟨p.cycle.vertices[edge].id, p.cycle.vertices[finRotate _ edge].id, p.cycle.vertices.length⟩ ::
          p.history.reverseInsertions :=
      p.history.reverseInsertions_insert h edge
    change q.history.reverseInsertions.map (fun info => rayForId q info.insertedId) =
      new :: p.history.reverseInsertions.map (fun info => rayForId p info.insertedId)
    rw [order, List.map_cons]
    have newest : rayForId q p.cycle.vertices.length = new := calc
      rayForId q p.cycle.vertices.length = q.fan.rays[q.rayOfVertex insert] :=
        rayForId_at q insert _ (inserted_vertex_id p.cycle h edge)
      _ = q.fan.rays[f.starSubdivideInserted j] :=
        congrArg (fun i : Fin q.fan.rays.size => q.fan.rays[i.val]'i.isLt)
          (p.starSubdivide_rayOfInsertedVertex edge)
      _ = new := f.starSubdivide_get_inserted j
    rw [newest]
    congr 1
    apply List.map_congr_left
    intro info mem
    obtain ⟨i, id⟩ := vertexId_exists p (p.history.reverseInsertions_id_lt mem)
    have id' : q.cycle.vertices[lift i].id = info.insertedId :=
      (congrArg Vertex.id (p.cycle.subdivide_get_lift h edge i)).trans id
    calc
      rayForId q info.insertedId = q.fan.rays[q.rayOfVertex (lift i)] := rayForId_at q _ _ id'
      _ = q.fan.rays[f.starSubdivideLift j (p.rayOfVertex i)] :=
        congrArg (fun a : Fin q.fan.rays.size => q.fan.rays[a.val]'a.isLt) (p.starSubdivide_rayOfVertex edge i)
      _ = p.fan.rays[p.rayOfVertex i] := f.starSubdivide_get_lift j _
      _ = rayForId p info.insertedId := (rayForId_at p i _ id).symm
  · exact f.starSubdivide_get_lift j p.offset

private theorem nextRayMissing (f : Fan) (j : Fin f.rays.size) :
    f.rays[j] + f.rays[finRotate _ j] ∉ f.rays.toList := by
  intro included
  obtain ⟨k, bound, atRay⟩ := List.mem_iff_getElem.mp included
  let i : Fin f.rays.size := ⟨k, bound⟩
  have old : f.rays[i] = f.rays[j] + f.rays[finRotate _ j] := (Array.getElem_toList bound).symm.trans atRay
  have collision : (f.starSubdivide j).rays[f.starSubdivideLift j i] =
      (f.starSubdivide j).rays[f.starSubdivideInserted j] :=
    (f.starSubdivide_get_lift j i).trans (old.trans (f.starSubdivide_get_inserted j).symm)
  exact f.starSubdivideLift_ne_inserted j i ((f.starSubdivide j).ray_index_injective collision)

private theorem starTransition (S : ValidatedPresentation) (edge : Fin S.shape.cycle.vertices.length) :
    let p := S.shape
    let P := encodeShape p
    HEq (transition P (encodeShape (p.starSubdivide edge)) Marking.identity P.toric P.exceptional)
      (encodedTransition (PresentationShape.starStructuralStep S edge).input) := by
  let p := S.shape
  let q := p.starSubdivide edge
  let P := encodeShape p
  let j := p.rayOfVertex edge
  let result := PresentationShape.starStructuralStep S edge
  let mark : BoundaryMarking p.n := ⟨.preserving, ⟨0, p.history.base_pos⟩⟩
  have marking : HEq result.input.marking mark :=
    (heq_of_eq result.marking_eq).trans (BoundaryMarking.heq_of_fields
      (congrArg (fun s : ValidatedPresentation => s.shape.n) result.source_eq) rfl rfl)
  change HEq (transition P (encodeShape q) (encodeMarking mark) P.toric P.exceptional) _
  apply transition_of_restriction result.input result.source_eq result.target_shape mark marking (p.starProjection edge)
  · intro x
    rw [result.embedding_apply, p.starProjection_starInclusion, S.contracted.project_embed]
  · intro r
    rcases p.fan.starSubdivide_eq_inserted_or_lift j r with inserted | ⟨i, lifted⟩
    · subst r
      change encodedAuxiliary p (P.toric ((p.fan.starSubdivide j).rays[p.fan.starSubdivideInserted j])) = _
      rw [p.fan.starSubdivide_get_inserted, encodedAux_missingRay p _ (nextRayMissing p.fan j)]
      exact (starProjection_toricInserted p edge).symm
    · subst r
      change encodedAuxiliary p (P.toric ((p.fan.starSubdivide j).rays[p.fan.starSubdivideLift j i])) = _
      rw [p.fan.starSubdivide_get_lift, encodedAux_toric]
      exact (starProjection_toricLift p edge i).symm
  · intro i
    let index := finCongr (p.starSubdivide_labelCount edge)
    let k := index i
    have old := starProjection_exceptional p edge k
    rw [show finCongr (p.starSubdivide_labelCount edge).symm k = i from index.symm_apply_apply i] at old
    exact (encodedAux_label p k).trans old.symm

private theorem list_insertIdx_split {A : Type*} (l : List A) (a : A) (n : ℕ) (bound : n ≤ l.length) :
    l.insertIdx n a = l.take n ++ a :: l.drop n := by
  induction n generalizing l with
  | zero => rfl
  | succ n ih =>
    cases l with
    | nil => simp at bound
    | cons h t =>
      simp only [List.length_cons, Nat.succ_le_succ_iff] at bound
      simp only [List.insertIdx_succ_cons, List.take_succ_cons, List.drop_succ_cons, ih t bound, List.cons_append]

private theorem starStep_replay (S : ValidatedPresentation) (edge : Fin S.shape.cycle.vertices.length) :
    let p := S.shape
    let j := p.rayOfVertex edge
    let move := Move.star p.fan.rays[j] p.fan.rays[finRotate _ j]
    let result := PresentationShape.starStructuralStep S edge
    ReplaysBefore (⟨result.input, result.source_eq⟩ : {a : StructuralInput // a.source = S}) [move] := by
  let p := S.shape
  let f := p.fan
  let j := p.rayOfVertex edge
  let P := encodeShape p
  let u := f.rays[j]
  let w := f.rays[finRotate _ j]
  let new := u + w
  let result := PresentationShape.starStructuralStep S edge
  have indexed : P.rays.idxOf? u = some j.val := by
    apply List.idxOf?_eq_some_iff.mpr
    refine ⟨j.isLt, Array.getElem_toList _, ?_⟩
    intro k before equal
    let i : Fin f.rays.size := ⟨k, before.trans j.isLt⟩
    have same : f.rays[i] = f.rays[j] := (Array.getElem_toList (before.trans j.isLt)).symm.trans equal
    exact before.ne (congrArg Fin.val (f.ray_index_injective same))
  have succIdx : (finRotate f.rays.size j).val = (j.val + 1) % P.rays.length := by
    rw [finRotate_apply, Fin.val_add]
    change (j.val + (1 % f.rays.size)) % f.rays.size = (j.val + 1) % f.rays.size
    have modulus : 1 % f.rays.size = 1 :=
      Nat.mod_eq_of_lt (by have := f.smoothCycle.three_le; omega)
    rw [modulus]
  have successor : P.rays[(j.val + 1) % P.rays.length]? = some w := by
    rw [← succIdx, List.getElem?_eq_getElem (finRotate _ j).isLt, Array.getElem_toList]
    rfl
  have fresh : P.rays.contains new = false := by
    simpa [P, new, u, w] using nextRayMissing f j
  have target : encodeShape (p.starSubdivide edge) =
      { P with
        rays := P.rays.take (j.val + 1) ++ new :: P.rays.drop (j.val + 1)
        contractions := new :: P.contractions } := by
    have shape := encodeStar p edge
    dsimp only at shape
    rw [list_insertIdx_split _ _ _ (by exact Nat.succ_le_of_lt j.isLt)] at shape
    exact shape
  apply replay_before_single
  change step P (.star u w) = some (encodedStep ⟨result.input, result.source_eq⟩)
  change P.rays.contains (u + w) = false at fresh
  simp only [step, indexed, successor, bind, Option.bind, bne_self_eq_false, Bool.false_or, fresh, Bool.false_eq_true, ite_false]
  change some (transition P
    { P with
      rays := P.rays.take (j.val + 1) ++ new :: P.rays.drop (j.val + 1)
      contractions := new :: P.contractions } Marking.identity P.toric P.exceptional) = _
  rw [← target]
  apply congrArg some
  apply eq_encodedStep_of_heq result.source_eq
  exact starTransition S edge

private theorem realize_transported_word {p q S T : Presentation} (sameSource : p = S) (sameTarget : q = T)
    (g : SignedIsometry S T) (word : List Move) (action : q.Free → p.Free)
    (checked : replay p word = some ⟨q, action, g.marking⟩)
    (proof : ∀ x : T.Free, Presentation.transferCoefficients sameSource
      (action (Presentation.transferCoefficients sameTarget.symm x)) = g.pullback *ᵥ x) :
    Realizes g word := by
  subst p
  subst q
  exact ⟨⟨T, action, g.marking⟩, checked, rfl, rfl, proof⟩

private theorem realize_encoded_word {S T : Presentation} (hs : S.Valid) (ht : T.Valid)
    (g : SignedIsometry S T) (word : List Move) {input : StructuralInput}
    (translation : Translation g hs ht input)
    (checked : replay (encodeShape input.source.shape) word = some (encodedTransition input)) :
    Realizes g word := by
  have compare (source target : ValidatedPresentation)
      (sourceAlign : source = S.validated hs) (targetAlign : target = T.validated ht)
      (action : (Fin target.rank → ℤ) →ₗ[ℤ] Fin source.rank → ℤ)
      (mark : BoundaryMarking source.shape.n)
      (actionAlign : HEq action (g.toLatticeMap hs ht))
      (markAlign : HEq mark (g.latticeMarking hs))
      (replayed : replay (encodeShape source.shape) word =
        some ⟨encodeShape target.shape, encodedAction source target action, encodeMarking mark⟩) :
      Realizes g word := by
    subst source
    subst target
    rw [eq_of_heq actionAlign, eq_of_heq markAlign, g.encodedMarking_input hs] at replayed
    exact realize_transported_word (S.encode_shape hs) (T.encode_shape ht) g word _ replayed
      (g.encodedAction_input hs ht)
  exact compare input.source input.target translation.source_eq translation.target_eq
    input.pullbackEquiv.toLinearMap input.marking translation.action_eq translation.marking_eq checked

private def factorizeFromReplay
    (move_replay : ∀ (S : ValidatedPresentation) (m : ClusterFactorization.Move) (first : {a : StructuralInput // a.source = S}),
      m.interpretStructural S = .ok first → ReplaysBefore first (encodeMove m first.val))
    {S T : Presentation} (hs : S.Valid) (ht : T.Valid)
    (g : SignedIsometry S T) (admissible : g.Admissible) : { word : List Move // Realizes g word } :=
  let encoded := g.translate hs ht
  let factor := ClusterFactorization.factorize encoded.val (g.translated_admissibility hs ht admissible encoded.property)
  let word := encodeWord encoded.val.source factor.val
  ⟨word, realize_encoded_word hs ht g word encoded.property
    (encodeWord_replay move_replay encoded.val.source factor.val ⟨encoded.val, rfl⟩ factor.property)⟩

private theorem relabel_step (S : ValidatedPresentation) (order : Array ℕ)
    (out : {a : StructuralInput // a.source = S}) (checked : PresentationShape.relabelStructural S order = .ok out) :
    step (encodeShape S.shape) (.relabel order.toList) = some (encodedStep out) := by
  obtain ⟨perm, serialization, rfl⟩ := relabelStructural_recovers S order out checked
  let p := S.shape
  let q := p.relabelShape perm
  let P := encodeShape p
  let raw := List.ofFn (fun i => (perm i).val)
  let result := PresentationShape.relabelStructuralStep S perm
  have count : q.labels.size = p.labels.size := Array.size_ofFn
  have rawEq : order.toList = raw := by rw [serialization, Array.toList_ofFn]
  have isPerm : raw.Perm (List.range P.labels.length) := by
    change (List.ofFn ((fun i : Fin p.labels.size => i.val) ∘ perm)).Perm (List.range (List.ofFn p.charge).length)
    rw [List.length_ofFn]
    have vals : List.ofFn (fun j : Fin p.labels.size => j.val) = List.range p.labels.size := by
      apply List.ext_getElem
      · simp
      · intro i hi hj
        rw [List.getElem_ofFn, List.getElem_range]
    rw [← vals]
    exact perm.ofFn_comp_perm _
  have charges : (encodeShape q).labels = List.ofFn (fun i => p.charge (perm i)) := by
    apply listOfFn_eq count
    intro i
    exact congrArg (fun r : Fin p.fan.rays.size => p.fan.rays[r.val]'r.isLt) (p.relabel_label perm i)
  have readLabel (i : Fin p.labels.size) : P.labels[(perm i).val]? = some (p.charge (perm i)) := by
    have bound : (perm i).val < P.labels.length := by simpa only [P, encodeShape, List.length_ofFn] using (perm i).isLt
    rw [List.getElem?_eq_getElem bound, List.getElem_ofFn]
  have mapLabels (l : List (Fin p.labels.size)) :
      ((l.map (fun i => (perm i).val)).mapM fun j => P.labels[j]?) = some (l.map (p.charge ∘ perm)) := by
    induction l with
    | nil => rfl
    | cons i l ih => simp only [List.map_cons, List.mapM_cons, readLabel, bind, Option.bind, ih, Function.comp_apply,
        pure]
  have decoded : (raw.mapM fun i => P.labels[i]?) = some (encodeShape q).labels := by
    rw [charges, show raw = (List.finRange p.labels.size).map (fun i => (perm i).val) from List.ofFn_eq_map,
      mapLabels]
    rw [List.ofFn_eq_map]
    rfl
  let label := fun i : ℕ => P.exceptional (raw[i]?.getD P.labels.length)
  rw [rawEq]
  have reduced : step P (.relabel raw) = some
      (transition P { P with labels := (encodeShape q).labels } Marking.identity P.toric label) := by
    change (do
      if !(decide (raw.Perm (List.range P.labels.length))) then none else
        let names ← raw.mapM (fun i => P.labels[i]?)
        pure (transition P { P with labels := names } Marking.identity P.toric label)) = _
    simp [isPerm, decoded]
  rw [reduced]
  have target : { P with labels := (encodeShape q).labels } = encodeShape q := by
    apply Presentation.equal_of_fields <;> rfl
  rw [target]
  apply congrArg some
  apply eq_encodedStep_of_heq result.source_eq
  apply auxiliaryTransition result
  · intro j
    exact (encodedAux_toric p j).trans (p.relabelPullback_toric perm j).symm
  · intro j
    let i := finCongr count j
    have named : raw[j.val]?.getD P.labels.length = (perm i).val := by
      have bound : j.val < raw.length := List.length_ofFn.symm ▸ (count ▸ j.isLt)
      rw [List.getElem?_eq_getElem bound, Option.getD_some]
      change (List.ofFn fun i => (perm i).val)[j.val]'bound = (perm i).val
      rw [List.getElem_ofFn]
      rfl
    change encodedAuxiliary p (P.exceptional (raw[j.val]?.getD P.labels.length)) =
      (p.relabelPullback perm) (q.exceptional j)
    rw [named, encodedAux_label p (perm i), p.relabelPullback_exceptional]
    rfl

private theorem encodeShape_contractions (p : PresentationShape) :
    (encodeShape p).contractions = p.contractionRays := by
  apply List.ext_getElem
  · simp
  · intro j hleft hright
    have bound : j < p.history.reverseInsertions.length := by simpa [encodeShape] using hleft
    let entry := p.history.reverseInsertions[j]
    let id : Fin p.cycle.vertices.length := ⟨entry.insertedId,
      p.history.reverseInsertions_id_lt (List.getElem_mem bound)⟩
    let atVertex := p.cycle.vertexIdEquiv.symm id
    have named : p.cycle.vertices[atVertex].id = entry.insertedId :=
      congrArg Fin.val (p.cycle.vertexIdEquiv.apply_symm_apply id)
    have read := p.contractionRays_getElem? j bound
    rw [List.getElem?_eq_getElem hright] at read
    change (p.history.reverseInsertions.map (fun info => rayForId p info.insertedId))[j]'hleft = _
    rw [List.getElem_map, rayForId_at p atVertex _ named]
    exact (Option.some.inj read).symm

private theorem shear_eq (v u : Ray) : shear v u = shearRay v u := by
  rw [shear, shearRay, positiveDet, det_eq_rayDet]
  rfl

private theorem unshear_shear (v u : Ray) : unshear v (shearRay v u) = u := by
  rw [unshear, positiveDet, det_eq_rayDet, det_through_shear, shearRay]
  exact add_sub_cancel_right u (max (rayDet u v) 0 • v)

private theorem encodedAux_fiber (p : PresentationShape) (v : Ray) :
    encodedAuxiliary p (fiber (encodeShape p) v) = p.fan.fiber p.labels.size v := by
  unfold encodedAuxiliary Fan.fiber
  apply congrArg (p.fan.reduce p.labels.size)
  funext i
  cases i with
  | inl i =>
    let j := (encodedRayIndex p).symm i
    change positiveDet ((encodeShape p).ray j) v = (rayDet p.fan.rays[i] v)⁺
    rw [positiveDet, det_eq_rayDet, encodedRayIndex_point p j]
    have eq : p.fan.rays[encodedRayIndex p j] = p.fan.rays[i] :=
      congrArg (fun i : Fin p.fan.rays.size => p.fan.rays[i]) ((encodedRayIndex p).apply_symm_apply i)
    rw [eq]
    rfl
  | inr i => rfl

private theorem encodeMutation (p : PresentationShape) (k : Fin p.labels.size) (r : p.MutationResult k) :
    let v := p.charge k
    let q := (encodeShape p).mapRays (shear v)
    encodeShape r.shape = {q with labels := q.labels.set k.val (-v)} := by
  let v := p.charge k
  let q := (encodeShape p).mapRays (shear v)
  apply Presentation.equal_of_fields
  · change r.shape.fan.rays.toList = p.fan.rays.toList.map (shear v)
    rw [r.rays_eq, Array.toList_map]
    exact List.map_congr_left (fun u _ => (shear_eq v u).symm)
  · apply List.ext_getElem
    · simp [Presentation.mapRays, r.labels_size]
    · intro i hi hj
      have bound : i < p.labels.size := by simpa [encodeShape, r.labels_size] using hi
      let j : Fin p.labels.size := ⟨i, bound⟩
      have known := r.charges_eq j
      rw [mutateCharges_apply] at known
      let l := (List.ofFn p.charge).map (shear v)
      have wise : i < (l.set k.val (-v)).length := by simp [l, bound]
      change (List.ofFn r.shape.charge)[i]'hi = (l.set k.val (-v))[i]'wise
      rw [List.getElem_ofFn, List.getElem_set]
      dsimp only [l]
      have left : (⟨i, by simpa only [List.length_ofFn] using hi⟩ : Fin r.shape.labels.size) =
          finCongr r.labels_size.symm j := Fin.ext rfl
      rw [left, known]
      by_cases same : k.val = i
      · have idx : j = k := Fin.ext same.symm
        simp [same, idx, v]
      · have idx : j ≠ k := fun he => same (congrArg Fin.val he.symm)
        simp [same, idx, v, shear_eq, j]
  · change (encodeShape r.shape).contractions = ((encodeShape p).contractions.map (shear v))
    rw [encodeShape_contractions, encodeShape_contractions, r.contractionRays_eq]
    exact List.map_congr_left (fun u _ => (shear_eq v u).symm)
  · change r.shape.fan.rays[r.shape.offset] = shear v p.fan.rays[p.offset]
    rw [shear_eq, ← r.shear_at p.offset]
    apply congrArg (fun i : Fin r.shape.fan.rays.size => r.shape.fan.rays[i])
    apply Fin.ext
    exact r.offset_eq

private theorem mutation_step (S : ValidatedPresentation) (k : Fin S.shape.labels.size)
    (r : S.shape.MutationResult k) :
    let result := r.auxiliaryPullback.structuralStep (source := S)
    step (encodeShape S.shape) (.mutate k.val) = some (encodedStep ⟨result.input, result.source_eq⟩) := by
  let p := S.shape
  let P := encodeShape p
  let v := p.charge k
  let q := (encodeShape p).mapRays (shear v)
  let result := r.auxiliaryPullback.structuralStep (source := S)
  have found : P.labels[k.val]? = some v := by
    have hk : k.val < P.labels.length := List.length_ofFn.symm ▸ k.isLt
    rw [List.getElem?_eq_getElem hk]
    exact congrArg some (List.getElem_ofFn ..)
  have opposite : P.rays.contains (-v) = true := by
    obtain ⟨j, neg⟩ := r.exists_opposite
    apply List.contains_iff_mem.mpr
    rw [← neg]
    exact encodedRay_mem p j
  change exchange P k.val = _
  simp only [exchange, found, bind, Option.bind, opposite, Bool.not_true, Bool.false_eq_true, ite_false]
  change some (transition P {q with labels := q.labels.set k.val (-v)} Marking.identity
    (fun u => let old := unshear v u
      P.toric old + if old = v then -P.exceptional k.val
      else if old = -v then fiber P v - P.exceptional k.val else 0)
    (fun i => if i = k.val then fiber P v - P.exceptional k.val else P.exceptional i)) = _
  rw [← encodeMutation p k r]
  apply congrArg some
  apply eq_encodedStep_of_heq result.source_eq
  apply auxiliaryTransition result
  · intro j
    let old := r.rayIndex j
    have h : r.shape.fan.rays[j] = shearRay v p.fan.rays[old] := by
      simpa only [Equiv.symm_apply_apply, old, v] using r.shear_at old
    change encodedAuxiliary p (P.toric (unshear v r.shape.fan.rays[j]) + _) =
      r.auxiliaryPullback.equivalence (r.shape.generator (.inl j))
    rw [h, unshear_shear, r.auxiliaryPullback.onGenerators, PresentationShape.MutationResult.generatorImage]
    have axis : p.fan.rays[old] = v ↔ old = p.labels[k] := p.fan.ray_index_injective.eq_iff
    change encodedAuxiliary p (P.toric p.fan.rays[old] +
      (if p.fan.rays[old] = v then -P.exceptional k.val
        else if p.fan.rays[old] = -v then fiber P v - P.exceptional k.val else 0)) =
      (if old = p.labels[k] then p.fan.toricBoundary p.labels.size old - p.exceptional k
        else if p.fan.rays[old] = -v then p.fan.toricBoundary p.labels.size old + p.fan.fiber p.labels.size v -
          p.exceptional k else p.fan.toricBoundary p.labels.size old)
    simp only [axis, map_add, P, encodedAux_toric]
    split
    · rw [map_neg, encodedAux_label, sub_eq_add_neg]
    · split <;> simp [encodedAux_fiber, encodedAux_label, sub_eq_add_neg, add_assoc]
  · intro j
    let i := finCongr r.labels_size j
    have hj : finCongr r.labels_size.symm i = j := by apply Fin.ext; rfl
    change encodedAuxiliary p (if j.val = k.val then fiber P v - P.exceptional k.val
      else P.exceptional j.val) = r.auxiliaryPullback.equivalence (r.shape.generator (.inr j))
    rw [r.auxiliaryPullback.onGenerators, ← hj, r.generatorImage_exceptional i]
    have same : (finCongr r.labels_size.symm i).val = i.val := rfl
    rw [same]
    change encodedAuxiliary p (if i.val = k.val then fiber (encodeShape p) v - (encodeShape p).exceptional k.val
      else (encodeShape p).exceptional i.val) = if i = k then p.fan.fiber p.labels.size v - p.exceptional k
        else p.exceptional i
    by_cases h : i = k
    · simp [h, encodedAux_fiber, encodedAux_label]
    · have h' : i.val ≠ k.val := fun e => h (Fin.ext e)
      simp [h, h', encodedAux_label]

private theorem transport_eq_mp {A : Type*} {B : A → Type*} {a b : A}
    (h : a = b) (x : B a) : (h ▸ x : B b) = Eq.mp (congrArg B h) x := by
  cases h
  rfl

private theorem checkedAuxiliaryTransitionBasis {S : ValidatedPresentation} {q : PresentationShape}
    {size : q.n = S.shape.n} {mark : BoundaryMarking S.shape.n}
    {L : q.LatticeCoordinates →ₗ[ℤ] S.shape.LatticeCoordinates}
    {out : {a : StructuralInput // a.source = S ∧ a.target.shape = q}}
    (checked : StructuralInput.validateAuxiliaryMove S q size mark L = .ok out)
    (toric : Ray → (encodeShape S.shape).Free) (label : ℕ → (encodeShape S.shape).Free)
    (rays : ∀ i : Fin q.fan.rays.size, 2 ≤ i.val →
      encodedAuxiliary S.shape (toric q.fan.rays[i]) = L (q.fan.toricBoundary q.labels.size i))
    (labels : ∀ i : Fin q.labels.size,
      encodedAuxiliary S.shape (label i.val) = L (q.exceptional i)) :
    transition (encodeShape S.shape) (encodeShape q) (encodeMarking mark) toric label =
      encodedStep ⟨out.val, out.property.1⟩ := by
  obtain ⟨marked, embedding⟩ := StructuralInput.validateAuxiliaryMove_sound checked
  apply eq_encodedStep_of_heq out.property.1
  apply transition_of_restriction_basis out.val out.property.1 out.property.2 mark marked L _ toric label rays labels
  intro x
  rw [transport_eq_mp (B := fun p => Coordinates p out.val.target.rank),
    transport_eq_mp (B := fun p : ValidatedPresentation => Fin p.rank → ℤ),
    embedding x, S.contracted.project_embed]

private theorem checkedAuxiliaryTransition {S : ValidatedPresentation} {q : PresentationShape}
    {size : q.n = S.shape.n} {mark : BoundaryMarking S.shape.n}
    {L : q.LatticeCoordinates →ₗ[ℤ] S.shape.LatticeCoordinates}
    {out : {a : StructuralInput // a.source = S ∧ a.target.shape = q}}
    (checked : StructuralInput.validateAuxiliaryMove S q size mark L = .ok out)
    (toric : Ray → (encodeShape S.shape).Free) (label : ℕ → (encodeShape S.shape).Free)
    (rays : ∀ i : Fin q.fan.rays.size,
      encodedAuxiliary S.shape (toric q.fan.rays[i]) = L (q.fan.toricBoundary q.labels.size i))
    (labels : ∀ i : Fin q.labels.size,
      encodedAuxiliary S.shape (label i.val) = L (q.exceptional i)) :
    transition (encodeShape S.shape) (encodeShape q) (encodeMarking mark) toric label =
      encodedStep ⟨out.val, out.property.1⟩ :=
  checkedAuxiliaryTransitionBasis checked toric label (fun i _ => rays i) labels

private theorem reorderHistory_step (S : ValidatedPresentation) (order : Array ℕ)
    (out : {a : StructuralInput // a.source = S})
    (checked : PresentationShape.reorderHistoryStructural S order = .ok out) :
    step (encodeShape S.shape) (.reorderContractions (encodeShape out.val.target.shape).contractions) =
      some (encodedStep out) := by
  obtain ⟨cycle, history, size, isPerm, result, decoded, rfl⟩ := reorderHistoryStructural_recovers S order out checked
  let p := S.shape
  let q := withHistory p cycle history size
  have target : result.val.target.shape = q := result.property.2
  rw [show (encodeShape result.val.target.shape).contractions = (encodeShape q).contractions from
    congrArg (fun shape => (encodeShape shape).contractions) target]
  have permutation : (encodeShape q).contractions.Perm (encodeShape p).contractions := by
    rw [encodeShape_contractions, encodeShape_contractions]
    exact isPerm
  change (if decide ((encodeShape q).contractions.Perm (encodeShape p).contractions) then
    some (reindex (encodeShape p) { encodeShape p with contractions := (encodeShape q).contractions } .identity)
    else none) = _
  rw [ite_eq_left (decide_eq_true permutation)]
  change some (transition (encodeShape p) (encodeShape q) _ (encodeShape p).toric (encodeShape p).exceptional) = _
  exact congrArg some (checkedAuxiliaryTransition decoded _ _ (encodedAux_toric p) (encodedAux_label p))

private theorem rayForId_map {p q : PresentationShape}
    (names : Fin q.cycle.vertices.length ≃ Fin p.cycle.vertices.length)
    (rename : ℕ → ℕ) (f : Ray → Ray)
    (ids : ∀ i, q.cycle.vertices[i].id = rename p.cycle.vertices[names i].id)
    (rays : ∀ i, q.fan.rays[q.rayOfVertex i] = f p.fan.rays[p.rayOfVertex (names i)])
    (id : ℕ) (inserted : id ∈ p.history.reverseInsertions.map Insertion.insertedId)
    (fixed : rename id = id) :
    rayForId q id = f (rayForId p id) := by
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp inserted
  let v : Fin p.cycle.vertices.length := ⟨a.insertedId, p.history.reverseInsertions_id_lt ha⟩
  let j := p.cycle.vertexIdEquiv.symm v
  let i := names.symm j
  have old : p.cycle.vertices[j].id = a.insertedId := congrArg Fin.val (p.cycle.vertexIdEquiv.apply_symm_apply v)
  have matched : names i = j := names.apply_symm_apply j
  have new : q.cycle.vertices[i].id = a.insertedId :=
    (ids i).trans ((congrArg (fun k : Fin p.cycle.vertices.length => rename p.cycle.vertices[k].id)
      matched).trans ((congrArg rename old).trans fixed))
  rw [rayForId_at q i _ new, rayForId_at p j _ old, rays i]
  exact congrArg (fun k : Fin p.cycle.vertices.length => f p.fan.rays[p.rayOfVertex k]) matched

private theorem boundaryRotation_contractions (p : PresentationShape) {shift : Fin p.n}
    (r : p.history.Rotation shift) :
    (encodeShape (boundaryRotation p r)).contractions = (encodeShape p).contractions := by
  change r.history.reverseInsertions.map _ = p.history.reverseInsertions.map _
  rw [r.reverseInsertions_eq, List.map_map]
  apply List.map_congr_left
  intro a ha
  exact rayForId_map (p := p) (q := boundaryRotation p r) r.indices (History.rotateId shift) id
    (fun j => congrArg Vertex.id (r.vertices_at j))
    (fun j => congrArg (fun i : Fin p.fan.rays.size => p.fan.rays[i]) (boundaryRotation_ray p r j))
    a.insertedId (List.mem_map.mpr ⟨a, ha, rfl⟩)
    (History.rotateId_ge shift (p.history.reverseInsertions_id_ge ha))

private theorem retainedNamed_ids {n : ℕ} {c : Cycle n} (h : History n c)
    (name : Fin c.vertices.length ↪ Ray) :
    ((namedVertices c name).filter (fun a => decide (a.1 < n))).map Prod.fst = List.range n := by
  induction h with
  | initial pos =>
    have atInitial (i : Fin (Cycle.initial n pos).vertices.length) :
        ((Cycle.initial n pos).vertices.get i).id = i.val := by
      simp [Cycle.vertices_initial]
    have count : (Cycle.initial n pos).vertices.length = n := by simp [Cycle.vertices_initial]
    have values : (namedVertices (Cycle.initial n pos) name).filter (fun a => decide (a.1 < n)) =
        namedVertices (Cycle.initial n pos) name := by
      apply List.filter_eq_self.mpr
      intro a mem
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp mem
      simp only [atInitial, decide_eq_true_eq]
      simpa only [count] using i.isLt
    rw [values, namedVertices, List.map_map]
    simp only [atInitial]
    apply List.ext_getElem
    · simp [count]
    · intro i hi hj
      rw [List.getElem_map, List.getElem_finRange, List.getElem_range]
      rfl
  | @insert c previous lower edge ih =>
    rw [namedVertices_insert c lower edge name, filter_insertIdx_of_false _ _ (by simp [Nat.not_lt.mpr lower])]
    exact ih (nameBeforeInsert c lower edge name)

private theorem encodedBoundary_get (S : ValidatedPresentation) (j : Fin S.shape.n) :
    (encodeShape S.shape).boundaryRays[j.val]? = some (rayForId S.shape j.val) := by
  let p := S.shape
  let P := encodeShape p
  let name : Fin p.cycle.vertices.length ↪ Ray := ⟨fun i => p.fan.rays[p.rayOfVertex i],
    fun _ _ h => p.rayOfVertex.injective (p.fan.ray_index_injective h)⟩
  let nodes := (namedVertices p.cycle name).filter (fun a => decide (a.1 < p.n))
  have atRay (i : Fin p.cycle.vertices.length) :
      p.fan.rays[p.rayOfVertex i] ∈ p.contractionRays ↔ p.n ≤ p.cycle.vertices[i].id :=
    contractionRays_mem p i
  have anchored : (namedVertices p.cycle name).map Prod.snd = P.anchoredRays := by
    have originIndex : P.rays.idxOf P.origin = p.offset.val := by
      have nop : P.rays.Nodup := (encodeShape_valid S).2.1
      have bound : p.offset.val < P.rays.length := Array.length_toList.symm ▸ p.offset.isLt
      have ray : P.rays[p.offset.val]'bound = P.origin := Array.getElem_toList _
      exact ray ▸ nop.idxOf_getElem p.offset.val bound
    rw [Presentation.anchoredRays, originIndex, namedVertices, List.map_map]
    apply List.ext_getElem
    · simp [P, p.cycle_length]
    · intro i hi hj
      rw [List.getElem_map, List.getElem_finRange, List.getElem_rotate]
      have length : P.rays.length = p.fan.rays.size := Array.length_toList
      have mBound : (i + p.offset.val) % P.rays.length < p.fan.rays.toList.length :=
        Nat.mod_lt _ (by simpa only [length] using p.offset.pos)
      change p.fan.rays[(p.rayOfVertex ⟨i, _⟩).val] = p.fan.rays.toList[(i + p.offset.val) % P.rays.length]'mBound
      rw [Array.getElem_toList]
      exact getElem_congr rfl (by simpa only [length] using p.rayOfVertex_val ⟨i, _⟩) _
  have names : nodes.map Prod.snd = P.boundaryRays := by
    let keep := fun u => !P.contractions.contains u
    have filtered : nodes.map Prod.snd = P.anchoredRays.filter keep := by
      rw [← anchored, List.filter_map]
      apply congrArg (List.map Prod.snd)
      apply List.filter_congr
      intro a mem
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp mem
      change decide (p.cycle.vertices[i].id < p.n) = !P.contractions.contains p.fan.rays[p.rayOfVertex i]
      rw [encodeShape_contractions]
      simp only [List.contains_eq_mem, atRay i]
      change decide (p.cycle.vertices[i].id < p.n) = !decide (p.n ≤ p.cycle.vertices[i].id)
      symm
      by_cases h : p.n ≤ p.cycle.vertices[i].id
      · rw [decide_eq_true h, decide_eq_false (Nat.not_lt_of_ge h)]; rfl
      · rw [decide_eq_false h, decide_eq_true (Nat.lt_of_not_ge h)]; rfl
    rw [filtered]
    exact filter_rotate_anchor P.rays P.origin keep (P.origin_mem (encodeShape_valid S)).1
      (by simpa [keep] using (P.origin_mem (encodeShape_valid S)).2)
  have ids : nodes.map Prod.fst = List.range p.n := retainedNamed_ids p.history name
  have length : nodes.length = p.n := by simpa only [List.length_map, List.length_range] using congrArg List.length ids
  have bound : j.val < nodes.length := by simpa only [length] using j.isLt
  have idEq : (nodes[j.val]'bound).1 = j.val := by
    have value := congrArg (fun l : List ℕ => l[j.val]?) ids
    rw [List.getElem?_map, List.getElem?_eq_getElem bound, Option.map_some,
      List.getElem?_eq_getElem (by simpa only [List.length_range] using j.isLt), List.getElem_range] at value
    exact Option.some.inj value
  have inCycle : nodes[j.val]'bound ∈ namedVertices p.cycle name :=
    (List.mem_filter.mp (List.getElem_mem bound)).1
  obtain ⟨i, _, paired⟩ := List.mem_map.mp inCycle
  have vertexId : p.cycle.vertices[i].id = j.val := (congrArg Prod.fst paired).trans idEq
  have vertexRay : (nodes[j.val]'bound).2 = p.fan.rays[p.rayOfVertex i] := (congrArg Prod.snd paired).symm
  rw [← names, List.getElem?_map, List.getElem?_eq_getElem bound, Option.map_some,
    vertexRay, rayForId_at p i j.val vertexId]

private theorem rotateBoundary_step (S : ValidatedPresentation) (shift : Fin S.shape.n)
    (out : {a : StructuralInput // a.source = S})
    (checked : PresentationShape.rotateBoundaryStructural S shift = .ok out) :
    step (encodeShape S.shape) (.rotateBoundary shift.val) = some (encodedStep out) := by
  obtain ⟨r, result, decoded, rfl⟩ := rotateBoundaryStructural_recovers S shift out checked
  let p := S.shape
  let P := encodeShape p
  let q := boundaryRotation p r
  change (do let origin ← P.boundaryRays[shift.val]?
             pure (reindex P {P with origin := origin} ⟨.preserving, shift.val⟩)) = _
  rw [encodedBoundary_get S shift, rayForId_at p r.origin shift.val r.origin_id]
  have target : { P with origin := p.fan.rays[p.rayOfVertex r.origin] } = encodeShape q := by
    exact Presentation.equal_of_fields rfl rfl (boundaryRotation_contractions p r).symm rfl
  change some (reindex P { P with origin := p.fan.rays[p.rayOfVertex r.origin] } _) = _
  rw [target]
  exact congrArg some (checkedAuxiliaryTransition decoded _ _ (encodedAux_toric p) (encodedAux_label p))

private def reflectTail (l : List Ray) : List Ray :=
  match l with
  | [] => []
  | first :: rest => first :: rest.reverse

private theorem reflectTail_length (l : List Ray) : (reflectTail l).length = l.length := by
  cases l <;> simp [reflectTail]

private theorem reflectTail_at (l : List Ray) (i : ℕ) (bound : i < (reflectTail l).length) :
    (reflectTail l)[i]'bound =
    l[if i = 0 then 0 else l.length - i]'(by
      have size := reflectTail_length l
      split <;> omega) := by
  cases l with
  | nil => simp [reflectTail] at bound
  | cons first rest =>
    cases i with
    | zero => rfl
    | succ i =>
      simp only [reflectTail, List.getElem_cons_succ, List.getElem_reverse, Nat.succ_ne_zero,
        ite_false, List.length_cons]
      have bound' : i < rest.length := by simpa [reflectTail] using bound
      have mid : rest.length - 1 - i + 1 < (first :: rest).length := by simp only [List.length_cons]; omega
      exact (List.getElem_cons_succ first rest _ mid).symm.trans
        (getElem_congr (rfl : first :: rest = first :: rest) (by omega) mid)

private theorem reflectedShape_encoded (p : PresentationShape) (f : Fan)
    (size : p.fan.rays.size = f.rays.size)
    (onRays : ∀ i : Fin p.fan.rays.size, f.rays[reflectIndex p f size i] = reflectRay p.fan.rays[i]) :
    encodeShape (rayReflection p f size) =
      { (encodeShape p).mapRays reflectRay with
        rays := reflectTail ((encodeShape p).rays.map reflectRay) } := by
  let q := rayReflection p f size
  let go := reflectIndex p f size
  apply Presentation.equal_of_fields
  · have length : (p.fan.rays.toList.map reflectRay).length = f.rays.size := by
      simpa only [List.length_map, Array.length_toList] using size
    apply List.ext_getElem (by rw [Array.length_toList, reflectTail_length, length])
    intro j hj hk
    let i : Fin f.rays.size := ⟨j, by simpa only [Array.length_toList] using hj⟩
    let k := go.symm i
    have find : go k = i := go.apply_symm_apply i
    have val := reflectIndex_val p f size k
    change (go k).val = _ at val
    have iVal : i.val = if k.val = 0 then 0 else p.fan.rays.size - k.val :=
      (congrArg Fin.val find).symm.trans val
    have kVal : k.val = if j = 0 then 0 else f.rays.size - j := by
      have bound := k.isLt
      change j = _ at iVal
      split at iVal <;> split <;> omega
    rw [reflectTail_at _ j hk, List.getElem_map]
    rw [Array.getElem_toList, Array.getElem_toList]
    refine (congrArg (fun u : Fin f.rays.size => f.rays[u]) find.symm).trans ((onRays k).trans ?_)
    apply congrArg reflectRay
    have len : ((encodeShape p).rays.map reflectRay).length = f.rays.size := length
    have same : k.val = if j = 0 then 0 else ((encodeShape p).rays.map reflectRay).length - j := by
      rw [len]
      exact kVal
    exact getElem_congr (rfl : p.fan.rays = p.fan.rays) same k.isLt
  · rw [Presentation.mapRays, List.map_ofFn]
    apply listOfFn_eq (m := p.labels.size) Array.size_map
    intro i
    change f.rays[(p.labels.map go)[i.val]'(by simpa only [Array.size_map] using i.isLt)] = reflectRay p.fan.rays[p.labels[i]]
    exact (congrArg (fun t : Fin f.rays.size => f.rays[t]) (Array.getElem_map go (xs := p.labels) _)).trans (onRays (p.labels[i]))
  · change p.history.reflect.history.reverseInsertions.map _ = (p.history.reverseInsertions.map _).map _
    rw [p.history.reflect_reverseInsertions, List.map_map, List.map_map]
    apply List.map_congr_left
    intro a ha
    exact rayForId_map (p := p) (q := q) p.history.reflect.indices (History.reflectId p.n) reflectRay
      (fun j => congrArg Vertex.id (p.history.reflect_vertices_at j))
      (fun j => (congrArg (fun i : Fin f.rays.size => f.rays[i]) (rayReflection_vertex p f size j)).trans
        (onRays (p.rayOfVertex (p.history.reflect.indices j))))
      a.insertedId (List.mem_map.mpr ⟨a, ha, rfl⟩) (History.reflectId_ge (p.history.reverseInsertions_id_ge ha))
  · exact onRays p.offset

private theorem reverseOrientation_step (S : ValidatedPresentation)
    (out : {a : StructuralInput // a.source = S})
    (checked : PresentationShape.reverseOrientationStructural S = .ok out) :
    step (encodeShape S.shape) .reverseOrientation = some (encodedStep out) := by
  obtain ⟨f, size, onRays, res, decoded, rfl⟩ := reverseOrientationStructural_recovers S out checked
  let p := S.shape
  let P := encodeShape p
  let go := reflectIndex p f size
  change some (transition P { P.mapRays reflectRay with rays := reflectTail (P.rays.map reflectRay) }
    ⟨.reversing, 0⟩ (fun u => P.toric (reflectRay u)) P.exceptional) = _
  rw [← reflectedShape_encoded p f size onRays]
  apply congrArg some
  apply checkedAuxiliaryTransition decoded
  · intro j
    have seen := onRays (go.symm j)
    have back : go (go.symm j) = j := go.apply_symm_apply j
    have reflected : reflectRay f.rays[j] = p.fan.rays[go.symm j] := by
      have e := (congrArg (fun t : Fin f.rays.size => f.rays[t]) back.symm).trans seen
      simpa [reflectRay] using congrArg reflectRay e
    rw [reflected, encodedAux_toric, reflectionPullback_toric p f size onRays]
  · intro j
    exact (encodedAux_label p (finCongr Array.size_map j)).trans (reflectionPullback_label p f size j).symm

private theorem unstar_step (S : ValidatedPresentation) (u : Ray)
    (out : {a : StructuralInput // a.source = S}) (checked : (ClusterFactorization.Move.unstar u).interpretStructural S = .ok out) :
    step (encodeShape S.shape) (.unstar u) = some (encodedStep out) := by
  obtain ⟨i, r, rfl, removed, res, decoded, rfl⟩ := interpretUnstar_recovers S u out checked
  let p := S.shape
  let P := encodeShape p
  let q := r.shape
  let u := p.fan.rays[i]
  let prev := (finRotate p.fan.rays.size).symm i
  let next := finRotate p.fan.rays.size i
  have indexed : P.rays.idxOf? u = some i.val := by
    apply List.idxOf?_eq_some_iff.mpr
    refine ⟨i.isLt, Array.getElem_toList _, ?_⟩
    intro k before equal
    let j : Fin p.fan.rays.size := ⟨k, before.trans i.isLt⟩
    have same : p.fan.rays[j] = p.fan.rays[i] :=
      (Array.getElem_toList (before.trans i.isLt)).symm.trans equal
    exact before.ne (congrArg Fin.val (p.fan.ray_index_injective same))
  have size : P.rays.length = p.fan.rays.size := Array.length_toList
  have nextVal : next.val = (i.val + 1) % P.rays.length := by
    rw [show next = finRotate _ i from rfl, finRotate_apply, Fin.val_add]
    change (i.val + (1 % p.fan.rays.size)) % p.fan.rays.size = _
    rw [size, Nat.mod_eq_of_lt (by have := p.fan.smoothCycle.three_le; omega : 1 < p.fan.rays.size)]
  have prevVal : prev.val = (i.val + P.rays.length - 1) % P.rays.length := by
    have := i.neZero
    have one : (1 : Fin p.fan.rays.size).val = 1 := by
      rw [Fin.val_one', Nat.mod_eq_of_lt (by have := p.fan.smoothCycle.three_le; omega)]
    rw [show prev = (finRotate _).symm i from rfl, finRotate_symm_apply, size, Fin.val_sub, one]
    congr
    have := p.fan.smoothCycle.three_le
    omega
  have nextRay : P.rays[(i.val + 1) % P.rays.length]? = some p.fan.rays[next] := by
    rw [← nextVal, List.getElem?_eq_getElem next.isLt, Array.getElem_toList]
    rfl
  have prevRay : P.rays[(i.val + P.rays.length - 1) % P.rays.length]? = some p.fan.rays[prev] := by
    rw [← prevVal, List.getElem?_eq_getElem prev.isLt, Array.getElem_toList]
    rfl
  have contracted : u ∈ P.contractions := by
    rw [encodeShape_contractions]
    exact unstar_contracted removed
  have sum : p.fan.rays[prev] + p.fan.rays[next] = u := (Fan.unstarSubdivide_sound r.fan_ok).2.symm
  have unlabeled : u ∉ P.labels := by
    intro mem
    obtain ⟨j, equal⟩ := List.mem_ofFn.mp mem
    exact r.labels_avoid j (p.fan.ray_index_injective equal)
  obtain ⟨origin, charges⟩ := unstar_origin_and_labels removed
  have target : encodeShape q = { P with rays := P.rays.erase u, contractions := P.contractions.erase u } := by
    apply Presentation.equal_of_fields
    · change q.fan.rays.toList = p.fan.rays.toList.erase u
      have atRay : P.rays[i.val]'i.isLt = u := Array.getElem_toList _
      have first : P.rays.idxOf u = i.val := atRay ▸ (encodeShape_valid S).2.1.idxOf_getElem i.val i.isLt
      rw [(Fan.unstarSubdivide_sound r.fan_ok).1, Array.toList_eraseIdx, List.erase_eq_eraseIdx_of_idxOf first]
    · exact listOfFn_eq r.labels_size _ _ charges
    · change (encodeShape q).contractions = P.contractions.erase u
      rw [encodeShape_contractions, encodeShape_contractions, PresentationShape.unstarSubdivide_contractionRays removed]
    · exact origin
  change (do let j ← P.rays.idxOf? u
             let a ← P.rays[(j + P.rays.length - 1) % P.rays.length]?
             let b ← P.rays[(j + 1) % P.rays.length]?
             if u ∉ P.contractions ∨ a + b ≠ u ∨ u ∈ P.labels then none
             else pure (transition P { P with rays := P.rays.erase u, contractions := P.contractions.erase u }
               .identity (fun v => P.toric v + if v = a ∨ v = b then P.toric u else 0) P.exceptional)) = _
  rw [indexed]
  simp only [bind, Option.bind, prevRay, nextRay, contracted, sum, unlabeled, not_true_eq_false,
    ne_self_iff_false, false_or, or_false, ite_false, pure]
  rw [← target]
  apply congrArg some
  apply checkedAuxiliaryTransitionBasis decoded
  · intro j kept
    let k := unstarLift r j
    have old : q.fan.rays[j] = p.fan.rays[k] := unstarLift_ray r j
    change encodedAuxiliary p (P.toric q.fan.rays[j] +
      (if q.fan.rays[j] = p.fan.rays[prev] ∨ q.fan.rays[j] = p.fan.rays[next] then P.toric u else 0)) = _
    rw [old, map_add, encodedAux_toric, q.fan.toricBoundary_remaining q.labels.size ⟨j, kept⟩, unstar_basis]
    have atPrev : p.fan.rays[k] = p.fan.rays[prev] ↔ k = prev := p.fan.ray_index_injective.eq_iff
    have atNext : p.fan.rays[k] = p.fan.rays[next] ↔ k = next := p.fan.ray_index_injective.eq_iff
    simp only [atPrev, atNext]
    rw [apply_ite (encodedAuxiliary p), encodedAux_toric p i, map_zero]
  · intro j
    exact (encodedAux_label p (finCongr r.labels_size j)).trans (unstar_label r j).symm

private theorem encodeMove_replay (S : ValidatedPresentation) (m : ClusterFactorization.Move)
    (out : {a : StructuralInput // a.source = S}) (checked : m.interpretStructural S = .ok out) :
    ReplaysBefore out (encodeMove m out.val) := by
  cases m with
  | star u v =>
    obtain ⟨edge, tail, head, rfl⟩ := interpretStar_recovers S u v out checked
    rw [← tail, ← head]
    have next : S.shape.rayOfVertex (finRotate _ edge) = finRotate _ (S.shape.rayOfVertex edge) :=
      S.shape.rayOfVertex_succ edge
    rw [show S.shape.fan.rays[S.shape.rayOfVertex (finRotate _ edge)] =
      S.shape.fan.rays[finRotate _ (S.shape.rayOfVertex edge)] from
        congrArg (fun j : Fin S.shape.fan.rays.size => S.shape.fan.rays[j]) next]
    exact starStep_replay S edge
  | unstar u => exact replay_before_single out _ (unstar_step S u out checked)
  | mutate k =>
    unfold ClusterFactorization.Move.interpretStructural at checked
    dsimp only at checked
    split at checked
    · rename_i bound
      let i : Fin S.shape.labels.size := ⟨k, bound⟩
      cases decoded : S.shape.mutate i with
      | error err => simp only [i, decoded, Except.mapError, bind, Except.bind] at checked; cases checked
      | ok r =>
        simp only [i, decoded, Except.mapError, bind, Except.bind, pure, Except.pure] at checked
        rw [← Except.ok.inj checked]
        exact replay_before_single _ _ (mutation_step S i r)
    · cases checked
  | reframe matrix =>
    change (PresentationShape.reframeStructural S matrix).mapError _ = .ok out at checked
    cases decoded : PresentationShape.reframeStructural S matrix with
    | error err => rw [decoded] at checked; cases checked
    | ok res =>
      rw [decoded] at checked
      exact replay_before_single out _ (reframe_step S matrix out (decoded.trans (congrArg Except.ok (Except.ok.inj checked))))
  | relabel order =>
    change (PresentationShape.relabelStructural S order).mapError _ = .ok out at checked
    cases decoded : PresentationShape.relabelStructural S order with
    | error err => rw [decoded] at checked; cases checked
    | ok res =>
      rw [decoded] at checked
      exact replay_before_single out _ (relabel_step S order out (decoded.trans (congrArg Except.ok (Except.ok.inj checked))))
  | reverseOrientation =>
    rw [ClusterFactorization.Move.interpretStructural_reverseOrientation] at checked
    cases decoded : PresentationShape.reverseOrientationStructural S with
    | error err => rw [decoded] at checked; cases checked
    | ok res =>
      rw [decoded] at checked
      exact replay_before_single out _ (reverseOrientation_step S out (decoded.trans (congrArg Except.ok (Except.ok.inj checked))))
  | rotateBoundary shift =>
    by_cases bound : shift < S.shape.n
    · let i : Fin S.shape.n := ⟨shift, bound⟩
      rw [show shift = i.val from rfl, ClusterFactorization.Move.interpretStructural_rotateBoundary] at checked
      cases decoded : PresentationShape.rotateBoundaryStructural S i with
      | error err => rw [decoded] at checked; cases checked
      | ok res =>
        rw [decoded] at checked
        exact replay_before_single out _ (rotateBoundary_step S i out (decoded.trans (congrArg Except.ok (Except.ok.inj checked))))
    · simp [ClusterFactorization.Move.interpretStructural, bound] at checked
  | rotateRays shift =>
    unfold ClusterFactorization.Move.interpretStructural at checked
    dsimp only at checked
    split at checked
    · rename_i bound
      rw [← Except.ok.inj checked]
      exact replay_before_single _ _ (rotateRays_step S ⟨shift, bound⟩)
    · cases checked
  | reorderHistory order =>
    rw [ClusterFactorization.Move.interpretStructural_reorderHistory] at checked
    cases decoded : PresentationShape.reorderHistoryStructural S order with
    | error err => rw [decoded] at checked; cases checked
    | ok res =>
      rw [decoded] at checked
      exact replay_before_single out _ (reorderHistory_step S order out (decoded.trans (congrArg Except.ok (Except.ok.inj checked))))

end

/-- The lattice evaluation of finite legal words realizes every admissible signed boundary
isometry between the two specified presentations. -/
theorem exists_word_realizing {source target : Presentation} (hs : source.Valid) (ht : target.Valid)
    (g : SignedIsometry source target) (admissible : g.Admissible) :
    ∃ word : List Move, Realizes g word :=
  let solution := factorizeFromReplay encodeMove_replay hs ht g admissible
  ⟨solution.val, solution.property⟩

end BoundaryFactorizationChallenge
