/-
Copyright (c) 2026 The ClusterFactorization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ClusterFactorization contributors
-/

module

public import ClusterFactorization.Boundary.History
public import ClusterFactorization.Fan.StarSubdivision.Basic

/-!
# Input and combinatorial validation

The boundary cycle is aligned with the rays by a cyclic shift. The lattice
conditions on the contracted boundary are checked separately from this shape.
-/

public section

namespace ClusterFactorization

/-- Finite input data for a decorated fan with a specified boundary subdivision history. -/
structure RawPresentation where
  /-- Candidate primitive rays in positive cyclic order. -/
  rays : Array (ℤ × ℤ)
  /-- The position of the ray carrying each interior label. -/
  labels : Array ℕ
  /-- The number of components before the boundary subdivisions. -/
  n : ℕ
  /-- The edge to subdivide at each step, indexed in the cycle at that step. -/
  nodeHistory : Array ℕ
  /-- The ray position corresponding to each vertex position in the final cycle. -/
  finalCycleMap : Array ℕ
  deriving Repr

/-- The rays, label positions and directed boundary history of a presentation. -/
structure PresentationShape where
  /-- The validated ray cycle. -/
  fan : Fan
  /-- The ray carrying each interior label, with its index bounded by the ray count. -/
  labels : Array (Fin fan.rays.size)
  /-- The number of components before the boundary subdivisions. -/
  n : ℕ
  /-- The directed boundary cycle obtained by replaying the subdivisions. -/
  cycle : Boundary.Cycle n
  /-- The subdivisions linking the minimal boundary to `cycle`. -/
  history : Boundary.History n cycle
  cycle_length : cycle.vertices.length = fan.rays.size
  /-- The ray corresponding to the first vertex. This determines the cyclic correspondence. -/
  offset : Fin fan.rays.size

/-- Match a position in the directed cycle to its ray. -/
def PresentationShape.rayOfVertex (p : PresentationShape) :
    Fin p.cycle.vertices.length ≃ Fin p.fan.rays.size :=
  haveI := p.offset.neZero
  (finCongr p.cycle_length).trans (Equiv.addRight p.offset)

namespace PresentationShape

/-- The vertex-to-ray correspondence is addition by the stored offset modulo the cycle length. -/
theorem rayOfVertex_val (p : PresentationShape) (i : Fin p.cycle.vertices.length) :
    (p.rayOfVertex i).val = (i.val + p.offset.val) % p.fan.rays.size := by
  rfl

/-- Perform a star step at a directed boundary edge. Old label identities are transported along
their old rays, and the new vertex is recorded in the subdivision history. -/
@[expose] def starSubdivide (p : PresentationShape) (edge : Fin p.cycle.vertices.length) :
    PresentationShape :=
  let j := p.rayOfVertex edge
  let hn := p.history.minimal_le
  { fan := p.fan.starSubdivide j
    labels := p.labels.map (p.fan.starSubdivideLift j)
    n := p.n
    cycle := p.cycle.subdivide hn edge
    history := .insert p.history hn edge
    cycle_length := by rw [Boundary.Cycle.length_subdivide, Fan.starSubdivide_size, p.cycle_length]
    offset := p.fan.starSubdivideLift j p.offset }

/-- No labels are created or removed by the decorated star step. -/
theorem starSubdivide_labelCount (p : PresentationShape) (edge : Fin p.cycle.vertices.length) :
    (p.starSubdivide edge).labels.size = p.labels.size := by
  exact Array.size_map

/-- Every interior label stays on the lift of its original ray. -/
theorem starSubdivide_label (p : PresentationShape) (edge : Fin p.cycle.vertices.length)
    (i : Fin p.labels.size) :
    (p.starSubdivide edge).labels[finCongr (p.starSubdivide_labelCount edge).symm i] =
      p.fan.starSubdivideLift (p.rayOfVertex edge) p.labels[i] := by
  exact Array.getElem_map _ _

/-- The inserted ray carries no interior label. -/
theorem starSubdivide_label_ne_inserted (p : PresentationShape) (edge : Fin p.cycle.vertices.length)
    (i : Fin (p.starSubdivide edge).labels.size) :
    (p.starSubdivide edge).labels[i] ≠ p.fan.starSubdivideInserted (p.rayOfVertex edge) := by
  let e := finCongr (p.starSubdivide_labelCount edge)
  have h := p.starSubdivide_label edge (e i)
  change (p.starSubdivide edge).labels[e.symm (e i)] =
    p.fan.starSubdivideLift (p.rayOfVertex edge) p.labels[e i] at h
  simp only [Equiv.symm_apply_apply] at h
  rw [h]
  exact p.fan.starSubdivideLift_ne_inserted _ _

/-- The new cyclic alignment sends every old boundary vertex to the lift of its ray. -/
theorem starSubdivide_rayOfVertex (p : PresentationShape) (edge i : Fin p.cycle.vertices.length) :
    (p.starSubdivide edge).rayOfVertex (p.cycle.subdivideLift p.history.minimal_le edge i) =
      p.fan.starSubdivideLift (p.rayOfVertex edge) (p.rayOfVertex i) := by
  apply Fin.ext
  have h := congrArg Fin.val (Fan.finCycle_succAbove_insert (finCongr p.cycle_length edge)
    (finCongr p.cycle_length i) p.offset)
  simp only [finCycle_apply, Fin.val_add, Fan.succAbove_succ_val, finCongr_apply, Fin.val_cast] at h
  calc
    _ = ((p.cycle.subdivideLift p.history.minimal_le edge i).val +
        (p.starSubdivide edge).offset.val) % (p.starSubdivide edge).fan.rays.size :=
      (p.starSubdivide edge).rayOfVertex_val _
    _ = _ := by
      simp only [rayOfVertex_val, starSubdivide, Boundary.Cycle.subdivideLift, Fan.starSubdivideLift,
        Fan.starSubdivide_size, finCongr_apply, Fin.val_cast, Fan.succAbove_succ_val]
      exact h

/-- The inserted boundary vertex corresponds to the inserted ray. -/
theorem starSubdivide_rayOfInsertedVertex (p : PresentationShape)
    (edge : Fin p.cycle.vertices.length) :
    (p.starSubdivide edge).rayOfVertex (p.cycle.subdivideInserted p.history.minimal_le edge) =
      p.fan.starSubdivideInserted (p.rayOfVertex edge) := by
  apply Fin.ext
  have h := congrArg Fin.val (Fan.finCycle_inserted (finCongr p.cycle_length edge) p.offset)
  simp only [finCycle_apply, Fin.val_add, Fan.succAbove_succ_val, finCongr_apply, Fin.val_cast,
    Fin.val_succ] at h
  calc
    _ = ((p.cycle.subdivideInserted p.history.minimal_le edge).val +
        (p.starSubdivide edge).offset.val) % (p.starSubdivide edge).fan.rays.size :=
      (p.starSubdivide edge).rayOfVertex_val _
    _ = _ := by
      simp only [rayOfVertex_val, starSubdivide, Boundary.Cycle.subdivideInserted, Fan.starSubdivideLift,
        Fan.starSubdivideInserted, Fan.starSubdivide_size, finCongr_apply, Fin.val_cast,
        Fan.succAbove_succ_val, Fin.val_succ]
      exact h

end PresentationShape

namespace RawPresentation

/-- Errors detected before computing the intersection lattice of a raw presentation. -/
inductive ShapeError
  | fan (error : Fan.InputError)
  | labelOutOfRange
  | history (error : Boundary.History.InputError)
  | cycleLengthMismatch
  | cycleMapLengthMismatch
  | noncyclicMap
  deriving DecidableEq, Repr

/-- Validate the finite ray, label and cycle data before checking the lattice. -/
def validateShape (raw : RawPresentation) : Except ShapeError PresentationShape := do
  let fan ← (Fan.validate raw.rays).mapError .fan
  let labels ← if h : ∀ i : Fin raw.labels.size, raw.labels[i] < fan.rays.size then
    pure (Array.ofFn fun i => (⟨raw.labels[i], h i⟩ : Fin fan.rays.size))
    else throw .labelOutOfRange
  let ⟨cycle, history⟩ ← (Boundary.History.validate raw.n raw.nodeHistory).mapError .history
  if hcycle : cycle.vertices.length = fan.rays.size then
    if hmap : raw.finalCycleMap.size = fan.rays.size then
      let offset := raw.finalCycleMap[0]'(by have := fan.smoothCycle.three_le; omega)
      if hoff : offset < fan.rays.size then
        if ∀ i : Fin raw.finalCycleMap.size, raw.finalCycleMap[i] =
            (i.val + offset) % fan.rays.size then
          return ⟨fan, labels, raw.n, cycle, history, hcycle, ⟨offset, hoff⟩⟩
        else throw .noncyclicMap
      else throw .noncyclicMap
    else throw .cycleMapLengthMismatch
  else throw .cycleLengthMismatch

end RawPresentation

end ClusterFactorization
