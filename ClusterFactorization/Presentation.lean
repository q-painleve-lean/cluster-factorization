/-
Copyright (c) 2026 The ClusterFactorization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ClusterFactorization contributors
-/

module

public import ClusterFactorization.Boundary.History
public import ClusterFactorization.Fan.Basic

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
