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

structure RawPresentation where
  rays : Array (ℤ × ℤ)
  labels : Array ℕ
  n : ℕ
  nodeHistory : Array ℕ
  finalCycleMap : Array ℕ
  deriving Repr

/-- The rays, label positions and directed boundary history of a presentation. -/
structure PresentationShape where
  fan : Fan
  labels : Array (Fin fan.rays.size)
  n : ℕ
  cycle : Boundary.Cycle n
  history : Boundary.History n cycle
  cycle_length : cycle.vertices.length = fan.rays.size
  offset : Fin fan.rays.size

/-- Match a position in the directed cycle to its ray. -/
def PresentationShape.rayOfVertex (p : PresentationShape) :
    Fin p.cycle.vertices.length ≃ Fin p.fan.rays.size :=
  haveI := p.offset.neZero
  (finCongr p.cycle_length).trans (Equiv.addRight p.offset)

namespace RawPresentation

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
