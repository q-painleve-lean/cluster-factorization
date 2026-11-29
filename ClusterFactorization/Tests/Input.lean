/-
Copyright (c) 2026 The ClusterFactorization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ClusterFactorization contributors
-/

module

import ClusterFactorization

/-! # Executable checks for input validation and auxiliary lattice coordinates -/

open ClusterFactorization

/-- A zero leading pair followed by a negative pivot, then a coprime coefficient. -/
private def kernelRow : Fin 4 → ℤ := ![0, 0, -6, 35]

private def kernelCoordinates := Lattice.kernelCoordinates kernelRow
  ⟨![0, 0, -6, -1], by decide⟩

private def planeRays : Array (ℤ × ℤ) := #[(1, 0), (0, 1), (-1, -1)]

private def planePresentation : RawPresentation where
  rays := planeRays
  labels := #[0, 0, 0, 1, 1, 1, 2, 2, 2]
  n := 3
  nodeHistory := #[]
  finalCycleMap := #[0, 1, 2]

private def check (name : String) (passed : Bool) : Except String Unit := do
  unless passed do throw name

/-- Run the integer validation and coordinate examples. -/
public def ClusterFactorization.Tests.checkInputs : Except String Unit := do
  check "Extended Euclidean kernel coordinates" <|
    let x := kernelCoordinates.symm ![2, -3, 8]
    dotProduct kernelRow x.val == 0 && decide (kernelCoordinates x = ![2, -3, 8])

  -- Distinct primitive rays with every adjacent determinant equal to one can
  -- nevertheless wind twice.
  check "Double winding" <|
    match Fan.validate #[(1, 0), (-2, 1), (-1, 0), (0, -1), (1, 1), (-2, -1)] with
      | .error .badWinding => true
      | _ => false
  check "Nonprimitive ray" <|
    match Fan.validate #[(0, 0), (0, 1), (-1, -1)] with
      | .error .nonprimitiveRay => true
      | _ => false

  -- One self-loop has two endpoints on vertex zero. The next step starts
  -- from vertex one in the two-edge cycle.
  check "Subdividing a self-loop" <|
    match Boundary.History.validate 1 #[0, 1] with
      | .error _ => false
      | .ok ⟨cycle, history⟩ =>
        cycle.vertices.map Boundary.Vertex.weight == [1, 2, 3] &&
          decide (history.reverseInsertions = [⟨1, 0, 2⟩, ⟨0, 0, 1⟩])
  check "Subdividing the second edge of a two-edge cycle" <|
    match Boundary.History.validate 2 #[1] with
      | .ok ⟨_, history⟩ => decide (history.reverseInsertions = [⟨1, 0, 2⟩])
      | .error _ => false
  check "Out-of-range edge" <|
    match Boundary.History.validate 1 #[1] with
      | .error (.badEdge 1) => true
      | _ => false
  check "Cyclic vertex map" <|
    match { planePresentation with finalCycleMap := #[1, 2, 0] }.validateShape with
      | .ok p => (List.finRange p.cycle.vertices.length).map
          (fun i => (p.rayOfVertex i).val) == [1, 2, 0]
      | .error _ => false
  check "Noncyclic vertex map" <|
    match { planePresentation with finalCycleMap := #[0, 2, 1] }.validateShape with
      | .error .noncyclicMap => true
      | _ => false
  check "Decorated star subdivision of a shifted closing edge" <|
    match { planePresentation with finalCycleMap := #[1, 2, 0] }.validateShape with
      | .error _ => false
      | .ok p =>
        let q := p.starSubdivide ⟨p.cycle.vertices.length - 1, by
          have := p.cycle.positive_length
          omega⟩
        let positions := (List.finRange q.cycle.vertices.length).map
          (fun i => (q.rayOfVertex i).val)
        q.fan.rays == #[(1, 0), (1, 1), (0, 1), (-1, -1)] &&
          positions == [2, 3, 0, 1] &&
          q.labels.map Fin.val == #[0, 0, 0, 2, 2, 2, 3, 3, 3] &&
          decide (q.history.reverseInsertions = [⟨2, 0, 3⟩])
  check "Out-of-range label" <|
    match { planePresentation with labels := #[3] }.validateShape with
      | .error .labelOutOfRange => true
      | _ => false

  check "Star subdivision at the first and closing edges" <|
    match Fan.validate #[(1, 0), (0, 1), (-1, 0), (0, -1)] with
      | .error _ => false
      | .ok f =>
        let first := f.starSubdivide f.first
        let last := f.starSubdivide ((finRotate f.rays.size).symm f.first)
        let firstInserted := finRotate first.rays.size first.first
        let lastInserted := (finRotate last.rays.size).symm last.first
        match first.unstarSubdivide firstInserted, last.unstarSubdivide lastInserted with
        | .ok firstBack, .ok lastBack =>
          first.rays == #[(1, 0), (1, 1), (0, 1), (-1, 0), (0, -1)] &&
            last.rays == #[(1, 0), (0, 1), (-1, 0), (0, -1), (1, -1)] &&
            firstBack.rays == f.rays && lastBack.rays == f.rays
        | _, _ => false

  check "Auxiliary star coordinates at the first and closing edges" <|
    match Fan.validate #[(1, 0), (0, 1), (-1, 0), (0, -1)] with
      | .error _ => false
      | .ok f =>
        let coeffs (g : Fan) (x : g.Coordinates 0) := (List.finRange g.rays.size).filterMap
          (fun i => if h : 2 ≤ i.val then some (x (.inl ⟨i, h⟩)) else none)
        let run (j : Fin f.rays.size) (expected : List ℤ) :=
          let e := f.starCoordinatesEquiv j 0
          let old := f.toricBoundary 0 f.first
          let refined := e (old, 3)
          let recovered := e.symm refined
          coeffs (f.starSubdivide j) refined == expected &&
            coeffs f recovered.1 == coeffs f old && recovered.2 == 3
        run f.first [-3, 1, 3] && run ((finRotate f.rays.size).symm f.first) [1, 0, 3]

  -- The two retained rays of the square fan have the hyperbolic Gram matrix.
  check "Hyperbolic Gram matrix on the square" <|
    match Fan.validate #[(1, 0), (0, 1), (-1, 0), (0, -1)] with
      | .error _ => false
      | .ok f =>
        let retained : List f.RemainingRay := (List.finRange f.rays.size).filterMap
          (fun i => if h : 2 ≤ i.val then some ⟨i, h⟩ else none)
        match retained with
        | [i, j] =>
          f.gram 0 (.inl i) (.inl i) == 0 && f.gram 0 (.inl j) (.inl j) == 0 &&
            f.gram 0 (.inl i) (.inl j) == 1 && f.gram 0 (.inl j) (.inl i) == 1
        | _ => false

  -- On the plane all three toric boundary classes reduce to the same line
  -- class. The nine interior labels have the negative unit Gram matrix.
  check "Toric and interior classes on the plane" <|
    match planePresentation.validateShape with
      | .error _ => false
      | .ok p => Id.run do
        let r := p.labels.size
        let retained : List p.fan.RemainingRay := (List.finRange p.fan.rays.size).filterMap
          (fun j => if h : 2 ≤ j.val then some ⟨j, h⟩ else none)
        if retained.length != 1 then return false
        for i in List.finRange p.fan.rays.size do
          for j in retained do
            if p.fan.toricBoundary r i (.inl j) != 1 then return false
            if p.fan.gram r (.inl j) (.inl j) != 1 then return false
            if p.canonicalClass (.inl j) != -3 then return false
          for j in List.finRange r do
            if p.boundaryClass i (.inr j) != (if p.labels[j] = i then -1 else 0) then return false
        for i in List.finRange r do
          for j in List.finRange r do
            if p.fan.gram r (.inr i) (.inr j) != (if i = j then -1 else 0) then
              return false
          if p.canonicalClass (.inr i) != 1 then return false
        return true
