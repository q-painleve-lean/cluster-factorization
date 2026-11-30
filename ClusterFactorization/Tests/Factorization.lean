/-
Copyright (c) 2026 The ClusterFactorization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ClusterFactorization contributors
-/

module

import ClusterFactorization

/-! # Integration tests for input validation, factorization, and replay -/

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

private def oneComponent : RawPresentation where
  rays := planeRays
  labels := #[0, 0, 1, 1, 1, 2, 2, 2, 2, 2, 2]
  n := 1
  nodeHistory := #[0, 0]
  finalCycleMap := #[2, 0, 1]

private def twoComponents : RawPresentation where
  rays := planeRays
  labels := #[0, 0, 1, 1, 1, 1, 2, 2, 2, 2]
  n := 2
  nodeHistory := #[1]
  finalCycleMap := #[1, 2, 0]

private def planeRoot (i : Fin 10) : ℤ :=
  if i.val = 0 then 1 else if i.val = 1 ∨ i.val = 4 ∨ i.val = 7 then -1 else 0

private def planeReflection : RawInput where
  source := planePresentation
  target := planePresentation
  pullback := Array.ofFn fun i : Fin 10 => Array.ofFn fun j : Fin 10 =>
    (if i = j then 1 else 0) + planeRoot i * (if j.val = 0 then planeRoot j else -planeRoot j)
  orientation := 1
  shift := 0

private def indexThreePresentation : RawPresentation where
  rays := #[(1, 0), (1, 1), (1, 2), (1, 3), (0, 1), (-1, -1), (-2, -3), (-1, -2), (0, -1)]
  labels := #[0, 3, 6]
  n := 9
  nodeHistory := #[]
  finalCycleMap := #[0, 1, 2, 3, 4, 5, 6, 7, 8]

private def indexThreePullback (i j : Fin 10) : ℤ :=
  if j.val < 7 then
    if i.val < 7 then
      let point := indexThreePresentation.rays[i.val + 2]!
      let ray := (j.val + 8) % 9
      if ray = 0 then -rayDet point (1, 1)
      else if ray = 1 then -rayDet (1, 0) point
      else if ray = i.val + 2 then 1 else 0
    else 0
  else
    if i.val = 7 + (j.val - 7 + 2) % 3 then 1 else 0

private def planeReflectionWord : List Move :=
  [.star (0, 1) (-1, -1), .mutate 0, .mutate 3, .mutate 6, .mutate 0,
    .unstar (-1, -1), .reframe !![0, 1; -1, 1], .relabel #[0, 1, 2, 6, 4, 5, 3, 7, 8]]

private def check (name : String) (passed : Bool) : Except String Unit := do
  unless passed do throw name

private def ruledPreparedCorner (s : Boundary.SynchronizedInput) {base : Fan}
    (frame : Fan.FrameChange (Descent.hirzebruchFan 0) base)
    (left : Fan.StarPath base s.sourceSide.target.shape.fan)
    (right : Fan.StarPath planeFan s.targetSide.target.shape.fan) : Bool :=
  let side := Descent.HirzebruchSection.negative 0
  let root := frame.rays side.ray
  let prepared := s.prepareRoot left right root
  let full := Fan.StarPath.cons root prepared.sourcePath
  let pivot := prepared.rebaseRuledCorner side frame
  let p := prepared.source
  let H := prepared.synchronized.goalClass prepared.targetPath
  let degree := (p.fan.gram p.labels.size).toBilin' H
  let r := p.labels.size
  let fiber := pivot.base.toricBoundary r (pivot.marking.rays (Descent.hirzebruchFiberRay 1))
  let newFiber := pivot.view.frame.coordinates r (pivot.view.path.pullback r fiber)
  let prior := s.ruledCoefficients frame left right
  let normalized := prepared.synchronized.normalizeSource pivot.view.frame
  let after := normalized.synchronized
  let sourceFan := congrArg PresentationShape.fan normalized.source_shape
  let targetFan := congrArg PresentationShape.fan normalized.target_shape
  let nextSource : Fan.StarPath pivot.base after.sourceSide.target.shape.fan :=
    sourceFan.symm ▸ pivot.view.path
  let nextTarget : Fan.StarPath planeFan after.targetSide.target.shape.fan :=
    targetFan.symm ▸ prepared.targetPath
  let next := after.ruledCoefficients pivot.marking nextSource nextTarget
  let state : Descent.RuledState 1 := ⟨after, pivot.base, pivot.marking, nextSource, nextTarget⟩
  let block := state.reduceToSquare
  let square := block.next.coefficients
  let matchesSide (before after : ValidInput) (word : List Move) : Bool :=
    match replayChecked before.target word with
    | .ok result =>
      let expected := before.pullback * result.pullback
      result.target.shape.toRaw == after.target.shape.toRaw &&
        (List.finRange 10).all (fun i =>
          (List.finRange 10).all (fun j => expected i j == after.pullback i j))
    | .error _ => false
  prepared.insertedEdge.isSome && prepared.sourceWord.length == 1 && prepared.targetWord.length == 1 &&
    Descent.centerMultiplicity p full H (.inl ⟨0, Nat.zero_lt_succ _⟩) == 0 &&
    degree newFiber == prior.sectionCoeff &&
    next.sectionCoeff == prior.sectionCoeff && next.fiberCoeff == prior.fiberCoeff + prior.sectionCoeff &&
    block.selectedMultiplicity == Descent.largestSum state.positiveSectionMultiplicities 1 &&
    square.sectionCoeff == next.sectionCoeff && square.fiberCoeff == next.fiberCoeff - block.selectedMultiplicity &&
    (match replay s.sourceSide.target.shape.toRaw prepared.sourceWord,
        replay s.targetSide.target.shape.toRaw prepared.targetWord with
    | .ok source, .ok target =>
      source.target.shape.toRaw == p.toRaw && target.target.shape.toRaw == prepared.target.toRaw
    | _, _ => false) &&
    matchesSide prepared.synchronized.sourceSide block.next.synchronized.sourceSide
      (Move.frameWord pivot.view.frame ++ block.sourceWord) &&
    matchesSide prepared.synchronized.targetSide block.next.synchronized.targetSide block.targetWord

private def ruledInteriorRoundTrip (s : Boundary.SynchronizedInput) {base : Fan}
    (frame : Fan.FrameChange (Descent.hirzebruchFan 0) base)
    (left : Fan.StarPath base s.sourceSide.target.shape.fan)
    (right : Fan.StarPath planeFan s.targetSide.target.shape.fan) : Bool :=
  let old := s.sourceSide.target.shape
  let y := s.ruledCoefficients frame left right
  let negative := Descent.HirzebruchSection.negative 0
  match s.findRuledCenterOnRay frame left right negative.ray with
  | some ⟨.inr i, found⟩ =>
    let first := s.ruledInteriorPivot negative frame left i found.2.charge_eq
    let z := first.coefficients left right
    let mid := first.synchronized
    let after := mid.synchronized
    let sourceShape := congrArg PresentationShape.fan mid.source_shape
    let targetShape := congrArg PresentationShape.fan mid.target_shape
    let midLeft : Fan.StarPath first.sheared.fan after.sourceSide.target.shape.fan :=
      sourceShape.symm ▸ (first.sourcePath left).val
    let midRight : Fan.StarPath planeFan after.targetSide.target.shape.fan := targetShape.symm ▸ right
    let count := congrArg (fun p : PresentationShape => p.labels.size) mid.source_shape
    let inverse := finCongr count.symm first.inverseCenter
    let positive := Descent.HirzebruchSection.positive 0
    let nextAxis := first.sheared.fan.rays[first.sheared.marking.rays positive.ray]
    if opposite : after.sourceSide.target.shape.charge inverse = nextAxis then
      let second := after.ruledInteriorPivot positive first.sheared.marking midLeft inverse opposite
      let final := second.coefficients midLeft midRight
      let steps := [first.move, second.move]
      (s.findMaxCenterOnRay right left (frame.rays negative.ray)).map Subtype.val == some (.inr i) &&
        z.sectionCoeff == y.sectionCoeff &&
        z.fiberCoeff == y.fiberCoeff + y.sectionCoeff - y.labelMultiplicity i &&
        z.labelMultiplicity first.inverseCenter == y.sectionCoeff - y.labelMultiplicity i &&
        z.totalMultiplicity < y.totalMultiplicity &&
        final.sectionCoeff == y.sectionCoeff && final.fiberCoeff == y.fiberCoeff &&
        final.labelMultiplicity second.inverseCenter == y.labelMultiplicity i &&
        final.totalMultiplicity == y.totalMultiplicity &&
        (match replay old.toRaw steps with
        | .ok result => result.target.shape.toRaw == second.mutation.shape.toRaw
        | .error _ => false)
    else false
  | _ => false

/-- Run the integer validation and coordinate examples. -/
public def ClusterFactorization.Tests.checkInputs : Except String Unit := do
  check "Extended Euclidean kernel coordinates" <|
    let x := kernelCoordinates.symm ![2, -3, 8]
    dotProduct kernelRow x.val == 0 && decide (kernelCoordinates x = ![2, -3, 8])

  check "Minimal coordinates on the plane" <|
    match coordinates planePresentation with
    | .ok data =>
      data.contracted.exceptional.isEmpty &&
        decide (data.delta = ![3, -1, -1, -1, -1, -1, -1, -1, -1, -1])
    | .error _ => false

  check "Degree and label multiplicities of the reflected plane line" <|
    match planeReflection.validate with
    | .error _ => false
    | .ok input =>
      let p := input.source.shape
      if h : planeFan.rays = p.fan.rays then
        let path : Fan.StarPath planeFan p.fan := Fan.ext h ▸ .nil planeFan
        let line : Fin 10 → ℤ := Pi.single 0 1
        let reflected := input.source.contracted.embedding (input.pullbackEquiv line)
        let (d, _, m) := Descent.planePathCoefficients p path reflected
        d == 2 && (List.finRange p.labels.size).all (fun i =>
          m i == if i.val = 0 ∨ i.val = 3 ∨ i.val = 6 then 1 else 0)
      else false

  check "Return to a plane through a single tracked high fiber" <|
    let raw : RawInput := { planeReflection with
      pullback := Array.ofFn fun i : Fin 10 => Array.ofFn fun j : Fin 10 => if i = j then 1 else 0 }
    match raw.validate with
    | .error _ => false
    | .ok input =>
      let initial := Boundary.synchronize input
      let state := initial.synchronized
      let p := state.sourceSide.target.shape
      let q := state.targetSide.target.shape
      if hs : planeFan.rays = p.fan.rays then
        if ht : planeFan.rays = q.fan.rays then
          let source : Fan.StarPath planeFan p.fan := Fan.ext hs ▸ .nil planeFan
          let target : Fan.StarPath planeFan q.fan := Fan.ext ht ▸ .nil planeFan
          if index : 0 < p.labels.size then
            let j : Fin p.labels.size := ⟨0, index⟩
            if hv : p.charge j = planeFan.rays[(0 : Fin 3)] then
              let pivot := state.planeInteriorPivot source target (0 : Fin 3) j hv
              let ruled := Descent.RuledState.ofPullback pivot.synchronized (Descent.planePivotFrame (0 : Fin 3))
                pivot.sourcePath.val pivot.prepared.targetPath
              let w := ruled.synchronized
              if sections : ∀ u : Fin 4, u = 0 ∨ u = 2 →
                  w.findRuledCenterOnRay ruled.marking ruled.source ruled.target u = none then
                let high := w.ruledHighFiberCenters ruled.marking ruled.source ruled.target
                if nonempty : high ≠ [] then
                  let center := high.head nonempty
                  if singleton : high = [center] then
                    let exit := (ruled.singleTrackedFiberExit sections singleton).val
                    let left := pivot.sourceWord ++ exit.sourceWord
                    let right := pivot.prepared.targetWord ++ exit.targetWord
                    match replay planePresentation left, replay planePresentation right with
                    | .ok x, .ok y =>
                      center.1 == 1 && exit.degree == 1 &&
                        x.target.shape.toRaw == exit.synchronized.sourceSide.target.shape.toRaw &&
                        y.target.shape.toRaw == exit.synchronized.targetSide.target.shape.toRaw &&
                        (List.finRange 10).all (fun row => (List.finRange 10).all fun col =>
                          x.pullback row col == exit.synchronized.sourceSide.pullback row col &&
                          y.pullback row col == exit.synchronized.targetSide.pullback row col)
                    | _, _ => false
                  else false
                else false
              else false
            else false
          else false
        else false
      else false

  check "Execute the interior pivot at the first proper high center of the plane reflection" <|
    match planeReflection.validate with
    | .error _ => false
    | .ok input =>
      let initial := Boundary.synchronize input
      let state := initial.synchronized
      let p := state.sourceSide.target.shape
      let q := state.targetSide.target.shape
      if hs : planeFan.rays = p.fan.rays then
        if ht : planeFan.rays = q.fan.rays then
          let source : Fan.StarPath planeFan p.fan := Fan.ext hs ▸ .nil planeFan
          let target : Fan.StarPath planeFan q.fan := Fan.ext ht ▸ .nil planeFan
          let goal := state.goalClass target
          let d := Descent.planeDegree p source goal
          if h : 1 < d then
            match (state.firstPlaneCenter source target h).val with
            | .inl _ => false
            | .inr i =>
              if hv : p.charge i = planeFan.rays[(0 : Fin 3)] then
                let pivot := state.planeInteriorPivot source target (0 : Fin 3) i hv
                let q := pivot.mutation.shape
                let transition := pivot.synchronized
                let next := transition.synchronized
                let pairing := (q.fan.gram q.labels.size).toBilin' pivot.goalClass
                let inverse := finCongr pivot.mutation.labels_size.symm pivot.center
                let ruledExit :=
                  let hs := congrArg PresentationShape.fan transition.source_shape
                  let ht := congrArg PresentationShape.fan transition.target_shape
                  let right : Fan.StarPath planeFan next.targetSide.target.shape.fan :=
                    ht.symm ▸ pivot.prepared.targetPath
                  let left : Fan.StarPath (Descent.planePivotBase (0 : Fin 3)) next.sourceSide.target.shape.fan :=
                    hs.symm ▸ pivot.sourcePath.val
                  let frame := Descent.planePivotFrame (0 : Fin 3)
                  let other := Descent.hirzebruchRulingSwap.trans frame
                  let coeff := next.ruledCoefficients other left right
                  let marked := next.ruledCoefficients frame left right
                  if decreases : coeff.fiberCoeff < coeff.sectionCoeff then
                    let swapped := next.swapRuling right other left decreases
                    let after := next.ruledCoefficients swapped.val left right
                    (next.findRuledCenter other left right).isNone &&
                      coeff.fiberCoeff == 1 && coeff.sectionCoeff == 2 &&
                      after.fiberCoeff == marked.fiberCoeff && after.sectionCoeff == marked.sectionCoeff &&
                      marked.fiberCoeff == 2 && marked.sectionCoeff == 1 &&
                      ruledInteriorRoundTrip next frame left right &&
                      ruledPreparedCorner next frame left right
                  else false
                let replays := match replay planePresentation pivot.sourceWord,
                    replay planePresentation pivot.prepared.targetWord with
                  | .ok left, .ok right =>
                    left.target.shape.toRaw == next.sourceSide.target.shape.toRaw &&
                      right.target.shape.toRaw == next.targetSide.target.shape.toRaw &&
                      (List.finRange 10).all (fun row =>
                        (List.finRange 10).all fun col =>
                          left.pullback row col == next.sourceSide.pullback row col &&
                            right.pullback row col == next.targetSide.pullback row col)
                  | _, _ => false
                i.val == 0 && d == 2 && pivot.prepared.sourceWord.length == 1 &&
                  pivot.prepared.targetWord.length == 1 && pivot.sourceWord.length == 2 &&
                  pivot.sourcePath.val.edges.isEmpty && pivot.prepared.targetPath.edges.length == 1 &&
                  q.fan.rays == #[(1, 0), (0, 1), (-1, 0), (0, -1)] && q.charge inverse == (-1, 0) &&
                  pairing pivot.rulingB == 2 && pairing pivot.rulingF == 1 &&
                  pairing (q.exceptional inverse) == 1 && replays && ruledExit
              else false
          else false
        else false
      else false

  check "Move an existing opposite corner ahead of an independent star" <|
    let f := planeFan
    let j : Fin 3 := 0
    let k := Descent.planeOppositeEdge j
    let next := f.starSubdivide j
    let lifted := f.starSubdivideLift j k
    let path := @Fan.StarPath.cons f (next.starSubdivide lifted) j
      (.cons lifted (.nil (next.starSubdivide lifted)))
    let wasPresent := match path.front k with
      | .present tail => tail.edges == [0]
      | .intact _ _ _ _ => false
    let selected : Fin path.edges.length := (0 : Fin 1).succ
    if proper : ∀ i, path.cornerIncidence i selected = 0 then
      let first := path.cornerFirst selected proper
      let newBase := f.starSubdivide first.edge
      let x := f.toricBoundary 0 k
      let frame := Descent.planeCornerFrame first.edge
      let standard := Descent.hirzebruchFan 1
      let plane := Descent.ruledOneToPlane frame first.remaining
      let retained := (List.finRange first.remaining.edges.length).all fun i =>
        let j := finCongr (Descent.ruledOneToPlane_length frame first.remaining).symm i.succ
        (first.remainingIndex i).val == 0 &&
          decide (path.cornerExceptional 0 (first.remainingIndex i) = first.remaining.cornerExceptional 0 i) &&
          decide (plane.frame.coordinates 0 (plane.path.cornerExceptional 0 j) =
            first.remaining.cornerExceptional 0 i)
      wasPresent && first.edge == k && first.remaining.edges == [0] && retained &&
        plane.path.edges.length == path.edges.length &&
        decide (plane.line 0 = path.pullback 0 (planeClass 0 1 (fun _ => 0))) &&
        decide (frame.coordinates 0 (standard.toricBoundary 0 (Descent.hirzebruchSectionRay 1)) =
          newBase.toricBoundary 0 (f.starSubdivideInserted first.edge)) &&
        decide (frame.coordinates 0 (standard.toricBoundary 0 (Descent.hirzebruchFiberRay 1)) =
          newBase.toricBoundary 0 (f.starSubdivideLift first.edge (finRotate _ first.edge))) &&
        decide (path.cornerExceptional 0 selected =
          first.remaining.pullback 0 (newBase.toricBoundary 0 (f.starSubdivideInserted first.edge))) &&
        decide (path.pullback 0 x = first.remaining.pullback 0 (f.starPullback first.edge 0 x))
    else false

  check "Rebase at a ruled section corner across the cyclic origin" <|
    let f := Descent.hirzebruchFan 0
    let rotation := Descent.hirzebruchRulingSwap
    let mark := (rotation.trans rotation).trans rotation
    let side := Descent.HirzebruchSection.negative 0
    let edge := mark.rays (side.cornerEdge .after)
    let other : Fin f.rays.size := (1 : Fin 4)
    let g := f.starSubdivide other
    let lift := f.starSubdivideLift other edge
    let h := g.starSubdivide lift
    let path := @Fan.StarPath.cons f h other (.cons lift (.nil h))
    let selected : Fin path.edges.length := (0 : Fin 1).succ
    if proper : ∀ i, path.cornerIncidence i selected = 0 then
      let first := path.cornerFirst selected proper
      if incident : path.rayIncidence (mark.rays side.ray) selected ≠ 0 then
        let neighbor := side.neighborAt mark first incident
        let next := side.rebaseCorner neighbor.val mark first neighbor.property
        let sameLength := side.rebaseCorner_length neighbor.val mark first neighbor.property
        let inv := finCongr sameLength.symm (finCongr first.length_eq 0)
        let oldFiber := path.pullback 0 (f.toricBoundary 0 (mark.rays (Descent.hirzebruchFiberRay 0)))
        let oldSection := path.pullback 0 (f.toricBoundary 0 (mark.rays side.ray))
        let newFiber := next.view.path.pullback 0
          (next.base.toricBoundary 0 (next.marking.rays (Descent.hirzebruchFiberRay 1)))
        let newSection := next.view.path.pullback 0
          (next.base.toricBoundary 0 (next.marking.rays (Descent.hirzebruchSectionRay 1)))
        edge.val == 3 && decide (neighbor.val = .after) && next.view.path.edges.length == 2 &&
          decide (next.view.frame.coordinates 0 newFiber = oldFiber) &&
          decide (next.view.frame.coordinates 0 newSection = oldSection - path.cornerExceptional 0 selected) &&
          decide (next.view.frame.coordinates 0 (next.view.path.cornerExceptional 0 inv) =
            oldFiber - path.cornerExceptional 0 selected) &&
          (List.finRange first.remaining.edges.length).all (fun j =>
            let moved := finCongr sameLength.symm (finCongr first.length_eq j.succ)
            decide (next.view.frame.coordinates 0 (next.view.path.cornerExceptional 0 moved) =
              path.cornerExceptional 0 (first.remainingIndex j)))
      else false
    else false

  check "Leave an index-one ruled fan whose negative section comes first" <|
    let f := Descent.hirzebruchFan 1
    let frame := Fan.FrameChange.refl f
    let old := Fan.StarPath.nil f
    let view := Descent.ruledOneToPlane frame old
    let negativeSection := f.toricBoundary 0 (Descent.hirzebruchSectionRay 1)
    let corner := finCongr (Descent.ruledOneToPlane_length frame old).symm 0
    view.path.edges == [1] &&
      decide (view.line 0 = f.toricBoundary 0 (Descent.hirzebruchFiberRay 1) + negativeSection) &&
      decide (view.frame.coordinates 0 (view.path.cornerExceptional 0 corner) = negativeSection)

  check "Contractions retaining a loop in the minimum boundary" <|
    match coordinates oneComponent with
    | .ok data =>
      data.contracted.exceptional.map Prod.fst == [1, 2] &&
        data.contracted.boundary.map Prod.fst == [0]
    | .error _ => false

  check "Contraction retaining both edges of a two-component boundary" <|
    match coordinates twoComponents with
    | .ok data =>
      data.contracted.exceptional.map Prod.fst == [2] &&
        data.contracted.boundary.map Prod.fst == [0, 1]
    | .error _ => false

  check "Orientation distinguishes the directed edges of a two-component cycle" <|
    let a : BoundaryMarking 2 := ⟨.preserving, 0⟩
    let b : BoundaryMarking 2 := ⟨.reversing, 0⟩
    a.vertices 0 == 0 && b.vertices 0 == 0 &&
      a.vertices 1 == 1 && b.vertices 1 == 1 &&
      a.edges 0 == 0 && b.edges 0 == 1 &&
      a.edges 1 == 1 && b.edges 1 == 0

  check "Wrong contracted square" <|
    match coordinates { oneComponent with labels := #[0, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2] } with
    | .error (.contraction (.wrongSquare 2 0)) => true
    | _ => false

  check "Wrong minimal intersection pairing" <|
    match coordinates { planePresentation with labels := #[0, 0, 1, 1, 1, 1, 2, 2, 2] } with
    | .error .wrongBoundaryPairing => true
    | _ => false

  check "Integral reflection and its inverse in the specified coordinates" <|
    match planeReflection.validate with
    | .ok input =>
      let basisVector := (Pi.single (0 : Fin 10) 1 : Fin 10 → ℤ)
      let image := ![2, -1, 0, 0, -1, 0, 0, -1, 0, 0]
      decide (input.pullbackEquiv basisVector = image) &&
        decide (input.pullbackEquiv.symm image = basisVector)
    | .error _ => false

  check "Reject a boundary marking that disagrees with the pullback" <|
    match { planeReflection with shift := 1 }.validate with
    | .error .boundaryMismatch => true
    | _ => false

  check "Reject an integral matrix of determinant two" <|
    let matrix : Array (Array ℤ) := Array.ofFn fun i : Fin 10 => Array.ofFn fun j : Fin 10 =>
      if i = j then if i.val = 0 then 2 else 1 else 0
    match { planeReflection with pullback := matrix }.validate with
    | .error .nonunimodular => true
    | _ => false

  check "Reject a unimodular matrix that changes the pairing" <|
    let matrix : Array (Array ℤ) := Array.ofFn fun i : Fin 10 => Array.ofFn fun j : Fin 10 =>
      if i = j ∨ (i.val = 0 ∧ j.val = 1) then 1 else 0
    match { planeReflection with pullback := matrix }.validate with
    | .error .nonisometric => true
    | _ => false

  check "Factorize the nine-label reflection from raw data and replay its exact action" <|
    match factorizeRaw planeReflection with
    | .error _ => false
    | .ok word =>
      let mutations := word.filter (fun move => match move with | .mutate _ => true | _ => false)
      match replay planeReflection.source word with
      | .error _ => false
      | .ok result =>
        mutations.length == 4 && result.target.shape.toRaw == planeReflection.target &&
          (Array.ofFn (fun i : Fin 10 => Array.ofFn (fun j : Fin 10 => result.pullback i j))) ==
            planeReflection.pullback &&
          result.marking.orientation.sign == planeReflection.orientation &&
          result.marking.shift.val == planeReflection.shift

  check "Replay the plane reflection on the exact minimal lattice" <|
    match planeReflection.validate, replay planePresentation planeReflectionWord with
    | .ok input, .ok result =>
      result.target.shape.toRaw == planePresentation &&
        decide (result.pullback = input.pullback) &&
        result.marking.orientation == .preserving && result.marking.shift.val == 0
    | _, _ => false

  check "Compose orientation reversal with its inverse on a boundary with a self-loop" <|
    match replay oneComponent [.reverseOrientation, .reverseOrientation] with
    | .ok result =>
      result.target.shape.toRaw == oneComponent &&
        decide (result.pullback = (1 : Matrix (Fin 10) (Fin 10) ℤ)) &&
        result.marking.orientation == .preserving && result.marking.shift.val == 0
    | .error _ => false

  check "Replay preserves the distinct orientation on a two-component boundary" <|
    match replay twoComponents [.reverseOrientation] with
    | .ok result => result.marking.orientation == .reversing && result.marking.shift.val == 0
    | .error _ => false

  check "Replay a cyclic change of boundary origin" <|
    match replay planePresentation [.rotateBoundary 2] with
    | .ok result =>
      result.target.shape.toRaw.finalCycleMap == #[2, 0, 1] &&
        result.marking.orientation == .preserving && result.marking.shift.val == 2
    | .error _ => false

  check "Factorize the nontrivial shift for charges spanning a sublattice of index three" <|
    let input : RawInput := {
      source := indexThreePresentation
      target := indexThreePresentation
      pullback := Array.ofFn fun i : Fin 10 => Array.ofFn (indexThreePullback i)
      orientation := 1
      shift := 6 }
    match factorizeRaw input with
    | .error _ => false
    | .ok moves =>
      match replay input.source moves with
      | .ok result =>
        result.target.shape.toRaw == input.target && result.source.shape.chargeIndex == 3 &&
          result.marking.orientation.sign == input.orientation && result.marking.shift.val == input.shift &&
          (Array.ofFn fun i : Fin 10 => Array.ofFn (result.pullback i)) == input.pullback
      | .error _ => false

  check "Synchronize by abstract addresses and extend the marked pullback" <|
    match replay planePresentation [.star (1, 0) (0, 1)] with
    | .error _ => false
    | .ok move =>
      let initial := Boundary.synchronize move
      let result := initial.synchronized
      result.sourceSide.target.shape.toRaw == result.targetSide.target.shape.toRaw &&
        result.sourceSide.target.contracted.exceptional.length == 1

  check "Different orders of independent subdivisions have the same abstract leaves" <|
    match Boundary.History.validate 4 #[0, 2], Boundary.History.validate 4 #[1, 0] with
    | .ok ⟨_, a⟩, .ok ⟨_, b⟩ =>
      decide (a.addressed.leaves = b.addressed.leaves) &&
        decide (a.addressed.splits ≠ b.addressed.splits)
    | _, _ => false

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
        let edge : Fin p.cycle.vertices.length := ⟨p.cycle.vertices.length - 1, by
          have := p.cycle.positive_length
          omega⟩
        let q := p.starSubdivide edge
        let inserted := q.rayOfVertex (p.cycle.subdivideInserted p.history.minimal_le edge)
        let positions := (List.finRange q.cycle.vertices.length).map
          (fun i => (q.rayOfVertex i).val)
        match q.unstarSubdivide inserted,
              ({ q with labels := q.labels.push inserted }).unstarSubdivide inserted with
        | .ok result, .error .labeledRay =>
          q.fan.rays == #[(1, 0), (1, 1), (0, 1), (-1, -1)] &&
            positions == [2, 3, 0, 1] &&
            q.labels.map Fin.val == #[0, 0, 0, 2, 2, 2, 3, 3, 3] &&
            decide (q.history.reverseInsertions = [⟨2, 0, 3⟩]) &&
            result.shape.fan.rays == p.fan.rays &&
            result.shape.labels.map Fin.val == p.labels.map Fin.val &&
            decide (result.shape.cycle.vertices = p.cycle.vertices) &&
            result.shape.offset.val == p.offset.val
        | _, _ => false
  check "Replay a shifted closing star and its exact inverse" <|
    let shifted := { planePresentation with finalCycleMap := #[1, 2, 0] }
    match replay shifted [.star (1, 0) (0, 1), .unstar (1, 1)] with
    | .ok result =>
      result.target.shape.toRaw == shifted &&
        decide (result.pullback = (1 : Matrix (Fin 10) (Fin 10) ℤ)) &&
        result.marking.orientation == .preserving && result.marking.shift.val == 0
    | .error _ => false
  check "Replay the inverse of consecutive subdivisions in reverse order" <|
    let stars : List Move := [.star (1, 0) (0, 1), .star (1, 0) (1, 1)]
    match Move.inverseStars stars, replay planePresentation stars with
    | some inverse, .ok forward =>
      match replayChecked forward.target inverse with
      | .ok result =>
        result.target.shape.toRaw == planePresentation &&
          decide (result.pullback = forward.symm.pullback) &&
          result.marking.orientation == .preserving && result.marking.shift.val == 0
      | .error _ => false
    | _, _ => false
  check "Undo a boundary rotation with recorded subdivisions" <|
    match replay planePresentation [.star (1, 0) (0, 1), .star (1, 0) (1, 1)] with
    | .ok refined =>
      match replayChecked refined.target [.rotateBoundary 1] with
      | .ok rotated =>
        match replayChecked rotated.target [.rotateBoundary 2] with
        | .ok restored =>
          restored.target.shape.toRaw == refined.target.shape.toRaw &&
            decide (restored.pullback = rotated.symm.pullback) &&
            restored.marking.orientation == .preserving && restored.marking.shift.val == 2
        | .error _ => false
      | .error _ => false
    | .error _ => false
  check "Undo the signed alignment of a subdivided boundary" <|
    match replay planePresentation [.star (1, 0) (0, 1), .reverseOrientation, .rotateBoundary 1] with
    | .ok input =>
      let initial := Boundary.synchronize input
      match replayChecked initial.alignment.target (Boundary.alignmentUndoWord input) with
      | .ok restored =>
        restored.target.shape.toRaw == input.target.shape.toRaw &&
          decide (restored.pullback = initial.alignment.symm.pullback) &&
          restored.marking.orientation == .reversing && restored.marking.shift.val == 2
      | .error _ => false
    | .error _ => false
  check "Exchange independent insertions and retain the exact minimal action" <|
    match replay planePresentation [.star (1, 0) (0, 1), .star (0, 1) (-1, -1)] with
    | .ok input =>
      match replayChecked input.target [.reorderHistory #[1, 0]],
          replayChecked input.target [.reorderHistory #[0, 1]] with
      | .ok reordered, .error (.historyOrder .differentLeaves) =>
        match replayChecked reordered.target [.reorderHistory #[0, 2]] with
        | .ok restored =>
          reordered.target.shape.toRaw == { input.target.shape.toRaw with nodeHistory := #[1, 0] } &&
            restored.target.shape.toRaw == input.target.shape.toRaw &&
            decide (restored.pullback = reordered.symm.pullback) &&
            restored.marking.orientation == .preserving && restored.marking.shift.val == 0
        | .error _ => false
      | _, _ => false
    | .error _ => false
  check "Undo an insertion before an independent insertion" <|
    match Boundary.History.validate 4 #[0, 3] with
    | .error _ => false
    | .ok ⟨c, history⟩ =>
      match (List.finRange c.vertices.length).find? (fun i => c.vertices[i].id == 4) with
      | none => false
      | some i =>
        match history.erase i with
        | .error _ => false
        | .ok result =>
          result.cycle.vertices.map Boundary.Vertex.id == [0, 1, 2, 4, 3] &&
            decide (result.history.reverseInsertions = [⟨2, 3, 4⟩])
  check "Reject undo when a later insertion uses the vertex" <|
    match Boundary.History.validate 4 #[0, 1] with
    | .error _ => false
    | .ok ⟨c, history⟩ =>
      match (List.finRange c.vertices.length).find? (fun i => c.vertices[i].id == 4) with
      | none => false
      | some i =>
        match history.erase i with
        | .error .usedByLaterInsertion => true
        | _ => false
  check "Out-of-range label" <|
    match { planePresentation with labels := #[3] }.validateShape with
      | .error .labelOutOfRange => true
      | _ => false

  check "Insert a primitive ray by a strictly decreasing sequence of mediants" <|
    match Fan.validate #[(1, 0), (0, 1), (-1, 0), (0, -1)] with
    | .error _ => false
    | .ok f =>
      match f.ensureRay (5, 2), f.ensureRay (0, -1), f.ensureRay (2, 2) with
      | some inserted, some existing, none =>
        inserted.path.edges == [0, 0, 0, 1] &&
          inserted.fan.rays == #[(1, 0), (3, 1), (5, 2), (2, 1), (1, 1), (0, 1), (-1, 0), (0, -1)] &&
          existing.path.edges.isEmpty && existing.fan.rays == f.rays
      | _, _, _ => false

  check "Star paths from two different fan origins and their corner coordinates" <|
    match Fan.validate planeRays, Fan.validate #[(-1, 0), (0, -1), (1, 0), (0, 1)] with
    | .ok plane, .ok square =>
      let common := plane.commonRefinement square
      let e := common.rightPath.coordinates 0
      let x := e (0, fun _ => 1)
      let result := e.symm x
      !common.leftPath.edges.isEmpty && !common.rightPath.edges.isEmpty &&
        decide (result.1 = 0) && decide (result.2 = fun _ => 1) &&
        (common.right.gram 0).toBilin' x x == -(common.rightPath.edges.length : ℤ)
    | _, _ => false

  check "Transport successive stars on both sides of a shear axis" <|
    let base := Descent.hirzebruchFan 0
    match base.ensureRay (5, 2) with
    | none => false
    | some upper =>
      match upper.fan.ensureRay (1, -1) with
      | none => false
      | some lower =>
        let path := upper.path.append lower.path
        let sheared := path.shear (Descent.hirzebruchFan 1) (1, 0)
          (Descent.hirzebruch_negative_shear 0).symm
        sheared.refinement.edges == [0, 0, 0, 1, 7] &&
          sheared.fan.rays ==
            #[(1, 0), (3, 1), (5, 2), (2, 1), (1, 1), (0, 1), (-1, 0), (1, -1), (2, -1)]

  check "Reject mutation on a missing opposite ray" <|
    match planePresentation.validateShape with
    | .error _ => false
    | .ok p =>
      if hp : 0 < p.labels.size then
        match p.mutate ⟨0, hp⟩ with
        | .error .missingOppositeRay => true
        | _ => false
      else false

  check "Check the auxiliary mutation isometry in a rank-ten presentation" <|
    let raw : RawPresentation :=
      ⟨#[(1, 0), (0, 1), (-1, 0), (0, -1)], #[0, 0, 1, 1, 2, 2, 3, 3], 4, #[], #[0, 1, 2, 3]⟩
    match raw.validateShape with
    | .error _ => false
    | .ok p =>
      if hp : 0 < p.labels.size then
        match p.mutate ⟨0, hp⟩ with
        | .error _ => false
        | .ok r =>
          match r.validateAuxiliaryPullback, r.shape.coordinates with
          | .ok checked, .ok _ =>
            let certified := r.auxiliaryPullback.equivalence
            let q := r.shape
            decide (∀ i : Fin q.fan.rays.size ⊕ Fin q.labels.size,
              certified (q.generator i) = checked.equivalence (q.generator i))
          | _, _ => false
      else false

  check "Mutate along an axis with labels at both ends, then apply the inverse frame" <|
    let raw : RawPresentation :=
      ⟨#[(1, 0), (0, 1), (-1, 0), (0, -1)], #[0, 2, 0, 1], 4, #[], #[0, 1, 2, 3]⟩
    match raw.validateShape with
    | .error _ => false
    | .ok p =>
      if hp : 0 < p.labels.size then
        let k : Fin p.labels.size := ⟨0, hp⟩
        match p.mutate k with
        | .error _ => false
        | .ok r =>
          match r.shape.mutate (finCongr r.labels_size.symm k) with
          | .error _ => false
          | .ok s =>
            r.shape.fan.rays == #[(1, 0), (0, 1), (-1, 0), (1, -1)] &&
              r.shape.labels.map Fin.val == #[2, 2, 0, 1] &&
              s.shape.fan.rays.map (fun (x, y) => (x + y, y)) == p.fan.rays &&
              s.shape.labels.map Fin.val == p.labels.map Fin.val
      else false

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
