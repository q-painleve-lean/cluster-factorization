/-
Copyright (c) 2026 The ClusterFactorization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ClusterFactorization contributors
-/
import ClusterFactorization
import ProofWidgets.Component.HtmlDisplay

/-! # Computing signed boundary factorizations

Open this file in VS Code and put the cursor on a `#html` command to see that example
in the Lean InfoView. Blue rays are retained, orange rays are contracted, and a ring marks
the boundary origin. The number by a ray counts its interior labels.

Each panel runs `factorize` on the given lattice isometry, independently replays the output,
and shows the recovered fan, word, and integer matrix.
-/

open ClusterFactorization ProofWidgets
open Lean (Json toJson)

namespace BoundaryFactorizationDemo

private def plane : RawPresentation :=
  ⟨#[(1, 0), (0, 1), (-1, -1)], #[0, 1], 3, #[], #[0, 1, 2]⟩

private def square : RawPresentation :=
  ⟨#[(1, 0), (0, 1), (-1, 0), (0, -1)], #[0, 1], 4, #[], #[0, 1, 2, 3]⟩

private def twoComponents : RawPresentation :=
  ⟨#[(1, 0), (0, 1), (-1, -1)], #[0, 2, 2], 2, #[1], #[0, 1, 2]⟩

private def presentation (raw : RawPresentation) : Except String Boundary.ValidatedPresentation :=
  raw.validate.mapError reprStr

private def moveName : Move → String
  | .star u v => s!"Star {u} · {v}"
  | .unstar u => s!"Unstar {u}"
  | .mutate k => s!"Mutate label {k}"
  | .reframe A => s!"Frame [{A 0 0}, {A 0 1}; {A 1 0}, {A 1 1}]"
  | .relabel order => s!"Relabel {reprStr order}"
  | .reverseOrientation => "Reverse orientation"
  | .rotateBoundary shift => s!"Move boundary origin by {shift}"
  | .rotateRays shift => s!"Rotate ray array by {shift}"
  | .reorderHistory steps => s!"Reorder contractions {reprStr steps}"

private def rayDiagram (p : Boundary.ValidatedPresentation) (name : String) : ProofWidgets.Html := Id.run do
  let s := p.shape
  let rays := s.fan.rays
  let contracted := s.contractionRays
  let origin := rays[s.offset]
  let extent : ℤ := rays.foldl (fun r u => max r (max |u.1| |u.2|)) 1
  let canvas : Array ProofWidgets.Html := #[
    jsx%{<title>{.text name}</title>},
    jsx%{<rect width="224" height="224" rx="8" fill="#f8fafc" />},
    jsx%{<line x1="12" y1="112" x2="212" y2="112" stroke="#cbd5e1" />},
    jsx%{<line x1="112" y1="12" x2="112" y2="212" stroke="#cbd5e1" />},
    jsx%{<circle cx="112" cy="112" r="3" fill="#334155" />}]
  let canvas := rays.toList.zipIdx.foldl (fun children (u, index) => Id.run do
    let x := toString (112 + 80 * u.1 / extent)
    let y := toString (112 - 80 * u.2 / extent)
    let labelX := toString (112 + 96 * u.1 / extent)
    let labelY := toString (116 - 96 * u.2 / extent)
    let color := if u ∈ contracted then "#b45309" else "#0369a1"
    let count := s.labels.toList.countP (fun i => i.val == index)
    let tooltip := s!"{u}, {count} interior labels"
    let children := children.push jsx%{
      <g><title>{.text tooltip}</title>
        <line x1="112" y1="112" x2={x} y2={y} stroke={color} strokeWidth="2.5" />
        <circle cx={x} cy={y} r="4" fill={color} />
      </g>}
    let children := if u = origin then children.push jsx%{
        <circle cx={x} cy={y} r="9" fill="none" stroke="#111827" strokeWidth="2" />}
      else children
    return if count = 0 then children else children.push jsx%{
      <text x={labelX} y={labelY} textAnchor="middle" fill="#1e293b" fontSize="12">
        {.text (toString count)}
      </text>}) canvas
  let svg := ProofWidgets.Html.element "svg"
    #[("viewBox", toJson "0 0 224 224"), ("width", toJson "190"), ("role", toJson "img"),
      ("aria-label", toJson name)] canvas
  return jsx%{<figure><figcaption>{.text name}</figcaption>{svg}</figure>}

private def showResult (title : String) (input : StructuralInput) (admissible : input.Admissible) :
    Except String ProofWidgets.Html := do
  let result := factorize input admissible
  let checked ← (replayStructural input.source result.val).mapError reprStr
  let recovered := checked.val
  unless recovered.source.shape.toRaw == input.source.shape.toRaw &&
      recovered.target.shape.toRaw == input.target.shape.toRaw &&
      matrixRows recovered.matrix == matrixRows input.matrix &&
      decide (recovered.marking.orientation = input.marking.orientation) &&
      recovered.marking.shift.val == input.marking.shift.val do
    throw "Independent replay did not recover the input."
  let info := s!"rank {recovered.source.rank} · sign {recovered.marking.orientation.sign} · shift {recovered.marking.shift.val} · {result.val.length} moves"
  let diagrams := #[rayDiagram recovered.source "Source fan", rayDiagram recovered.target "Replayed target fan"]
  let moveList := result.val.toArray.map fun move => jsx%{<li>{.text (moveName move)}</li>}
  let matrix := (matrixRows recovered.matrix).map fun row =>
    ProofWidgets.Html.element "tr" #[] (row.map fun x => jsx%{<td>{.text (toString x)}</td>})
  return jsx%{
    <section>
      <h3>{.text title}</h3>
      <p>{.text info}</p>
      <p>Independent replay recovered the target, matrix, orientation and shift.</p>
      {ProofWidgets.Html.element "div" #[("style", Json.mkObj [("display", toJson "flex"), ("flexWrap", toJson "wrap")])] diagrams}
      {ProofWidgets.Html.element "ol" #[] moveList}
      <details><summary>Recovered pullback matrix</summary>{ProofWidgets.Html.element "table" #[] matrix}</details>
    </section>}

private def subdivision (inverse : Bool) : Except String ProofWidgets.Html := do
  let p ← presentation plane
  let edge : Fin p.shape.cycle.vertices.length := ⟨0, by
    rw [p.shape.cycle_length]
    exact Nat.zero_lt_of_lt p.shape.offset.isLt⟩
  let step := PresentationShape.starStructuralStep p edge
  if inverse then showResult "Inverse subdivision between distinct presentations" step.input.symm step.admissible.symm
  else showResult "Star subdivision between distinct presentations" step.input step.admissible

private def mutation : Except String ProofWidgets.Html := do
  let p ← presentation square
  if hk : 0 < p.shape.labels.size then
    let move ← (p.shape.mutate ⟨0, hk⟩).mapError reprStr
    let step := move.auxiliaryPullback.structuralStep (source := p)
    showResult "Mutation at label 0" step.input move.auxiliaryPullback.structuralStep_admissible
  else throw "The input must have a label 0."

private def reversal : Except String ProofWidgets.Html := do
  let p ← presentation twoComponents
  match seen : PresentationShape.reverseOrientationStructural p with
  | .error e => throw (reprStr e)
  | .ok step =>
    have admissible : step.val.Admissible := by
      obtain ⟨a, checked, _, property⟩ := PresentationShape.reverseOrientationStructural_succeeds p
      exact (Except.ok.inj (checked.symm.trans seen)) ▸ property
    showResult "Orientation reversal with two boundary components" step.val admissible

private def rotation : Except String ProofWidgets.Html := do
  let p ← presentation plane
  if hn : 1 < p.shape.n then
    let shift : Fin p.shape.n := ⟨1, hn⟩
    match seen : PresentationShape.rotateBoundaryStructural p shift with
    | .error e => throw (reprStr e)
    | .ok step =>
      have admissible : step.val.Admissible := by
        obtain ⟨a, checked, _, property⟩ := PresentationShape.rotateBoundaryStructural_succeeds p shift
        exact (Except.ok.inj (checked.symm.trans seen)) ▸ property
      showResult "Boundary origin shifted by one component" step.val admissible
  else throw "The input must have at least two boundary components."

private def render : Except String ProofWidgets.Html → ProofWidgets.Html
  | .ok html => html
  | .error message => jsx%{<strong>{.text message}</strong>}

#html render (subdivision false)
#html render (subdivision true)
#html render mutation
#html render reversal
#html render rotation

end BoundaryFactorizationDemo
