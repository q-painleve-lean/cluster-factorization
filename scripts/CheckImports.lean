import Lean

open Lean

private def forbiddenPrefixes : List Name :=
  [`QPainleve, `Mathlib.AlgebraicGeometry, `TauCeti.AlgebraicGeometry,
    `TauCeti.Algebra.AlgebraicGroup, `TauCeti.Geometry.AlgebraicGeometry]

private def forbiddenToricComponents : List String :=
  ["Over", "DenseTorus", "TorusAction", "RationalMap"]

private def forbiddenToricComponent (component : Name) : Bool :=
  let name := component.toString
  name.endsWith "Scheme" || forbiddenToricComponents.contains name

private def forbidden (mod : Name) : Bool :=
  forbiddenPrefixes.any (·.isPrefixOf mod) ||
    ((`TauCeti.Geometry.Toric.Algebraic).isPrefixOf mod &&
      mod.components.any forbiddenToricComponent)

def main (args : List String) : IO Unit := do
  let roots := if args.isEmpty then ["ClusterFactorization"] else args
  initSearchPath (← findSysroot)
  let imports := roots.toArray.map fun root : String => ({ module := root.toName } : Import)
  let env ← importModules imports {}
  let bad := env.header.moduleNames.filter forbidden
  unless bad.isEmpty do
    throw <| IO.userError s!"Forbidden imports: {bad.toList}"
  IO.println s!"Checked {env.header.moduleNames.size} modules reachable from {roots}."
