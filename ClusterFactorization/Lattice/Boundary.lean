/-
Copyright (c) 2026 The ClusterFactorization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ClusterFactorization contributors
-/

module

public import ClusterFactorization.Lattice.Coordinates
public import ClusterFactorization.Presentation

/-!
# Boundary classes in auxiliary coordinates

The label of an interior exceptional generator determines which toric boundary
class is changed by that generator.
-/

public section

namespace ClusterFactorization.PresentationShape

/-- The auxiliary lattice coordinates of a presentation, before boundary contraction. -/
abbrev LatticeCoordinates (p : PresentationShape) := p.fan.Coordinates p.labels.size

/-- The exceptional class of an interior label in the auxiliary lattice. -/
def exceptional (p : PresentationShape) (i : Fin p.labels.size) : p.LatticeCoordinates :=
  Pi.single (.inr i) 1

/-- The strict boundary class at a ray, subtracting the labels on that ray. -/
def boundaryClass (p : PresentationShape) (j : Fin p.fan.rays.size) : p.LatticeCoordinates :=
  p.fan.toricBoundary p.labels.size j - ∑ i with p.labels[i] = j, p.exceptional i

/-- The canonical class of the auxiliary boundary lattice. -/
def canonicalClass (p : PresentationShape) : p.LatticeCoordinates :=
  -∑ j : Fin p.fan.rays.size, p.boundaryClass j

end ClusterFactorization.PresentationShape
