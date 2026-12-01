/-
Copyright (c) 2026 The ClusterFactorization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ClusterFactorization contributors
-/

module

public import ClusterFactorization.Geometry.Toric.Algebraic.Lattice.Hirzebruch.Basic
public import ClusterFactorization.Geometry.Toric.Algebraic.Lattice.StarSubdivision.Centers

/-! # Sections and integer frames of Hirzebruch fans -/

public section

namespace ClusterFactorization.Descent

/-- Compute the total of all center multiplicities on the actual presentation. -/
def RuledRefinement.totalMultiplicity {k : ℕ} {p : PresentationShape}
    (next : RuledRefinement k p.fan) (x : p.LatticeCoordinates) : ℤ :=
  ∑ c, framedCenterMultiplicity p next.view.frame next.view.path x c

theorem RuledRefinement.totalMultiplicity_def {k : ℕ} {p : PresentationShape}
    (next : RuledRefinement k p.fan) (x : p.LatticeCoordinates) :
    let L := (p.fan.gram p.labels.size).toBilin' x
    next.totalMultiplicity x =
      (∑ j : Fin next.view.path.edges.length, L (next.view.frame.coordinates p.labels.size
        (next.view.path.cornerExceptional p.labels.size j))) +
        ∑ i : Fin p.labels.size, L (p.exceptional i) := by
  rw [RuledRefinement.totalMultiplicity, Fintype.sum_sum_type]
  simp only [framedCenterMultiplicity_corner, framedCenterMultiplicity_label]

/-- The normalized degrees and total multiplicity read the same classes on the original presentation. -/
theorem RuledRefinement.coefficients_inFrame {k : ℕ} {p : PresentationShape}
    (refinement : RuledRefinement k p.fan) (H : p.LatticeCoordinates) :
    let e := refinement.view.frame
    let q := p.inFrame e
    let path := refinement.view.path
    let y := hirzebruchPathCoefficients q k refinement.marking path ((p.inFramePullback e).symm H)
    let L := (p.fan.gram p.labels.size).toBilin' H
    let R (j : Fin (hirzebruchFan k).rays.size) :=
      L (e.coordinates p.labels.size (path.pullback p.labels.size
        (refinement.base.toricBoundary p.labels.size (refinement.marking.rays j))))
    (y.sectionCoeff, y.fiberCoeff, y.totalMultiplicity) =
      (R (hirzebruchFiberRay k), R (hirzebruchPositiveSectionRay k), refinement.totalMultiplicity H) := by
  let e := refinement.view.frame
  let q := p.inFrame e
  let path : Fan.StarPath refinement.base q.fan := refinement.view.path
  let A := p.inFramePullback e
  let H' := A.symm H
  have pair (j : Fin (hirzebruchFan k).rays.size) :
      let x (r : ℕ) :=
        refinement.view.path.pullback r (refinement.base.toricBoundary r (refinement.marking.rays j))
      (q.fan.gram q.labels.size).toBilin' (A.symm H) (x _) =
        (p.fan.gram p.labels.size).toBilin' H (e.coordinates p.labels.size (x _)) := by
    let x (r : ℕ) :=
      refinement.view.path.pullback r (refinement.base.toricBoundary r (refinement.marking.rays j))
    have h : (refinement.view.fan.gram q.labels.size).toBilin' (A.symm H) (x q.labels.size) =
        (p.fan.gram p.labels.size).toBilin' H (A (x q.labels.size)) := by
      simpa only [A, LinearEquiv.apply_symm_apply] using
        (p.inFramePullback_pairing e (A.symm H) (x q.labels.size)).symm
    exact h.trans (congrArg ((p.fan.gram p.labels.size).toBilin' H) (p.inFramePullback_family e x))
  have b := (hirzebruchPathCoefficients_pairings q k refinement.marking refinement.view.path (A.symm H)).1
  have a := hirzebruchPathCoefficients_positive_pairing q k refinement.marking refinement.view.path (A.symm H)
  dsimp only
  apply Prod.ext (b.symm.trans (pair _))
  apply Prod.ext (a.symm.trans (pair _))
  let M := framedCenterMultiplicity p e path H
  let indices := inFrameCenterIndex p e path
  rw [HirzebruchCoordinates.totalMultiplicity_def (hirzebruchPathCoefficients q k refinement.marking path H')]
  rw [hirzebruchPathCoefficients_centers q refinement.marking path H']
  have eq (c : Fin path.edges.length ⊕ Fin q.labels.size) :
      centerMultiplicity q path H' c = M (indices c) :=
    centerMultiplicity_inFrame p e path H c
  calc
    _ = ∑ c, M (indices c) := Finset.sum_congr rfl (fun c _ => eq c)
    _ = refinement.totalMultiplicity H := Equiv.sum_comp indices M

end ClusterFactorization.Descent
