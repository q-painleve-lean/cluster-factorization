/-
Copyright (c) 2026 The ClusterFactorization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ClusterFactorization contributors
-/

module

public import Mathlib.LinearAlgebra.PerfectPairing.Basic
public import Mathlib.LinearAlgebra.Pi
public import Mathlib.RingTheory.OrzechProperty

/-! # Perfect pairings in finite coordinates -/

public section

namespace LinearMap.BilinForm

/-- A form surjective onto the dual of finite coordinates is perfect over an Orzech ring. -/
theorem isPerfPair_of_surjective_pi {R I : Type*} [CommRing R] [OrzechProperty R]
    [Fintype I] [DecidableEq I] (B : LinearMap.BilinForm R (I → R))
    (surj : Function.Surjective B) : B.IsPerfPair := by
  let e := LinearEquiv.piRing R R I R
  apply LinearMap.IsPerfPair.of_bijective
  exact OrzechProperty.bijective_of_surjective_of_injective e.symm.toLinearMap B e.symm.injective surj

end LinearMap.BilinForm
