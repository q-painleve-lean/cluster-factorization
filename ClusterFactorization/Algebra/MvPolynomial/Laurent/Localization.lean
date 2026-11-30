/-
Copyright (c) 2026 The ClusterFactorization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ClusterFactorization contributors
-/

module

public import TauCeti.Algebra.MvPolynomial.Laurent.Basic
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.RingTheory.Localization.Away.Basic

import TauCeti.RingTheory.Localization.Defs


/-! # Localization of the Laurent ring inside its function field -/

public section

noncomputable section

namespace ClusterFactorization.LaurentChart

open TauCeti

variable {K : Type*} [Field K]

local notation "Laurent" => LaurentRing K (Option Unit)
local notation "FunctionField" => FractionRing Laurent
local notation "Away[" q "]" => Localization.Away q

/-- The localization at a nonzero Laurent polynomial embeds into its fraction field. -/
def laurentAwayEmbedding (q : Laurent) (hq : q ≠ 0) : Away[q] →ₐ[K] FunctionField :=
  IsLocalization.Away.liftAlgHom q (f := IsScalarTower.toAlgHom K Laurent FunctionField)
    (isUnit_iff_ne_zero.mpr (fun zero => hq ((IsFractionRing.injective Laurent FunctionField)
      (zero.trans (map_zero _).symm))))

/-- The localization embedding is injective. -/
theorem laurentAwayEmbedding_injective (q : Laurent) (hq : q ≠ 0) :
    Function.Injective (laurentAwayEmbedding q hq) := by
  unfold laurentAwayEmbedding
  apply IsLocalization.lift_injective_of_injective
  exact IsFractionRing.injective Laurent FunctionField

/-- On Laurent polynomials the localization embedding is the usual fraction-field inclusion. -/
theorem laurentAwayEmbedding_algebraMap (q : Laurent) (hq : q ≠ 0) (f : Laurent) :
    laurentAwayEmbedding q hq (algebraMap Laurent (Away[q]) f) = algebraMap Laurent FunctionField f := by
  rw [laurentAwayEmbedding, IsLocalization.Away.liftAlgHom_apply, IsLocalization.Away.lift_eq]
  rfl

end ClusterFactorization.LaurentChart
