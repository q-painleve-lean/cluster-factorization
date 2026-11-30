/-
Copyright (c) 2026 The ClusterFactorization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ClusterFactorization contributors
-/

module

public import ClusterFactorization.Algebra.Cluster.Factorization.Action.Mutation.Prime
public import ClusterFactorization.Algebra.MvPolynomial.Laurent.Localization

/-! # The mutation isomorphism away from the special binomial -/

public section

noncomputable section

namespace ClusterFactorization.LaurentChart

open TauCeti

variable {K : Type*} [Field K]

local notation "Laurent" => LaurentRing K (Option Unit)
local notation "FunctionField" => FractionRing Laurent
local notation "Away[" q "]" => Localization.Away q

private def liftLaurentTransport (q : Laurent) (hq : q ≠ 0) (transport : FunctionField →ₐ[K] FunctionField)
    (power : Option Unit → ℤ)
    (fixes : transport (algebraMap Laurent FunctionField q) = algebraMap Laurent FunctionField q)
    (onVariables : ∀ i : Option Unit,
      transport (algebraMap Laurent FunctionField (LaurentRing.X i)) =
        algebraMap Laurent FunctionField (LaurentRing.X i) * algebraMap Laurent FunctionField q ^ power i) :
    { f : Away[q] →ₐ[K] Away[q] //
      (laurentAwayEmbedding q hq).comp f = transport.comp (laurentAwayEmbedding q hq) } := by
  let binomial := (IsLocalization.Away.algebraMap_isUnit (S := Away[q]) q).unit
  let variableUnit (i : Option Unit) := Units.map (algebraMap Laurent (Away[q])).toMonoidHom (LaurentRing.unitX i)
  let f := LaurentRing.aeval (R := K) fun i => variableUnit i * binomial ^ power i
  let embedding := laurentAwayEmbedding q hq
  let inclusion := IsScalarTower.toAlgHom K Laurent FunctionField
  have onRing : embedding.comp f = transport.comp inclusion := by
    apply LaurentRing.algHom_ext
    intro i
    rw [AlgHom.comp_apply, AlgHom.comp_apply]
    change embedding (f (LaurentRing.X i)) = transport (algebraMap Laurent FunctionField (LaurentRing.X i))
    rw [show f (LaurentRing.X i) = (↑(variableUnit i * binomial ^ power i) : Away[q]) from LaurentRing.aeval_X _ _,
      onVariables]
    change (↑(Units.map embedding.toMonoidHom (variableUnit i * binomial ^ power i)) : FunctionField) = _
    rw [map_mul, map_zpow, Units.val_mul, Units.val_zpow_eq_zpow_val]
    have variableValue : (↑(Units.map embedding.toMonoidHom (variableUnit i)) : FunctionField) =
        algebraMap Laurent FunctionField (LaurentRing.X i) := by
      rw [Units.coe_map, show (↑(variableUnit i) : Away[q]) =
        algebraMap Laurent (Away[q]) (LaurentRing.X i) from by
          change (↑(Units.map (algebraMap Laurent (Away[q])).toMonoidHom
            (LaurentRing.unitX i)) : Away[q]) = _
          rw [Units.coe_map, LaurentRing.val_unitX]
          rfl]
      exact laurentAwayEmbedding_algebraMap _ _ _
    have binomialValue : (↑(Units.map embedding.toMonoidHom binomial) : FunctionField) =
        algebraMap Laurent FunctionField q := by
      rw [Units.coe_map, show (↑binomial : Away[q]) = algebraMap Laurent (Away[q]) q from IsUnit.unit_spec _]
      exact laurentAwayEmbedding_algebraMap _ _ _
    rw [variableValue, binomialValue]
  have unit : IsUnit (f q) := by
    suffices same : f q = algebraMap Laurent (Away[q]) q from
      same ▸ IsLocalization.Away.algebraMap_isUnit q
    apply laurentAwayEmbedding_injective q hq
    have value := DFunLike.congr_fun onRing q
    change embedding (f q) = transport (algebraMap Laurent FunctionField q) at value
    rw [value, fixes]
    exact (laurentAwayEmbedding_algebraMap q hq q).symm
  refine ⟨IsLocalization.Away.liftAlgHom q unit, ?_⟩
  apply IsLocalization.algHom_ext (Submonoid.powers q)
  apply AlgHom.ext
  intro z
  change embedding (IsLocalization.Away.liftAlgHom q unit (algebraMap Laurent (Away[q]) z)) =
    transport (embedding (algebraMap Laurent (Away[q]) z))
  rw [IsLocalization.Away.liftAlgHom_apply, IsLocalization.Away.lift_eq, laurentAwayEmbedding_algebraMap]
  exact DFunLike.congr_fun onRing z

private theorem torusMonomial_variable (i : Option Unit) :
    torusMonomial K (exponentPair (Finsupp.single i (1 : ℤ))) =
      algebraMap Laurent FunctionField (LaurentRing.X i) := by
  rw [torusMonomial_eq_single, LinearEquiv.symm_apply_apply, LaurentRing.X_def]

private def mutationAwayAut (h v : ℤ × ℤ) (d : rayDet h v = 1) (c : Kˣ) :
    { f : Away[mutationLaurentBinomial v c] ≃ₐ[K] Away[mutationLaurentBinomial v c] //
      let q := mutationLaurentBinomial v c
      let incl := laurentAwayEmbedding q (prime_mutationLaurentBinomial h v d c).ne_zero
      incl.comp f.toAlgHom = (mutationPullback h v d c).toAlgHom.comp incl } := by
  let q := mutationLaurentBinomial v c
  have hq : q ≠ 0 := (prime_mutationLaurentBinomial h v d c).ne_zero
  let incl := laurentAwayEmbedding q hq
  let transport := mutationPullback h v d c
  let normal (i : Option Unit) := rayDet (exponentPair (Finsupp.single i (1 : ℤ))) v
  have map_q : transport (algebraMap Laurent FunctionField q) = algebraMap Laurent FunctionField q := by
    change transport (algebraMap Laurent FunctionField (mutationLaurentBinomial v c)) = _
    rw [algebraMap_mutationLaurentBinomial]
    exact mutationPullback_binomial h v d c
  let forward := liftLaurentTransport q hq transport.toAlgHom (fun i => -normal i) map_q (by
    intro i
    rw [← torusMonomial_variable (K := K) i, algebraMap_mutationLaurentBinomial]
    exact mutationPullback_monomial h v d c _)
  let inverse := liftLaurentTransport q hq transport.symm.toAlgHom normal (by
    apply transport.injective
    change transport (transport.symm (algebraMap Laurent FunctionField q)) =
      transport (algebraMap Laurent FunctionField q)
    rw [AlgEquiv.apply_symm_apply, map_q]) (by
    intro i
    rw [← torusMonomial_variable (K := K) i, algebraMap_mutationLaurentBinomial]
    exact mutationPullback_symm_monomial h v d c _)
  have fw (a : Away[q]) : incl (forward.val a) = transport (incl a) :=
    DFunLike.congr_fun forward.property a
  have inv (a : Away[q]) : incl (inverse.val a) = transport.symm (incl a) :=
    DFunLike.congr_fun inverse.property a
  refine ⟨AlgEquiv.ofAlgHom forward.val inverse.val ?_ ?_, forward.property⟩
  · apply AlgHom.ext
    intro a
    apply laurentAwayEmbedding_injective q hq
    change incl (forward.val (inverse.val a)) = incl a
    rw [fw, inv, AlgEquiv.apply_symm_apply]
  · apply AlgHom.ext
    intro a
    apply laurentAwayEmbedding_injective q hq
    change incl (inverse.val (forward.val a)) = incl a
    rw [inv, fw, AlgEquiv.symm_apply_apply]

private def awayEquivOfAssociated (q' q : Laurent) (associated : Associated q' q) :
    Away[q'] ≃ₐ[K] Away[q] := by
  letI : IsLocalization.Away q' (Away[q]) :=
    IsLocalization.Away.of_associated associated.symm
  exact (IsLocalization.algEquiv (Submonoid.powers q') (Away[q']) (Away[q])).restrictScalars K

private theorem awayEquivOfAssociated_algebraMap (q' q : Laurent) (associated : Associated q' q)
    (a : Laurent) :
    awayEquivOfAssociated q' q associated (algebraMap Laurent (Away[q']) a) =
      algebraMap Laurent (Away[q]) a := by
  let _ : IsLocalization.Away q' (Away[q]) :=
    IsLocalization.Away.of_associated associated.symm
  exact (IsLocalization.algEquiv (Submonoid.powers q') (Away[q']) (Away[q])).commutes a

private theorem laurentAwayEmbedding_of_associated (q' q : Laurent) (associated : Associated q' q)
    (hq' : q' ≠ 0) (hq : q ≠ 0) (x : Away[q']) :
    laurentAwayEmbedding q hq (awayEquivOfAssociated q' q associated x) =
      laurentAwayEmbedding q' hq' x := by
  have commutes :
      (laurentAwayEmbedding q hq).comp (awayEquivOfAssociated q' q associated).toAlgHom =
        laurentAwayEmbedding q' hq' := by
    apply IsLocalization.algHom_ext (Submonoid.powers q')
    apply AlgHom.ext
    intro a
    change laurentAwayEmbedding q hq (awayEquivOfAssociated q' q associated (algebraMap Laurent (Away[q']) a)) =
      laurentAwayEmbedding q' hq' (algebraMap Laurent (Away[q']) a)
    rw [awayEquivOfAssociated_algebraMap, laurentAwayEmbedding_algebraMap, laurentAwayEmbedding_algebraMap]
  exact DFunLike.congr_fun commutes x

/-- The target localization away from the reverse binomial maps isomorphically
to the source localization away from the original binomial. -/
def mutationAwayEquiv (h v : ℤ × ℤ) (d : rayDet h v = 1) (c : Kˣ) :
    Away[mutationLaurentBinomial (-v) c⁻¹] ≃ₐ[K] Away[mutationLaurentBinomial v c] :=
  (awayEquivOfAssociated _ _ (mutationLaurentBinomial_associated v c)).trans (mutationAwayAut h v d c).val

/-- The localization equivalence induces the specified Laurent function-field pullback. -/
theorem mutationAwayEquiv_apply (h v : ℤ × ℤ) (d : rayDet h v = 1) (c : Kˣ)
    (x : Away[mutationLaurentBinomial (-v) c⁻¹]) :
    let q := mutationLaurentBinomial v c
    let q' := mutationLaurentBinomial (-v) c⁻¹
    let prime := prime_mutationLaurentBinomial h v d c
    let prime' : Prime q' := (mutationLaurentBinomial_associated v c).prime_iff.mpr prime
    laurentAwayEmbedding q prime.ne_zero (mutationAwayEquiv h v d c x) =
      mutationPullback h v d c (laurentAwayEmbedding q' prime'.ne_zero x) := by
  dsimp only
  rw [mutationAwayEquiv, AlgEquiv.trans_apply]
  let q := mutationLaurentBinomial v c
  have hq : q ≠ 0 := (prime_mutationLaurentBinomial h v d c).ne_zero
  let associated := mutationLaurentBinomial_associated v c
  let moved := awayEquivOfAssociated _ _ associated x
  have relation :
      laurentAwayEmbedding q hq ((mutationAwayAut h v d c).val moved) =
        mutationPullback h v d c (laurentAwayEmbedding q hq moved) :=
    DFunLike.congr_fun (mutationAwayAut h v d c).property moved
  change laurentAwayEmbedding q hq ((mutationAwayAut h v d c).val moved) = _
  rw [relation]
  have hq' := (associated.prime_iff.mpr (prime_mutationLaurentBinomial h v d c)).ne_zero
  exact congrArg (mutationPullback h v d c)
    (laurentAwayEmbedding_of_associated _ q associated hq' hq x)

end ClusterFactorization.LaurentChart
