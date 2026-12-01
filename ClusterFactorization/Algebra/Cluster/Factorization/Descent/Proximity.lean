/-
Copyright (c) 2026 The ClusterFactorization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ClusterFactorization contributors
-/

module

public import ClusterFactorization.Algebra.Cluster.Factorization.Descent.Arithmetic
public import ClusterFactorization.Algebra.Cluster.Factorization.Descent.PositiveGoal
public import ClusterFactorization.Data.List.FinRange
public import ClusterFactorization.Geometry.Toric.Algebraic.Lattice.StarSubdivision.Centers

import Mathlib.Data.List.MinMax
import Mathlib.Order.Prod.Lex.Basic

/-! # Selecting centers for descent -/

public section

namespace ClusterFactorization.Descent

/-- Prefer larger multiplicities, then the earlier index in `List.finRangeSum`. -/
@[expose] def centerPriority {corners labels : ℕ} (m : Fin corners ⊕ Fin labels → ℤ)
    (c : Fin corners ⊕ Fin labels) : Lex (ℤ × ℕᵒᵈ) :=
  toLex (m c, OrderDual.toDual (finSumFinEquiv c).val)

/-- The coordinates of a plane class give exactly the intersection
multiplicities of its total-transform centers. -/
private theorem planePathCoefficients_multiplicities (p : PresentationShape) (path : Fan.StarPath planeFan p.fan)
    (x : p.LatticeCoordinates) :
    let y := planePathCoefficients p path x
    centerMultiplicity p path x = Sum.elim y.2.1 y.2.2 := by
  funext c
  cases c with
  | inl j =>
    rw [centerMultiplicity_corner, path.pairing_cornerExceptional]
    exact (planePathCoefficients_corner p path x j).symm
  | inr j =>
    rw [centerMultiplicity_label, PresentationShape.exceptional, path.pairing_label]
    exact (planePathCoefficients_label p path x j).symm

/-- Every center of a positive-degree square-one plane class has strictly smaller multiplicity. -/
theorem planeCenterMultiplicity_lt_degree (p : PresentationShape) (path : Fan.StarPath planeFan p.fan)
    (x : p.LatticeCoordinates) (c : Fin path.edges.length ⊕ Fin p.labels.size)
    (degree : 0 < planeDegree p path x) (square : (p.fan.gram p.labels.size).toBilin' x x = 1) :
    centerMultiplicity p path x c < planeDegree p path x := by
  let y := planePathCoefficients p path x
  let m := centerMultiplicity p path x
  have hdeg : planeDegree p path x = y.1 := planeDegree_eq_coefficient p path x
  have hmult : m = Sum.elim y.2.1 y.2.2 := planePathCoefficients_multiplicities p path x
  have hx : planePathClass p path y.1 y.2.1 y.2.2 = x := planePathClass_coefficients p path x
  rw [← hx, planePathClass_pairing, ← hmult] at square
  have bound : m c * m c ≤ ∑ i, m i * m i :=
    Finset.single_le_sum (fun i _ => mul_self_nonneg (m i)) (Finset.mem_univ c)
  rw [hdeg] at degree ⊢
  change m c < y.1
  by_contra! hm
  have hsq := mul_le_mul hm hm degree.le (degree.le.trans hm)
  omega

/-- Maximize multiplicity on one base ray. Ties give priority to the earliest corner
and then to the original order of the interior labels. -/
def findMaxCenterOnRay (p : PresentationShape)
    {base : Fan} (path : Fan.StarPath base p.fan) (H : p.LatticeCoordinates)
    (nonnegative : ∀ c, 0 ≤ centerMultiplicity p path H c)
    (boundary : ∀ u, 0 ≤ (p.fan.gram p.labels.size).toBilin' H (p.boundaryClass u))
    (u : Fin base.rays.size) :
    Option { c // IsProperCenter p path c ∧ OnBaseRay p path u c ∧
      ∀ d, OnBaseRay p path u d → centerMultiplicity p path H d ≤ centerMultiplicity p path H c } :=
  let M := centerMultiplicity p path H
  let centers := (List.finRangeSum path.edges.length p.labels.size).filter fun c => decide (OnBaseRay p path u c)
  let score := centerPriority M
  match h : centers.argmax score with
  | none => none
  | some c => by
    have winner : c ∈ centers.argmax score := Option.mem_def.mpr h
    have incidence : OnBaseRay p path u c :=
      of_decide_eq_true (List.mem_filter.mp (List.argmax_mem winner)).2
    have score_le (d) (hd : OnBaseRay p path u d) : score d ≤ score c :=
      List.le_of_mem_argmax (List.mem_filter.mpr ⟨List.mem_finRangeSum d, decide_eq_true hd⟩) winner
    have maximum (d) (hd : OnBaseRay p path u d) : M d ≤ M c := by
      rcases Prod.Lex.toLex_le_toLex.mp (score_le d hd) with less | ⟨eq, _⟩
      · exact less.le
      · exact eq.le
    refine some ⟨c, ?_, incidence, maximum⟩
    cases c with
    | inr i => exact incidence.label_proper
    | inl j =>
      apply (isProperCenter_inl p path j).mpr
      intro i
      by_contra hj
      have earlier : i < j := lt_of_not_ge fun ge => hj (path.cornerIncidence_eq_zero i j ge)
      have before : OnBaseRay p path u (.inl i) := (onBaseRay_inl p path u i).mpr
        (path.rayIncidence_ne_zero_of_corner u i j ((onBaseRay_inl p path u j).mp incidence) hj)
      have le : M (.inl j) ≤ M (.inl i) := cornerMultiplicity_le_of_incidence p path H nonnegative boundary hj
      have better : score (.inl j) < score (.inl i) := by
        apply Prod.Lex.toLex_lt_toLex.mpr
        rcases le.lt_or_eq with low | tie
        · exact Or.inl low
        · refine Or.inr ⟨tie, ?_⟩
          rw [OrderDual.toDual_lt_toDual, finSumFinEquiv_apply_left, finSumFinEquiv_apply_left]
          exact earlier
      exact (not_lt_of_ge (score_le (.inl i) before)) better

/-- An empty maximum search certifies absence of all incident centers. -/
theorem findMaxCenterOnRay_none_iff (p : PresentationShape)
    {base : Fan} (path : Fan.StarPath base p.fan) (H : p.LatticeCoordinates)
    (nonnegative : ∀ c, 0 ≤ centerMultiplicity p path H c)
    (boundary : ∀ u, 0 ≤ (p.fan.gram p.labels.size).toBilin' H (p.boundaryClass u))
    (u : Fin base.rays.size) :
    Descent.findMaxCenterOnRay p path H nonnegative boundary u = none ↔
      ∀ c, ¬ OnBaseRay p path u c := by
  unfold Descent.findMaxCenterOnRay
  dsimp only
  split
  · rename_i empty
    simp only [true_iff]
    intro c hc
    have hmem : c ∈ (List.finRangeSum path.edges.length p.labels.size).filter
        (fun j => decide (OnBaseRay p path u j)) :=
      List.mem_filter.mpr ⟨List.mem_finRangeSum c, decide_eq_true hc⟩
    rw [List.argmax_eq_none.mp empty] at hmem
    exact List.not_mem_nil hmem
  · rename_i c found
    simp only [reduceCtorEq, false_iff]
    exact fun h => h c (of_decide_eq_true (List.mem_filter.mp (List.argmax_mem (Option.mem_def.mpr found))).2)

/-- A high multiplicity reaches a proper center by following the corner incidences backwards. -/
theorem high_properLabel_or_corner (p : PresentationShape)
    {f : Fan} (path : Fan.StarPath f p.fan) (H : p.LatticeCoordinates)
    (nonnegative : ∀ c, 0 ≤ centerMultiplicity p path H c)
    (boundary : ∀ u, 0 ≤ (p.fan.gram p.labels.size).toBilin' H (p.boundaryClass u))
    (weight threshold : ℤ) (hw : 0 ≤ weight)
    (c : Fin path.edges.length ⊕ Fin p.labels.size)
    (high : threshold < weight * centerMultiplicity p path H c) :
    ((∃ i, c = .inr i) ∧ IsProperCenter p path c) ∨ ∃ j : Fin path.edges.length,
      IsProperCenter p path (.inl j) ∧ threshold < weight * centerMultiplicity p path H (.inl j) := by
  let M := centerMultiplicity p path H
  let C (i : Fin path.edges.length) := M (.inl i)
  let L (i : Fin p.labels.size) := M (.inr i)
  have hC (i : Fin path.edges.length) : 0 ≤ C i :=
    nonnegative (.inl i)
  have hL (i : Fin p.labels.size) : 0 ≤ L i :=
    nonnegative (.inr i)
  have hInc (i j : Fin path.edges.length) : 0 ≤ path.cornerIncidence i j := by
    rcases path.cornerIncidence_zero_or_one i j with h | h
    · exact h.symm ▸ le_rfl
    · exact h.symm ▸ zero_le_one
  let cornerSum (i : Fin path.edges.length) := ∑ j, C j * path.cornerIncidence i j
  let labelSum (i : Fin path.edges.length) := ∑ k with p.labels[k] = path.cornerPosition i, L k
  have hcorner (i : Fin path.edges.length) : 0 ≤ cornerSum i :=
    Finset.sum_nonneg fun j _ => mul_nonneg (hC j) (hInc i j)
  have hp (i : Fin path.edges.length) : cornerSum i + labelSum i ≤ C i := by
    simpa only [cornerSum, labelSum, C, L, M, centerMultiplicity_corner, centerMultiplicity_label]
      using corner_proximity_of_nonneg p path H boundary i
  have climb (j : Fin path.edges.length) (hj : threshold < weight * C j) :
      ∃ i : Fin path.edges.length, IsProperCenter p path (.inl i) ∧
        threshold < weight * M (.inl i) := by
    revert hj
    induction j using (measure (Fin.val : Fin path.edges.length → ℕ)).wf.induction with
    | h i ih =>
      intro hj
      by_cases hi : IsProperCenter p path (.inl i)
      · exact ⟨i, hi, hj⟩
      · rw [isProperCenter_inl] at hi
        push Not at hi
        obtain ⟨k, hk⟩ := hi
        have before : k < i := lt_of_not_ge fun h => hk (path.cornerIncidence_eq_zero k i h)
        have hc : C i ≤ C k := cornerMultiplicity_le_of_incidence p path H nonnegative boundary hk
        exact ih k before (hj.trans_le (mul_le_mul_of_nonneg_left hc hw))
  cases c with
  | inl j => exact Or.inr (climb j high)
  | inr k =>
    by_cases hk : IsProperCenter p path (.inr k)
    · exact Or.inl ⟨⟨k, rfl⟩, hk⟩
    · rw [isProperCenter_inr] at hk
      push Not at hk
      obtain ⟨i, hi⟩ := hk
      have single : L k ≤ labelSum i :=
        Finset.single_le_sum (fun j _ => hL j) (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hi⟩)
      have hl : L k ≤ C i := by
        have := hp i
        have := hcorner i
        omega
      exact Or.inr (climb i (high.trans_le (mul_le_mul_of_nonneg_left hl hw)))

/-- Search the chosen finite center list in insertion order and then label order. -/
def findProperHighCenterWhere (p : PresentationShape)
    {f : Fan} (path : Fan.StarPath f p.fan) (H : p.LatticeCoordinates) (weight threshold : ℤ)
    (allowed : (Fin path.edges.length ⊕ Fin p.labels.size) → Prop) [DecidablePred allowed] :
    Option { c // (IsProperCenter p path c ∧ threshold < weight * centerMultiplicity p path H c) ∧ allowed c } :=
  let centers := List.finRangeSum path.edges.length p.labels.size
  let eligible c := decide ((IsProperCenter p path c ∧ threshold < weight * centerMultiplicity p path H c) ∧ allowed c)
  match h : centers.find? eligible with
  | some c =>
    have hc : eligible c = true := List.find?_some h
    some ⟨c, of_decide_eq_true hc⟩
  | none => none

/-- The center search fails exactly when every eligible center is at or below the threshold. -/
theorem findProperHighCenterWhere_none_iff (p : PresentationShape)
    {f : Fan} (path : Fan.StarPath f p.fan) (H : p.LatticeCoordinates) (weight threshold : ℤ)
    (allowed : (Fin path.edges.length ⊕ Fin p.labels.size) → Prop) [DecidablePred allowed] :
    Descent.findProperHighCenterWhere p path H weight threshold allowed = none ↔
      ∀ c, IsProperCenter p path c → allowed c → weight * centerMultiplicity p path H c ≤ threshold := by
  unfold Descent.findProperHighCenterWhere
  dsimp only
  split
  · rename_i c hc
    simp only [reduceCtorEq, false_iff]
    intro h
    have hb := List.find?_some hc
    have hs : (IsProperCenter p path c ∧ threshold <
        weight * centerMultiplicity p path H c) ∧ allowed c :=
      of_decide_eq_true hb
    exact (not_lt_of_ge (h c hs.1.1 hs.2)) hs.1.2
  · rename_i h
    simp only [true_iff]
    intro c hp ha
    by_contra! high
    exact List.find?_eq_none.mp h c (List.mem_finRangeSum c) (decide_eq_true ⟨⟨hp, high⟩, ha⟩)

/-- The plane square and canonical degree force a high center in degree greater than one. -/
theorem exists_high_plane_center (p : PresentationShape)
    (source : Fan.StarPath planeFan p.fan) (H : p.LatticeCoordinates)
    (nonnegative : ∀ c, 0 ≤ centerMultiplicity p source H c)
    (sq : (p.fan.gram p.labels.size).toBilin' H H = 1)
    (canon : (p.fan.gram p.labels.size).toBilin' p.canonicalClass H = -3)
    (hd : 1 < planeDegree p source H) :
    ∃ c, planeDegree p source H < 3 * centerMultiplicity p source H c := by
  let a := planePathCoefficients p source H
  let m := centerMultiplicity p source H
  have he : planePathClass p source a.1 a.2.1 a.2.2 = H := planePathClass_coefficients p source H
  have hd' : planeDegree p source H = a.1 := planeDegree_eq_coefficient p source H
  have hm : m = Sum.elim a.2.1 a.2.2 := planePathCoefficients_multiplicities p source H
  change (p.fan.gram p.labels.size).toBilin' H H = 1 at sq
  rw [← he, planePathClass_pairing, ← hm] at sq
  change (p.fan.gram p.labels.size).toBilin' p.canonicalClass H = -3 at canon
  rw [← he, canonicalClass_planePath p source, planePathClass_pairing] at canon
  have hs (i : Fin source.edges.length ⊕ Fin p.labels.size) :
      Sum.elim (fun _ => (-1 : ℤ)) (fun _ => -1) i = -1 := by
    cases i <;> rfl
  simp only [hs, neg_one_mul, Finset.sum_neg_distrib, ← hm] at canon
  change 1 < planeDegree p source H at hd
  rw [hd'] at hd
  change ∃ c, planeDegree p source H < 3 * m c
  rw [hd']
  exact exists_plane_high m a.1 hd nonnegative
    (by simpa only [pow_two] using (show (∑ i, m i * m i) = a.1 * a.1 - 1 by omega))
    (by omega)

end ClusterFactorization.Descent

namespace ClusterFactorization.Boundary.AlignedSynchronization

open Descent

/-- The multiplicities of both corner centers and marked labels are nonnegative. -/
theorem centerMultiplicity_nonnegative {input : StructuralInput} (sync : AlignedSynchronization input)
    (marking : input.HasIdentityMarking) (valid : input.Admissible)
    (target : Fan.StarPath planeFan sync.target.action.val.target.shape.fan)
    {f : Fan} (source : Fan.StarPath f sync.source.action.val.target.shape.fan)
    (c : Fin source.edges.length ⊕ Fin sync.source.action.val.target.shape.labels.size) :
    0 ≤ centerMultiplicity _ source (sync.goalClass marking target) c := by
  cases c with
  | inl i =>
    rw [centerMultiplicity_corner]
    exact sync.goalClass_pairing_nonneg marking valid target _
      (PresentationShape.corner_mem_positiveNumericalExceptionals _ source i)
  | inr i =>
    rw [centerMultiplicity_label]
    exact sync.goalClass_pairing_nonneg marking valid target _ (PresentationShape.label_mem_positiveNumericalExceptionals _ i)

/-- Select the first proper plane center whose multiplicity exceeds a third of the degree. -/
def firstPlaneCenter {input : StructuralInput} (sync : AlignedSynchronization input)
    (marking : input.HasIdentityMarking) (valid : input.Admissible)
    (source : Fan.StarPath planeFan sync.source.action.val.target.shape.fan)
    (target : Fan.StarPath planeFan sync.target.action.val.target.shape.fan)
    (large : 1 < planeDegree _ source (sync.goalClass marking target)) :
    let p := sync.source.action.val.target.shape
    let H := sync.goalClass marking target
    { c // IsProperCenter p source c ∧ planeDegree p source H < 3 * centerMultiplicity p source H c } := by
  let p := sync.source.action.val.target.shape
  let H := sync.goalClass marking target
  let degree := planeDegree p source H
  let nonnegative := sync.centerMultiplicity_nonnegative marking valid target source
  let boundary := sync.goalClass_boundary_nonnegative marking target
  let L := sync.pullback marking
  let pairing := sync.pullback_pairing marking
  have high := Descent.exists_high_plane_center p source H nonnegative
    (planeLinePullback_square L pairing target) (planeLinePullback_canonical L pairing (sync.pullback_canonical marking) target)
    large
  have exists_proper : ∃ c, IsProperCenter p source c ∧ degree < 3 * centerMultiplicity p source H c := by
    obtain ⟨c, hc⟩ := high
    rcases Descent.high_properLabel_or_corner p source H nonnegative boundary 3 degree (by decide) c hc with
      ⟨_, proper⟩ | ⟨i, proper, high⟩
    · exact ⟨c, proper, hc⟩
    · exact ⟨.inl i, proper, high⟩
  match checked : Descent.findProperHighCenterWhere p source H 3 degree (fun _ => True) with
  | some c => exact ⟨c.val, c.property.1⟩
  | none => exact False.elim (by
    obtain ⟨c, proper, high⟩ := exists_proper
    have bound := (Descent.findProperHighCenterWhere_none_iff p source H 3 degree (fun _ => True)).mp checked
    exact (not_lt_of_ge (bound c proper trivial)) high)

end ClusterFactorization.Boundary.AlignedSynchronization
